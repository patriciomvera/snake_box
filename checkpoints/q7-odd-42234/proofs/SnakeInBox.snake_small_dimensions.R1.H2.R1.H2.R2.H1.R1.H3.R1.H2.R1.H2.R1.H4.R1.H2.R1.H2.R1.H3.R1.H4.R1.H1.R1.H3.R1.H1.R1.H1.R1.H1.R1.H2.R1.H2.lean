import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1822003 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1908953) (lf 286739) (lf 286739)) (node (lf 1035927981531660455) (lf 116559507521576) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1026937276696404162) (lf 9298154428528259072156)) (node (node (lf 954862087250813074) (lf 3260685) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12684992677) (lf 125357748158536) (lf 12684992677) (lf 12684992677)) (lf 58829979607107) (lf 1876069)) (node (node (lf 102815008776339) (lf 3277117) (lf 102815008776339) (lf 102815008776339)) (lf 1499191) (lf 62128917192777) (lf 16175145129)) (node (node (lf 123156108132504) (lf 3359079) (lf 123156108132504) (lf 123156108132504)) (lf 139100906021037) (lf 48933972287513) (lf 69826438324327))) (node (node (node (lf 630829) (lf 14020088513050675347548) (lf 630829) (lf 630829)) (node (lf 97318121824421) (lf 119858847760436) (lf 97318121824421) (lf 97318121824421)) (lf 127007083520195) (lf 69825364418639)) (node (node (lf 118209782161559) (lf 3326231) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819243183) (lf 123159664394326) (lf 12819243183) (lf 12819243183)) (lf 5167996997) (lf 129757741613220)) (node (node (lf 4093878293) (lf 3424585) (lf 4093878293) (lf 4093878293)) (lf 1515577) (lf 1794263) (lf 130857723322570)) (node (node (lf 1351717) (lf 3457393) (lf 1351717) (lf 1351717)) (lf 69823216672799) (lf 1794139) (lf 140203773485231))) (node (node (node (lf 1812111379) (lf 14093884494345342271550) (lf 1812111379) (lf 1812111379)) (node (lf 58827831877675) (lf 126456051843126) (lf 58827831877675) (lf 58827831877675)) (lf 44535120437257) (lf 9371954918371161194702)) (node (node (lf 88520954929301) (lf 3227941) (lf 88520954929301) (lf 88520954929301)) (node (lf 97318457409704) (lf 128657893703776) (lf 97318457409704) (lf 97318457409704)) (lf 15906480325) (lf 131407143297191)) (node (node (lf 2214846491) (lf 3539285) (lf 2214846491) (lf 2214846491)) (lf 1531963) (lf 14832804037) (lf 68726792429613)) (node (node (lf 125906229436579) (lf 3441021) (lf 125906229436579) (lf 125906229436579)) (lf 5033730115) (lf 1810525) (lf 13577312605488510795824))) (node (node (node (lf 46732801122323) (lf 3219847) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288703019) (lf 139650460008506) (lf 3288703019) (lf 3288703019)) (lf 128107668906181) (lf 15101321425)) (node (node (lf 7969822190145161560200) (lf 3391797) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 29140480991253) (lf 138554572243056) (lf 29140480991253) (lf 29140480991253)) (lf 14966989007) (lf 62129453998121)) (node (node (lf 14966579355) (lf 3342687) (lf 14966579355) (lf 14966579355)) (lf 855787295844155546) (lf 14564384919) (lf 139104127590573)) (node (node (lf 56628540137507) (lf 109961363914776) (lf 56628540137507) (lf 56628540137507)) (lf 46734412161093) (lf 68725718556701) (lf 1007715)))) (node (node (node (node (lf 1597587) (lf 15571026104) (lf 1597587) (lf 1597587)) (node (lf 31338833174565) (lf 125355600674856) (lf 31338833174565) (lf 31338833174565)) (lf 47833655337027) (lf 53332690034767)) (node (node (lf 47830433718291) (lf 3211535) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288719403) (lf 138551887888456) (lf 3288719403) (lf 3288719403)) (lf 129206509478091) (lf 107598678076773038304280644)) (node (node (lf 837756402579759250) (lf 3350935) (lf 837756402579759250) (lf 837756402579759250)) (lf 93696104703966975552176150) (lf 123709085573325) (lf 61030211084387)) (node (node (lf 2885984291) (lf 3506535) (lf 2885984291) (lf 2885984291)) (lf 851282596235411612) (lf 123709622509769) (lf 69826438291535))) (node (node (node (lf 1679533) (lf 114852565098911132447113276) (lf 1679533) (lf 1679533)) (node (lf 101716168319113) (lf 128654940913716) (lf 101716168319113) (lf 101716168319113)) (lf 127007486173379) (lf 140202833862875)) (node (node (lf 819742003801809042) (lf 3522841) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16040452267) (lf 131955757547606) (lf 16040452267) (lf 16040452267)) (lf 7315529805) (lf 61029942616135)) (node (node (lf 10805813403) (lf 3195211) (lf 10805813403) (lf 10805813403)) (lf 31339638497305) (lf 1794195) (lf 130857655943338)) (node (node (lf 55528894275619) (lf 3391859) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866551) (lf 12765696389844770185242) (lf 9372026984762366017710))) (node (node (node (lf 3422773267) (lf 17114587327) (lf 3422773267) (lf 3422773267)) (node (lf 10994736874783114616866) (lf 139650191573046) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 99135754527527676485877768) (lf 9371954918370892693662)) (node (node (lf 119307280507017) (lf 3424553) (lf 119307280507017) (lf 119307280507017)) (node (lf 3959857203) (lf 126459138850916) (lf 3959857203) (lf 3959857203)) (lf 5436465227) (lf 1071984270166769830)) (node (node (lf 2080595991) (lf 3473751) (lf 2080595991) (lf 2080595991)) (lf 34638576115739) (lf 121510330671253) (lf 132507057873069)) (node (node (lf 125906229502117) (lf 3359103) (lf 125906229502117) (lf 125906229502117)) (lf 6644392003) (lf 53332555816989) (lf 132507192107217))) (node (node (node (lf 46732801187861) (lf 3326211) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315267629) (lf 1785946) (lf 7315267629) (lf 7315267629)) (lf 128107132035209) (lf 15101206689)) (node (node (lf 50029725442067) (lf 3522869) (lf 50029725442067) (lf 50029725442067)) (lf 93091568007182266614972436) (lf 16040714443) (lf 128108608659625)) (node (node (lf 8191210140627843104918) (lf 3473761) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504365) (lf 14430036119) (lf 9298240007368015970476)) (node (node (lf 100616656707747) (lf 123155503644696) (lf 100616656707747) (lf 100616656707747)) (lf 11953868503918762827842) (lf 139103322218715) (lf 8389566565)))) (node (node (node (node (lf 40134926082057) (lf 8389615675) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999397) (lf 138549740404776) (lf 57728185999397) (lf 57728185999397)) (lf 56630687899719) (lf 69825498701911)) (node (node (lf 47830836371475) (lf 3326223) (lf 47830836371475) (lf 47830836371475)) (node (lf 3154468903) (lf 123159530176596) (lf 3154468903) (lf 3154468903)) (lf 120410416439491) (lf 107598678076773038304034852)) (node (node (lf 1286173) (lf 3227973) (lf 1286173) (lf 1286173)) (lf 105015777091735) (lf 1080978823360118984) (lf 61030076801067)) (node (node (lf 3422871587) (lf 3441003) (lf 3422871587) (lf 3422871587)) (lf 1135011022027194524) (lf 14564384921) (lf 132507192090831))) (node (node (node (lf 647215) (lf 16980353213) (lf 647215) (lf 647215)) (node (lf 8560118009301034123428) (lf 102266795671606) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1035941177416278210) (lf 123710025162911)) (node (node (lf 1253401) (lf 3277083) (lf 1253401) (lf 1253401)) (node (lf 8781505959783715651750) (lf 125358956118106) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027432139) (lf 108203214782563847118798886)) (node (node (lf 10805813397) (lf 3178833) (lf 10805813397) (lf 10805813397)) (lf 101717107875993) (lf 51132995510293) (lf 68726792478821)) (node (node (lf 55528894341157) (lf 3539315) (lf 55528894341157) (lf 55528894341157)) (lf 140200551833759) (lf 122610379350171) (lf 1974385))) (node (node (node (lf 1220755) (lf 2089185) (lf 1220755) (lf 1220755)) (node (lf 102816082649251) (lf 117660227125306) (lf 102816082649251) (lf 102816082649251)) (lf 128106595147973) (lf 53332555735073)) (node (node (lf 119307280490633) (lf 3195179) (lf 119307280490633) (lf 119307280490633)) (node (lf 3691405347) (lf 139653278580836) (lf 3691405347) (lf 3691405347)) (lf 5302214727) (lf 57731273498697)) (node (node (lf 6375596055) (lf 3359067) (lf 6375596055) (lf 6375596055)) (lf 94905178124557991190806554) (lf 52232641372183) (lf 139104127639757)) (node (node (lf 1026919682631073957) (lf 3473791) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 13624729795) (lf 68725718605901) (lf 8892402629997261095088))) (node (node (node (lf 99516339626131) (lf 3482023) (lf 99516339626131) (lf 99516339626131)) (node (lf 90673421238059478307651620) (lf 1917034) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8560262138234951729288) (lf 6778806339)) (node (node (lf 10404224882845128286226) (lf 3473719) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916265447573) (lf 8781650092566125297862) (lf 128108608430249)) (node (node (lf 1297054836638056472) (lf 3195235) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 68723570860061) (lf 53332287348821) (lf 69826572574827)) (node (node (lf 127005875314855) (lf 131951596797976) (lf 127005875314855) (lf 127005875314855)) (lf 125907571876035) (lf 139103053766813) (lf 7852564533)))) (node (node (node (node (lf 13423018121) (lf 8255266907) (lf 13423018121) (lf 13423018121)) (node (lf 89464347790445215167578120) (lf 1474612) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 12027736546106405347394) (lf 69825364451415)) (node (node (lf 87421443301523) (lf 3227925) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449468967) (lf 131955623329876) (lf 7449468967) (lf 7449468967)) (lf 1053955576194228418) (lf 130307497435301)) (node (node (lf 6241361947) (lf 3227975) (lf 6241361947) (lf 6241361947)) (lf 104465954168982) (lf 1761493) (lf 109412288176132714901618730)) (node (node (lf 11208532131) (lf 3309935) (lf 11208532131) (lf 11208532131)) (lf 69823216705591) (lf 15101272265) (lf 140203773485287))) (node (node (node (lf 1695919) (lf 14093884496544902529118) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034107016) (lf 117659958689846) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 44535120453701) (lf 140202699612367)) (node (node (lf 48929945329673) (lf 3277089) (lf 48929945329673) (lf 48929945329673)) (node (lf 62125695688745) (lf 138553095848026) (lf 62125695688745) (lf 62125695688745)) (lf 14027432133) (lf 108203214782563297027211302)) (node (node (lf 14832345237) (lf 3391829) (lf 14832345237) (lf 14832345237)) (lf 12416622761) (lf 12544308436063486509076) (lf 62129722662957)) (node (node (lf 99517145063587) (lf 3219847) (lf 99517145063587) (lf 99517145063587)) (lf 1144019321196232862) (lf 14967070923) (lf 62129722695761))) (node (node (node (lf 1220629) (lf 139654890127584) (lf 1220629) (lf 1220629)) (node (lf 837765199746654370) (lf 126456320278586) (lf 837765199746654370) (lf 837765199746654370)) (lf 128106595147913) (lf 12986944728738332016672)) (node (node (lf 7969714099905612644488) (lf 3178801) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 92484965266054652776169490) (lf 139653412798566) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 7449862223) (lf 57731273269289)) (node (node (lf 12819112095) (lf 3539291) (lf 12819112095) (lf 12819112095)) (lf 105015911211163) (lf 12618104419557713690646) (lf 132507057823917)) (node (node (lf 30239724216359) (lf 98966247473176) (lf 30239724216359) (lf 30239724216359)) (lf 46734143692867) (lf 53332555767837) (lf 958515))) (node (node (node (lf 117110136316053) (lf 3227913) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906218155) (lf 116561655005256) (lf 15906218155) (lf 15906218155)) (lf 50032947060803) (lf 6913024035)) (node (node (lf 120407194837147) (lf 3391803) (lf 120407194837147) (lf 120407194837147)) (lf 103366442524820) (lf 62128917192783) (lf 15638241481)) (node (node (lf 123705863954585) (lf 3424613) (lf 123705863954585) (lf 123705863954585)) (lf 11658900734477227884572) (lf 53332287348761) (lf 62129856897103)) (node (node (lf 127005875364007) (lf 100066832859176) (lf 127005875364007) (lf 127005875364007)) (lf 125907840344261) (lf 139103053717661) (lf 8523800631))))) (node (node (node (node (node (lf 548883) (lf 1908921) (lf 548883) (lf 548883)) (node (lf 1035927981531652258) (lf 117659019165736) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1026937276964839618) (lf 9298167940976408625308)) (node (node (lf 954862087519248530) (lf 3293453) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 15906218149) (lf 126457259802696) (lf 15906218149) (lf 15906218149)) (lf 12175256455500821782594) (lf 59930162520133)) (node (node (lf 120407194820755) (lf 3309885) (lf 120407194820755) (lf 120407194820755)) (lf 30239992635415) (lf 12396644407632502292552) (lf 15638012073)) (node (node (lf 123156108116120) (lf 3408231) (lf 123156108116120) (lf 123156108116120)) (lf 139100906021021) (lf 53332287234073) (lf 61030076833839))) (node (node (node (lf 147339658756124) (lf 14020088513050675347516) (lf 147339658756124) (lf 147339658756124)) (node (lf 101716168335525) (lf 123157382692916) (lf 101716168335525) (lf 101716168335525)) (lf 118211393167559) (lf 69825364418591)) (node (node (lf 100615985488019) (lf 3408153) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040468655) (lf 125358687682646) (lf 16040468655) (lf 16040468655)) (lf 7315497035) (lf 1062977070777794724)) (node (node (lf 6241361941) (lf 3457353) (lf 6241361941) (lf 6241361941)) (lf 31339772813353) (lf 1761475) (lf 130857723322538)) (node (node (lf 29139809902627) (lf 3482023) (lf 29139809902627) (lf 29139809902627)) (lf 11732412989545260630046) (lf 52233044189259) (lf 140203773452495))) (node (node (node (lf 3422724115) (lf 115457101795695841518534718) (lf 3422724115) (lf 3422724115)) (node (lf 32438747488291) (lf 128655075131446) (lf 32438747488291) (lf 32438747488291)) (lf 48933703852041) (lf 8265145767599913156766)) (node (node (lf 101715094462613) (lf 3227943) (lf 101715094462613) (lf 101715094462613)) (node (lf 131953275027628) (lf 131956428636256) (lf 131953275027628) (lf 131953275027628)) (lf 15906611405) (lf 130857454854342)) (node (node (lf 2214846487) (lf 3359063) (lf 2214846487) (lf 2214846487)) (lf 34638710399019) (lf 14832803989) (lf 110016382146554406048989228)) (node (node (lf 99517413531813) (lf 3473789) (lf 99517413531813) (lf 99517413531813)) (lf 6644342851) (lf 53332555817045) (lf 13577312605488242360368))) (node (node (node (lf 29139004497941) (lf 3227907) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234859) (lf 1638472) (lf 7315234859) (lf 7315234859)) (lf 119310502109321) (lf 15101321377)) (node (node (lf 1269787) (lf 3424565) (lf 1269787) (lf 1269787)) (node (lf 93089501971846011145191444) (lf 139654083887216) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 16040730831) (lf 132506789404901)) (node (node (lf 12819095703) (lf 3375457) (lf 12819095703) (lf 12819095703)) (lf 103366643761306) (lf 122610110881991) (lf 9298240007368016167116)) (node (node (lf 56628540203047) (lf 116558433779736) (lf 56628540203047) (lf 56628540203047)) (lf 55530505183301) (lf 105180088500219139439820828) (lf 1007667)))) (node (node (node (node (lf 1597603) (lf 8523849851) (lf 1597603) (lf 1597603)) (node (lf 31339370061863) (lf 126455112319016) (lf 31339370061863) (lf 31339370061863)) (lf 56629748359235) (lf 69825498701915)) (node (node (lf 30238650343447) (lf 3244303) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288719399) (lf 139651399532616) (lf 3288719399) (lf 3288719399)) (lf 120410282221763) (lf 107598678076773038304280612)) (node (node (lf 981871590655615122) (lf 3547567) (lf 981871590655615122) (lf 981871590655615122)) (lf 93696104730989123407757334) (lf 123709085573321) (lf 59930565173323)) (node (node (lf 3422855203) (lf 3539303) (lf 3422855203) (lf 3422855203)) (lf 1135011022429913260) (lf 15101272279) (lf 69826438291503))) (node (node (node (lf 13691617436) (lf 14020088509751603462204) (lf 13691617436) (lf 13691617436)) (node (lf 128105521160357) (lf 131953475846196) (lf 128105521160357) (lf 128105521160357)) (lf 127008023044291) (lf 123710025195679)) (node (node (lf 963857191877664914) (lf 3162395) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12819226791) (lf 138552827412566) (lf 12819226791) (lf 12819226791)) (lf 6241755205) (lf 61029808365639)) (node (node (lf 10537361557) (lf 3244363) (lf 10537361557) (lf 10537361557)) (lf 101717107974313) (lf 981902380739608722) (lf 1941613)) (node (node (lf 29140078370853) (lf 3424627) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866543) (lf 104576584825608357357895706) (lf 8855513644349823500462))) (node (node (node (lf 10109040946669330530323) (lf 140203706269886) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 102815948431523) (lf 1523770) (lf 102815948431523) (lf 102815948431523)) (lf 99135754527527676485861384) (lf 9371950412022486253726)) (node (node (lf 88520954912905) (lf 3457321) (lf 88520954912905) (lf 88520954912905)) (node (lf 3557187619) (lf 128658162139236) (lf 3557187619) (lf 3557187619)) (lf 5436465223) (lf 130857387475110)) (node (node (lf 4228112411) (lf 3490135) (lf 4228112411) (lf 4228112411)) (lf 94905178124558541550665770) (lf 990910679573102740) (lf 139104127639781)) (node (node (lf 810742502202319010) (lf 3383707) (lf 810742502202319010) (lf 810742502202319010)) (lf 13356277955) (lf 51133398294605) (lf 16175194345))) (node (node (node (lf 10182836931263069331474) (lf 3350935) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 4094009381) (lf 1835104) (lf 4094009381) (lf 4094009381)) (lf 8560262142083443769540) (lf 8302034753247350751392)) (node (node (lf 50031738724379) (lf 3359031) (lf 50031738724379) (lf 50031738724379)) (lf 93091568025196665124454420) (lf 14966972615) (lf 16175145191)) (node (node (lf 1318945) (lf 3490145) (lf 1318945) (lf 1318945)) (lf 33539064504349) (lf 122609976533143) (lf 9298240007367613317292)) (node (node (lf 127004935774371) (lf 125354526933016) (lf 127004935774371) (lf 127004935774371)) (lf 11953940561512800755778) (lf 123709890977949) (lf 8389566549)))) (node (node (node (node (lf 145140366901257) (lf 8523833451) (lf 145140366901257) (lf 145140366901257)) (node (lf 31339370061833) (lf 139649252048936) (lf 31339370061833) (lf 31339370061833)) (lf 56630687883331) (lf 53332690001951)) (node (node (lf 47832446984211) (lf 3522835) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228243499) (lf 125358553464916) (lf 4228243499) (lf 4228243499)) (lf 129207314800843) (lf 130307766132933)) (node (node (lf 2214830107) (lf 3342661) (lf 2214830107) (lf 2214830107)) (lf 101717107859607) (lf 1080987069898670284) (lf 61030076604459)) (node (node (lf 3422904355) (lf 3457387) (lf 3422904355) (lf 3422904355)) (lf 1564735) (lf 15101272277) (lf 132507192090799))) (node (node (node (lf 148439304618014) (lf 139104060407996) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560081976655523119240) (lf 1490998) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1035945575462789314) (lf 122610245099727)) (node (node (lf 18143619768341) (lf 3490077) (lf 18143619768341) (lf 18143619768341)) (node (lf 1450033) (lf 126458467762266) (lf 1450033) (lf 1450033)) (lf 13758980293) (lf 108202919607636519910162470)) (node (node (lf 12684894365) (lf 3211601) (lf 12684894365) (lf 12684894365)) (lf 12416639145) (lf 12544308438262711230532) (lf 68726792478797)) (node (node (lf 10773348923201055662114) (lf 3252619) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 860289795624386718) (lf 14832853195) (lf 62129856946281))) (node (node (node (lf 10403111059) (lf 2072817) (lf 10403111059) (lf 10403111059)) (node (lf 129204361715875) (lf 119859250413626) (lf 129204361715875) (lf 129204361715875)) (lf 110514274869385) (lf 12986944728738600517712)) (node (node (lf 119309428007061) (lf 3244331) (lf 119309428007061) (lf 119309428007061)) (node (lf 3691405331) (lf 128658296356966) (lf 3691405331) (lf 3691405331)) (lf 7449731147) (lf 57731273498665)) (node (node (lf 6375858207) (lf 3391835) (lf 6375858207) (lf 6375858207)) (lf 105016045559979) (lf 12618104422856315822150) (lf 139104127639725)) (node (node (lf 1368103) (lf 3506559) (lf 1368103) (lf 1368103)) (lf 1630403) (lf 68725718605853) (lf 974965))) (node (node (node (lf 117110136283283) (lf 3514795) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686315) (lf 1966192) (lf 11879686315) (lf 11879686315)) (lf 8560262142083443769480) (lf 6778806307)) (node (node (lf 10404368998033204142098) (lf 3506487) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101716973625493) (lf 1712209) (lf 16175145189)) (node (node (lf 1297089471455674396) (lf 3228003) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 68723570810925) (lf 48934106603593) (lf 62129856929871)) (node (node (lf 100617059360931) (lf 138548666662936) (lf 100617059360931) (lf 100617059360931)) (lf 125907840311491) (lf 123709890928845) (lf 7852433461)))) (node (node (node (node (lf 13423149193) (lf 8255266875) (lf 13423149193) (lf 13423149193)) (node (lf 89464347826474012186542088) (lf 109963242962996) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 12027736550504854511682) (lf 52232909938719)) (node (node (lf 100615582834835) (lf 3277077) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449600047) (lf 138552693194836) (lf 7449600047) (lf 7449600047)) (lf 1053962173263995074) (lf 129757943210180)) (node (node (lf 2214830101) (lf 3342663) (lf 2214830101) (lf 2214830101)) (lf 101167352037526) (lf 1794261) (lf 131407546245323)) (node (node (lf 11476967587) (lf 3375473) (lf 11476967587) (lf 11476967587)) (lf 69823216705583) (lf 15101272217) (lf 131407411994831))) (node (node (node (lf 13825851550) (lf 14093884496544902529086) (lf 13825851550) (lf 13825851550)) (node (lf 1400875) (lf 119858981978166) (lf 1400875) (lf 1400875)) (lf 48933166964805) (lf 140202699612319)) (node (node (lf 84628054252196339615170568) (lf 3391779) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 62125695672361) (lf 139652607492186) (lf 62125695672361) (lf 62125695672361)) (lf 14832771277) (lf 131407277777095)) (node (node (lf 14832607389) (lf 3424597) (lf 14832607389) (lf 14832607389)) (lf 12416622745) (lf 12544308438262509764628) (lf 68727060930637)) (node (node (lf 125905424130211) (lf 3375485) (lf 125905424130211) (lf 125905424130211)) (lf 1144019320927797406) (lf 14967070875) (lf 62129722499121))) (node (node (node (lf 46730922074131) (lf 3162371) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053937981860438178) (lf 128655343566906) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 119311039013061) (lf 12986944727638820388896)) (node (node (lf 7969822190145161576596) (lf 3211569) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1482805) (lf 131957099724906) (lf 1482805) (lf 1482805)) (lf 100949364644900102929465414) (lf 62129454227529)) (node (node (lf 14966595743) (lf 3277149) (lf 14966595743) (lf 14966595743)) (lf 855787295844155546) (lf 103367511432038939215052822) (lf 139104396091597)) (node (node (lf 56628003282983) (lf 100065759117336) (lf 56628003282983) (lf 56628003282983)) (lf 55530236715075) (lf 68725987057741) (lf 1007735))) (node (node (node (lf 117110136348821) (lf 3178765) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686309) (lf 117661166649416) (lf 11879686309) (lf 11879686309)) (lf 58829979623499) (lf 7181459523)) (node (node (lf 102814874558611) (lf 3440955) (lf 102814874558611) (lf 102814874558611)) (lf 101167217803412) (lf 53331750395977) (lf 15638241449)) (node (node (lf 123705863938201) (lf 3457381) (lf 123705863938201) (lf 123705863938201)) (lf 103916399665325) (lf 48934106505241) (lf 62129856897071)) (node (node (lf 819750800968704162) (lf 102265856147496) (lf 819750800968704162) (lf 819750800968704162)) (lf 125908377215173) (lf 9298167940976811344076) (lf 7986798679))))) (node (node (node (node (node (lf 141841429446674) (lf 1777849) (lf 141841429446674) (lf 141841429446674)) (node (lf 1384489) (lf 119858042454056) (lf 1384489) (lf 1384489)) (lf 1026937276964864197) (lf 1826911)) (node (node (lf 1237015) (lf 3326221) (lf 1237015) (lf 1237015)) (node (lf 15906349229) (lf 128656283091016) (lf 15906349229) (lf 15906349229)) (lf 12175328513094859710530) (lf 59930162520101)) (node (node (lf 120409073901723) (lf 3162431) (lf 120409073901723) (lf 120409073901723)) (lf 93696104730989123407855654) (lf 12396716465226540220488) (lf 8855486620552901755048)) (node (node (lf 1335331) (lf 3424615) (lf 1335331) (lf 1335331)) (lf 139100905971885) (lf 12691792317210438467608) (lf 69826438324303))) (node (node (node (lf 1417373) (lf 14020088513050675216444) (lf 1417373) (lf 1417373)) (node (lf 128104447402149) (lf 125356405981236) (lf 128104447402149) (lf 128104447402149)) (lf 127007486189767) (lf 105784551419033653416149022)) (node (node (lf 118209782145171) (lf 3424537) (lf 118209782145171) (lf 118209782145171)) (node (lf 11745452199) (lf 126458199326806) (lf 11745452199) (lf 11745452199)) (lf 5436448837) (lf 1892455)) (node (node (lf 6241624093) (lf 3490121) (lf 6241624093) (lf 6241624093)) (lf 31339772813337) (lf 1761427) (lf 1071986469458493610)) (node (node (lf 55528088969251) (lf 3506545) (lf 55528088969251) (lf 55528088969251)) (lf 105015911309487) (lf 52233044189211) (lf 140203773452463))) (node (node (node (lf 1812127763) (lf 17114718431) (lf 1812127763) (lf 1812127763)) (node (lf 58827831861283) (lf 131953610063926) (lf 58827831861283) (lf 58827831861283)) (lf 99135754527527676485877828) (lf 9371954918371161194654)) (node (node (lf 119307280507029) (lf 3375401) (lf 119307280507029) (lf 119307280507029)) (node (lf 131953275011240) (lf 138553498501216) (lf 131953275011240) (lf 131953275011240)) (lf 8707854109071898132676) (lf 130857454854310)) (node (node (lf 4228128799) (lf 3408215) (lf 4228128799) (lf 4228128799)) (lf 34638710399003) (lf 14295802005) (lf 132507057873125)) (node (node (lf 125905692598437) (lf 3506557) (lf 125905692598437) (lf 125905692598437)) (lf 5033746499) (lf 53332555817037) (lf 13577312604388730732592))) (node (node (node (lf 46731190542357) (lf 3260675) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288703013) (lf 1736788) (lf 3288703013) (lf 3288703013)) (lf 128106595131529) (lf 123709890961569)) (node (node (lf 50029859676187) (lf 3473717) (lf 50029859676187) (lf 50029859676187)) (node (lf 93091568025198314593337380) (lf 139654889193596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 13893198023) (lf 15638257893)) (node (node (lf 14966579351) (lf 3408225) (lf 14966579351) (lf 14966579351)) (lf 104466155389082) (lf 14967038151) (lf 9298240007368016167084)) (node (node (lf 10847144912193109418018) (lf 117657945423896) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 55531042054213) (lf 105181121531399715726917660) (lf 811059)))) (node (node (node (node (lf 13020446866) (lf 8389615723) (lf 13020446866) (lf 13020446866)) (node (lf 31339370061861) (lf 128654135607336) (lf 31339370061861) (lf 31339370061861)) (lf 47834058006599) (lf 53332690034719)) (node (node (lf 47830836387863) (lf 3260687) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228259887) (lf 117661971955796) (lf 4228259887) (lf 4228259887)) (lf 129206375243971) (lf 107598382910851810972958756)) (node (node (lf 981886983818403986) (lf 3178821) (lf 981886983818403986) (lf 981886983818403986)) (lf 93696104730988573316399126) (lf 123709085556937) (lf 59930565173291)) (node (node (lf 6644080675) (lf 3359083) (lf 6644080675) (lf 6644080675)) (lf 1135011022429913244) (lf 14564384969) (lf 110620845065368920025317422))) (node (node (node (lf 385055) (lf 16980484317) (lf 385055) (lf 385055)) (node (lf 128104447385737) (lf 138550545711156) (lf 128104447385737) (lf 128104447385737)) (lf 127008023109831) (lf 123710025162959)) (node (node (lf 963870386017198226) (lf 3195163) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16040452263) (lf 139652339056726) (lf 16040452263) (lf 16040452263)) (lf 7315497029) (lf 56631493189671)) (node (node (lf 12684861595) (lf 3342667) (lf 12684861595) (lf 12684861595)) (lf 101717107974297) (lf 1744981) (lf 62129722712165)) (node (node (lf 55528357437477) (lf 3473779) (lf 55528357437477) (lf 55528357437477)) (lf 140200551866527) (lf 12765696388745191309338) (lf 9372026984762365821102))) (node (node (node (lf 10134659219) (lf 2089213) (lf 10134659219) (lf 10134659219)) (node (lf 129204227498147) (lf 109963645616186) (lf 129204227498147) (lf 129204227498147)) (lf 114912455614661) (lf 1843297)) (node (node (lf 101715631349909) (lf 3522857) (lf 101715631349909) (lf 101715631349909)) (node (lf 3557187603) (lf 131956697071716) (lf 3557187603) (lf 3557187603)) (lf 6376005711) (lf 1908841)) (node (node (lf 6375596059) (lf 3539287) (lf 6375596059) (lf 6375596059)) (lf 94905178124558541550665754) (lf 1761367) (lf 130307900350669)) (node (node (lf 1026915284316102818) (lf 3408255) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 13624713411) (lf 68725718605909) (lf 16175194321))) (node (node (node (lf 10182981046451145187346) (lf 3416479) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7315234853) (lf 1867876) (lf 7315234853) (lf 7315234853)) (lf 7969930299079227113608) (lf 6913040483)) (node (node (lf 50031738740763) (lf 3408183) (lf 50031738740763) (lf 50031738740763)) (lf 93091568025198314593222676) (lf 16040714439) (lf 15638257865)) (node (node (lf 53328528793625) (lf 3514795) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860085) (lf 999917878962077846) (lf 1957999)) (node (node (lf 100617059377319) (lf 126454038577176) (lf 100617059377319) (lf 100617059377319)) (lf 11953940565911115702338) (lf 139103053766869) (lf 8389566517)))) (node (node (node (node (lf 110512261243017) (lf 8523833435) (lf 110512261243017) (lf 110512261243017)) (node (lf 57728186064937) (lf 100067638165556) (lf 57728186064937) (lf 57728186064937)) (lf 56630687948871) (lf 69825498701903)) (node (node (lf 47832447049751) (lf 3178773) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449468971) (lf 126458065109076) (lf 7449468971) (lf 7449468971)) (lf 129207314768067) (lf 130307766132901)) (node (node (lf 1946378261) (lf 3162439) (lf 1946378261) (lf 1946378261)) (lf 105015642742935) (lf 1080987069898670280) (lf 109412288176133265261609034)) (node (node (lf 6644129827) (lf 3342701) (lf 6644129827) (lf 6644129827)) (lf 34638576148527) (lf 14564368585) (lf 132507192058063))) (node (node (node (lf 1433759) (lf 2089087) (lf 1433759) (lf 1433759)) (node (lf 8560118005452542083208) (lf 109963377180726) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1035945575865442498) (lf 140202699612375)) (node (node (lf 13745439023113) (lf 3178785) (lf 13745439023113) (lf 13745439023113)) (node (lf 26941189365801) (lf 128657491050586) (lf 26941189365801) (lf 26941189365801)) (lf 14832738507) (lf 108203214755541699262988326)) (node (node (lf 14832378013) (lf 3342673) (lf 14832378013) (lf 14832378013)) (lf 12416639129) (lf 12544200349672429617172) (lf 68727060930661)) (node (node (lf 10773348927599370608674) (lf 3449251) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 1144019321196298414) (lf 14832853147) (lf 62129856946257))) (node (node (node (lf 1237139) (lf 2072801) (lf 1237139) (lf 1237139)) (node (lf 129205167055019) (lf 123157785346106) (lf 129205167055019) (lf 129205167055019)) (lf 119311039013063) (lf 12986944728738600517664)) (node (node (lf 101715631349897) (lf 3309867) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959840803) (lf 131956831289446) (lf 3959840803) (lf 3959840803)) (lf 6375989319) (lf 62129454243913)) (node (node (lf 10805829787) (lf 3440987) (lf 10805829787) (lf 10805829787)) (lf 105016045559963) (lf 12617996333166656798742) (lf 139104396091621)) (node (node (lf 30239321546787) (lf 3539327) (lf 30239321546787) (lf 30239321546787)) (lf 1663171) (lf 53332555767885) (lf 1007733))) (node (node (node (lf 99516339658901) (lf 3547567) (lf 99516339658901) (lf 99516339658901)) (node (lf 11611234469) (lf 2064508) (lf 11611234469) (lf 11611234469)) (lf 8560262142083443753096) (lf 7181492323)) (node (node (lf 87421711769747) (lf 3522871) (lf 87421711769747) (lf 87421711769747)) (lf 103915996881045) (lf 53331750412361) (lf 132506789388489)) (node (node (lf 88521357631641) (lf 3375461) (lf 88521357631641) (lf 88521357631641)) (lf 68723570810909) (lf 48934106603545) (lf 62129856929839)) (node (node (lf 127005338427555) (lf 139648178307096) (lf 127005338427555) (lf 127005338427555)) (lf 125908377182403) (lf 123709890928797) (lf 8523800679)))) (node (node (node (node (lf 368669) (lf 8255135803) (lf 368669) (lf 368669)) (node (lf 89464347826477860678582280) (lf 116560312827956) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 113812943986883) (lf 69825364451407)) (node (node (lf 100615985504407) (lf 3227927) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702699) (lf 139652204838996) (lf 11879702699) (lf 11879702699)) (lf 1679437) (lf 129757943210148)) (node (node (lf 4093911069) (lf 3375433) (lf 4093911069) (lf 4093911069)) (lf 855785096552431766) (lf 1745091) (lf 131407546245291)) (node (node (lf 11476983971) (lf 3408241) (lf 11476983971) (lf 11476983971)) (lf 69823216705567) (lf 14564270233) (lf 131407411994799))) (node (node (node (lf 1204243) (lf 14093884496544902398014) (lf 1204243) (lf 1204243)) (node (lf 32438747504683) (lf 123157516910646) (lf 32438747504683) (lf 32438747504683)) (lf 57729259987013) (lf 140202699579599)) (node (node (lf 84628054252200188107210760) (lf 3522851) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1369121227842879528) (lf 125359358771296) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 15906513101) (lf 131407277777063)) (node (node (lf 8117414157133615939732) (lf 3473749) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12416524441) (lf 14564368581) (lf 68727060930605)) (node (node (lf 99517413499043) (lf 3391869) (lf 99517413499043) (lf 99517413499043)) (lf 1597507) (lf 14698504347) (lf 13577312605488510992464))) (node (node (node (lf 29139004465171) (lf 3187075) (lf 29139004465171) (lf 29139004465171)) (node (lf 1053944579064430763) (lf 131953878499386) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 128107132035269) (lf 15101321437)) (node (node (lf 7969822186296669536392) (lf 3277107) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538661834789) (lf 138554169589866) (lf 33538661834789) (lf 33538661834789)) (lf 14027448523) (lf 62129454227497)) (node (node (lf 10671579287) (lf 3342685) (lf 10671579287) (lf 10671579287)) (lf 104466222637226) (lf 12618104422856248573974) (lf 139104396091565)) (node (node (lf 56628540153895) (lf 102264782405656) (lf 56628540153895) (lf 56628540153895)) (lf 46734412128323) (lf 68725987057693) (lf 974947))) (node (node (node (lf 810733705035423890) (lf 3195149) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12685025453) (lf 119860189937736) (lf 12685025453) (lf 12685025453)) (lf 50033081278531) (lf 7181459491)) (node (node (lf 120407060603027) (lf 3522875) (lf 120407060603027) (lf 120407060603027)) (lf 103366241058964) (lf 62127843418185) (lf 128108474212521)) (node (node (lf 88521290514584) (lf 3506533) (lf 88521290514584) (lf 88521290514584)) (lf 103916399665309) (lf 53332287332425) (lf 69826572574799)) (node (node (lf 1035923583082487970) (lf 1376296) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 125908377247941) (lf 8265136760400524181660) (lf 7986798647))))) (node (node (node (node (node (lf 1335443) (lf 15638143161) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 123156577386536) (lf 26940786663461) (lf 26940786663461)) (lf 1630279) (lf 53332690034775)) (node (node (lf 30238247673875) (lf 3162383) (lf 30238247673875) (lf 30238247673875)) (node (lf 1433647) (lf 131954818023496) (lf 1433647) (lf 1433647)) (lf 120410416455883) (lf 55531981545509)) (node (node (lf 120409073868947) (lf 3277119) (lf 120409073868947) (lf 120409073868947)) (lf 93696104730989123407855638) (lf 114912858317001) (lf 1925227)) (node (node (lf 2617548835) (lf 3457383) (lf 2617548835) (lf 2617548835)) (lf 139100905971869) (lf 14564384981) (lf 69826438324271))) (node (node (node (lf 1679517) (lf 14020088513050138345532) (lf 1679517) (lf 1679517)) (node (lf 128104447402121) (lf 126455917625396) (lf 128104447402121) (lf 128104447402121)) (lf 127008023060679) (lf 123710025195727)) (node (node (lf 118209782210711) (lf 3490073) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819226795) (lf 128657222615126) (lf 12819226795) (lf 12819226795)) (lf 6241787981) (lf 61029942616163)) (node (node (lf 85837127663781805736280084) (lf 3162443) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 31339772715033) (lf 1794243) (lf 129758144315562)) (node (node (lf 55528357404707) (lf 3359091) (lf 55528357404707) (lf 55528357404707)) (lf 105015911309471) (lf 12765696389844770185290) (lf 9372026984762366017742))) (node (node (node (lf 3422740499) (lf 17114718399) (lf 3422740499) (lf 3422740499)) (node (lf 10994520702001000833058) (lf 138550679928886) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 99135754527523827993837576) (lf 9371954918371161129118)) (node (node (lf 101715094462601) (lf 3408169) (lf 101715094462601) (lf 101715094462601)) (node (lf 3691421747) (lf 139653010145376) (lf 3691421747) (lf 3691421747)) (lf 1695823) (lf 127558852591782)) (node (node (lf 6375612447) (lf 3424599) (lf 6375612447) (lf 6375612447)) (lf 33539064487979) (lf 119311307415701) (lf 132507057873101)) (node (node (lf 125906229469349) (lf 3539325) (lf 125906229469349) (lf 125906229469349)) (lf 6644359235) (lf 68725987057755) (lf 16175194349))) (node (node (node (lf 46732801155093) (lf 3293443) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094042157) (lf 1753174) (lf 4094042157) (lf 4094042157)) (lf 119311039013001) (lf 15101305041)) (node (node (lf 32437539397651) (lf 3506485) (lf 32437539397651) (lf 32437539397651)) (lf 93091568025198314593337364) (lf 14966972619) (lf 128108608659657)) (node (node (lf 14966841503) (lf 3440993) (lf 14966841503) (lf 14966841503)) (lf 1548349) (lf 14967038103) (lf 8855504637150434525356)) (node (node (lf 96218610196643) (lf 119856968712216) (lf 96218610196643) (lf 96218610196643)) (lf 55531042086981) (lf 123709890977997) (lf 13651140118578578866226)))) (node (node (node (node (lf 1122313) (lf 8389615707) (lf 1122313) (lf 1122313)) (node (lf 57727649128485) (lf 131952670539816) (lf 57727649128485) (lf 57727649128485)) (lf 56630151028807) (lf 53332690001999)) (node (node (lf 47832447000599) (lf 3293455) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449485359) (lf 119860995244116) (lf 7449485359) (lf 7449485359)) (lf 129207314784459) (lf 107598678058756990325784612)) (node (node (lf 981886983952621714) (lf 3195205) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015777091751) (lf 132505178579145) (lf 61030076801099)) (node (node (lf 2886000675) (lf 3391851) (lf 2886000675) (lf 2886000675)) (lf 1135011022429847708) (lf 119311441666201) (lf 132507192090855))) (node (node (node (lf 647199) (lf 16980484285) (lf 647199) (lf 647199)) (node (lf 6789194545579406164104) (lf 139650057355316) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 963883583378350274) (lf 140202833862871)) (node (node (lf 963870386419851410) (lf 3244315) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16040583343) (lf 123159932829786) (lf 16040583343) (lf 16040583343)) (lf 7315628109) (lf 108203214782563847118798918)) (node (node (lf 14832345243) (lf 3457359) (lf 14832345243) (lf 14832345243)) (lf 12416639157) (lf 51133264076821) (lf 68727060930667)) (node (node (lf 55528894308389) (lf 3506547) (lf 55528894308389) (lf 55528894308389)) (lf 140200551833775) (lf 12765696389844702937114) (lf 9372026984762097385646))) (node (node (node (lf 10403094675) (lf 2089201) (lf 10403094675) (lf 10403094675)) (node (lf 129205167038635) (lf 116560715481146) (lf 129205167038635) (lf 129205167038635)) (lf 119310502125765) (lf 53332690051153)) (node (node (lf 101715094446217) (lf 3162411) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959873587) (lf 138553766936676) (lf 3959873587) (lf 3959873587)) (lf 7449747535) (lf 62129454243941)) (node (node (lf 4228112407) (lf 3178841) (lf 4228112407) (lf 4228112407)) (lf 94905178115550791936065562) (lf 48934106488855) (lf 130307900350637)) (node (node (lf 1026919682631049378) (lf 3441023) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1614019) (lf 51133398294557) (lf 16175194289))) (node (node (node (lf 99516071190675) (lf 3449251) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315365933) (lf 1884262) (lf 7315365933) (lf 7315365933)) (lf 8560226109437932765320) (lf 7181475939)) (node (node (lf 50031738707987) (lf 3424567) (lf 50031738707987) (lf 50031738707987)) (lf 103916265447589) (lf 16040845519) (lf 15638257833)) (node (node (lf 53328528777241) (lf 3162467) (lf 53328528777241) (lf 53328528777241)) (lf 68723570860077) (lf 1777753) (lf 62129856929895)) (node (node (lf 127005338443943) (lf 128653061865496) (lf 127005338443943) (lf 127005338443943)) (lf 112713432342723) (lf 139103053766861) (lf 7852564565)))) (node (node (node (node (lf 11275534473) (lf 8523833403) (lf 11275534473) (lf 11275534473)) (node (lf 89464347826477860678582308) (lf 102266661453876) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 12027664488512367419458) (lf 69825498701855)) (node (node (lf 10256632915856673923090) (lf 3195157) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 4228243495) (lf 128657088397396) (lf 4228243495) (lf 4228243495)) (lf 981897982156300482) (lf 128108474179749)) (node (node (lf 4093878299) (lf 3211591) (lf 4093878299) (lf 4093878299)) (lf 104465954168998) (lf 1080987069898653896) (lf 109412288176133265261609002)) (node (node (lf 87650737709102135901454371) (lf 3285391) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 34638576148511) (lf 14564368537) (lf 132507192058031))) (node (node (node (lf 1695903) (lf 69826438225983) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123400) (lf 116560447045686) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1646665) (lf 122610245099679)) (node (node (lf 31338296188951) (lf 3211553) (lf 31338296188951) (lf 31338296188951)) (node (lf 62125695688749) (lf 131956025983066) (lf 62125695688749) (lf 62125695688749)) (lf 15906480331) (lf 108203214782563847118569510)) (node (node (lf 12684861589) (lf 3375445) (lf 12684861589) (lf 12684861589)) (lf 101716973658265) (lf 12544308438262711230484) (lf 62129722662989)) (node (node (lf 95119098552483) (lf 3187075) (lf 95119098552483) (lf 95119098552483)) (lf 1144019321196298398) (lf 121510733373595) (lf 62129856946225))) (node (node (node (lf 1269907) (lf 1974497) (lf 1269907) (lf 1269907)) (node (lf 129205167022243) (lf 125356808634426) (lf 129205167022243) (lf 129205167022243)) (lf 119310502125705) (lf 12986944728738600452128)) (node (node (lf 6789122479188201341064) (lf 3522861) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840787) (lf 138553901154406) (lf 3959840787) (lf 3959840787)) (lf 7449731143) (lf 62129454243881)) (node (node (lf 10805829783) (lf 3490139) (lf 10805829783) (lf 10805829783)) (lf 103916399583387) (lf 12618104422856315822102) (lf 132507057823949)) (node (node (lf 56627600613411) (lf 92369177608216) (lf 56627600613411) (lf 56627600613411)) (lf 1613893) (lf 68725987057749) (lf 958563))) (node (node (node (lf 117108525703317) (lf 3383707) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992683) (lf 2080894) (lf 12684992683) (lf 12684992683)) (lf 1663051) (lf 6913024067)) (node (node (lf 102815008792731) (lf 3359035) (lf 102815008792731) (lf 102815008792731)) (lf 103366442524836) (lf 62127843434569) (lf 132506789388457)) (node (node (lf 123705863954589) (lf 3391845) (lf 123705863954589) (lf 123705863954589)) (lf 11658617006051033448476) (lf 53332287348809) (lf 69826572574823)) (node (node (lf 127005875298467) (lf 98967321215016) (lf 127005875298467) (lf 127005875298467)) (lf 117111747322053) (lf 139103053717709) (lf 8523800663)))) (node (node (node (node (lf 630813) (lf 2072701) (lf 630813) (lf 630813)) (node (lf 89464347826477860678565896) (lf 117659824472116) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 118210990497987) (lf 69825364451359)) (node (node (lf 118208171548823) (lf 3277079) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879702695) (lf 119861129461846) (lf 11879702695) (lf 11879702695)) (lf 5436448843) (lf 127558718357668)) (node (node (lf 6241394717) (lf 3408201) (lf 6241394717) (lf 6241394717)) (lf 104465886920854) (lf 1745043) (lf 130307900137643)) (node (node (lf 93469629776035) (lf 3441009) (lf 93469629776035) (lf 93469629776035)) (lf 69823216672815) (lf 8265118743802991411352) (lf 140203773485263))) (node (node (node (lf 1543675923) (lf 14093884496544365527102) (lf 1543675923) (lf 1543675923)) (node (lf 58827026571307) (lf 125356540198966) (lf 58827026571307) (lf 58827026571307)) (lf 48933703852103) (lf 140202699579551)) (node (node (lf 84628054252200188107194376) (lf 3178789) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1369155862660497452) (lf 126458870415456) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 14832738501) (lf 128108608413863)) (node (node (lf 1302559) (lf 3490133) (lf 1302559) (lf 1302559)) (lf 833265998702641304) (lf 14564368533) (lf 68726792429645)) (node (node (lf 125905692565667) (lf 3416479) (lf 125905692565667) (lf 125905692565667)) (lf 4765294659) (lf 999920078253801626) (lf 13577312605488510992432))) (node (node (node (lf 46731190509587) (lf 3195139) (lf 46731190509587) (lf 46731190509587)) (node (lf 1417261) (lf 138550948364346) (lf 1417261) (lf 1417261)) (lf 114912455598217) (lf 15101321433)) (node (node (lf 7969822190145161576584) (lf 3375413) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538661834773) (lf 139653681234026) (lf 33538661834773) (lf 33538661834773)) (lf 14027448519) (lf 57731139051561)) (node (node (lf 12819095707) (lf 3318163) (lf 12819095707) (lf 12819095707)) (lf 104466222637210) (lf 14564384967) (lf 139104127590605)) (node (node (lf 56628003266595) (lf 1245208) (lf 56628003266595) (lf 56628003266595)) (lf 55531042021443) (lf 68725718556749) (lf 974899))) (node (node (node (lf 954848893111279762) (lf 3244301) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 15906250925) (lf 123158724870216) (lf 15906250925) (lf 15906250925)) (lf 58829979639883) (lf 106993846205060452603936802)) (node (node (lf 120409073885339) (lf 3178813) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163456660) (lf 62128917192781) (lf 16175145161)) (node (node (lf 123156108132508) (lf 3539301) (lf 123156108132508) (lf 123156108132508)) (lf 139100906021045) (lf 53332287332377) (lf 69826572574767)) (node (node (lf 1035927981128999074) (lf 109962437656616) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 954875284611965122) (lf 9298167940976811344028) (lf 7986667575))))))
set_option maxRecDepth 524288 in
private def p1822003 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aba652c8131075328e336873517f532862a986af193f261c4a44c4b8aee312a64ecc451071326e0f586c499330e4c18b4c978dca1b1264ac4070aa5324e4e887c31923268c4d04c8f88223236280844496d7071c374869e927f24fc5b582e6990b1cb46424c8b8eee1044644cbb71071321e003800b0a553216337868a99070c1c59983049117222c0194c81971219524b5c96d12d531fe406872f10412cee59d871698fb31dc32a4c7b86ce209263cc81106da209263bcbb112c52bfe0028aff116931d662286b698e72d3c4dd4c71938e23a41724c6f8f7a27264e48c6d9396266a635c07901c131a65de882498cf2ef441c4c658caa2094631c9bd12c9318619a80de98bf1dbc62ec6750d5d316e07185a898b31fc40d78288985f204c6174c57840e1efa48cc9190065315621386ed0b1a11ca629c58d1011314603382e8989f07743584c4d8afa312e280865290db07743f386b110da26a2624c305188f273c477c9b511dd31164e78985936a2612621c7ef035e0b945b08b4c9883016429d4c3f8142037a61ec94b12da23ca61dc945137e26a261cc7fb08220f9461bc553164214ca4a1c7ff128530d63f98bfc9287023c2ab4877926e1ffc04788771286155a618cc3105cd30ce1f2853298632ec446f4c2f8ee220e2616c529021130ae203846e98530ccc18d4c2782da1962612c1f70d95308e0fb86c698431e043574c1f8c2220e260ec5d70a6e2e644144c1b8a021f12437c86f12f1306619782f6982f14043de4c1588221ad2609c7810d6130461ed8409088d303e3988822981b016417d4c0b90360b3c3f34c0986ce0bda603c82f06b9217e4dc885e96132c240194c0580c60b9a601c0670a7130060e986b090f721ec0114bff928a15625fec0670a6d2fee1f2868890bb2dc4344485b90ba216a5fcc4110aa52fde4e288730a6d2fd603382e693330f943c6c68912f614ca240c0330f1a223c4af8998848b090412285a90b4e03ac077848108f62c0a493c9b7124d0e361e684b308050e2e1c6802507150c4e0cc831305f52fce4058825137621dc4e48afa97e312f425c869a97df07d43634bed8f2e07d43624beb897e0ffa5f4c6c70f2e07ea5f3cbe714fe162c53d4be78b1a16645504be5897e100a5eecbdd17ca27fc36e8a8097cb1b8436d8a0897c72a8c3678aa497c32a2c36f8ad097bb2f745664bdf8652004405f4bdd950e1b7c5074bdb97b62a0c36f8a0a97b71b4436989fe962f17c458b4bd99376269e43b89a70fcd2f5e21286c297771e8c01d48e1977623825eac0770bea152a5e9c1d304352f46141802a979f07a418d49239346248a5e6c72b0d352f2e0e986ca979307dc18d4bc787322e3a5e2c28100552f0e0e9831a978320bc34e4bbf90422ef65af89ba977726fc4634bb98c222e3c5dbcb590aa52ed64da894697672c842a94bb19396250a5d7cb4f12e9241e01983a3111a265c4834bad8a1213125d5c4110d5d133e26684ce91232584435c03310d622425d4c9811396247249cc939137e25925d3c7f50f1220e25d2c32f101123363ab802a90eb21d446648c9936a23225d1cb5f12e92e860b382ab07712e7e5cd8824973b2dc45a6475d87f61a6a3adc75b0eb92e6e43788e2973321bc49d4b978eee2e5633686ae8d2319b435a468d8d1a1f5c3484b9383e21b125c8c3a906bd2e3e30887f710792e3621386c2971720e45c4cb5f12c5228e5c288a2970f0aac01d4b1f963e2722267c4cf107123fe47f8378970b26fc4704977937e25da3aec75d00552e0e47588c4914f25b445348ab936e22aa5c0c70316c52dfe41e84d91075222601980f3111222b64dc88ac96fb0dfc1af4b7b87fa00aa5bcc32f0631232e472821b10e321c44654b778ec200aa4dec9bf13792dd647588de90db21b44c148e990ea23a25b9c32b063521ce439893e96e314e44bdc97b134624f25b7c2e916db24fc5b5c96d11cd2da648f8b67937e24e25b2cb5f12392d8e19c880896c32c9c4724b5f93962722461c5c710490bb64d988c285c70b8c3ec82ec96bb0d2c47bc87711ed2496439892496b710542a984d90d5d2d664a389b5139d246644589b312312d5e1d883af00752d56197831a96a7109c37686c696a30b241b682e4969f272c4c04b4d8fde0f9434742898cda1a2a123c289048d2d2e34f869d09821d640154b498d3e1a7426083fe968f13b459c4b458f4a13b401d4b4384ae1ca25a0c66f0e5a1c5a59fc1eb0dde1b1a59ec66f0e621c5259dc9bb131b272c4c64b39855e00ea59bc1d3033d2cd61d683ab00752cce04a809316592cc64f4806714452cbe47889879346261a596c1e103c62bd657a80049657016429b4b29830605a2593c87112f52c960478306964707741824b2192862c7e43b8936963b1a8434d86fb03952c0600281b116012c6e2948b198a4e003258bc5ef00552c561c18afc96270e0c1c0802a96231c8c3948285161f12dc0154b0d81fe2bf2585c7a10f3e00ea584c88910fb008c430c86110f92c1e3b786b090b7216c0024b0580c201a4581c0051603008c42d89b710f52bfe4db885a91d7272c4754afd8ea61d440154afb8ff20e6441d4af987ca29fa57bc7fb0d5d2bd6019885f13722222579c889006521be43789c095e30f343904aef8a462bb6292800c95d707ac3634ae983720bea573c12b0055) (q (ReplayFast.packedGroup 6 0x1c826cec03909ce1ca413c82589b3720444068a5a9b3327746c189da9b2f138428a4d9589d610d26c9c80f101a2ad2609c6750fea304a6c7cd8f149536461cc8a329b1f360c5194d879b0e363656f873115a1362e6c18a45185e290a6c4c76f0e29361e56f8ad11b0b19bc34449cb93962b6c3988acc9b071fe41cc883c9afb14040088448994713bc3d78645806a1922320c645006e190261cc8111016298260ec1650155303e61e8308972f059405749cb8e5e1cd456549bf957a171c55849b993ce023c51d49b7901e204452949a9800e26a24dac81118f2208439a8a2493670db44088735135a2e6c41149b18cda24ba4d7c72104f21daa4b7c19b12dd26b60d78b5093571b3c50549a980e6268e17d82f9050207324ccc595132f1bb440449738b2a25c637c880884f31c8413c872892df09d40e5496d835a0a224afc7ef1331255e2b88c1c92a71fac65149518ae630e24a5c6cf172d24264068c0e853b0a746be40239212008a002c9090009228648488a08067257c019486792be219a440c997110121a64cb886890cb265c432488d93662232431c9b310c523064d988c0913b26cc44e48999366226243cc9b310f119fe4dc867e925326e449448d19372234244bc9b9112d223e4db888e920b26dc48248cf936e233a459c9b5116524be4df89a8832f26fc0cb490b937e254a47cc9bf11f123f64e5895084e3242c138488592162212025c90b0095237648588fc9153242c454412792da049a46bc96d12ad22f64b6894a89b7268c26d47e793621f9a45dc9af0fcd22ce4d587e6912726b43f3467f92e219fa447c96f0cfd22364b9867e89b724bc26d42d991ba0b62138c8d704e1065e45d8196910b22f40cb41279166049a025c893009500ce4478032910322340194023910a008a43fc87f004521a64408022800b21a4002486790ce0012432c8650009218e431800499071ff4641424590360912660c7ef198132a63678ca898df1fdc6374d818ff61562621c6df188532b639a8cac998b1fbc6624baf8cda2eba4ccc6d1133130763f58c1c96b71fec5ad4cfb8fbe33ea651c6d5194530e63f78c389aab1fb46aa4d598ff23562680c7f91a0135763f68d5c99fb1ffc67e4cbb8fee32ea5cbc7f5172d303e3f48c0e978f205c5e34d138d9e344a1dbc6e7076d34c619e8d3098f31fb463c4c598da631625a8c7ed16a12bee40b8afa967b203459e4d398df2314a130c2751a71091e1308246999b12cc6664d7f8df620226bec273058535ee09d86031af300a41c84d77885a1b2a6bac4930e4135ce21c87bc9ae3124c3cd87209adf124c27849939346264a471c9b511c5263e4df898e9adb0fe43514d6b8e9a1c84259869a9ad304bc1af4d6782c20d7a3a4c7470e9200aa6b2c24f06b9221e44380329ac712243904d6184f2096a62ec41118b9357e25986a087db112422583bf07d935762ee83751049356e14d8299060935661d08d578c2e20f26aac06306ea0b9a6a9c12305cd220e011895f1105354630c85529a9f20346a6c72f1045352e2e38a8e98df14046378cba934326844d189689a930b1c3ff808f064a0c2461e855a9a8f26f44a24d1b9a361ef26a2cbbd18fd350e04283089a83202c41148db8cda2a4a42fc85f0009218615e802310c2236a488c9b3122134fe499890f9372243a4a3c9b5128e155a69ec72d152d34ee027812b010534e60cd81ce9a6f13cc20384729a6b06741ae4d338eda101c36149c993921efa698c0150b3a037a697c80f1a5b171c4104d2b811e278a694cb591285349e13a835c83c31ff40f086790d613496286866a9a471e0441c4d2184ae0d7268fc3f10d3531b63de898198da260268ec7bf1a37208c68cc9bd1339345e1fc869a919b0d941ae812d16211d963a587228eb31d6446647638ec600a43b24d15901a2d0248ac9b71229344e33687f50eee1ac2688c1f1062d343e16783990699343657d8a329a17342c3fc87ff1559342e51c87f71491342656c87f71549341e0fb831e9a0b009c0128766876f109436343b5876e00d41da4d039382259c2ee8825023a1952680c3a10c4620f267fcc6f15f533f6047857b0ab133ee3f187e519f3329c41d4cf7885e137c27687d099eb0e9c5a34cf38552096a678c5f90bee00aa115c22b045211d2677c60f0cb2132c2a94ced804e00a41c44ceb866a028467580df08b233a2675c13102fe056418c4ce98ada0c6418d88491741339e0b383b899cb14043b786d50e5e1ef2671c5710a65338617d82f7026e01fa4ccc66d13311e362be878c935326a43f34cdf8de629b266ec1bb0d39336e2998b69088d33661f28a6299af18fc31e803a99ab15f46194cd385920b1c5184cd18fe61fc45494ccf8b7e0f5424c4c3b8cda19bc5694c0b8ffe302c61d8942910f26dc4434ccd879a12625d7c6af175e1a22665c7e71876154a664c033012e22344cb889e998f0b241724cc58a6625ec3474ca18ff63282661cc9f0aa5330636783e5088a2da42994cbf858e2c9265ec80d0e62208265dc80b183d32e64058820996f1b3c3444cb585e61a7a659c7eb0e6a0f94658c821195f2e64299493b936a24ea2a8c551089132b63f486db104221bc3454979936a25e2452c9b51149329e65389d099570cfc4044ca990161cd45cb8c73104124864da892091eb242c47a4ca7930e) (ReplayFast.packedGroup 6 0x169c077834909a63a7276bc0b30ca911e623c85a69a97175c6a548e191f2238276ac5c714d13b4e74586551b83221c08d8dc09da3182c745865315e621f424f85a69d9f04d40704ecd8b8e182c63c8bbd107935560b88887116901160a4804501e52d760a781450179256e0a58eb291c301041a7892f05261c32257c2c906da31e441184af16ba178c08c8123069a0b9c47188fa91470b241b68c79104612bc10f85e3023e048c6aa88a3017d178e2f1886912b5087e0d58e7504d2238410f4ecb9d6a03cc0a485569d9335745cd8d5496bb0b245ae44fb8bb613ea763c86f10453b1601f85568e232204388889b000201b2761c1ab05d53b0645b8af302e213d432c4ebf94ca3af628c8a668e1b1c341244ebb87f61a8a388c88115e6226c734806d008222cc388834e9d73331c73a8eb783462c0a75ac0450aad3ace1648e7505ce21a402088b101e53ac60a2865499df05c46774eaf859227044dd88e3116623dc1a6834b032a1c44124801d035603cc756c06105d53a8e164836d1d562dfc4e789cd11c626f447c8e6b1cea31e41a685df1d4622ac43d4eab85920db4440888711623aac63c88230bbe178443d8b5d9cea098c5ae88de9d570b244e089bb11c623dc751834c9d532e3c73b4ea780d214da752c06905d53a6e0d18e9a9d470b2473582e700c203ca750c0610a6d3a7e4c38892976f18845db8ba69d3b2bcc74a88b29d370f74745c6151d150f7644383dd15e53a665158777144d3a5e514877114550f7643d83dd10bd3a56339867110bd3a4e30885569d231e045604bdf95861dc456048a788fe393a328c8e7114e21cc472892300ce15fc00883e518662f7c328844a9d1f381c2158b489bc3067412c4b6f873a378243cc8170ae22e3c5b789cc802701a4030887b10fe216c43c81d70026086a49fc93f0a6d3a36435888b1236227404b806108320f9429c4299851e0a6410b43dd87ba14ca745c4cf0ca53a261f2868c8eb71d6c57e8e809d0f29b4704869c9d0b1ddc5374e119c2229c2704ca6d1c6a1bcc7044e83959a1dc45654e8194e21dc45394e7f8cde2a9a73ec3e50a6939ee0e98c129cf3184473bc52114cd39d61b481ab198d083e3de820f0f8139ce2c684749ce31efc3de82b91b5539be33d88b29cdb023c4eb4e6b85920dac03482e68e331c5c251871897972f2c10d4e69915a2344124834f008203ca733c01108953996371869c9cc71cdc27f87bc9cc305c432b4e5f835e1a3272ec51b14c9222614a88889cb7395c1a64e598f1e1b0a72bc8dd13a9373649d83d70a712dbe0d78dcc88ff17642ea887c868b170c164832900ce393c49b894111fa23a42d4834505cd0ad60338b6f1c9d09c61e489cd12162754122867d08f611fc385885f10b621ec579836903560ad41384e55879219bc339885f000a22dc49681710cae127c26484849c6b38d45364e538afa298a728c5010b06194a727c57f17f939363058a689c970efc20d4e498a021dc43de4e478dfe2b8a21dc43b0872194a722c675125d390e0ed81d715e939062e284fb89f6194a71fc69f0d360a0c0e54e3d81420c620c3c21f043a061c0f24e3b8ca617141f64e398c1629aa71bc1dd182538d63728a6e9c67194c531850114e538c656d8501150938be493887a9c5b382c41c4df78ae2273c4e9893b176a37dc4594e2b92d6194a5c5c77717163132714c3d703421a7a713ce1714e1227e432889e9c4b07ec00581991691388e63b8c4a9c433884548857314fd38862b8857714f1387e5ac88389c3b360c1cc832303ba311c6d94e1b8822328270cc399060d385e33a8781125e38564e688389c2713b42174e11985e29ca707c9431489383633a8a6e9c1729bc704c77714e5381e37286c29c0b1bcc34e4e03873a0e6c5844e01859224bc4e6883d1176235c45e89a711be258c6658e010aad378e0778b029b8f19bc33986710cda273c4e68979176a242c2a985a90b4e03bc6e38de29c03053c1cd883909ae2204443889b1172380c2d4865501d63802701c2c90b92171443d836905d6331c01f832900d938061a281710652331a6ffc39b1072135c48c84189bfb242c2d48def0b4d37ee1d8803a9bf3181c5344df792d6154c48a86529beb0fac0028912922b0f1c26585370a66018421c84a5122914c629882ea9be70b244974df191fa263412287169bdf154c2ab8de7029224bc0788ded8596218c4574deb953a1fdc5464de994ce1fdc53b4de78cda19cc6e94de5902e207455d4de389a2374c24286df07c6128c346491587d6243448a885b0cf210626f0c39b1991377e5338ddd8ae229aa6edcd831bb324bc4e64dd18ce619c433685330a6e0f940308dd09baf05c46eac8691171374e2688dd18832373e002891a9b9b0b245b38b85125e0ba466386710ce601a4030836910b621ec6e5c5d51b930f9c2994dc790c624aa6e2ca210c0e287a6e1ca91151e181c5464dc1916a05c26dfc5c30ca619542678881117205c4089811b0b5214dc49d89549b7b363c6ddc817102a294a6dcc8171b1d36d66da8db7155e18645504db78c16184454f4db5958e2ab43038aba9b670b3c1824db189c213ac2394daf93fa1b745394dad84ae23326d5c4ff09f22c2222dc45b08c21f426d4c08f0ab5369e1fe86a09b4b0aa4156819e9b4707d43654da184ae1d243914d9f8e92))) (q (ReplayFast.packedGroup 6 0x155c1838a67146623ee050859118c122763bb8a6f0b3a1bb464a880903a60cd4105cdb31465047e4ef881705920e741cd8d91066a23ec08f820b0a02298c20cc59d1c022022105c9df0416298c2be86e1189a1f0c2ec82bb1139082e2ce88090d9a1be437687c314da29bc1058d12823f1df43bb888110d622e448d852114ce15c42a9811f125e0f1c20c48fb9b220e6c1ce82c91cea39ac20d877d0026298c2be8c4d113b11fc760401393be0cd421b859d10121b3437c86ed14da29bc0d7866d1cc6252c174868f077e004a20dcaf3110211fc45c8e6086a329cc73c88170592360c41e8839185e0e741cd89590efa1ddc5328a63110e222c2be8521116a2274533811f12ce24ec5da88b30aae154c04b83c700023a34446411f8a02196408f8170843f205c1648a73043e273c5328e7900ce0ca4471893b0afe0ba429c83d7035e29b40d082e706ce393c2e0869f1dca389c71a421f8652168440b8bcb043e20f45c7883b16fe185c3bf87710eee0d4447189211cea229c5328a630afe221c43d8dab0dc230fa1a8c81711f62994531857f10d62bcc00885010dc2246c1a888e51246399c22483d908350d460338329059239ac73a835105d1087e1ce839b14ca298c2bf85010dc2087c30a88371dba33a437085010afe019c1948967133e1f0c15d847f0cb605bc74d887d123e30fa10fc6e10a0200442bf8329102e20e43be8edd043e33a6471892103b230fe1f08e66843f1b842808967133e313423f82bb043e1f125e5c8171d52256640b8d911cf220e43b6877714de1bb436286c303ee10842e2c5290019075628d81d514e9076619488a71cea21f20eacbcb12b214b442989cf11c629cc4e9896b13a23244477881705920d0453489df0c16165c61f8d9114660c8c18383051c3a39d40e981d514de076400d8a630a021b842e281af040e38d464a87c28b8b021416482e9198e016401f836b01b201b40b5889b0cae17144344c958eda1b120ecc60b139a242c4e78bb5102e1bb428c8a6711662bfc0ec8c950d8d30fe2cb860b130a238c19a88090d9a37fc720801b14c614043e187bd1b8e1cac02c8ce905d60d9c61f85c1106530fe2808c3e99d31b3419a81af040e38d435b8411080e299c0508ce89c83165c19a880913321be45378a6d0cda22ca6ffc597066a20243bb8e0914de06bc4cc801b14c614046e3805900ee0bac3ad83671066170461fcc4b0cae30fc5334dc781c203740b580a10cb215dc533495990a629cc5e5852d102e0d0453489df0c1620e46c78c2f0eda1ddc19a8a7114de14644cc8a6714c615dc4ac8dfe9797214c16480b106522f2c4e789d311c623bc4b588a71cea29a453980171b8e1df43bf87771e1229bc6c88a33067e0c1c4cc808b14c63c2c5794dc794d2182c5398329139e238c73a88a713a625ac4e88c911242371c53185830022140437086591c8211243e1851902da21f415c8a67081a2bca6e3c9cd102e0b242ca8dc71c031bb437c8f0314dd371e53989d11922273c4bc8f0d1c021cac6e34f03936229b2700c7bd09e611d41eb83fb1e05371e534860b0652273c471852d102e1d7453681af198e0d9c41985190b82299c2bc8dc71c013c26305885314e61db43be877f0eee29bc784899914c6160c28086591c8205b45844f0d94e61b7453683fb08ea1a6c23884bd1c77137c2894bcb9c762f2c6c84e3b902e393441e4bcb8652214c2968817073a0e6c5348a730c1620e43b6877d0eee3b74537890f1e122664531858300221b84785850111ca239c438892312d6112471d8407035e2f2a785c6e10022160c3bb8a6f0eda182c19488a71cea21f46d58e4112ce2484733844907c6101c70486c29e13200c3628f0783ee3c1628e851f001930fe0b58c3e9e07397c5364ec385920da47614f018c223af277fc7450d353bf63508efb92de1c9a77ac96f0d3933be4e78bb5139a154c6fb892f08fe0f1c45b891719de106257fc5c91de907664e9896b139a242c4e788ef13a2205c1cc8305060e07642a78093012a36ac77d85c50b4e39841e48afe9df721f443d8af310b61df423e84da99df274c4b589cf176a00bc6774ef98caa194c0a1817109fe375277bc577023f1404625811f0cb13bd607585a89dc712142d74dff902e20f41ce839b10721df444088b902e23b744948897185e360c1648ee31bfe00841b481ab05d601b400180ef1d8a12144a28ef3921616ba4acc2c9022217241b580eb15fa16a43918959047623741a74ee3873a0e6c44088b91dba205c771887d12ce25942e28bb5121616a42ab80ef16dd111e00884469cc336ac7304ef183f21b2a777c3d71ccd3bb60f983169dd704ac027807c9c9700442248e4b08953ba657e88329aa70b246a94ee78dce2e32444c2c905ce0d341a58061029a22226dfcdbf12ce259449d88b3121614cc2d383c309421212772c74b1065354e1b58d529dc705c46d586589bff205c41c8777107a0e7446f88e71762269c4b585530cb20f1c2808dfe9dc32bcc4688248980b1d2c35048a785920dac602435191a222b416481af034609244538351126e03cc4d380030cfd3a6e40b82c916ce2e147508e751d360ba276fc36f1046098c1a54edd873a0e6c5794edb8e8225b270cc2cf1c313b6641e839b073a209441086531d160dbc2548b089d3b27044dd88fd0b52) (q (ReplayFast.packedGroup 6 0x261419082c906a202d40eb8249069e03cc03082eb0412083435b84cb0f8502e61908817059219342f1812302320d4405a87771072273c4e688e3130a23e417581d7069e02e477040b5864202d205cc20d0412084419088170efa20e44e789d1130a32443e184cb0d6e02d671a880880db0e6c1ce836d102e0b2403689c11376238c47b88fd16be2d441738e75107230bc0d1877d15e62344124834f022a010443e8e6910be174423c406d902e0db4411872f0e7631e4730839907360b240c78e0310d221fc441877d11360bb446a8839139e27344e888c911c62ed447c8b5105ce09c40d188e10b9a218c036847d11660f1c33b84db03ca1ee43dd821d017202d42ac8ebe8f670db463c881710463984397818f0e760e6c787821f0efa09c472b8838831f0e6c1ce88170592354c08c88e511be21c447b8b5f069e20e43be87b70f663b840d1818f042d0a5614a836d102e0b2463c88231cc217842ef87350e5e21a443f887d11622bcc75289cf139a2ed445988f906960d3412180f3008a000c2ac84111119187e30f861d06da205c1648c791cc216942e885d3069a21f446e8af313aa3a9272dc36d102e0b247518eb31cb63a92755c36d102e0b2447b8b5f069a3a945bf814d1d5514c6701836b042214c278bc39b073a221c4988e030a0601a42b985369e2b22b4164801f094a14ec0308e6901e606541a742158f7a08543e04f138e6a1ef2761cb6f139e27345da89bd0aa610347884b6f843e0e6440b8839185e1ddc3be8ec31e2201844e08b6f128d3c4640b8c791cc23c3a761cedd06da205c1648ec305d6068c0d78f0f18f2270449d88b30a760f0c33f4f0f8bc2177c7014f0d8ba2174c7014f0b937623f42d34f0981de03ac0364f0390e622ea77aca671daf18645344c93902e2bcc76e8c929da71b74642489191221892768c0131d9b215453a48a78022019c19482c91276229447188b30a7202ec17488a71cea0f841e180891d6d32160d78c8496db2db429c4ec9907230bc3bb8ad29d832e8c6174eaf868620ea754cb2711253a9640b839b0efe20ea5bbc75f16ed3a6e49288e69ccf0f8422248b9804624d21b5c2c906d63a922a8c3e70e6e397a0ecc72d0d1105ce2478510817b229c0088e75102e188c3108e6710761dfc4408af3117207640b984fd0aa202f2733c8371c0613f43de84ad1ccd3a362bb8bf89cef1bac4044e4b8b06392a649c77f0572324a731ce610bba21ec2ed873b104117762ee8371104939861b78e558e7a208a720cbb51276155c059853698af344c39a8c57051109a649d8bb512d614dc76b8556830f221c44588d905da061c15f826906de208a009c0131431324e649883a9c4f07746d941d78cf2075c3584e1d8dce1d72700c96b0cad004e0098a769bff10442224dc7823611126dfc4ff095a1ef2677c4090aa533a6146821c8027004c535470d832a1c32653c39d0736221c49885df0bc2380c20c873d05761b8428187c098c306bc7568e94979716744b84271910623541b682c904e1087e1b6881711be23a45af89c7107231e4411877d0bbe178439e8e02802727f4009836d102e0b2410f8bcb1d9a29942eb8c79137623dc5af834d107a2dfc41d814d00650a564dd8b5f107600ce16489bb11ee0d2c14a8033110223544588eae987f1a7435086f907fd2e6e5cd8c7897970db440f881705920e741cd885914ca36442eb8c79138226ec4e2893b11c62d7c4b5899713be2f2c29b8ed30c1618445face7714d12f2e19a856f0afa298c37f8808932f0ca45fa495b97360b9a138cb5112b609c210fc013103e216410f89598a32146c6da489d8de62d2a10fc817113a256440b82c9073a0e6c6c889df0b2e0cd440486cd0de61bac37f8a6d14de298c3368997110e2f6410f49978f12103c6538ba6913b205c44e89599d9a247e28d8a68913b205c16483291d920e741cd851b14d2171c63c89c11376271447188fd16be25ac73a8ed10af23af243cca6f1a4629c2000c00100823b0c1244531841a1f0a20cc2bb0e7a1efa1a8c6cd10110d1663c8c630ca5046e5d8891c803b0074164811b02260bac138c34f0346092210fc36d18f2357441185db0e8221ea109c6e51011004e00989fc83ab037406f813102fd004e0ea801314e9047e3768b8c8027214c0098a73102e0b245328a690c16170c08f89cf139a274c49d88b3121625ac7278aff0b4e16a4626847701de03b453182711caa29c4536874b0df23bd4393411f8b86182c40b82c9068220f441c8d8f185e0e741cd83450efa1ddc57989df14de24a419a841b1ca636fa009c21f06a229cc5328e7913be274c4b589d11922273c4c28bb51242238c4648979139a205c164811f00260c841918a3310f21064531857d0a021b8462687c30f7a1704109820d0e5620cc22583670a611066190841890f3277c3be877f0eee29bc20d801b14c615f42808c4d0cb217640b58d550286155c53380a10b22037a20dc59d132d004e4e9896b13a232444e688f9139e2ed447788e3102e0b2473a8e6b0836004c531857d0a021b8462686590f861ef42e0847f05721cac760883302820d9c1a64013939e238c7358e7513a232444c288ef119225e440b82c9086e004c5198e1d060a29bc0e98b5314ce15c443c8cee8837277c3be877f0836227400d8a630afa140432c816b0286) (ReplayFast.packedGroup 6 0x2084411883b04d60f8c092818d017b21f405e418f8eee1fd4367866d10161cd43f487bd0f7e13f421c868912ea2c9c5af89c310762084411818d017a0494133887c831b1ddc3678735052e0a3468989810f7d061e3f9836d0b9a24fa093c63d0f46212a08cc15d015102f626a80b982a62bca036c6fd002a11c202ec675160d00ce30e8ba6806318645514001800227f2017c77d081a322200ec18d0365000676880130c9a0004539801d005e166c2c9858b0b320b241b6856f102e00c419489e313ca278403686230c320a52018c2c906da15bc40b805d00da00c44e089bb11c623dc5af8997069a20ec4f2814d0c3200ca018c36d059231e409385cd0bbe178446f899713ca188c72d402f805e0c84018836d102e0b2405c81af0dba1cd441189c1137625e447188f716be1a2c1a68ea516fe05346308af2817300bc1908329064600c41b688170592193405c89c1138626ec49d88c9192223dc5af834b069a3a9441d8b7f029a1dc43bb803315e6221c44586190b4a23444a782ed1166065433f824903ca0f0c0d5873d057614cc2c286e10432110c3e240b9805e0c84018836d102e0b243268c791046398430f85df0bc21cbc434802310fa21ec458893517ea188c3108af30efe0ae475289cf139a27444c288b311f232441a5834d01720a440798003111e1b5c3e186b70822140a018c36d102e0b2432680bd139a3a9441d8b7f006206bc36e8735104627044dd897911c623dc34582eb06960d340ca8671029a010457a40bd86da205c16489bd11f231e44118e610c3e0d3439d81190bc500c67048808805f02f41b68817059200bc0c380bd024e237c018412798f217347554031817a31e42f088171366177c1b688230e5617341648b510342396c40b814d069a23744ea8e87107500be40b802f0062187475140bd86da205c164864d017a049c0c3c9c11376238c47b8b5f16a239d41a5834d1d4a20ec0d1814d0ee23b82093c8170c3e12ba05ec8170c3a2dfc5de84ae80db15bc31084d5099a2f9c4f286e10022265c74d844880bb205c4f18a8d14f218643708011114627044e189bb114a238c4908c9116be02f200ec00114e601741b681871382238c4dd8b5f11ee270c64889c5031e0e6c40b864d041a1cec39e872f00da083c30e8edd1c062344034801d01d6049a107c64d031e061c4e089c3192226ec47b8b5f041a1cf439d88e3106e2fd4310820f0a6101b641b864d0b9a01b4653420d86da238c49d8329106e0e6c1ce8817042a133c76e8ca7110e24c44a7820f0c32084428186e11a3a1064106836b10f9084625284fd0b0a14ca107c39d073621ac4b0888b05920db441b8ca71dba24ec40b862511660844252820f0a7639bc33e806110c508461cd839d110e24c465385030dc2106478b420f80423c520c7c83707360db440b82c90c9a061c4e089c31376238c64888f716be265c7358b5105ce39d40d18061031e0844107873b0e5e380c30e8270842324ec1cd839d102e133c76e88871c060f7442f894f09fa39bc2c286191cd1063e164836d11c60b9c0308e751cd617342ef82711cde3ae20c3cc791e221734036c62117e901760008a650a3629a4016c6191d7900061b68817059200042b7859b0b26162c2cc805d00da20f44e789cd11c62ed44de88f918f2208c730834b069a1cec397811910d222c4016832913c627942e68eca805b0b241b681191106235443f8b5105ce068c0208249005a3acc43185cd151a33bc53c406d80da0ca44f189e51d862782036c2c906da01b44e089bb11c62d7c532899716de2792036c81706da208c397873b1cc231e44d9818f00da31e42e687b2816b22a44a6406d902e278c53c887f1c061b8400889110efa13dc41c8b6507d901761b68817059227c454c8aa9150e0ca44cb8067114e004447288df11ce269c4e089cf10e22ec4439883d1b0620e42a98539073a0e6c35584d7087a061a000c36d102e0b243268a7300ba20f44e789cd13a224ec4718985137a23e46488c79104639841a5834d0e561cec39a872f023221a4441887d10f601b445888d5126602d42e6800101720924016877f052222cc079800300c2223c36b86b71926140c21c843f0a7102e60ca88b2800300bc018800101e502d608c887b130a205c164864d016a178c36b877703ae0842036c8e305920db41738b510346068408c88c90c9a21a4441887d113623544998249005a00c43bf82b905223acc2e68f0900da1b343e1821d0022140a036c69d14d9017653980b900ba205c4dd8b5f10721df4164836d1382238c4bc839b073a2bcc03681af0dba1cd4630868a80db02e440b89bb16be20e43bb80b500d9017640b89bb16be20e43be8777185e01b4194839b07320e741b680b50e6a27044bc86dd035e1a2c3388e5f11c60b2417589bb11fa23dc4e18c9115e6017444b89291d3a3c242558ee280bb25e436e81af0d1619c43398e5f11c60b2417588c915e6222c4878e9505da01740f2871100420aec1f487c50882086205cc06d06420e6c1b68817059231e44118e610e761cd439780b90ba63c34441887b0efa235441c8351016a273c4e6898511f2075c124834f042303bc42d8677116502e640b836d10461cd4397873b1cc231e4036839b073a02e42f08f0f043e21a444188b111aa205c3be883913a232444e688f9139e)))) (q (q (ReplayFast.packedGroup 6 0x1fdc30885d70aa6351c65c4f838cda1ac27c0c1d1033d3dfe19a80aa995b15c46564f7d8fd21cc433789090d160d9c0d082f69ef706640e64f798e7221ea7bbc947139d3dd611c82370332073a7b9c3d108613dc630c84429b0310446c043e18fd6177c1f085329edf0f5c29d4f6d866a202278ccf1912393dae0428b789ed30eec7b3c19d06c93d960e082fc9ec70f5c34d4f618fd6273c4e6893b137a14cc7afc8211ebb0f5c5e64f5b8a4a01fc17e44cd899a13643de4f5984b21ca27abc6d50cea3c427aac2fb009a33827a9c16d0ca93d460eb885a9e9f041c1b14f4d8e621a2a45cc8b90a093d0e39a8f430d1132c639787eb19613d2e4c389d119753d262eb8c7e97f71fbc36d8bfa9e8f1fac67285d7133a26f463f42198a020f943de82190d113d162eb857d12bd3d0e59389c310413d064b58c4c9e7f25dc4a24f3d859e3a7a6eccdd91ae50b6643282d89e77074c3634f3981c2037c02680ae9e6f1cac3e84f3588e60a5c23a4f3386fe0d72798c72d0e293cbe5188a611c6e296a796c31b19120c62795c7f519493ca6004807e9e4f095c3934f1f85f60bdc09b8f1e9e4b0bdc791c37b06fa00aa790c2fb05ee1a7434f813709823c7e142802a9e3b1bbc5b14f1b9042209439d837110f53c665d885529e2f0ce419d80169e2b167c00b846e986b15d461a4f118af6386a5fdc72d17f53c3e261813b005526ce3f489b29db704a4085488192161fbc40a85a70b5220f4269814b0082045414d888111162bcc45888631d2a03c416a892e83df07bc36249058fd23b6a1d1c36d06e60e8c482887a89eb13ec329865509ea04745844df1903237c2786c6c50d8610840fb800c9e13008c4ca87429dc7015460e48e5858e1ffc3f888e49dc313fc2ea8e9c9da30c5c18d816301550f1e23a83c708e13b2e02880809c4f389c3ff8305060e077404789ec9c4f2a9452887fd1c4d3b0e17d805119c10efe1df85529d7f205430c88389d7312cc24b4eb784fa0b0a759c73505113ac613a82589d5704bc08540b9899a02e2754c2f905fa0ce40e64e9d8c22194a0c6c3e707be06324b6c28912da3a7214cc1db05321ac2751c1ad1d3b06945814e7580ce39d25cdcb9b16a13a6e3ce87ba9d2705740554e8782ba042a73ec619185d39d63f886df07ca2dc405d461b811a186c2ab4e69814e0c7a031c37500c60b8a72dc621174d2dd60fe82ad16e902ee0d780bb0fca2d3272bc6190aad39560428393063135ce40a86191079358630385569aaf10441f64d538bae14ca677c59908e132b63fb8e9299531e7c31c884a828f05140a3883c994f0a841614c938fea004a644c2ab03f93216408882298c30f645814c5786fe0bf2618c57512852fe63f585cd101e20925fac5cd0a6d2f9e030804a96ff09541b24b75854a1c8a5b7c2550e512db615783ba96cb09541d58364964b096c1b141ab83563ada590c16b01b12c1e3b88ca496031bbc4044af787be218a4eac5811cf921de3f9857517fa186443b465180ce1fcc3284961835e32b2148c1dd052102ee0d780ba929f1fb44ad8822927f1dc468a490f83f61b2a0a8c7f907420c1c0a8883c92030dcc72a48e78c16205441e85a90726038c1af48e58cda332a470c5df10410b9e5ba82e689070f0424148df91ea0c22468c6131d61229e04a855686ef21a44808376914b104467e42158dba0852451c067030d223e3b7867510d9223640b839d1aad21ae3038c4a894f129425385328fcf1db4420402f8c4200ba3ddc2550e451a0e4de882116ce24bc34185328f6f02140b580d68ce319c4339885a8ca306bc32882e88f6708d411c829f058502ee1f287f316da0ba205ac0b501751c46400866a8cff1044220c6750881193e3f9857500ce30c44a146258ffe2c9230fc0e101ba18760ab817e8bc7110c63b8c4c8b4b2e2462545858dda10ba298c703101113f61f383df1605136e2b889431642393a257c675194111f60af83b288f3056c0bf44438ff62fe2220c76f15ed10fe3a7874d005510f619d840d80f20be21f6c7fb0ab20fa664f86b487bb10442bd801119fa046c22443c787a6137c21a439b8826105457a436b870a0e1c015435191ea1f9a14ac28105290bb62ba8c02852f0f2c21a4295825a0e42148c9830d6109c61af827706c909ae1af8363054e358210fc1c70d3908664bb899c842b1fc43378ea9190908461978b55062e01341d380aa841f0ea41ae420d8fde0f940f2cea90d1106ce25a802a832b19cc0c7c2cb116506360d48b00824b19cc165892e817b202c39a87e90cda1b3c3fa8777032a20ec41c8153031a02f43578baf1952260c4c284ab12ee26f44cf828910461ef4092826b10f6133c44340bd8eee1fd440581951076063441c86cf0cda1cd43f4818f133e26744bc89bd05121a2441088230956049413580bc83470cbc18b418f90161ddc3fa8195107213540c7883b031a054c367866d0e6a1fa43de888710d624c448d81a30d122c9c4e18821094e193c28141a389aa0efc25284170c22140a0cac7770d9e19b440587350fd2273c4e689d112f226144de8c9105121a246898c571042208c3df826b09560a2c0928860831f1ddc3fa86cf0cda202c39a87e9031e20e44e789d112f232446b98688831f063c3bb87f50d9e19b440587350fd2267c4ce899b12f226f45af82890d12) (q (ReplayFast.packedGroup 6 0x7c418d45ad8b9a16b2641c8ef116619dc64150958e5209e46f05093866a0ccc00b4d6587023592848c7030b2a0ccc404508f90362064529508d9da207a400649ad8f522d844d6508b875e40b2844c1bb0d3d32763c08c9d1825421e3a686e51c0e1b14073819d0e5142160dc82f69c271b1470986c6868f273c4e6898f11660d1c38b425384a600ea841c1bd070a0bf26d3c6cb0d8a1b9c21745438a860e141c38da68a870bf483f854316ee20ca840c36302be042a83fc07b05f941f63738bd6a0f71a841fe8541162620ca6d3c02b16ee369a83ccb430e462c5414284b70ed541de33789090e622cea83ac7a3109613ac3655073821600ac0af838104960d72646c3e5191941c63f487ed1449230e2d089b7118541be1378376a0db0d8c1ae8eab82be3aaa835c35d06be093c07f802aa0d3109436450678c0e110a832c13308193d363378f4ca0c704b408550618e62257a82fccf10ed141760e3821f0d3e130478f505b8ffa2d3c47590350fca0c2282cca3d03ba2afa67cc7d70fa61f543bb86d519f1415e3f68000a0ab149405450538502414609d838ea09f175c65e504d8dda11bc235859d002d3f5e57e87229acf0e0c1c0835500562c5c24785be9a331fac7c448ff86361b1c7eb86c490eb34643de44d782ce359a14cc32303ba1ff4369866d0fe206bc347897512fe2d3c475887511d23e0c35a830506120a6410b82e505d2135c0a782670242221c47f504b855a07ea6e3cdc70ab141262f985f50055411e3fa8841188a3e0a7c6c7f50eee3e3468950459636410e8218ae5101e2aea821c80b102a2ae2820cae110162b8a81fc7270e420aa412c503d854e096281dc32f05f140e64c488bd0aee184422150378c22322a81ac1dd0db21ad2819cc9f0ab5039e27283d1092d017e37786c4809721f442f805f01ce012a818c0a5063d40be00480aaa05b1e944254ff782ba3fda815c72f145140a637186c4a04f173465c50258dce1b12811c0ff06c540863c08a28a03f07d401d48b98bae18444a885710fea202c4e789cd13a624ec5da89bd12d614cc29b85531972209474e83e7024210543a088b8a03b0444015430d87320b3c186501b8ae632ca04cc099001940664058cb90ff2319a80bc0bd1455405611d8716a02707e43625011925e2734421500f901a319c65e40d581aa005a240cb5f11fa20f441c85a70536134c240500d8f4a00ea805c3e508221b445d75009942e0b3c50a50078ae2181c329500594de29ac5398a6d14ca19b42eb873520072f64410500194ae06bc4fd4fff82c60eca7fec0250c053fee39a8a729ff320445254ff780a604227fac73514d93fce36d83e50afa32327f8c6d10d9e2a1a7f7ca2b143a289c4a98a1a9fdb20844078a689fd319b47f44feb8cda32da7f4c6af0da61b3c5074d4b9a962a442e68aae9fcf06840e982b30461390e3098e429fcb1374258851298bf3a7c62f4fe383da0c5a7f0c17f030204c400a80dc9fbf0ccc1b2819d03f93f762b886cf08220f942808dc708850b9e17386249fb711c423984b908053f66395872113953f5e0b18b469fab06846104fd3835e0ad27e8c7fd14653f3e00a82369eb70ab401d4ed39a9620826fec7f11bf908663f78218911f1b5c4474e639022398a328c3290ca1000641a80009c2f1fd470b4eb38a323d6a327c2c70c9d3a3e3728e8e997f0c9465f4c218d9e3aca3d4c7f11da51e9e3fa8c208bff1e9c01c87a88bf717ec01385fe9bdf3ad46f749b18ffa26c248ac7d7122937463eb8dd087470dd41d146838fde1a0a10cc6db0431223e3fe888e996320346584f438fd23d0a7c8c6db1f2102ee36f80ba8ca31b7c3284e8d8ff63a320c3c2c9030d39062ba8e4080030b6c0004edf90223b7a15ac7f305693f363f78c329c2f204c70b4d8b902e362a7abc76f1ead228e16488a289b71fcc26d464f864a193a747cee71d1d36e61a08db89a1b205c6864fb98fee3ee2798c66f1e6131463f98c50997f1ffc65f49018fda240230dc5750c353ace3f48eb2832b1fc40ca45dd902217722a8c6dd0aa139864088e60824b1fc40924e4f8fe6393a57fc81d15fd265e3f989969ba70f146e94de78792379a6cec4ef1b3936a63ff8da8984319d46104fa790223e9a482c6d3120932f63f48cbc8cff1b5433f4bfb8cde2fea795c7811e5535ce3fb8d7297eb1fac5fa4e578fee395a019c81500653a863f98ea09cd71fcc7354d83902e360a687c8171a1d1c363cc86ca84c7098c3864de1854a37827b9c4e51ee53ac60cd8eb08233014c08c4fcb996628d25ebcbd700753a4e0298e929f9322a44a04fc7866a2f2a7e2c3991b653f0e00381c119c13f060fd86c69f7f0f3c28c83fe9e331fd430884111e3211127decb6719c53eee1ea84969f7318446174fb787520c5a7dac55b16b22e3a7d9c0a1065a0c6a03ec00700f9232e3f98011119631427d8cce11eaa001c7964269938209a44e24e498dc239227d7c81106da253a7d6c615174d3eae03c8fa9866e0bea7d3c7ed06da208a7d2c8df13153e8e0cd81cc9f430dfc4194f9f84ae1c8a7cec1e9062d3e6e00380829f331c0c23a4f9787a610d27cac007033233827c9c2c706113e463f483e50bae3d0a7c7c00b085d2e0e1848b8304353e3662288409f1731a441d4f898bae32e27c3c80506313e162cb8e769a8f) (ReplayFast.packedGroup 6 0x2b828aec9cb1045361e0098a4a88bb361c572440588ba12e42025157804e00a41c7445188a20f2c200514f92f21a24536514ba2b229243fe8ad888f3146c23c51418ac610ba87fc7f514dd3d364e59141159d1bd63f48f4c88f311e4005914b21fe1a5c59a912f007604140b385bf199a123c12b83ff0e461b9c37a87aea25f0aac886c251033d43fe8a5847900160e4c1eb86cd08060e3420080291e4e114487f816700762e1c12883ab074a1bb438186ff221a3e847c0510d8c0a442489791150c0a455c886512fa22a30ec897915d107a273c4bc86891396450656e872d15c143fe79383930d9a43fc2df9109020a0d64290803b170e0abc1d583a5033e368c88981a10e061bfc8978c3b22ba1a3c8a7897515ba450456b515d94122b245658a3f1e56311471b514f8d1e25d45af8a6f017a3cac56d512f94262b9456c8adf15c629246c381dd12ea2d3c02e5115a22a44ba8a5c479229e1be48a5515b9872205c52f5155907a20ec31987771745454e15782a70e45452e23c914f08a2002c1eb8403071a4534013914b0342001c366803b02120abc2df87210c0a454c2908da32226192442a910922b630ec1c98a77107a273c4bc9154a2b730e4897d12f15c9455e8ab91598fea1fe452051578fbe284c56c8adf111e29228aac68f14d9454e0038109109216fa884d109159e1fbc54d5151859e28ca8a7c00b08020ffc34b84b32297452c8a6c16702be16fa8a5c03b170e0a9c0cf5149806e00e41dc5147a0e2004c5308a5714b202f452e5145825604228a1d1130d9a1bcc37d9125226a1fb40098a4d14c2294452c8a5b14aa104481c87a6a26b289c50f8a23145e28ac50d9039226945065af8f2a982b444c5568ad9182a2a2a23cc51b08f1260633f898119c944d65138a1f145219fc50d4479801644d434b8479090e30fa89fc0dd01be04c4041513d8cea1ac289dca970cea2a5282cd059140d44de54c8a2b180627c223cc479007200dc89b83b8a2732a5c64e8a94a26f44d434b8479006e002c00391330212009c61f513588f200e401b800b000e100c1c68027021244cc1dc510ba2162a4a899c6390b7d11e628d8478a2632b2c5518ac9150210443d35113a2263424556512f9016204c56e512d95961e04564447988f2002c37f86f3080111e628d8478a10b0ce4842512595124494570512b86720bda894cacf15ae28445238a2d05330b1c14c510d95c62b5456d8a0f159a29143c0904783ba411a87dcae51556184456250f3a21a2a8a5d1cabf0c222a92319cae3155218445614479a1e6002c00383930d9a2e8c37c86970dca1bec1ff90fb0036009c25986050c66189c79388591f4220cc23c808306a6200440180e1033e441c0e9912314de446c68487771082273c4c28c130d6e2a14893c411154d446e88d8aaca24b2b945558add158a2b5c81c867ea2472aa4257cae315aa2b6c88e8781095d44865718ad5193a2b6a88fc41114c5447656a8411150d446e5458ae315be2b647ab89f4974743cc005839307ae1b34201838d080200a425c8f2708a21bb438191110c0a18cc3138c3b22322e8c7d0883303a20d4c0cf81d314ee446c684911d15962b244098c9ca23b3e345374d098fea342288dcad515b62b343c0904697472b845728aab15ba2b3c54d8ac50e5a1fbc3448ba31f71446640f8858987730ec56586751591445e5638a9d0ae22ab288ac80b101a2b7a889c7fb1a11444679385ff09e143ee290869721e6002c1ff90fb09663c9c2df85ff06b21af40cf510f97461a22886c6111579442e2eb8abca1e700e400583a90c7243cc37c86970dca1bec100851b033e0ffc1ac84b30b7d43ce28d800b0c720e3442390f2a2131fa43f58a92a20f441c88489e30af22a42884c5710aea27a2883caa1151a15fc4f25105996229c2881caa1151a2aa455385d71961440688087ff0ffa2a92880ca390ff6290287fc5bf06aa20ca87eca35148a290c5208ce5147943ee34b800b07fe12cc25c85bf09e20d6421986bf033d43e641090f794ca43d62eb8a6aa1e7146c20184010972114427850f1870600aa877c4b907fd43b62618720a1d71c8c3a3874920473c8c81150e982c605741b250e785560eea872c15d00a602ba186c7f90619438e396866f03c9438656b85cd1565437e0708d7f00350e5e37a875c872b0e541cb8af28f07076c3c186b098bf19d462f485d8fde2172723c72b15a20e34201872109722b7c239872d1c8d437616b89a6a1b71e6442550d98b9a32c286bc0671429435637490d383762d22868cc9112461ef47ae84449bc71ba436240eb81d6378a867c2ab03f543061c6846e98671f4c619456b83f20c7c860856b1b4543362e18e4ea0d31e8c83450cb80ce253a0c3c0671496061c53a50c9814e4032860ce6920624034860800c9cd30ec473450c7885a43161d283a70075430e7ad86c6a18310ac36550bf89de059c59c50bd8f3a1e6c01d50bb8f2e00ea460c8c110fd42e66838aeea02b40541ae50b78656344285ac32b212d42ce11b823504f60b0a858c79f109542b60138131215942be099813b215b144433550ab99c201fc854c0250399429e26f842ea14b070417d50a383f20ebc18b500d8f464032850c01b01bd427e0e48f1f0d414276211856ca1370ea44254e678fee332a253c4a71ccd426603a82f8a12f))) (q (ReplayFast.packedGroup 6 0x46464908985232211143d38c1324b244745545259930a24846ff900103ba10445015253a226458c5bc81a3010a3fdc0e985bf0c0a46248ed91391072273c49d8bb5130a14e42ab87d70d622a928d9ccc514e9468e8d991a315c946ce8a58a7722d6292a8d8ccc5002545ae82b8a18a2bf415c53b51438a361be437286f30d2e076423c8c3f17d6469c25c86f9232a2fac34b802722ae453c8ce86f30dca17fc8b086f90df61b342908529228610cc8ea915f100247f4906916aa2bf444c8af9234a2d747a491283351dc5453e294925083b321340ec86e50dda146c2005001950a45a44ff41d98a360762662c7ed1431076623c83d70d9a45ac2018401071a1bfc381852110a249640ec914f14ae400452a8a59149e29443368cc4a29f44248a78a9315362a548d98a98a29f29ac8a78acf15ae28445558a2d0cda06bc662514f9022492c4e0893b19c62a8c55291b11551076692c8851005244242949253034207340cd81990e4e458461d81d91306068c8809191229e2b3c5558a9b198b15c4662525f94d649762eb8a74a2d71b341eb88510de61be434b8c3f0a4214a4929919d243e49648b5521f9c42293452f8a5514b2293c52e921f14a145ae92e8e219c4229ec8b58a8ca4bb4674893893d1276248c4e08c8f1022492a92dd20b152949664289256a42348445555257a1ee29d292acae10bae2b0a905d20b15ad494e013915724a30bf417b833b00fd493e2a78532a49b30e4925d2491049323e56b8aab15c22b146478a88a49346d45255247813a00ea922c8212487474453851e1902e38b28d1d1a3188a478291aca6115be2b645098a49059e077433a92351125490671e8fb0a47f0c5c061831ea47b2b745608d53152d48b639787be9b17362c9168a5aa47714a4912523998de295291bca5d000228aa029c053001940ae8158a2aa46b261c60a523394be29542eb8a4ea45f0594917523199762952917c15d0b7d48b66178a5ca4571844528522986560bda8d3d19507fe469c39087272412009c0038109006e1eba893ca6514ea354c535444595a62a1471891270889489e552894313d9489601d921b001947be42591ef0b7d488e54389f1148a447467e52219522288c60189e884930d3c1a682930491487e28084111aa62da42224dff946a28f451c85011bfd487651a8443148137fe51a8dff1481486e0f9831ea433023c4f45217952a2a345488e8d14f14856560805d157d484e6d28b1aa4232a842eb8a8ca41f00ec6d1800ca41b18ac8fe520b8bae2afa084c10904a613bc2df51f1952647c454d52098e420aa43935207953628b460189f2a40b06dc0cf5203806a1eba900ca5d18f228aa081c103001947fe39a8fa6a3fb16fc3358155021147ee0e182f6a3f328fc05e8a44a3ef29bc8faca6d14ea47ce05e8a72a3e32a6405e8a94a3df13a466651ed809a0032804c24d0e4d307e53b8a6714d6456c60f4cd399a640228f5c31f062e0cb477151e9862e00340f9803aa3cf06bc4fc51e5988a210a8f1ca5f0732291a22ecad115be2b9422e886f1979478652f8ad715ba291c3c08afaa3bf17b45f251dd94da32f453851dba3b61ddc3b88ad2a3b72b543c08adaa3b329cc8ebcc4d14c5475631384f0a3a7146c20151d18e5e29ca592c3a51649473e12787269cff39fc5514cbf955628b45238cbf13e535be31c879f1add47368a9824f23971c8c39384930f5d47260b1803aa38f290c3978a44a31b4634556518194c22a748c08a2ea38b17ac01544798a4e11e28e1ca4f153a000450e4cf994f22a645468a9d152a104467c51c198f228ac63f8a28a37f04e409d82fca37b0cac17d44798a3611e28ddca51011e27728d7cadd15122aac56b867f15c111e68d7869708f212fc61f51b9833e00328dbc32d05f5451e009914714bd46d61b68a18a36720448d8c66d1e85453e7a691611042453c4e051af8a3646ba0eccf4d03b146be23c852717c907664bb89bd104207628d6cee507020e0c1a9802b09661c9a8d5cf2305f946a637f86ed0f5d469e8ca83ff005240fa8d2cc451e55111e5428a0d15a62a9c22389eea3472b745238ad71c6e28428d0c8250bae2a5c6a68a98a33f2b7c5728a9d15162b8c56c8f47158d46768ce8a9b0fe628b28cec7ed0fd628728afd15f19a6000452d8a3114b227ec4478a5ca2bf28ac50b8a15145227dc8af8a269e5f296479789faa337145c2785199a3162a728cbca5f15ca00045164e979d2e28ba8cac4b3079a0ffa8c9ca590eee29728c8cac3157e2b0451e9169140d463e2b98a62a31b294482b8a1ea3172a2c2b98aaca3132b7c5458ae3155a2b6420886750ede3282223c411088d461e53991859e8e29aa8c1ca6714c629bc33f8a72a3031fcc009517f9456289c50d8a2314523d1c50e517d95ca1fd456b517b80720eca8bcc3cd001945de0099173a0e245ca800d001142d45d65408acb14122af47248acca04340845134baf88222eba8b9cacf0fe228b28b8c073001945be1e5842ea2db2b743c08ad6866f0cdc17c490f8dde243a8b5c57d154145a60ee805ca2cf2b7c571845d155a2b645458975169e19fa8b2cad1153a2b7c5458ae515c62b1c3378f9088f311e458d5163a2c6205c4098a5aa2c7298440d8adea2c3366c52f881b15b9457e167888ea28b014c055914501c107665678add03b2) (q (ReplayFast.packedGroup 6 0x11460828364888f30bc3b889c8880b13ac27786ca8533407c79741d98496067a084c1090a3614a4223838d1c8e111c28d840300520764200870303a21bfc2328461004e0e3490a85290a4204241a0847907ae1b344498405103e200c42a85c508a248bc18c913f05311146041817f01c202ac18c829994de114453689251452283414c8a42924b299453687ef23b629bc88391131876204c49281d320b2067c8d1823b1072273c4e6893b131e2d0489b49259026441c64e86b12346260c5b3922088a32b445098a2f05322922202c51b242a224c223840300520764200870303a21bfc0138451071a1014294810908f200341c8835f020a2ea2449c51b088e100438186ff08ca11842018029004e485408481d908f20f5c899884d10a230ec28d8529010614841a086cd22e63d340068803072229b40bf835d06be34d434480e1047616ec7db897512fa441c4259129131a21cc3b6923d1a2a44da223c51b0a52042437c91951c8e146c34b8c3f0972009c29092150df210cc8ca86fb0de614a408481d908f20f5c3668447109a200440188551c4217144498a8515a62a9c56f8ac11c623c62449d1351c42444c0418893020a48bc2df83190c0a29dc8918a6f185e46444e748939c42444c0bf90df01560c6453b91db102629bc33a9191139e20e4539860522223cbc0e9805d1312261c4928dff058e224c3f98a64888f146c34b8c3f097200a40138521242a1be421991950df61bcc08481d908f20f5c36685c5088e2da2647c2c7111d2da62ff91150a42444c28d919d16d238848cf91252206476c8bc8ec9228e323c082835f0b7e0d941b3860504762cec8914ec9950a2b6c81b8ac0991f2ea41b3851b0a4238848929179233e476c88a9147191e18142dd912306ca08ec59d4c8fa22644447648f2f2322074c4e08c9d1a9a18ca5d4c35f1a6a16ec8888f2e96d3355c8ea8f2f072234d2223c51b233a14a404186f90df61bcc29083d70d9a21448998e211002200c0bf90df1752461c710844716d248f259dc80d0e5e2cec6a64ba9991e2ea48d751878df21bcc3408e3514c6461c5325147a27619d456a914715ad485637286ed0801440e8818aaaa417495454c4ec98b7e44440828ec8a3df095c1b24d279e46349c8d541d98a3607628efca6d23a71cc453851b9837207ac79741d983b22f9437c8bea9fef201c2cd8ce081a70bf406982f6888b00ec0f38f2e83b3042423c81d90a523e841eb86cd088a100c200840508a2442401380290dfe1c0c3768ff7001a3c9c8e9836718763d348848a6d0d122c9c4e191b914e9474e1ae819b24a146e6484882b228729ac2eb8a96a267041431d91ee9fef14a47d088510a42355c00691131e4e30ec88a85ff23aa00ec128835d06ce29dc16291db14de0ac40e986b114ea260c4de915c9d9300ec0f98f2e9aaf041431585be888b042423c81d90a523e8436686810d2e1bcc37286fb0df230fc01384b924a23fdc42c8fa107ae1484710914316363b240cf81d323722de422280850fae44cc56b8aab1aae2a22899c7d71c421fac8818a951aae29e2764c35704a247bc8998ec8a37308040ce8da506ca16ec42544459c4246e45bc832f0346021417d81d300b211128dcd1b915ae1fec55551b9a2061fec8bccad5152a2b4c8a3d20b19611116710844515ae2b845558a89228e2b12222ce212206111454a8a91153229e48a3c5010822371a222c539126e24f45a78bb11246156488e92150bae32c422251438a52391a7fbc5291f42391c7fb913994ea44863f58a64a21b2b943f58a9c9fef148421988510bfe47541b3910d0c563fdc0e98f2f163544361b388510a4214a42df83571fee074c8dc4ff78d9a44548898a7114e629d46a68e351382261402e4f2fa21a00ea764c63b0075391e793800c99471c8490487ae83b312cc1c68f230d2e0d741af91ab020e2b9c12591788213450c8a391df1066042467691d28213146c8a3914323be20cc1c3836b09660e1442a8853100620040ec84790d9a100422884650e061bb465186ed0e0629dc8a586cd0a4204248b18c3b14ca29b43f791fd1b16273c4c288b322a23cba651cb79034602147fb81d31ef616fc92082fb0c0a328c8898059212a458c61d91211c8e476c89c8ec9139e2ed44c286b1242a49966568aa49c8f10041eb8ad1153a445c723885ca4c7342c6c35261a45e02aa929c7e914d947f653591a38c22299a322c0390c89451e28d9146a2fb07e418b5147a28607641eb86cd2212100437f87030dda47f48d1925322b6451c3ee917d0fea2b545648a9524163d0a084d2090e4240fc3938529235200dc08451a3a3fa450c20086ed0e061bfc23084030052009c1c6840517ca076423c9261234549664e78d8ea3471b3492c91a2a4c31c8481f87270a524834084525990060c649178ff70b7e189c29491e8a3fb450c20086ff03b247f442c525395a22b9456c8ae3153a2b1c3368c390bae3d0a8fed14308021bb438186ff08c210140ec847917ca0e342018029004e455c162914f039a066c0cc80070e4e48348fe85ff0c4e0ac401d51438a36450a8d3c1dd13f9450e8a186f90df61b94379869703b211e41eb86cd187e2fac8ca80270052469c419880310aa0e2429082fb1c42444c02c925314ee49645268a5514b23cbc81c8a50a4b3476c68689cf14de) (ReplayFast.packedGroup 6 0x4cfe880881122a2401280ec8bd0d9a0cbc5338a650a4e14a44089109203a4b1e53590dd8bae15c48bc89c112f224ec6108c0d0a6d40763fd866d10224424507920b158600348bc8571030a27044dd8979127624147178d530a6e0f7c02c90dd05f60be443d81bd22ae4072606c1a1181935165668acb157a442c5518d451f7122f6537884f14ee29d428d88bc99bf33f40478327258e253245ec85719bd22ee45e88baa67b17ac041533b8ae615ec4f14b9d87ca0be417b805903422e7299cc1990019337e37f8cdf0a42298c9998a6aa66f1fd42088bb8a667299453385d726653a7e5038aa1147a104474f527fa4fe3b6260fca710f02307a918c7f514a22eac4c389d12461304e7be8983139a304c795933583a60e4c0d153338c222542091cb67024614ca79ec3ed03a60c5a091c1230a7138de4ff8a85149a28d479e8e36a6634084517532f950a1e04545512da25a2b422f2c9850bc94cb65388b3d14d917965d58a628247048c2f24e9f859e3a7c81a532b930a1ada994cb170b661d4c80452e780d24b9a4c6c98d133543b62d990ed135d4c9e2eb9002a64b1d840df86a0a647299450c8c5113bd4c86274849887132ddc41986a105020e2298fcaa70c4a27ba98ec1c7237945ee01b917aa6371dbc7985319947a28dc50a8e4f13b54c5e512866d144d4c5658b8831038648a2989c037006a1eaa988c43f0e3617ac9884d758f3e35d2988c0f90b7d4c3e33a92caa61b1cac21f871b104203e42e085bea613482c948921124b619fc8a14d6f8072124c98487290e4209643a6800b0a2e35bc2908432a61707040064d898cea3622984c49304f14c1e24989aea60b10542098b32a6072c4413b838ea60305640b180dea5f34be452250ed891e43b297fc027098630b297eca9b155630d451652fba2a61c8c75886a0a597206c96552f9859e24ba97bd2f715010c0e35a8303134d450e8a18adca5ef2b242218aa2a5eb4b2c50d52f394b229442218a4ca5e32a54546923d14f14bbe8ee910b228629948278a6aa5db0eac6d6800c990b46d464252eb849e1c8a974c82b10462044919428b930e32443bd8f8305161efa77ccef90aad4b9e030818ca5cb373c20b52e39fca144c2718720a5c3093c7a752df902e38546f9c8171be54b760f4822ea5b71484846522ba45629aa19bc833066e01d457e495d817a2b0a2f2c02312ba1792846c5270a52423296cc257033d4b5e098813305f14b5654c80bd15354b4e55480bd1555437686e885aa5a31d1c96052cf839a066c95f52cd854e0d7a965c2c9134d4b2608484c4985b30b42df52c791ea0c2a691c8131a454b1652a82c914454ade53d861114fd176e2ed873f197149fe40586150c2e177495b887b24fe20ea961c3e514c94b062478f26a57f408c2478726a047408c0154c278b66473a49ac02310fa24d46134f898f1210543574c2795e614146134741920a1d047c452bd8e7e38bc7c4c86f1f1141ae791906a8997132c35752bb8caa194c0a38887126214141f384a90d1143c68358d6521e14ae61b58832a56f177470152b5926214121b8c3711c0539e673c8a6aa567076c3c58f82a563179c26252af891e13127d1c2751f4538be1f3873f0d11120e71784829efb25dc4de8f7c82fb0554094817ca50b06bc37a4347939a0d1c94252ab95aa304c56d509f8052427a954d2a925554ab61ec8e42a557072458b8ee4a5530a043a581c106d6123c81f52a7962e20ca718cadb158238c43de52a594ba2bec52252a3806e18ac66752a19326274294fd1fd10f14a762f085df10f50d0e4de898f0686353294dc6950e9a3c7a17fc07505fd472e33b86ae899b133426a899f130a1e9a674cb7519d207cc8e54ce9833a2dd238cc1db19d10d0e1b7837106861c6470152998d26042294bc5bf0e3e0d8a94ace2d2527202c53a529195124a3e53c85d714fd4a365448411155548de14091cd246e3b92945cfa103922c5a944cf2704ae067c2498723055a1eba943cbbf10754a164de8d4c8f771e4c3dd51c58bce4712941c4930f221c82940c373104949fe3c58886857f221c46c82bea4fb1e046504491892200ea7fec0291ff949ee1af8363054e096a465c323058e0774465527985020e4293bca710cde29b28bac9c1138625e46488d8522e949a63f78a648213042425f851b24d2149c2015275a3ee29da939cd91149d49c66c88a7681a70dac069526f94062a945538a3903ba44f2936c5b504e149ae548850114f149a634b851b021212fc2938c3ea4cf3c8c9285129a252270292aca0103ba28da920d13d0d6e1044542523d8cda2eaa91bd1cf0b6e09c28d7c611154d40ce3fd9032a3332a6451587f3246d464657087e9159940ce62e8411206546266c3918799a228743f78a24a30729b48bccffb104104262938108a28f0cd49305137a2c246845609161248a35349054b699e9a2da45705133939e44a64c29110a24b13bc3d65111a30629c2881ca3d0bae28da5b4cadd15122a6c5678b69158941668898460a03f3d344e7897914da361680f8d85145140de3978a70a03f361472f8a0c9e333c6453d858113c93c662b9857513c134565408a930b0227aa5d4c72d16d319bc3b88218931346648c4492595462a04568913120722af2449cad315be2a145538ac123b640e45d5447986ae1c9a230d1db1071))))) (q (q (q (ReplayFast.packedGroup 6 0x3f763088fdca08f19b442a8e21155a2a2c54e8ac707ca104428087ef1b8e2e74042836b070e2de42478f2aa06721548898feea0174abc95c4fef8eee298c5338a6b1ed740e491e44af928e148419c87030096214c566866d0096214c54c87ef150e1b345548573223a2e7479e836b070e17bc795848f10aa12ba795d14d1859251e0258853128e21542908e5a9ce30a0c17b49479ce2012c42a85211e561b344a34e79952e2a9c6568ac0928f444c8b18a7714ce29945358a711cf24a7c2b8805d139e02144a34f2b80963abe4298a729ce3012c4298521100621546748e5b949629ac3668d6f94ee29b45338a3313fa382c6c88611208d33a642985290a4e33a4006875115fa20bc78f82f9033201d4768404b809629ba4cbc3931ed5012e28d804a917b44a4925404b9d5e2144025434386460ca44ed404b94ea22f472d86f90686012c669919d0df629cc50c8a4b06da14847108a6b14ca175c63c89c1138a24ec471896b14c6140432d816b13fa265c4ef801b1006200459580e0868729d452588bd1cb61be437d85210d9a0d0c4fe88bd0096396c7578521233a28641b6881114e64a643668f2b100635bc3b687a1108e1e7c18c803b027e028c2938ed1001a0664350872b087e4c3468e8111138629ac15d8c911ce13cae19a8d6f0f42211c3cf8edda48e0c626b7c6f9109635bc5ab4eaf8a42146c8898e5b0df6012c45e919d232e22f40258e5b1432292c88986fb22bd396e02588bd0a42396a74fc7fb201539ee3fd8a669cb729d4536917314e6292c39a8c851022270453387fb0cda22cc71bc2c91431353652e8811268133e61f28a86993f1fd453b4c6fa3322b8a62ed16715a1048e5708acf15122aac62e812298bf0aac1014c5d95c21ddc5724baf806e480a5add34314d926067f78a2491234bf44f946b589861daa025c51b009517964c285e524dd13de989884a873b476c3b78ade809729d40258baf073a148442886fb0df222f43668342868f2a5c1a38a78873b012c428839c899b14a498544a78822077466f439d809622f45d7839d0eda4a6453986f90d9a29945258a6b094e298a1cec8030739129e40887eb0a02175c43a872b26950e7694c884b25364bea1b8cfc316350d0e1a18a7114c646141a3ca9113022a321a1ce2122c229745548adb1532283c543920b223a2b0c3fd86750fd649144e0893b176a26144598d5308862d6c35a82d72559012e290804a85233434525404b94ea444c27b9161175e1bec37c9299117a1b342d0804b06860a4488692348523444c67c8291150a19d471b4291a226292c8ed82910c9a40dc1a38aa724de31141ce4347894e29c2148ca5d15b62a6433a87eb05210d0e8899161233e388425791db19f227ec33a872f251e48c474f84a71e8e2a32025ca77222645848ed8c5d009629e45268a7b150a1fac33a872f068e20ec72d83930686068c4c18e7a809745848898c6f18ba476c197804b224219341b88a51154e19d41a3839d907220ec75284cd073a22421b8c32f08220dc452d8a4f0cea15cc62f8f3d072633ea1b8c411193e02142538a970ae60dc2253c6750cfe260c4c389bd131e27446a68eaf0e2d0dc654b802f0ab225144a48bb516ce26f449189cf094e39846a083711075327e02e8a708097476c395873d0e5e1cec3508a5b141a2a5c55381c1082215cc0178f2d010a15644a4894d176a261c4e781d7175620ec3f2867700963b7262ed1db065e2aa456d8a99150e44742b98c5d0cea1fac79e8983072633ec4974c6fa22645848cf8e2123b612bc4fd872f00ba02146378a7f14f229ec65d8c83977a3462637c72f0cea476c8b0923119061fac5488c6f151901765aa8b7903a60e4c8d2805c99071cbc8ed8e21190631fc43a89c10a022ed46c08aa0990719d48ed8e2124224c248198983130e18841a189d11e5527ee8898ec9154d12be7108aa90c6612ba27bcbaf0df61be494c88bd0d9a4d348a5852109ee4d2c5708aab151228445728a47087e1ddc20881dd23c61adc66f903913e64d4456244f7917a2ebc91c8a770df21bec9a6914b25324d2c21f935126aa1cac61c8cf914c61ddc37c93510df61b3427b8a5113f628c44ee841103ba33f464f86b689ef1ddc37c93510df61b345198399059e33fc57d84f7139e299c4fe89df064e320a9aaca5d1552283c543911d148a27c40ee839919bd4d4619d859b00ea05ec86f5239975e22f453b934d0df248e467cc7eb24e633e291cc6f9269a30e49a887771c424a64366934b0e564a3c9aa923914a14a3e95b928f203228d29aad34d14ce364499b8a6aa6a7070458d53519c4229745548a87148a2b0c9a7c399266d4d3694c832f25364d2e294852726161a825d7c521175d4d268f689a2a68f2a7480ec3e515152ebe80e8a7482471fec1f28573247a2ebc4c187390e6e048a8b3d109153a2a2c1f29166a03b40745364f3d96f2021479e501da03a21449a3487590ea20829a3c8bd268b29cc9a1c0bd14ed33a66748b550346058c963d1530771407680e8a74a43f0cbc5ab8b79034647a40cc809d1f610a465078a4525f20a4280ed109117a1b3480e8703258e293c5268a5707ca487a963ca6d06724b1c7a2caa9154229ec54687351e894b1e408910914ca4b1c9a0d109150e482c56183e522f22e64671501d949629b445e9109203a) (q (ReplayFast.packedGroup 6 0x13dc889804b001e004c6578d758b3a40ca657d19d220e29945358c390bae35d43a2869b07ae32ba6bac5d7138e37fa46ec33b179513de525884f0096003c40888dd1cea46d45328fc70a52149c27b8f9126723b448498805078e0fe434c92e31aea10d42394f91a20e467434f869d07ae1cac65792e90bae270449d922089ef46740079137138224ec7c883d70d3e1a6c1418769096e130c97f914d09ed3e46883919d1aa6488273ac32f1796459a46ec811109e012c0078a6511ba25c41908f911cea3c5c50c8ddf21ea3f565cd8e29195f1fac657924a869b441c1a64f9197e2144c2718ca89ceb11cc23a829709da32a68bd884a91bb012c4278a650ade16744028371069b4404408800f236a14a429380ad1cea0d341c989df109632a43d0803b001a237434e843f0e3603e42df813502d1237666981a10376286453585d7056a0d0e1a189fc869b204488091b51cea3b2c29488dd19a60e2c1a5834d0476038c7c8884b19521e8401d8cd311ba20448da834d01c602b43f5800f02d2060c09a85bf0e361a6c1eb8a6b0bae354c5cc924a9f23211c39487230b6610fc7a2c13d02b2060273accd30fd644dc4e08e5b9166271e33a8a7091bb1fac40888dd138e353687a924a9a1f30d44ef4263867a2f2a025ca7514da29bc0258d4d1cb5011647782cf1a1e22cc1a5804504c6078c1864e5b90a24d1271bc40709e611aa6a6c857009533461948e74900f0c944ef42e19526287454c89b31401012e53a804b05c2201c19791090a424cfc525480794da29ac170800f101215bc0258cd10b22167453285d7100e296456a8aa51506204480d48078bae44247a28d4d100e293440890dc99a329bc53285d705c2003c404856f0096442466887db22f227044bc893b0a6e016429087fb15523f5417d4cd1949619b4532804b001e20446688c5314e63e445314cd18096442453285d7102245e44e0893b12f20b8400788090ade3344167853700b20bec0d08c2122ce2912668c04b2212204480242e18a420b84660ce7b14dd0b865358a6f1ff2012c88482e10fca401264fc6d515010b86884804b14ca175c92589c1127625e464f8e3714ba294452b8a170ae230841708536993f44242eb8cc08097213c025927492bb2b1455e8abf12ba2b1a646cae521f64b7a479d2d51525012e5378a6b193e29d402588f314ca175c64648f398720c84884832f06720cec5328a4b14ee36442eb8a6d1466277c4fe866d0afe1d0436981dd257a36cc47688f311de26f44b589cf0bba49fa025ca6b14ea396c025800f14ca202488485d70b1a16446684e5b94de396c53a50619be6273272dc04b2226442453285d71cb5012e537852100952f0e531906114e1012e53a87b1001e20240259167178545de60f8a76a2cf14a42938ed126723382025c59d0095457e2eb8a64a08f013c095807ea0670cf44044bdb97b629b2668ca6d19a22862595cb2b05f1396e5258a6d0cda37fe53b915b14320b246608a74991b292c884917706663232668ca6514ea30e492589c11276275653189df00ce2752660cbd924953236536866d14ee456c53a8cd317b24932449c66d07ca224a60aca63266629b25e1ca4b2212299453a8a77187236445338b8f117229b2025ca6d14ee4ccc531400f8a36012c426800e900f10442808cc088db201c23649fb944a1cb451449478f3e2d5a007c04b10aa012c00785210f6d02960528f2c8f6f1bcc37d86f922261edc6378947152a289c3f99046928f46045258e210026251c4fd8a1f0fe62a324fdc81719161844535494794f21fcc50d47b78df2388437986fb25321b3422587b714ee29bc2f2d1db22c6444c4fd86750bca273c7088d0d24551ede3a5934a88974a6419785290a4e00340e08fc3214a1a8403a8b76801f012c42a85211786003c366844b0e061c045378cd3095e38843db8a5715022b4455e8aa3147e205c9a747b7a2963fbc53b44af94ba2b8c56a8a99159a205c33687ef128d112e5e1914b001e12bc37f87b719a2112c72d90469787012c42a852114da40cc38183331bfe29bc71091130d9a19b47f78aad15162a74563841107ca14046468dc7123a02145a78bc3182940ce6ff800f0096148442a911320663342823c01314b133463d88a57144a2b446688000a067112c6c34f6ba58a281c5118215158137fe3db870114e5251e5438ac30afa2b8c5548633223a399a449cf030a651ede25786ff14e512be02588530e09112e3f887ef1439003e02586cd10aa12bc44989470e060ce42908e21124a296454a8ad915922afc5208a83154a205c3f78ba307320f942808b8f139e274c49d8921176a25ac29c844b244e32b432c8059001e1eda4a3c94714dd224e257804b10a6297456a8a99159a251c3f7866d0e0614844498a86895f12bc5374925924a452c42a8e211bfe295c5408ad121e62a8c40b8c8a9bff452c53b87771bfe29445268f6b14a937fe3bb866d1c42205c68689cf176a261497886af0d6237fc95b8a7b146a4c142ab4dff8fde24841f28dff059e22ca492c85314ba2a645668a870fde19b4449c85315c6205c54c914b25f22aa44a285730886215431944af928e1c0c02588530d9a1484257903310aa0e7461d9113124a224c3968fef15162a7410c8ac6a06712bc4a3852114da012c98a911306721c0c3669033208d) (ReplayFast.packedGroup 6 0x39d64928a729be72fcc010804b1266480c5188a73001e3e442578e751be5295e5278a5514a229347ee8a56895f444c2578a6f1fdf44848c38e210eee3fbc8798a81144a322c52b87e125bd3fbe7f88fee895f12bc5154f918e961a6c7fc869c9463003c5188f911462480c4998bf314e639d45258df3a20e444c40b92711aea45545d18a41139e2ed49134d7594ca299c3bb8d0d139e2ed44ef91e3146528c690189330042012c5f99113001e28c46018d751fa9300e3a5869b07f24b8c5258e0b0e961a6c34e83f107ae300c29493391da2424c199880512de11cc3b284ed052d300e53291071a1a273c533893b176a46d43f98c0313bd28c6901893317e6444c5378a7314da461c52587770cda28644e3ca6b14ce184496f45e58cda29ba10cc74b25521a72025c5211462008442a8bf31266003c02583351012167453b91db138e37cc61d85e515922a5455f8ad515a608645414df3869a46140e38f2d01362c622f2ca6b14ce444481c8a62809729bc518804b067637cc5e58df3001e00844998bf310aa012c53b8e21230a071c43385e4a30b149c5a44df3801e00845f9893314624614025c02110aa24cc6698a771be6293c50b87f3009537ce537893322262fcc53b91db1a1a273c669916314e219d469588b2946314845188e75138f292c0108855240624cc5328df3138e29ba6f9d11322c64a7c50c89cd0fe637ca901c93314ed28c6010885517e624cc9018a3114c1480e533893317e6008442a9163222649c453b9155139e29945198bb510aa277c8f1c08f195a29aa6b6c82f1ada0daa8daca2313b228540478cac9c1f441c55489f10c66383a694cacd0fde4be2518d10714aa294452e89dd1462296c3088d291f7129669138a408097296452a804b14a1467e25b8766a3330cec4188b17262a202417b82f9037a03147965185867629cc49291798b3a202264fc7ef0a6d249649286cf193d45de0e4869ca26f1b3c7f75121954a2f8c7f78aa2895f297416484aea11b29ac538821914c53f566958d869bab16444044d6f838a1a72695ca650fe6286266fc6cf1add310e5668a2b13e22a1c3288a0e84331cb410c4c1f9e6229c25f9c853004124ce426802091ab2b2c5428c431419233e6958a8c8043148401048bd965e1ada458ca6b113f15fc4ef486790ce1b6436a8a0e90cf2a1c36b89fe8f8712dc34d454fa2262a545468a9d13c628dc9398a79140249542088cde869b070479042e78bae2d9c4de892f0a6e398c33b867900b6216a0a6c067064a0b9a025ca5b0c22385a010c02114e901160a6834c80430084007804500960cbc43291668097292c007804b0042011442888572242444c61c864d14de29cc5328a67146629dc70582cf15f6273c4e888ef130a22cc64886770cf20f744fe86d703ba0c3435b80950126153c20884150736217c7b082b91266177c28187c2899b16645c044a794de299c51989df14c6129c4fe43dd838e0ce47904045808a292a171c0670aea24ec4718c031c520b8a022c4cd2226003c010804510ca0f7450c8a7720ae0ccc84648658b363db2022c3dd099a46745259113187216848da8a6f14e629945198a1914ee382c6c88d0d17e6273c4e685e10bbe26f447c89011f4e21ec45588cf00891336428802087bb215c010434d8e8a1a6c34e8249a32a3bea010ca7514de008442c800f00961334124834d00422994535800f0bae444c61c8e211ec245da1a6c7450d361a748ca81c9038240fa124c02110b21334010834d0096003c124434da33a388452a923314a22984926861113822ed49794249a22638845328a6b233a175c92689bb16be270449d8d5307ae1a6c3a28c1f15be4c3c517414d8e8a1a6c34e9195038a06ec81f4021899a012c00790dd149629ac02584cd069a213c53285d707ba02c440887eb0bae492c4e2896b13822ed449d89bb138646d41808e21001e168445e8a670e0e175c3f586810ff6354c1eb869b0e5610fc088889f004210448bc8442804323dc2eb88110fd6286c97a82c91d4219dc33c8865000a219c458891311aa0fac01084a504920d140a680f2913f1fec3f58d530bae20445158a87223a0b24750844307b215649938613012e19e444f48bd90221fac2eb88bc87bb003c02584cd14ca38842cf880906423f5450c434d94962994266884f069a29ac0588e2114ce175c40891010fd629cc5318a330822178c28086d5059e183c30983dd12ce270432d88210bba39840b8873b1ba90f7649d8bb5130a22cc29b85590cee19e401f8b3310be1adc3bd8af2869b29ac007834d099a167c5b1884f14e6299c4ef8a63146627f428086d507b90d365258a65099a012c007834d0162213c89b8e21230a29aa7eac8111fa9461653388110fd6175c92589c1127627144b589c31aa60f5c34d843f022229cc5318c4b082245e628086d50c1e184c32d90d10ef6355289bd1b50fd644a489b434d94ca012c427834ca1bb14a4293800d200b07045a44ff9a32a37fe9048eb10e4d1336525800f1bfe13347c8c59d0676202227bc57109ed13366ff84cd1ceb0cbc8b344f78bae299c5198a771ec22f1a266d107001e012c27b91131bfe299461c84cd14ee43d46c88f6122a913365358e750e8a1a6c34e83f1099939d63f589df220e299c5388a3314ee19d43088c0a9bff13dc5258859233a))) (q (ReplayFast.packedGroup 6 0x1edc10c8adf10f2396c4e742e784622864426800f0c7618e43028a670fca1f743eb87e1244229946658a6b14ea29cc51985710bae178c53188dd13be250c1738944846319b4007884f0c8a339c50c885314ca29b43798a6704620cbc0d1834d20ba07f2118c66d14da1bcc3f08a6b09ee29d2110ca6f14960114532823114ce08843e0800f0c8a339c50c8b7914d6021488986050ae2155c5da89cf23c229da492cbb5195908c65358231008a003c53282210f82286463d91130c0a24943db821922c629cc53b8e2d139e2614694ca7119bf27f46f78a32924b08c4022800f14ca08843e0860514da337c6944231808a299411087c1143231ec4928339001e19143db81c7069a080c1188eb705ed2496022800f14ca08843e08c7b0c0a34a449292331aea29da694d11315c6205c7168d29139931ee11088590f832134007863b0c72088430287c118f628b4665c03b065e0ebc7768b1a98f7003c30282210f82299c007863b0c7218143fd8a1914d60cbc3f588110bae15c401d83af16f202142ab8945182b2d9c4de892f18f62caa3e0ca7522021f047108a670fd6204466582cf147a291488185e314691f0650c8a6714d61fac88087c106762f2c99f47c18ae228cc3f588111fde277a110c00f109e214c3228ce72226181450c87c116f2059401d84e109de29d45bc81a3065e444c53382211c42298c2088f3d0d9a1b444048c150b3e0d3406281fd038e46da110c7eb010a1bfc404856f0b3a155c7aa8945033226f40fe8c0304423cda3e0c6050f8229d2830cf6315a11f063f5881114ee36e43e089ce9fdf0b3c45d89429d931fac53a4c03902243d441047c1a2a222ca022c00f0f82300c0228a4a8a5f19b43f08aa3159a2a042b98c8a808b215402240fd95a21d2c56f404594de1814314911314ca1f943eb87e10c4e0b6c336867501fa011453b91e1000229b44e786fb176a14bc555865d9fba2a22297d11323c227344de89cf11c60b6c1b68c79190a1cac34d869d232a068465182eb15b62a9c542852f1915011653686f3008903f6302862922260b6c1c587e50fae215c53b91e10002273c4e6870311c626f4331865d244229d416d836d190a1cac34d869d07f20fc40d081c503760bac015800d00b203f409e4c039806292a657c777195d300e3e088551805332e88f8cca995f1b5481c4c03801e1f04314860505b64674889885720c11f0600787c114de292c533923905b61f5c3ee8caf00261f8433a866d0c0a48d460192331c423fbc37d8f911d922b7a7f7cad11fde2b32601c2db0026441c53b8a6d14e61bec6458a63180629c291aca650cda181491a8a74995f48e433a866d0fba1f5c42982db00261c046579233182a01160228a70982b2b3c5688c15157932be16d8a6d195e29d291cc84d14ca18145258a6714ea19b491aca6b0fba1f5c3f082db0ae2175c9258345138224ec5da89150aa548863368a6c8f831f0453749c7986a27d23e0ce7b1496488453287c1138d41868308a76a467167400a87031b6219240b2815b1a61418683091e0938f1fcc53b8a730eee271a3e0c7c12463213453a522b8ede2a5a910c7c1241b214c53a520b897a144a903c03b16ae486a3e0ca4b14ca2fcc53546a78f8a1a9c3e04ea78fe601a42ec853688ff1fcc6e591ad10fa11fc75351ad8e7206c414444d98fe613624b6c6d312d922e63f488b89e37398478d51378fea44da8aac83522a9459e3a591ac821b001c0864d478fd6351a6ecc8151bb12ede3fd8bb6829b0b1c0a651218a42459a052c007014915ae1d7856a993b204c64e50d58da2448283bc7f521a937be36b90769aa715c46a942ed8fe60bb25f3c2cd17cd0e763d8839c91131fc46f744d989b2222277cc5711df1120640a84809bef1fcc6fb517597ba45d2646c7f31919407e8b9901e85c71fcc1714f1b90223c6a02ec7f500b9480e3f59326a3c7355c9065155a2264552645c7f7191533ae2ce8cea96571f6459551b58aee4cda82cc83520b11d063f58740a33344049375169a20e48828b2d11522c941ce8ce92069b37366c922410da0e6043287cc7ed21f137663fb8dd8805f1fdc01745e38afa178a5dbc415176d33fe40b8cfe829b1fcc0a6428b8d9e0a2a8adc7fb248145160ae91448ad71e942b5507984ae41e2856c1392159437e5e590de993b1fd464e505b83ba416a770c5711dc126d683889b480971fdc0254e9f8fde3a7a8a0c62b26213e263fb8f88a2431fec91e4c4f8ffa313a86ac6d3256538be3f48e2e9b971fbc6e54d278052349a83bc7fd22d1354e3f58d52a0cf149c91d4cd18b02334282fc00b21a91e0e33a8782a0731fec5d55035901a41da2d6c80f0b59409e3fe9034a00f1fac8134ff98b86401a7d7c2c91f5d348e3fa8d229fbb15cc2214f0f8f424bb21cec6a507393b8e261905e9db715dc8334e198ff2386275cc4eb228139d641a915a9a1320d46844df382aa3b6a2b3c5671dc536fe1e68eb899d30a1478741df90fa21ec57981df10b52fce16487f30bae20445ec8c7894af393c329865b0c2605c2518cdbf07d524ce3a5869c83bf1dec0ef86b0895f1de4579404b8c22348a010c7452505003e01088550a4229bc5f98021009624cc9018a3114e6003c7c884af14ae37cc19d8e75233233a42938337080220bc1b583872016123c61680370a29) (q (ReplayFast.packedGroup 6 0x4532441c02503922d2a439c9cd0fc31fac60a47bb8de60cbc1a68b1a8f1701bc006460f8442008422588588b6f00842db86f30e8a4d4c34e45b7804208842db8b1a8bb30cec2ea43dd8df60f722eacf231e4a0be40e48075005516de0e0825725121d3c3a6902288970dfc4268551089616dc41685f12516453a2dbc37f1f422ddc3af876101fe408c5be826b04a20eec0b38037199d112e2a8837f065e112c1a682f725162ddc07f826a8aa31d2c94581098d42042434e40218042299a1cec5b706c103f67108fc7220d00860108a6e81230efc036c2cb1be900865358221012201b407e919d14ca29d450c8021109e2d94539839b8ede29c2010c5710eda1fec3408a770c221e2c40587811c163824538874500420a4c3dd87210e461edc01d83d7128a04fc63d8d530aa600f449b86ab07360b2c4d340fd8eda214c42680fd15c6476c3a5855081fb2134429876d0d021dbc3bb839d01fa15462a887210e4646541278257163901b65328091044201b44e089cf143229ac3f985d514ea175c65d8a7716ca29c44278c7f14e5175653585710ff6214c4268a7314ee3ee43088a7110721f842a88a630daa386a2a8c74b109a1be4499869b07f248dc58992a688ff09c412d41d7948e3f1c544406d8ff629940488221127623bc5da8985143229ac3f9857100da075c4fe86d70db229cc531885314ea449c2eb83d7186a0a4c4ef8a711f8e19d440682eb836228ca0ebca6b03ae1b547ee8a730c220a364278a7683af2864531826314d6277c61a85d714ea213453b8611186225fa036ca6b0ae228643fd8681082a0bac53b8611195a3a342a98a63080e01b44fe81d7051a277c7e38a33058e0c8c04a81dd01260c141cf839a851b30d41768089051901b653186f9010a29ac2b887f30d0215444ef847f0b3a214c03683d7224d154604284150ff630d4176808f011217545198df5185219e460042eb882a29ac2b88a190fe61fec4268a75224e175c61a8ea113be15444fe884f03ae29cc42d88b5121a0bac2088fdd0d6e183c72142eb8ae23a8420a8ea70ff61a041758a3109fe26944b58a568aa310542b887fb04c60cf453184111fba360435b860f03a62ccc7db8a3288ff0cf400a859d1a6201b42398fe107f200dc28944158ff6104c8e54379882235f2175c6811bea075c0f089ff1f8e27e2149c6f31dfd0a362ea8df483b703fc1b241b1858e22ca048ca1914da29944928cb72226239440f918704420d045378a6714ee29ac5398e0b0d9e18442b881b113fa06bc0488967133e273c770883910821f8c146873903b601a42ec8ea70caa250408e82ea83b706bc2b886110cda3284209841510fa220c43d890306f211fc579907703b60a4c4c1898b110a2e14756885a88ff053c0a58cad129225344c38be71ea10a362b886cf18b21ef43df897512fa0a3415d8bb110e632b4753814f1b55024636785710c2219b46508413082a25e449d8bb5130a46b42a8847f1d4e32b483b81d710fe2bcc04888628363299c537892514e61b3c5328a6b0ae232dc53b8e0b0c2219b46508413082a44dc88988e5103e461c1108341040a31b44b3899f139e3b8441c88410fc63b7c4ef806704ce06c43df87391106240c1bc864f12ff28cc474c33325b506c614681b110c1099e2ec816f82de19520d8c6cf036246b4133897f05d723a41754c6d976a26146568d13010a2ccc0e98c29146519fe3b785010cfe1b546364cb7909a239650c8925230e08841a08cb711ca29d265bca75196e29b25b2cddb166a3cf401d8495892a041c5b24f3d820a47bc58d4cb7a30e2494532822114de29cc39a8cb7138243e4535880d0bae20ac1b38a711bb62cd46908b1a996f1cd433689791276308465b8a6714d615c42eb92e70a6d3b7e2ce8ec98e0640ca24ac7a104aa3c3c24a87289bb7124c3cf8b4316352396889895d14ee47c45368a6f017a23949694bd9858e2f6235acffd0d6924964298a1914ea299c4278a77230e299453691130f6208841a08a6b14de23962b885d71016239445c8b8f11a2053c49289669b1b0c647ef831e91cb202c2eb8571176e22e45c78cbb053623944834951907a20e41c9876d1b5923965c7861112a215c45db866d058e239445989a70d520e7c4b389752575332e37f9178995f445454e8ac715ca29246c685d7058e400a63dc49504ae0032479d2d315451ab68fc8a468c5323cc54e400f949628646ed885514de003c31491130c0a396c6658c7b0cea215c8f089cf176a1ab41978f37195e298c7ee8f3d154d32be1978f37151a2a6453c913b19164d34432933a8d5b31ec42b800f199618a48898a6514ce18a453a92710c0a47844e688f9137a273c5da88ef0fca1f5c76f86790cee1f5c5198a730d5a024c42d88631e36177c2f0887e8d5b1574356830c98f7332c00786292226181442b91e1139e2ed44c28c7b065e3cdc6578a631fba299a657ca8d153232bc53c4c7b801e1814665862914ca444c7648c7a9e7b4d3443291209e6f16644b84ddb94de21546ed4e5b9022205c5724ddb90ae47d46654d75a3e629b2665c00f0c5229da63dca330f83205c1678dda8f6f175c5b389bd1ebe354a27bc1c7069a0b9e11c8235053e080a118c1dd064e023c607422194de292c11086750cda1f943ee87d70fc2003c302804504620b9c50c885914da) (ReplayFast.packedGroup 6 0xe4c2534d5f90aa42340828529015a05a40bb852706ca09c400691c50056066c6ab84b71abd44de37d9137238a07148c25137820a355c95191950f8543ae01b80350f5e064c8758177087e4bac01550ad806e00842cd817921d6440c00d91372602058c19d80d9215a14a404151378042166c893c179020a05a413891c5245e447e33584b12545440e19e8d7ea1d700dc01a87af0326144433585eb238a10fc975508d820a00d41d38d8d06ca09c4294835f013a47142939261001a31ec0ce92a30346009c1c849b5936a480280bca27145e28b480b8a24a067009c012876aa02b0ab439444c389861da27f4d0190d593f9e2c685309fc7363c53b4fdf988e363a7bbc9bd25de29d25a6cad7159e19b45a64f5f8e0232727a8ceff14c93c5696683628ca329ac5198a6313be27f45368a19058e1942781ca9b13e628b45678a1119a22a22398d109104a35048a1873122152d363688b4c9dff29c48278a6c93ab27545364ead8046244c1f54e439c8629e42bf89e09c8715f42c189e29bb7497453247cf8f9e08da6e5c47308e212e42894d818f7a14045354d7da4e62a4c92a8f8c9adf0cec6ea4cb79c32292a650c703193b0cf46ea4c939b72292a636c6fb067213da624cabd158629fc5fd8ac0982b324c5374c13866614c2433c86715aa282c3708a82980329ac5328a6f14e629d45f3ca631e8e29c25e7ca6f193a29c25e1c72b105e40525d1c3a51fc51e9e8d287a696cb20cc2628b1295ef29cc8468a6c93f727ec5154a31858e28624d2ca6f132f348c538497f8d3620cc1f98b1292fb17c458b8b771add0086290802092db0a040e8495d850607424add14b103e202c634929491d30a8c11b4873850a0e423ddc0a1179d1e4e1ce91ce8d53312441d45b792b62092220cf031c9d0e6e5098fd313e90d1e7bb8d228327064c58d422181fe10fa0c9c74d258100860108a66818b071c8954047927622cc29982d305a22bda010ca65018a213c35483470042031442991090b6e011c5378a75222a444c61d8a6b0ae2064c19d8a6d0bae474c9018821138226ec4bc893b16be354c6e5853707be010c1108a1313ea01944b64221809629c2023c021018a214c2db911522261aa41a39109187608841a0832f008e2afc56c8ad724b615c43c94047a2260cbc1cd8301008e2b1c5608ac5140e1b4c6094047a2260e6c88a8c3b05b615c422080470bae480c41089c11276354c29b83df00b2010c4d1818505b10e6e55e857107351aa6062884f14ca29bc01080c510a616dc3548339068e44245358193a22a440461d857107361eec0c98a748f7715c422046a9818a1c04010833910a60d1c2db8c3b16c6213c2b79113222a1aa455f8ad915ae496c3c9c7e1128a27346568997171d1aa601083470b6e03144298339109e1c045b1856f22260e6c22086a9158e2b043c08e9f14fe332c47446a984420d0401083470b6e0314429910906720c04427870116c615bc22091130736445461d82db008e064e2eb87e1104227344e08979127614dc02c82fb03421a2c53b8d470d5232ea023d11522262b9487d8add22da385c02589cf139a2ed44c78cad0aa61c5c023841303260b62220d1130736474c53a439ba22a30ec55e8ad1159e44b42eb8873197503165328a73018a0e6c2db834708822134537910914d629d492e831394e231fc4e0898519bd03161cd85b7068e08840108441109a1d8c19783a91f6e2de43c98007001606740cc8313243e0d947928fb10c72121c2da80c52136202427192c88f2700841cd83470f2519fe55e8acf0f762b2a1cdc4410042088419c8a651636421433f9101073519fe1d48f9c873729ac01085b7068e110442691091e9a0d9c536925f14e629bc19c867f0e060e6c3678a75105627044e18979130a32446108f831fce1efa33fc571178619fa220c5b7068e444c4ae8b1b044200841bf897d088229da4bec0070be22c5c0de925088830d1c58d802104420dfc842844114d618442db8a650ae229b43f7800b000e444c61d8fa10e56341492881a1037a066c811919f1e66130425e8393229a0eec4d28039139e10d44bc8bb512fe1a2c366846b0b3a3c52220cb1b004208841bf90850b6e17fc8898347065e0bdc17c9121037a066c0cc8b1720463ccc1b18b551f4212dc1c990c50b76021406284bd14ca20242788ddd0d9a101c2ac8949176a261c4e7897d15b22b8c2208ade92fb476c4be90f31fd22e8a4aed1091e9a2574314911514ea175c41089bb16be29dc3089294934b18444be497f8fde154c345911d0d9e1b6c541497da3b621023c9c32f1e5a149c9a445b7844200842db8b1b0f23095c3c990eb0f2200ec082836325a23c8a4abd293107124961d380a316f11e4e3c9825521d516de2db8b65044116de1a3822100422c6c2db88588c5318a454a45b784ae001c1bf8f33210a0d8c07f8afd24a2473496743478b6e213c1a3444b8eae345a1a3c221004216dc5b2844b0a522c6c0e089030df24a64350872b068e23949288a6b124a19fc56b48e5804e2392492c5d70fd60d9c894882a8cff2b84544867f15b9240e34e869f0982499c472c0250ed10d1e54a8a99068e2a6a442c67f14c51eee40689568c1f070496c45b7844200842db860f0de61eec4418b1b001607045a58027237e0df407f902306be09441dd80370932)))) (q (q (ReplayFast.packedGroup 6 0x3cdc187914f222a1e9c53b80171fe227344de91511972170401d86270a1611cc33584e502fa16fa8a8c9cf127640ac01d850b08ea0f5c8a8872f15322aa417689f0a2a32a5c55382ed13dd1e9e56b8ae515c22b7401d8a110a161b5c23984070f4d453e2938529078e00ec006849304ae067c34c8f26a23f01140108fc719b9419e8f98a6e83b7076c797c02119bb215493a4c27939e12465da9126883b16643818015067a3cd43348f388443142c20e849123a9080e6ba8a76820f00d401c82550a4e0d940838c2683b7008402286f910aa33740ed8cdd0406008442a80450df2088479782010a52447a797c52910aa42342cc80ab1b1a419c0be85b50b76142c33542218442008266eccdd03cf14a401a80390a4e00340f381bb1e5d44de4e7912b976a44a6532912794ce28cc61889de99bb011401088550df2088458d8cdd037623942f5869f1a6a0fe40ec802a99bb337458d45eb91ca21ca110cf3d0076189c11042038042215402286f9040617ac0edc1db020e197a0edd0e704a20d741b281db01fe21cc34e50e79c7e0fc4006465d84aa23322f5cfc704021be42cc885521ce00ec3138529223e088624982210bd619748e2511fa24e44ac89483f107f21a6488f800ca25344a434f512b8d3a44a64b7835ca24f449c34f869b11ca49e2893c3f107f200340ed869d223f07643b441db92de076c93c50ed8eee1aa2873c62b1e7a449a101cfc70df200842cc8015067a080c01a8529015e44fa101d0b3040606ec69a8eb704710116022885700413e2e791835519d212dc2df4f3f86be0d7407f81071f46494274fc80b107a2ef46a04d5f9d260d9262ecdad16312c3e141926693130cbc8904981820a14a46ab92a318f61c8a4a9c80b1f1509f6160827304fa0d72331c08f13bd197e09183648b6300d401c82a91eb60d941ae823301fe49e2297ca9d155a292462e8a2e894f002c71f41238a52094458c40458042048c007c045001d048e01084a70c56189c302864d0b4214bc2e085b10bd2471432f803b221218a409189530cc6256c1b38f148cc74314138465d849e10fc393452f894e18148898989094e181432f8b0f004221542d0864d221218a409189530a5e19943569113252a273c5da8c310a120cec2cd862b0a4e1004330866310123ce4382822d22563c941b392af0e5619724a9cad9155a462c5458ae315a2110c79f89528a5f1ab4314910922264a5440589cf12f2260416388b30a5e29ba587c4a70c0a444c58789899312357c88a8e9e9abf2154010498995b22a2c57186d5131131760a689f48cbb444c94a89cf139a2ed44de8d4115562a6c32e8ad68cbf008442a84a70c5618146af865f18ba44548898e9f2235197e01084a710aa2c3c88a86052226197c43389891d3f44cc230465f8666197c6bf4d5f8042129c302859b1abe440c4338989226626926afc021094e18ac5878c5d8a4e14a42dd85b9001a2d0c5b691ee961f008425386270a52149c2dd8d5e8e33272c587869a87471c641d148f390164a1a332c8f3154914264f689f1017a27aa110c5270a52391c11085be894f199401088550c9a168425391090c52048c2848e9f1aea317274fc5a10c9a442431481230a4e14a400682571d3e2db41dd872920f216f478a4e9f8a52149c8f78dad0b7a1db4723872b1d3d3dfe4dd8b5f1c1620ea284c5a10042193442a84a7221218a40918665222643b488a85ff1e9a31742938529001a439c2948f7f0b7a16d42844f7f86ca09440ce8d8d1efe0c5a284c527086614a48ed85bf01fe309c8ea84f30a1200ac125835d06ce0a048ae81d91382270c0e981e9130a324443387bd2555439e1c990e6a1db1684010864d10aa129c88486290246149c294800d04ae43b486284931c8e1ca4395876d1d3f35d456c8aad15163a7c5684d759aea29ba876c529001a00848f78d2101fe16f4723887303460cbc0f491210e0a2192253c021094e47142f385270b6a2c6c12581bf06c633a461f4ff1a3b620ea253c4a71fe2008442a8393222a444c53b90e7a3b644cc41d4ff18a4e10cc29484a70bfe19940108855001a3fc407f85bd21ce0d741258251005600ec28491d4a1cf0d9c53a8a6514e629c43f591291a9d3fc62df827106ca4654128819b00761a842438768984f47a491283351d25129e01084a70bd6471421f8c26894f14a429384a701fe16f421f8e46894f00840c9852707fe14a433291130b7e124c2888d5f1fe20e4c87383bb04aa454c58d8f15033e10fc0dd81330cd6166c2534ff1a3de41ac13883650e3e2c726afd0c5229d272e34f82830d3519960108855211a0414889864d0b42199488486290d5a048c6af89cb222a30ec62e91db2252457465c83670b8214a46ab92a30916009c006835f06c6066c1c992511076273c4bc88b3058e260262ecad918ba3fc456850ad820a447c6ab4d5f8cca00dc01a87af0042215479e90ed0a4e0414294914d0b8a31ec83c836282e7056401b914d02e619aa091cad7159e3fc409146ad94921ab4520412382462b5a332c02110aa423488990ad1abe45443328393226e129a332c1050a5202b40b486651aae4a8c8ca848b096e00341b2819b0d4145460108855211a42b48758f3d0726444c253514fa3de0032875c5270df62d240dd85c49abf008442a908d215a444c87591371abe) (q (ReplayFast.packedGroup 6 0x3382201cac115b62604565424994f629fc5438fb91509079e29081e7007200dc124800f08f21bb42128bd709c6100c58d800b167e2f94826440383ce003c01c803708f21bb45eb84e30f36109412485290a4e00347e78b3f209a0f5c20184c10be23e8442c45f19a16461c2978a7714da28cc538866f102628c46d781e48a5f29b4538872d14e511e671081e70492003c23c85c10be214bc2949109222a3d348b28b69197235144e189bb13262d7c3278429001a16d41af83651af608ec0ce81a31a16384431992b7196624fc54b464f849214bc884800f0be245945b48f4d0b8232e44e18c910a52149c0068b3f0b6a2f741af836506ce08ec0ce86cb0eda40d471845f19ae217c435a447983ce09240078529178a149c00684010c9e1d8c3438479214e13942628f2320d511e68b28b690ec63d3488a800f167e3f3c5ee8f3f1a160d9c7918731090e13144e189bb09e632445af8e110c661ef423c8771235d1a1e1249109001e079c5e2916516d235143b18f4d222a149c2008529001a1a1c85384e5098a16fc07f802b04960d741b392790e6207644dd81eb03ee2d7c8ba8d0b1c224b0c95b4687a21245945b48d451e9a44540078b3f1f9e2f746858a33161e3a5c16390f9138245d44bc88b30cde1a1c54b8c5d9d122a12327c00f03ce2f1412484010c9e429c2728c5d16c941ae8428f3e9c8f28941638a3e98bb29dc682875b161d193e294800d0492003c59f864f06fe3cfa327c1e7006e14a4007800d1f9e02bc62e8b3f0036092432784e90b7e03fc69d817f1c8d193e0f380370a52003c0068fcf015e317459f801b0d9634d41b3838302fe020e041880101b2193a81bca9d151628bc50989f519a22b427e7c1f7184a341c18b84e9228d317600781e704922f145d186c2978b14a43cd8c5c83cf079c42c465f8d8e1b0c15687ac8247003c006840112061eb432f8123242603fc2de835d098a2f12797cf2f1b593d3e9078f2f8f3a00ea723c80101b21e4a0f3c52f03cd2f7e3b88a9688f32f7c56341e783ce0924007852908f2391c3768527001a11443d6812324260d741c08f3303a1114636281f5033a114401d4e47801e11e429481e704921454293842f0802003448187ad0cbe048c90985bd16ca3ccc4ae49038d96483c0ce84508f27194453241e78a5e079a2f8c5ef16262c5c2f88afd049e1e4a0f3c00f18f6240c377852908f2149c00681eb0d8a1eb401a8123054646e41ae81e706ce193e5328a6714d629dc50c8a3313be18443274d579012115c11b4479a1e21d44247883308f216fa66ec753106531ee1998d109207240c0074ba38eda2c3e5328af794da29c43378af693033fcc542497f95462b448798552920714a429387a68f871b1c7ad86c28f4f10bc59f800c8493148412488588e231b9498589028aa30f440064445885e13345a44249801e1b94124803700720e74222842520fa138c2a8904d07f22c6c5898d348aa307ac58d450989d2139436144458a52149c99c9184873b1b1427686c68493003c3728249088a14242a8839c8a131b94297841d01fe2ddc34d850910650e763a589330e2220c44b7839d0e4d11164be8711083a041422247118e963b9434d850987f22c4a124c00f0dca43ac29785090aa20922297d26d162d1426294841d01fe2ddc34e869b12fe45bc266d3390d8d10762df8ccf09661f0a124c74b1266092434d400f801e214401041e78e060cf47e741db820e00ea0c9d32f150505f67498318820f0ccc5d1400f8a42003a060c1bd001901160608a76801f0084022800e818314244f940458042215c0108cdd008a05f4060810703ce008442a819303b61074791876b004a4b84587441d8bce123c6ab8b6d07760a9c39441938326076c3a791c52046095438f8d570775076e8a991cd257e0eec8e2852918f6355a083c1db02fa041c79f837f24e9041e0be8045020e079a1f7ca71044319d438b41e78df214a40108855163607044814107832641aa060c1db02fa0084022859922262154197908d12e244240838393074a4314313850b03ce17fc7a69115044229d453b832f1fe227344de915d19720d9c2e082f705f214a43359339042203045aa41e78042189c1978527092614a48908b1b1c8e095c7c582f706c60be40cc85b516aa03043354107804201142cc832f101225c442a831706323cfc791837b0bce14347bd8f5505f6026c06087110c4e00ec8f4810707de122c3b192b083b705f401084cd008905f6797817d03b60e4c01080450b32444c37c8855233a079c53a8a77101610742978ff10b8227345398f7f137a0eec01c82a7206e208c1b38f4f21ce002c89784351e2a06fc07f802b0a1a0fe4235441d8726202c3d391530e5610fc07f841d1e291e9e405819307260eec01b862b020a1ebc3d3872b0e9e471494b841d86ce26020f3c02110aa4674022817d03b60e4c2cc911314ea107488a8a770a5e17047bf81e707753dfe3158159215914be7f889cd137a29c48e88cb8883b079c20e4445963606ec222441d832600840ed839302fa2154022841d14ea467488983bb006e18ac08287af0f4e1cac3a791c5252e0d9c297880b13033dfc6a047a7a39a47144c0441d8b32005419e9301077600e420e417d8042215493a8021008a447c42a919d0b32304c00b81db074a0e9c1c991130df2) (ReplayFast.packedGroup 6 0xe458d835310aa053406a86e50ec6002c90a86ed0dde148426383bb02e6092c4b6819f06ae16fc27284e90d95092e1ae835f049603fc2de8bad005505ce2d0819d1a6a0d9407f817286a747142da824b24da0d8c1dd828103ee076206ac5211636002c003800f0106048c0a68039006e21542d0839d0a1207ac0fb8199033a0eec1b28d3501fe16d406a87110bd61a7206ac4c70ec603542008173175a3c8a0b9cbdd06ce44247a691151a1629d441189bb16be27044bc839104be05cc4c0848306a6143c9a38d848907208c4e18993138225e4532932d0bc2177c53684831b0905ce5ee8172930329945398a67106f29b43c8d01b14c503562cc84250a1620247ed80d50cd51bd654c85e7959a27c45078cd1150d0a665ef8a9882e705cc5324229953a271c556414d84922c6a091c08310ae148458d800b029a003c11486ed085e048c2f38299006a04143d68363033a1b2a2f3c19903361bd436541238a422c6c005800f04521bb4217814d010621543728f4d22121bbc3668007222a0d9c0918299006a1eb44818c250726342c5328a75104627044bc81731e463fdc2f38f7e82e705cc1a98e81203a3612091c3670a422c6c005800f04521bb4217808310aa053437287631e9a44243668007222a066414086cb238a1db4327812309e629d441189c319221ef453942299636053400782290f220a6401a81050f5a0d8c0ce86c48f2306640cd86c50deb193c1ae4229801e020c2908b1b0016053432f842f0b32202400388550dea44241148f2306fa0bbc78b85e70a1a0a648f18ccd08e908a61b3800b0cbe10bc003822912da0a6401a87ad08a23c341c98d0b14ea05cc2d8ce8114ed08a60f5805f0f5a0a8c6d2864f045216c237ac0830b32002c0038855001e1c442f5869d0d3606fc93c844d238a04cc33546038dea3172287c8371c210d4e7418ad0829b003c58d80070016143c3768521085e3d3c00780831636143c29086ed0dca1bbc42a8353218a095c0058007020a0d8c1b390790eda1af40a6819f1f160dec967450f801e020c42a8b1b06a6095c290852f074e04141b183670a1e1db430191091a160e4c53a817394da29dc405883b139a29cc4de87351a8105360ac81630726003c3d3801b029a166c0b9933d01b105368848d0b1e0629dc405883b139a29cc4de8d410e6a2a4c5518a25147e05344f54603801e0d4c29781590a42002c003844522821664793869d0d3616cc0cc866b089a1b1a287c25706a614bc082836302b214840058b430d861b1483c85b3085e066434f859908f3113433543539e7a3cba0f3c41906ed020e00780830dd6079c58d8bed06a600dc1ce81f707750d4e3c8800f01061bac58d8bed0016214c0f383930a5e4314082852113022ca4203842f08f2180c5a383531e460dec7c5850f05822c3436087d0961b0d9c68591150d8a1db40cf82ef161a106c54e8aad158e445c5248adf15ca2b444fa85d70cde023c3f08bfe968f001c1b1819b24a2009c8df8cce8c07112c20e81c10c0604e48d54479800e0ce40dc847896531bac36186c70eda06640ce836306ce0df45a58a77161b342c88a883b139a26f43988a7493032c6c0f390c50106214c00786eb0a5e148468581050f224454005839312fe0d8c0cd819d0d8e1b14217876d130217bc535883b139a26f47a88a749303002c375844b0f8e30fa4bfcd7b199e24fe0138d788f232c6c0418853001e079c1c987910f1e095c6d082490e4603fc862872b06c60d9c2908a77233a342c53a91fd1d3d17be685919d145e2b7c568866f195d09c63fb8a668493124c138411b8cde1dc413e408382362c6c0418039006e079c00783bb03ee1a1c1ce86e50dda44242908e2104e244547a6916514ca2da46a290f5104227044dd893b16be14cc1f2824884e31e6c5a1411b83ce2c6c00782710a42001c0418039006e0eec0fb839d0d9a1bbc37286ed0036388434385ef01fe0d641aa85b502fe067c419880110061cac141831b1da21d9c0e8808501c212f402c8b0f0eda13c42038a6502362a2c56f8ad107ca19bc42e411b9d0638843f7811b0cde1dc45ce8a868237100c08d8e788bdf17bc2df468789d2139461245ef8bde2c5c589867f84960d8a041c08310b114be3e18b87168e1b12041c1e7001e14a458d800b218a1484138864f0a5e1bbc376801b085e483c365810502c605640ce836306ce0e0c1bf80828a5f079c0078b1b04e2193c3628b87020a14ba327c2af0f5914be00781e716361484138865f080e43141c9819d06c60dfc58985ef083a16fc23b8a77230e342c5328a6d0a5e29c4409866f146609f474b8771058e2aa43198ddd1ccd09f6409871525423292138cd672652095c4198b0d06c5079e29081e710a614a400786eb04e200dc01c8795073a2f5c3618429001a4ce46d681eb03ee067469a836501fe0d9c20386eb04fa33dc395875910e644243278a9d158e2a2c5098ae515a2175c1f28be108b9193e8848d0b222a388453a8731138224ec5da897f14ca193c02c82fb067619fc5508a7f147a33f44f4467f8bae351c29983e514f5193e8848e210c9e14dc29c83e52521193e33f8aa284e3214c294800f0dd62c6c0058bed08a200ec3c7810504e20d7c1b2819b033a1b1c217864f004e04ec667464f8722068c23c833b0be302b459444799996))) (q (q (ReplayFast.packedGroup 6 0x436a120d3530d3d03ce49d8ea712763a84737867d01e6216c27f88b514ad03ce42d886310f622bc120836901e60d3a797c1c71ada48a2654c09d1951326e3788c9b163518e631c8a709d2f07ac1ce4af995222be455e44918a42079428d800f205a0aac28d800f0f4a00d401c8b1b0d8a1bb42484ddf94ea28cc1678a67114f1ffc9014791930e1a4231dca631fe629b231cca6317f629b2309c613114d18d67f290c083cb18ec31c81e50075125637287c283cb18d40f28e5d0f22377c24a47918a36003c3d081f90d8a200c85144958c6a299c918851b0c0a18e431d81e5092a1e84007884f1cba292c40887eb0d4a29ac5398a330bae1ffc1678791080e154c4a286831c6a1edc53647919c0e1f0c53686ed0f2139e640090a0901b1bbc40641e5909e079240dca4b259628620f7cb991aa5079628d881b03ca003c0f78c859b5e29b20f2c81b03ca29ca40dc51b001e1e943728e790d8907965388e5d0a3603fc0078635190a079474b8e2083cb146c007863501fe39746428e830c0a07942418a4b14ce29b451989df0fde19bc60541e59d06292c533881b14c629b451983e50fde19bc39682cf0ffe0792642c7a5190a15bc71091070dda3b248098f2f1036299c2b88abd147a1ffc7b54f2f94aa15c45284c858f4a181464286ed03de404c7974f3d8f5229b2642c84d19093cbe7688a66990b298c7a6918714963cbc59389c3190a29d2797cbfb18922894567850122160d12768ccd3149628644fe8a6d1466206c3ff82149d2f120c8834e83865e428a0f7c6ef03dd39e60fa8b1a88772b0455e8a230f52281a202ca8708761012733d26b1531377655f8a9114fe3f745504c4998922a426d1c035007214bc86d4d7b83e241a26bcc3af2435359e37e90889a8b1b9c4e54cf9a626057c42544ab82da36aa252c4ab094a194a67bcadd0cde2b3a666ca291456353c5164caf9542435455e4cab83a61a42654c32d06312b2e5698aa7150a43545654ca58036035a634c1bf0d3931765bb802b10660a0434e498d931a1ef25ffc509199a1a6c472871883df1e940f74be5a3560dec13a836297c30f443614bdf885e1b0a5e2c7a319512eb60f890b2973b26cc4fe4297852e372a5b4ce93063d2d1e6428a4a96530ebc4254b0d8b2e440a573c9791841271e36e8f4291d300ec7ad88e8930329c44bfc76f14dd255e2ca8b809207292c7d78a18905729bc4ef8a6714c627f44158a32910b29cc5388a6f14d6221453345b78fda16da1bcc5790dae0de2415c4110ff60774193808f1f4a409a406c79d03dd1cc63cd93068e2310bc3e146f5969238fc0e5802907fd18de0f8833311fe34422ddc50907a21f0a2c2d0ab134506f6395869b1e9904163ce872881ff003c06a80ff006e18ec1d681051096436c428884d109e1db429481bd00160d7c1b2852106ce25fc11d819d06fa068c2f88483085e1b1c3728af7152e2a6c81a8a92837b04141d6844a81ff035442780d5001e03fc58d81f7201a3edc40186c481ff035400780ff0c6a18e40de86ed16361246005803b085e1e946d141bd81aa03fc31c800f037a2c6a241c33b0835114624889c084930ce46ab41bd80762cd43d2845081ff161406a800f0b7614a424186cd0dde1b94376801b1636002c01d92150f460924426884b1002200c8848f4d0ec6148405780ff06aa180c06f8a6d037a2992301d2d702fd06f6007824901aa1e8c67081a10332066c0de86cb06c6408c26f84e506ce131453a85c10c0621bc41543559c42006c89f863681ff388400d80ff06aa05fc06f904705f218de781812314e229b453290f50e2116ee1d5902c8907003c2dd80d500761e8c1ce8bd7033246142c285bb0076003c06a87a30d8610b45eb8e21080e212c1ce819d0332213412485090c6e1bd42df83630b820d9c7a6910914ea20ac4e0893b1242120c532853314da33e4388c80d1966298a37ac0ff06aa494231bc5bb0076003c06a87a30d8610b4057839d03d62f5c00d819d109a14242c286370e2203fc69d86f502fe201406b47118b7e35ec1b146f581fe34ec0bf80d88c6f167c65545bb81aa003c00685b50a5e40b401d45b58f4610a4361458590a20352287c35714ed112e01a835282cf202c634883881ab020c302800f01aa1bac42983911636002c5f6803b0c5618dc082816702ca135c1b291ef08a2341c1b3823b033606743b686c7080e10bc2c28f23089644242878a6d15be40d457245859a1644548ce850f153a2ab4563911715ca17bc3db89450aa5143e685911512ae27344de8a750e62208c3958e64898f208453a439189d613bc36140d58106003c06a85291636002c29085bb072200d40b391ef0f5a11442c289028907100c54b447f95c62b4436d8a8a880b154c5544391807609441b2852f055e1bb42178da286af1fe4519435388fe0d92151c59b220505ce151829f0d89053615282a90d890356041800f080a00e401b8b1b0b7607dc7b440838106215c06a41238dea28aa06acb1b0016003c0418123029a00e401b885501aa1bbc37292150ec60d4c0b983571e463cfc1dd8687065e16fc17b82f9037a2b9a1abc487175905ce007808302462c6c06a86ed0dca1bbc3668521029a21540b9824b072629dc5328e8114ce445453b87f7107629b466c901e849707dc401831682e7003c0418123006e) (ReplayFast.packedGroup 6 0x12e449287d10f2a1e5c2178fc0924b2e94197859f05f24224492838e84e3215c42986eb001a147c2948d4b15da213c6da904500aa0f7413886e30d8e1db43cb81fb16f203f41c98a77107e29d47b08a6484e3215c42986eb001a147c2948d4b0bf62bb44278db5208a015c02a805107ba09c482886c121120604883813d06fa41e417d832f20d1422619d84830c06329283ccd4b0bf636d40c09107027a0bbc109859f17ae07e4834ca6514ee29d47b08d8e84e3101c42b88530dd6003428f85291a962bb44278db5208a015c02a805107ba00dc01a842f11ba441c83481fb174a0cbc5bc844f05f20e4c5e883670e5629dc138883d139e27345da89bd0aa6209c555506b94a2293c6a38a5ea0d3215c46e910710a6352c2fd884f1b6a1bac3628b550f8e399434d844f203a39dc177813d02d61954832d12b12cd4146362839d21753f2614889cf11de0c34525435b86fa0d6a05fcfc9017d408e3fc883b139e24ec29a8a64843f1bac34d87970f2a087c44183cb07e20fcc01d86c7003600ac0fd8ba5065e4b5c82885232045414604e905082eb02740ba905180ea035a811c51d07e2167a80fc7c7043d407642b8a6a8fa31b143e8817303f540563808b629c133ebc5254bcd9382255450c830110161fe46c788391b06171c2d485a701c63ffc3f587e914ca29b4704901506ce3c8c41383fd1799405618087f91b1e20f41c9835e9fff202c65c88250946045c8374ffd947a182c51d4ff79e2a0eea7f9c813102a2ad252eca55149a394452e4fdd979e29da7bcc08f0ffe15e46b0461d8b2e038406e854b026a187239bc7371ef13f3e050913e923b24745d88eda881f0664709440b8816103c57a416f8b9205ba7d2ca931562170c55e4f8b8a464ce417b4d4b9a962ae456285c315353dfe7218a7f0b0227a222cc45900353dae316909c9ed319c433d87429ea3049416587430cfa24ba795c33500f2165c7d58809044a08b418b8f2b01c10fde21e807910620dac1fb854a9e9f1bbc31b4f3f960207c484b86ef019242ca795d3010c053c962b7859d0b2e2a1c54c83e50fde3b462e185329cdf142424c4ddf9bc240526d3c1650c8535c625f85fc9a2f273c41e4ce188420fc4237464980562ddc68b46438c8603cc3244cb1996214da667c4250a0e11ba658cd4b0b862ae264dc66515592f46373869a978b07047824bbb80f60cbc5d282fb05f21a5c09d854a968b2c3400d8b2980f60cec2cb906501c126b617c8f2500f62f42470c6e5073a369a398cd8f177a4932386c845108e05a2374c79f0f3210c20d9c43f0d4207240e081b3207d1ad60a28143060d171654e901d15a116d6337872d221e30ba079c85101e512465198a6d13be0b3c73743558f422ca21a7c6e9043d09764de8d9a84831cec47041e58a3603fa079c51b03ca124400780f30f3209047038355069e148412e43558a36003c21285b484bb146c00780f30f32090437286c5109a03fc248825d03f606740cc87230d3e1cac1eb8a6514ce29ac53a8a4b1aa61fac5cc8c0284bb146c00780f30f32090429386e50d8a07ac2e242418a42146c07f849103ca003c07990db0f322134427825d0766149c12086ed0d8a0d548a685c5091e14a40f5819d03321c8c3b58025050a494407f8a7314ea292c5198a6d13fa286419189b285c30b8452743559ffa1ad46f0872284bb436c1a783b1092635c497f87308483146c0f2800f01e61e6407f90db0a4e12441aa8fff076610bc0ac870d0d861bbc4008803121e006c06f800703322994670865081e7148428d800f109a0974372884f17fe12444d680f301fa14a478687a3168a0ec458d8d07245e17047fe84c314e61a6c1eb8a65220a29d2079c51b109a495c28d800f109a213c12e86e501e606f41eb8a6514ce29ac53a8a7114e615c465840f383ca146c007884f092209744d68355168a04fc37280ff109a45842d08a6514ce29ac53a8a71149629cc5198ddf0ffe15c43f58c03059e32c43db89c113760f5c4b288f7048203cc50c4b458dca2f5c5a28494935b09744d685b58a36003c37285b5073a2d242949338935b146c007825d0dca149c294844486ab146c07f8bc5001d0976290884d0a3603fc007884f06aa1bb412e884716362eec31b81f703460c5c53a832113fa29c45398a4b143226b45364bbb909a213c7a6851b01fe3cac532425d8a36003c1aa86ed109e097401b884d01fe07944258c9b0762057c29385290d8a4ce45398bbb0b8248448a18ccf004e455c9288ed097773d345dd8f2ba2c229ac5388a4b14da19bc6ef4bbba21245845468a9b152e293c51b8a930ffe0b3c33790028f4f46fc92843d187a210ba1aac51b06aa1db44278b0e86ab213c12e8037109a146c00781e51096058c29385290f4e10bc00d86cb0d864ce44008803260233841aa425d8a422eec28d800f0922211c12e84038dda2f5a12ec51b01fe12445dd83b3108e213c426800f03ca149c294803b001a07dc3438c25073a017c20388011006006c18d8f2b1ffa0974828819f03a20be402c85c11c4244245328537127a24ec59389231382100c8ee8a63159e2fec5704f2b8b7e3cac09491449777146c007849103ca2eec4254f1b8ffe28d2737ca6714e21ffc312866f06a11b8e37186c28c7729ac31d8a729bf7398494e8f1a94af06740fd434f9bf6)) (q (ReplayFast.packedGroup 6 0x3c5c19d83210b0a1bac5f68825197a0d9c65d89cf11de29c43c786c503a613ec22e830a89f7165405b8f170dd6147c36287cd08424ce417e807b09f629c265dc83d1072363c53883930eda30466d68f0497db27044e28bb512d6277c53385791d3a34dc6d44bd3816e0ce4197881f106a14643aa42678dd6161405b832f0672207c41a875504ce146c42b851f17a62fb400588350a3225646858e13033a304401b842f0d861db4371836702cd30460ce83bb1a6a0d941be810a97a702dc1978339103e20d43aa88d18a3a003242ecf7913d5099e05b8339065e207c41a87550a3602dc19786eb0642161442b808314d6393440582670f9f26ec5af8d8e84cf202c41a91dd14661e3c3fc86c51b1e074c4e788ef0f2a292a05bc857109e02dc53582670e7f393453b42678a42213c42b80b719b629aa05bc0b714ca1bac04185851cee214c1338a750e7e24ec4e08a6723ba157c72c473f84ce299c04185851cee214c05b91090ade16342a8c53319b229b2133c85314ea213c53b808310ae161473b856f016e214c884826714d602c440587f70aa227044dd89c512762d7c4b58e8b19762e3c14d8a6511a219546e085368aa31fdc375808310ae161473b856f016e214c8848267090629ac8ee8e59080e298c5368a650aa60f947de894489f739643c78da10aa2367a133c85714d6020c42b8585109e214c73b856f016e13ec53a910905b6277c5368a3314ee299440587f70f9e19541338e411382273c65c88251db21cfc83747cf92c62d7c4b289bd101620945c7836707260bdc68881a316f2066402644fb94ea0c042a682db14d629dc894885d14d2202c5da80ff24b102de42b8a6b1cee161c4278cdb109e29dc4298e770ade3e142c380b714ce0b6c42e891e816f1f3c05b416f8fee3ed205bc85714d639dc2c38a6705b6020c42b85851cee213c4298f851332161c28d900f1b6a410c2b78a7513be29b44fe8a7714c629a43f480110fee407c36f84fb0caa05bc81488c912422ed46088e57010a022405b831b1d462f4a814c9551382273c2d385a91db23ffa80fc7f712ce258c5da8b5f107a0e4c5bc80851cae29a2807ca7714d615bc5348a671b6a217653a89df146621744a14bdf97c214245ef45858b0a146c42988571f8329a45358f7f8b8e29d23e7c6eb0c6d16163e788530dd62e9442b8d4b0b0a16442418be98a4e2c6c0fb8e128b0b215c3e7832f10a644846a5404d934601342c247cf90ae1bac5f48b630f9e161c87b920c8f9f214c3e78a749bb7149c294800d03d6384a3e7c85714d62fa43758b630f9e165c8af47cf9466215c4298a6b0f9e376c07f8d4a9bb739d453a47cf90ae2fa44298a6b1bb61bac5b1856f0672213c4ab801913be29dc5338a4b0c22023c5e389cf11de2ed41868da903a6101c3e786c88f9b1b0c3e6847297d3215c5f4885314ea29ac73ac5c7123d39964e788ef1c3134660058e1299b7468c53b4c039daa29d25f4c84f0f09293653287878b8629a23c2c8530eab1d5480e8a4d208629d453b88571a96020c88486eb1ade277c5368a3313fa299453487f90afe182c5f48e5914e219bc827900f0f0e27044dd8785008e2d7c6ac888a97d3101c2138a6300221b7c1f28cda949b14843aa492595222be47bf85328eab215c53589250eaa03fc041885310ae36d416d8a7513be29b45198a7714ca299c534848314c60f946a9893712762d7c5e649258eaa03fc42988571b6a0b6c058901d14ea28cc53b8a69225221765da89cf17991d5642987548f2f49a453647558eaa120c80e845d14ce29dc73a87578c2244dc5c7475590ae020c375885314ee299c7108d0b14d639d4884845d0c222e3c4e789cd176a26f42a984071cb228cc9778cf70f82297a248c49114951b8e1b1835d02be2db225cc39306ba11769388a4a861736cc8dd830a8853087c421435b93722a7a138ca8907ca2b3a10fc61914cd082e1f2885c82eb173422e40838106070473281750f8e1b8a0bac40710ae020c0e08e650eae1d143aa872b0dd60d3419d832f06422d2c5f6800b109e1f1c88a902903a606740ba85191d1d05d60ba807b14ee0bf48d5851b12b20d9c6c789cf139a23bc4de8a6b14ea209c2e38a3b153e26e465b4175969241f453b8a6b1a1605d406a80f71b6a0d6c1c99137107905d68838d0b14ca41ac938820b11da23bc4de89cf1a3243ec6c740838dd609c40048857149a020c5d2832f0c6e087c70390291e1a10ac1e5842903f2167c00d869b007605d43ac421f90ae09c43e3821e810709c425c842b04e212e41e58b6b0dd61a6c3e3902903f600d40e987590e561a7c429884f052644542038be9149a215c6018e7706420cec17782f30c8a06044928083203a29dc53a8a651a3228cc3cb89c0924b388468585fb14ee04f4071892489731bac371901f0971300e42b86eb04e22fa4526859f100a3884427885300122dac149869b0036445439587590eae1f1c03a85d9205207ec01a80af01ae05ac2938d4b1b6a29ac32a896512c626f45af8d8f15ca443454e8c0314c12fa61f8842116d612e2526c51d04e124965338a690c32154c4a2890b110716a43e8ca750b9a29923cbcd0b11de2ed43ca89dd149a33f45284795a4e236ca25ccbe90dc509c657686eb001a0f74441885310ae147c028805504e21d64015869b07f2) (ReplayFast.packedGroup 6 0x1ce039852514ce215442681391b6a01cc0e6837f14ee09ac534805700a20d7c17c8393065e44dc6b9426b8a3e01ca09cc84d0a360352039c13900e5096e5478a99146e233c40a877717a504e61bf813905f22014135413982723e843b0874b06fe096c07f872b10a6213442a81cd00b2411c1b1835f24f608ec1c9800b1f8607040ce832f10061a7c5a483d70a562d4c8a5827514ee3fcc16fd1db107627344c783ee84eb27b456c8ab3152a290455f91db102a15fc2e1902284d707341bf80c5002e04e47d0874b04b603fc429884d10aa0be462b832f1006070434c800d0a460f4c8838db51a161c2c238886714de446c8ed89a51466448c4e78bb5130a37748008e8d2331096e09c8fa106fe01cc5bb875f00f626b462b8805045b1a642a54139909a21540e6837f105a096c836813919e209d417b82df10061a8c03941398f4e066c13a800d04d604e411682f9100610161e7869a84d701fc01582f91d5212fc401869a84b717b406a422d804a04e475441cd86fe0cec17c806f05ee103407f807504d6066c006827500562154426822d066e10146da8d0b0baa00d412d8afd091a1c843b681cd1072205453441cd90aa29ac4e7893b06fe0cec17c8075081a03fc037826b05ee066c13a884d045a175401a825b15fa00340158fa1097e00dc429848d0e421ebc3ad88010d36170442a84051b6a0cdc02c868f102a07347928acc8eb72c041098fa28bab042c78a83bb06bd101619d82f900de148c006426b86fe09aa19bc84d14ed08b64268a7706fe0cec17c807505ee103407f806f0eb609d4015819b001a2154426822d1b6a10142ea8fa3020e096c57e8337091a1c843b687e706be0e4c41fc8410fb620fa3f3ceab1952042a3adc37f1e660d8c1d3810a8bab0dfc19d82f900de01d420680ff05ee175406281c103922ddc0068fa107e612d434d86e51a123cb404e810b06be2c941c987e70e41101619d837f081a03fc42a82f705f201bc116884d1b6a214c03a8059139e274c49d8bb512d601cc2ea88dd018a07045bb80fd001a3e841f985c10d361b946ee8d09242e3cb429a8085080a155c6268a7a8d1f2a3c5588a9f0ae2327a25dc93918990c2e6e08c4c845b0cec7c58fb2839b274c4b589cd1216273c49d837f06760be403a805905ee214c42688550b52038c1b18f1506be3e8c0cd827504b60cdc01584bf097608b43298501061616740e6430b9cce327c540422d867615bc0e68e211ade08941168fb326020eea0e6c0151f3101ce429884d10aa0dfc5358a6d14ee29cc039833b081a0bdc17c80ff14ca068402c8a690b861fbc305881511ce3134531848314de382c33686cf0fea20e44e789cd12f224ec4c288b312161a3c29b8d13129606442d485a707be15c426884170092373a039c85314e6213453b885514d60dfc4ef8e4516fa29a4305881511a217047d0807313520cbc519875b0ff2009c0128d0500f646ac0e6851912a2299c18589ce8eb7213453b87f9102a2154535860b0eb620e44e78bb51ef23af24d4c37f05ee0be44d48fa300f609ae8408f3280e70dfc19c908523f60be44d6807300f61d44135810b006a057c12d8f3296fb0dfc42a8a6b109a29dc4298a7313be146c72248d186fe2154535884d14ee214c53989df1c8a182c40a88e71ca2298c4688ebd139e2ed42ca8c8918263de451948d1909a29dc72f885314e630bc41e8a71072625445be805711a132262bc88150c16273c4e68bb512163de472b85a914660214071832f16aa2de41b18999033a3222473c8150c1625944b1890b16be239a73bcdb11b95397e3fc87f5146629bc19789989c8b29b407f8a6514d2170c3f7857f0c16205470f8a631c8a194c2798e5f126e2d7c47e88e791ce16a43fc87f501c628cc5378363065e3d3c7d182f69cbf14cc29b83d700b20be478b8803100a11d2722c5c312ce25944b1893b12162d7c29b88e700b21fe417c832f1465387e3f785c31ca2370649c8cd49b43384c1e986c69b3f2ddc34a82fe9a7b1fa439a8d2e844f35bc2c8878f1f66028411384590ad92a16540872d15092a4e69e8a928f132e9c3c484d50d6d34de40c8e449a4b1d2c77e4d1184fe0b0a139c2730465336e28a92ae99b33a2c6aa86549987170c15a4bed8ff6330c35b4bd38fee395c30c8e1e932b205430c8c8a8cc3198479b48a583ba0c8c04788a5187a3e4a330c8030cc211ca48ec025049e3f5a440c339016d1806404870110b116262c48261884e15b209dc13b0c0108be130829d045d17ce2f98d2490df109c1e78fda8f9b205444088388f0b02dc19787848f1f0cec47d8e3d02b2180a3a1c42718aa047c271865e8e17381c2fed04b0d8d16b60e386990a93005c23a42df897e0bf48df85490bf904861998d7e800726f45b3880f17f22084299826f024212b443d88690046226c48989950b5a000c03582df0f1e3da449740038006010c34183ea8b5b2d9c29984ad101e242c1f283d90e861e3c0358043008224bc38585ac8f1f2d9c29984ad1d423d4442d47558c22181c52480f314750de648e83788b0b3d2c81c44fb997221bc72f428d9c0e10ac77386e51d1e066411186f484cf099c146430b976a15e44a14267903e02dc19c832f010620d43aa901d1e0229b405b832f146620d405b832f17a6342c80e8339103e1d5413385951016)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40fc43c89cf176a155c53342ff8eae237419b885514ce29ac53187d314ca15c430887d5106a01cc22e8b8f139e2ed42a98407067642843f78c8b14de38d41a682ff0e151d5e19b883510aa01cc3ea8a6708ba1d5c53550ab9bfe14246df42ff838e0d3c5bb882f05fd429e3ec87d71055428e7e18aeea14329cc4299138981f023c6078f78a13b01bc19682f8a13301c417e508d80e20032842c76122ed113622690eea1032bbc29190050b1a3b9c21387a31b9541f619d859b042541e60428bd2a0db15bc2cc88510b1629e454e8995151905be308808502dd338667084210a26138c7034f45a0da01c407d8f4506bd41b619d90989c0b1d1470244f78df613dc6bf869f08c60062835c7271bfe25bc589804b1dc941a63778c9ca07f002c1ea903ea0c31be432450398fae1f4c81c8c451d7d1c66372871884fb1f4c3eb827ca0a336fc2748722a09f095c34d8e231b7e3c9a825cd21208b04b48f74fe190121bfc42c44a7873a1b1c709916f094d2e86005800726721af434e4227866a38f47d98ba1044d3c360038c231e1a13b43d64f0b9e1620827aac59910b1132e367877909961ef26d9c9f1148a2aa40478575135104e601b813886a30b3c1a88db29c471c8c27487269aef1e6c6bb4dcf8a461484698c7230e5212dc24b4b7f86ba0d8c1a3815f023200ec31e879f100a15b4272872893733344548494b8aa6156430389b891a70e945bf46c98b2e0cec03c80dc888f388c76d42498b3a0054381913f1a6200247f08037086a372a123c0b709061c0c85a90b703e23d540b181c30772329c15782490d91064633683df07ce261440a87f51a261ddc4a588b3107206444e6890b131e16a42d3804909a2218c469892b090a1cb42238b41048a091a687c2cd05ae288c0398a5487772b243f783ba9713373c54848af810a2d5239fca8715122a0405e8a82809703fc2fd80731432012c53540959fce0062025c0ff0bf6214c5348a7301fe17042fd88530096299404a884d14ee393440a8fbd0b4b24dc5b38b5f12ca3134531858d182628cc3fc88391c5a1db408f409594ca012c07f85fb109a214c2e0833d194216446bf8b010e7e03fc53b8a690fe6153440a809507761fd471643bb95aa2a0c1858ac8812b1fcc4e789d3127625ac0928c4d012a1fd45414125950e33545664095902a273448585a713a625ac4e789850fe631345408a830cda252c09288b309a20f1416692e4809703fc2fd884d10a601cc2e0804b14ee28645328db514d229ac5338095139e24ec68740958fee3afc6b98393012a0c0426d4095946631ec705404b81fe17ec0398a19067a03fc2fd884d1b6a214c2e0809500960eec20d88af15222a645468a9d14f216947dc48af8dde03fc2fd884d1a1636d441688530b8229ac5338a730fe6298c625896712c625e449d8b5f17f6338c6179060877703fc2fd884d10a617045328edf1b6a2c721a3c36306ba057c1dd404b812a0cf407f85fb109a214c2e081071dbe22bc7108a65222636d45338347156e2b0c5718a8715aa012c5ac8f70868f29ac1a38ab315062b644358b891cf90d1e3f985e314fa2a2c73e83471c2e273c4e98085059a0b2c49d8bb512d630a418c8ce31dc2074c1c983bf1f1a37d258eca6714d63cfc539409581fe17ec4268db510a6170404a81071dbe29944578b1d14ce29ac79fca630bc629ba58ec0ff1d5e17ea457c33d1e7d20c63bb8ebe812b299451980ff14d203fc2e085fb10a621345358d0b1b6a02544a2896514ce15c42ab8655010a05ac69891d8812b299c4858b67058e0d0407f85c10bf6213453587f31a1636d4418882d00e615c46718ea11d4e0f5c53b8a71102a16a42d380e308ee128439091cf1ea21db458e8bd314da02541f288ae89b7299c50c8a3309b6277a814ca67088629ba811ce4f16ce407e4b291d6915f242c3f9892f0b520f0c07888af1222218c09283ea93432684329500f8fe629bc5348a3314e21ff4800c675058e20642204fbd9c9e277a7dac60b20313a1e013893f1d0e0d7a7d0d11508c132c65da893b1c42377465892169f330cbc1a681c71ed23cb45d2856101553e2e8038b9917e93da61978f2d006a058c0fe81a29eb3080496c4c618fd616045fa853307c2019402d8c609ea3095c1b14f4b8b8e3c2c6974f338cee24ba792d0b3006a23a2139c51f0a3a00341fd8d66836f06dc13992049e033a4c0558efd82ae04f2755c1f51b4a1b125bdc69d0d3607245bd4e9d93ea3a7c4f947c387221f0a745d2a515c5397e01c879b1eb11dae141876a9c8b26dc4114dcf9cce194a6e0c5cd153d35ee9808b869a531b141ce87ac98a336ec41c4b6197622d7c6b989b90ab102ee0338581035e0c8c1638c5116c202ea449c7ef112532ee0798a9e996b27945018a7b151a33445514c9f93d61b744eb4c899012424c6d84c57865a38f25bec1d30d512d4e14d84f4964b06640fd49a99ae62d6472b4939902e2074473ca7701e629a2468c3af076235ec01d48cf81e6233c3918721207a00a407348cf81e61d343a780e7207a1ca2420c6fb0c6d1f9e42a8a6a853720e414d883c8d4714042e388748d1f186493e45d58c3239f465d452b8df225cc1fd8f1708ea199c65a854a897f291451f86cf14810fbe9158a9886ff043c135c181027907364e789851a5229ca09cc0390775) (q (ReplayFast.packedGroup 6 0x2a3c1f786d50e5e1a8a576c2c514d528ee57089f3145a2b148118a9a8f2728f45038ac1191e2b0a162ca63201e27c47a389ee85630ac40cf827b0589133657782531b9d049e2928523024e18fc31e85672449049e05d8519109621344278851024e39a453a8b0b0999049e427851901762144426884b024e1e7c60044cd94de29945398be714d5049e29184311eb6029c7c3856c81772bbc05d812715da40b401d84cd03ee39a2266ca3b10a214642928523067e1e4c37282131692157c2664aed8a4a148c2b2863f108a483a51dc0bb10a214644278aef20be2cfc0f5856500be436c5d140bb95de211c45180bb142f07ac02f48a396ae10b461240bb908e28ec42885210a3221346a58849109e149419f82131e0602ec59a83ad05c310b4054856c817702ec03789b72496270449d9319124a28642d28e43142e0b8445189de947720042af86c29197279c5598a8f14fa288451d88cb1409296e84e8a9688bf385c53b438990aa0e221f9c60b20450e2628c85210dca0a844298a6f14c629945388a6910323ff2150c1d910a61d2c15086e50a32003c1f9884d15de148c292845f232a30144b78e230e46125c3d78027096a00d4157810b23de0e2222fc52315de1d2c6928f271f7e2fac6768ee487e71464150880321450a860ec851904431d2c34d89331f2246540398efa83b3146437d885503b208841ee874b12661a6c1f983cd20d5088628c8a650df6327428c900d001e0f7411087e708be2862110c85514d61464806800f14d2088453841d9a01a07641508a6e83b3076437d89330a4a4ce2150c2a103b2403437d8aed106a348c7f3822314b60ed41558c5f033a2f041a34a5b83b23f9c11182a10df62bbc0ce8a5b180e1a72691c6fb0a32434c5774aeda01a0a8404a87e70a32003c37d8c9d109a01bc8a58a49153a2aec4fa8adf145e170c80042a183b207a457741d98df6076464e885306663f9c00c823721660a847769031001907660ec8aed14b7403404a8fd319a61464429800f0df6327442a806f037624cc52d8a71066e45648ed8291139e24ec4598675211d16964038a18812b1bec64e8c6d0672025222fca69219a277a14ec60b1a45088642985c310320cdc30585a514e50766039851910a6403400786fb193a2154292800d0376067c0ec89330d3e2d2434e823b053a09447f3858d0c920fe4395882f0466213453b83330936114c22f85ff23b63fcc8ac9055007613c43028461139e273449d898f2112423c1108ac1213b27bc55a90cd1451423e4f68ab3157e43345135089952a088454b505581ee135c1af81630ad940368068b3f15dd403621385190856417c5764a1794a6293c4ee90cd142d401653b8a330ff230bc148860b01aa29a27feca6b0b8629cc53b860b0fea2e2a778c60b1b89353653a8c3914ca01bc6a642a7854e3bc41e881049fe3276450f93311e213f4e28c8a6487d310441f48442983b0c6418b8c1d000e07f2797d27315391e463c889489d9f146c00740bb94762ac453e8a051442279c05d8a8e996b32d450f4399873218926e2c52114d135c65368d2b8fe228624dcca23140e29fc4dc89e8994b29841648a2e8147028c006439b87362b1c3fb8aa0873737ac1cd89fd0fee287c7e989e487370e6c5174a5ba11e296c40e8ab498af32942cf4c3d954a1864559403180622ac259bc06f149e2a3451b913b1fdd1ece2c686ed084e216442288090ada4324806809f067d1e5e50789ff1412275c5008a05142228341f2858121b11ae640789bd121620942d4836701c60d822fec5fd0d8512ae1aa8aef23d5101632a84ab0ca501be037879686d7287c6e2861101e628ba1a7c08f064e250c61e8e1880df01bc69542df8c0e178a13fc339038e0d3c11c827f0d7106ce404858b10b1035e2c8833b0df61b940508fb318ae4a6c796819d2602388c5c3406fa27201cc03782df0f661b9437d8405001e006c19d859110aa21343c780d706d63b9459b8d7103652cde03a8ece86d71d2c22e836706d629dc59b84b3180a367e0e08aee966f1f643ea87210e4e1db411d8291139a23e41a58a4a8f6701bc16f87868d73071c3d942df80de01cc85087b10df2237469c858d10aa3c5c197884d0a423154645840708ba42843d887d70fa61f5457781c1126635b434e869f05fa29dc39583d700b2476c7f88275139e0b7c4c2823b166e1ae2645ce771b9615b401b905498ab163437c8c55084e3b9c2718dca8f0f1d5c57740d7a1421ec4532886714d629dc3c380d68eaf002c8024405880a200c7e1440595de01ba17fc96b23ad035e41a845d21421ec453287d70fa61f548ed8ff1139e274c4c2896b14d6298c5378c4d01ae313c7fe40d7a14229943e987d5141628144ff860b171501be17f832f00de3f0c06b86e50df63da479680550155035e17f832f00de3f0c42a90a10f622e942cf8f2f1e42005c0e49061004e0e1c17c8071001a33847cc406f90aa0bfc1978757069a035c03a806f16ee0034842869b07e600aa06bc32f069a3f1c98e82f9003620bc04d8f2d16f2035c0ac90888137026c202800c8eaf0bfc42a832f0dca1bec3ab90a51ed2180c40090de8eaf01cc42a833705fe0cbc07e86e50df6003c3ab838716ee0dac17a806f0d420fcc643800c8eaf20d46da87d30faa0bdc84e8d9f039207040068f2d010a) (ReplayFast.packedGroup 6 0x6642178ba30d95046e2b4880310a6146c00786e50dde1bb4366883301e6215423b80d50aca4ae41c3848b090e01fc00682fb0a420664890842f0d96342c22e876d14ee0a444e789d1176a32447078e31023629b22b4c8530a36003c079872b096e10c436686ed0dde1b943b3828510aa200c738856590a6146c07980d500de29b48c487df206e299453183e51b0a25dc4ce8a6b13fa310c7248a70886310c45f08e6e89f710ac361443189d21eb499080350b75049e09380f314e2204c53b43a3933e32444778d4307450b8650c82c705c10c2e28c8a6314ca1ec429185250a421464117824b109a0c2c8a58a6914ee29bc2e1860b102a2e2a1f9c2ab04010e8e49e89690a6e196c02c8b208617193442c830b0dca2d2499c86c7080e325c3b6822114ca298c53989fd14e215f428090050dc243444e8430b94ca29dc0378a6314d229cc53685c30c160c2a125c24b14d60e2642b8a72852b027c318856c845f02a45778335045e1eec00d424b84961a9405487b1052a0e2400d822f14650e2628c852315de046419e87bb147a215442886ac852b1f9c14a42e193fa223c5384295849629ac50c852110a2410c57785230a320a543fe87b10d4a01bc1638a770eee00044fe8a4b03ba0c8c44786a914e20e4c8f78d21025a24fc93c8873187e47da14ac11910a229dc3d891f4849702a4125906914dd092e535885514d628644fe80a9003608bc519885714e6092c537851900de20d43fc800106460b1c054801b045e1484292852315de29945318a6914ea292c2e681b714da38d414a8b4906ce06846388bf8836f1b841f281b6852b1b945a4933903361b8c64b424b90a229da117c5910a32149419a8fce840704e46e741b78e6a13ea08cc6fb21a502a650c851901760464054852114ee29944ef8a6914e6170c1f940a9815229aa08cc0a9017614647658aef0a4229ac532885314ee29d472688531c8628646a58a69056a214c2fd8d4b208601bc49b8b67127623f44b289c10b4e16a432a88e921f2209423b80e302d61cac1b38f27027a0d8c77f819b113902a62c585190a42149429180a90aca159c318862d0232215c42a87c3101206dc101862e836f14642918aef21a6092a08cc1190dde0e8a08cc857015218b431880bb036e1c141c48118836f02a431686310076159429285230d4a1254907879d05c1046605d86cd0076159c30285190a4214942918aef0e0a18bc0db811904070cfc8629224836f14842928aef099a42fc8f790631a4104663178251036e067c08c912f1a6906de317904303424ce418d8a77134a232c4e6890b036e0d9c1b180e3110506de53a8a7700de1f444ad40a98b1602ec28c85210a4a148c5778203036e08bc2b4885710aa1c1431780a90ada3dcc21884df006e00e4276813904022d0c351819f052a0d1a351c96f02320d7c6f9810b1ad219aa08cc93f0d4502a6054811902c643a41af91ef1d0e25bc351c5eb187d15a611781b707471bec3808855049702ec93a422f8176080c0db858b0a32148c577885710aa202419f90d324e906de101858b01761464290852515de08bc125885710aa2024190833f03d6017c0db864f0f5a053475583a306ba061a0dbcaef0406162c1258809067e07ac28c8019036e0c8442a88570a4a08bc290880d058608cc0cd83a316fe061a1d1c93f215e49e2125c5250b16080c11786a50a322bbc29086eb0dca1bbc194885504961aec1708dcf04ae061a170c8550a3214842b4424b8dde0ca405d85190dd61494117852115de15b40548119006a058c12586cb033a0d940c3424b86521eb48f78186845f00dc1704203817614642908aef04061a940fb8f4f045e1bac372824b074643146bb88550ad31e5c50c8a6513be298c6688e348497092c57743a395de07dc8a48803063615a40538b39184908be1018f4f06522bbc28c852110aa308c2b48d07218e061a101c58b0176006428c806f15de215c42a83a3066607a4090822f033e18a480b81a1008a019c1018a8904e216045b88b4c8747277c05d8329060229d428c8a650a4214648218a1910ce01bc0338a7314c629a45378a7713fa382c2c087d10fea004429b8937127a250449d8b5f10e222a44e0883b04822fe45ae83a28c5f061c194c9df14320ca44fe4295852a0d920c3ca6513be298c2c08186841b19b4106412794e2206453440bb95de148428c80bb024e01bc4268851108e21246a586a3138229d4474909b0c5e095c391872b1fd923a64db924a8d47214442686a28f57318c5fc46a38d4628623c9c9f3158a393c54d46a39a96194649d82b594ca3ef45354127817614642908127056a18f4858884d10a218be6a58a1914ca29ac80789de87df296c56042b5824e02ec28c806f0a4214942918aef08620fbc425884d109e21446a582b50ada02a408c931323de29d44db924b138224ec98c862f1c8629aa317c5a5030d0b1640786a2830f29944ef8a19030e29a215ac851109e213400c880510020b143d582b51e4a4ce40ce82391a220b0c3938029092d0ad66a58a6514d6277c50c89fd1466194419482c71692068415a42c590022014428884d109e006401a87a111d229d45378d4b00de45fc6c98793058a29921f7c127109e18bc28c80bb0a4229bc31f860500de21344228d4b099a28ec8bf8d9315da2a645488a79152e))) (q (ReplayFast.packedGroup 6 0x1e6c5eb42e98a9a193430386390c6506ae1748539077e06aa052c0a1066a006c052878f227d1916570880f208218e60798ab68c5f006c364833b0b2e31ac0ab851f0a3202ba15fc079236d085e2e38fb482a31b4c0ee88c711da260c4e6821702a241dc3c482be8c5b38741fd85f1905a2ddc03b854a8bdf0e1c17c45e989ce2d0a172cb9f05c916ee005842b0e1516963768b8d10a221343d945698dda109c5c686c70eda2df22b3c33501422f245774565884e308c577450f8b860f9436f878c891701e430f447f8b2a3f8222acabf1d222b1a227d16d0fd244b2222c587202910c634687e91d8d10762d28a3286a328f43aa8a388183146c06040d58b2e0cf458040c1801e1bbc1a88b9301e6035400780c108621074440807f024e41a42224431867a10c2222c5ef08ba29ac7bb89cd171e299a1a8c00f01e6035403f876d088a215c4408f4f0a42342c2f78291139a26f49778350888b030419e800f083a10c62cd8b00883b03cc03f885881831484060411b96be0a42060c07f01820e6c08d80f301aa215c0378a6d14ea4bbc4dd8a710cde299c3fb881a823714a4293811a86a333dc54d8a5f191a28b208dc00f00fe3d3406086ef01e6049c0068e9703d61b143d6864f006a148400786ef001a07ac362876d01e6035403780ab1a0e29dc22e8d0b1076273c4e688ef137a2d1c65f40c180fe03cc007888110b2003c78e86ef0b32162c6ed407f8a3601fc58b835102360e14060435180fe2c5c28d800f0dca1d846348b1a8237146c00780f301aa0d44377811b0c6e334a1cdc0f314ed046e28d807f0bd2046c0798a6d0b8201bc0938a7114ca277c5358a190cde14846f4844086a301fc2f4811b01e6146c06a8a6d0b820ca48c487df0a420e6a08dc07f162e046c1c2851b018105ce53d8aa31542107455340c18a4e14a406087a6823701fc2f483510b82214c28d800f01e60354093811b0a4205cc3728be882e729c47108173089e29ca20ecba9155105ce54e8adf15c62a2c6528ad117f610c44bd8c328237107403f85e906a2214c28d800f01e60354093811b20d21bbc4be844501e605ca227c771161d046e7ea8d0b0b22084c08d87f9089e290a08dcadf02362b8a20ec07f0bd203cc28d80d5067a0cd419d850f1fa901fe42a851b00fe0d4420e8521066a214c00780f301aa149c294800d03ee0c6c18b809d229210bc327920e883b148420e411b97ba115431c8a930236293a22ac45d12ea2d7c53b844f0ff22c1a227ca3f146e291451e8ba9146911166858adf14c229241678430883b01fc28d800f083a0d443778dda88632b8c037847f086110760798d0b00fe0d44429851b001e0354037841d02e61b9452590dd002505ce5258a6d14ca05cc685806f15b62914319866f0f8110760798d0b00fe0d4428d80d500de214c0938adf15c629845098a4915161b84167841d08632b442e290e2883b03cc06a8d0b2302003c37290dc86a3146c00780f301aa01bc241841b1dbe0cd4290926285632c1c5384299a26e38420b9ca710ee22bda0adc333160101fe294807e82372a6454e8e67146e0a6467f407f8a36003c07980d500fe1b9408d8b7718ba20cc34e935319d9046e28d800f00fe1b9408d80f301aa01bc0b98b1b0016056c1c8839d10aa16fc0fb93390a4204ac0968d0b05fa361a0adc52101e6146c08d807f001e2c6c42a86e502e60354037926102b6107407c803b0a5e3aac68381c124c5056e08d88530a36003c03f8b1b0016215437284450562441c07980d500de049c30286430c8a056c07c91251e1a04f44708d0b08ba29dc5328059267220f434f8dcd139d0ac600588530a36003c37280f3025a20bc2df869d0c8a066489288e082e7214c28d800f01e62c6c372800b21a606ec74b81eb167e359c02f84530f5a05cc119407f90a6146c007811b01e6035403f885505623414419812d0b7e159c29085270c8a00348928ce71a0e342c50b9188856303cc28d80d500fe2154007811b0a420ac493084310a4e46240068d0b1a0e45341dc42b190a6146c00786ef01e60354290843116363a5c0f587ad00bd01fe429851b06a201fc158848716310d460138d0525710ac658c851b00fe005c0078521210600ac158883305f20bf426084bd100620140cc84751a310ac628d807f0236215428d8853001e002c07980d5210600ac15892150dda0d4441784c486a314546cb803718590ac6429851b001e03cc06a8521001601bc158840110aa441c4c4845d14d629dc2188351006e0e4461643519a16049c32f87ad080e113c3628bb91012074c1908350886303cc01a864518590ac641782b086a328e473f83508563214c28d800f01e60354290801700de049c42a84c5131211741588809064212421a8c35114a10ac62cf8455199e197a08dc8530a36003c07980d50ad220cc08d8431004e122c676807f001a121c25987190561121e19c8ae88563214c079851b001e046c2188487091600342b488551066035467685210b7a16e40138477024e26241da85f1007605340fa82b114ee1db41488a6d139e27345da898f183e383a08dc56910660d9c079885310aa146c00780d50dda1bbc372811b0aca29b48c4832913f61f743ef8a6511aa1cb42f345658ad2200c429851b001e1b94376883310aa4ae41c3848b090e01fc00682fb0a42) (q (ReplayFast.packedGroup 6 0x13b453987e7101a02ac903881307522124278847714d649244db87610fda39144e08bb514de37e47a58e8d14f9204e4018318901b00d41d8884b100630723f3c76d0f421e7c5ab803b0f4e29ac92489b710ce1d843f68d1b0f87140453147a781ee47ba3cbcc1714c50ebe006874510a201c4249843f0e9a1d2c395869f0652299c0d08199033613b408787a10f3e211c01d831f21d2492453583af0ec328ac5108a2713ee27641bc8a1a875f1fb472289c111c6331c525410f8e52125c01b84e70302426c1c5810f075e170409e80590ec2171c5118faf14a91d865108faf14a513b65708ad7157228445628a8906f227ca1d7c3af12ca26f43e143af94ea28645cd8a5313ba29543038a5c826b3f1c37c859507f6005c1e3412f90a201c4249843f0e9a1d1409a86f912e616541fd833f1c7e1a7c28c851d00ee066c2a58ce9025e3d441d7846b01ce10d42768728826b1464533874b087e124c03888510ec201dc880801b0e5604d4322808521ca1e9c1c58797027a27042e087c394ea1ece4db9249104d1e9e872851f0a3a0034057816323dd1e5e5da8a6314d615dc6b08a68826b1d2c21f849300e221443b0859700ee1cac09a81330252152c1fa851f001a3d4450c8a7524921fb472289c1176a298c5358a6f1db629a23b0c76114cd1e2602a80ac8ec344045318a6f1432277c4fe88a51465191603b859701b118ae8808a59243a155c221808f13c10eae5da9028845b299c6a5821f94ca29a45358607163904164ef89fd064e28ca038c071092610fc3a6874b0e560f74082821f002e08b479188510c560eac37c85e315de3c1488385fb1a963d1400683cf07a60f1c237880509e60be402c8a6b0ec237e4322476180de2aac54f8a8d17ee34ba322d10714d6419432945e38382183c6d6912f04010eae11680710e9a3c8c3158851043e124c3a587450e560eac690884b15de3c143028d4b14ea298c537910714ce01bc2218945176a26f44b38821171219142f18a6a87571d343a28071045a214428b8f230c5604141ee8493087e1d2c1f983ad07562124307803b1e0a17ec7a2800d07a60f54278462b8f421e7c38e803b075a0d72116c22d10064a6a116c21f020a0f74249843f0e961cac116862b0f1207043ab907f0a320d9c53a87611382429c7224761a2022ed45358a6314ce29bc2bb87608f132bbc782910100de352c8838a75136e20844e08bb514d6298c5338a6f0ec310444a5419f8382067a315c85100e108b6038885107ba087c00b810500e2124c21f874d0e961d1439583af045a45ec3b0856f0b1a1654643806f14ca352c31586991f2e11ba3b0c0170e563cd423a851907ae01bc6a584e10a272994458853289c3352c037893b138229d44db8820845b1d143a68071020a08b41d783dd043e005c27088051b62144a315c69f07ae0fc4299800d127642644e083671c8a29d2289c805108a3cd431f84cc89c30f7410f8017020a01c4858884b100a1e8438e8f350b5a0804255c19f15dd08b61ee821f002e0414038874d0e8a3c7c404834d0d322bbc4288f050b3e0ebc23783d3086a365411643af8a261384116d17b2161087e082807107ba124c21f874d0e961d1439588510bb201d4539833b11ba4a6c96b88091baa2d144338c5700de352c02a8a75015e2e5c4db882102c6270c4258c910eda1d82082c07107ba1d3c3a6832f25363c7c1a68f691e5a01547cc800d0bb20f5408283af1bbe12aa082c25900761e7c3944071887e1d340828f230bb2087c1978c1925360be40388f98843f04143a685d91e46124c21f874b0e8a1c6c577862b045a29dc534821f0f111e36402866a8f13452c82191371c591dc653b8a6f0eee20ec4e689bd14ea29a48038a648ecf14a4571471f825205dc7fb422d80f617d42c9822d235518ae082874d1e461c6c57785d9092610fc3a587450e561c7c1c98f0514ea410c315471f94ea36d432090430e560d7c1ae80fb01ee095438f871d001a00ec28e83d300de352c88384f1104213cc4e28e2b14d518ae3158a768e37095c0e08d21225e0d1a082c105092610fc3a587450e362eec2c988588e371c6c42c47619b02298a38dc45d14ee01ec39585f50b2614ac38d93510a96146453a869920fe0d9c8538e4513762d7c53487559ae6299a38dc339038e13dc2cd8d7e8a9f281c3058a04820b1d2c249843f0e9a1d1439583dd020a4a6c78f83dd020a20242b781b310b23cdc2a78ae115ca2aac56b8ab9132a2a222a7c3dd020a216479b88090b3606cc2b7834d00de153c7cc8f2d00e2021417c83671c8a27045da8a6914ee1c6672b8a668a9f444c037904308ba29dc2a7871b0dbd0416037904306420cbc22e8a77229629d436f8719020a1c6e2e68a68820b452c92a81048e33438454a46df9c164a1a364cae514be291c5558a11069e27ca315c06f22aa352c5df46278dae27f2294ca991b662ada249c74b01e603e43a2885888f33a9415c89c884a7396c61c8a5e820b293c54c8a9d1e5e28dc54a8e5b059e43b207cc5291632094c0f2843f01f2146c00786e50b7a04143cd90950739094e3a791c5087e146c290800f0dca094c2df84930e362f7c64b8e070d4616640cc803b0d3e05dc23c42538c56189c2dc81058076094c08246a3801607d4470468da3de42fc5a1463987260d9c74f46338076) (ReplayFast.packedGroup 6 0x298c0a9cf7f10d504d604082730df601c4249874f087e1d2c3a2872b0a32147c28e8b0d001a06ec34f83d70a7a15142a081211afe4404190813510a229cc0a98ad7148e2a2456289f31556140420886d50b06023c6e341539432440400c87ed02a60e2c924837f1c8a00d44e082c311de2ed411981d314d605ec7c9835b075f277c7bc8a6682f7290451a8a3906a23a320a9c7ed075e1e7c5a1847714d229ac2e3861c826b020437d851f0a3a00340dd869f0a7a0484586851904e6124c3a58745208629dc533812f9dae440471689cf176a18ac4ef857b14c502e62bd8994810302e40a980810a3204d2040c74b14ea1d143a6843f0926020405c815302f610e43a5812f208601c439585192226463425586191442415c52944aba492219c889918d08fa273c4e68985137a39143eb87ed144e3a645d58a1a88fb20e48f091928873164c2fa851d0a32147c00683b3087219ac28884dd09c62d0a21cc257087204b407b835d0c9642fc2f44439a3de1a3427390c4876704cc0948f5082f71d143a5808110b1054e3a58a7500e2286409780b901021d140a98a6514de29cc249874b0e56189c0bd43a39c5214ea0bdcfc7002e1ddc37c8fc700de410c4ef8a6900ce17348038f8b10ea27042ba84f31276299c7b78e7282a729943a28867003601bc09780b90e96124c040904300e210fc3958859074629a42e690071382270c4dd8bb519222d7c0bd87f514e61ddc0a98ebf045e280a0a9c77702a505ee54189ed066a166c0bd88fb01be2a9404285731cad054e18087bf057229bc019c7f50066415c943883902a6241a1d1c72b092604bc03383791f1629a21bcc58114c504be0408a76821f423c54a40b9810229dc3a580810e561d142498071021e219c05c8a73229629bc534877713fa28cc53181dd0a32299c75f841118e902e64338a73017229dc8a58a752086046e0378e0b14d21f4494340b980de452c82180b914ea29dc5378a690eee29944fe8a3314c61f4480381dd10ea270421c932a821f1d14040874b00e2124c21f872b0236043c1eb8a73025e02e653a8a192296410c53b8a6f0eee29a40378a6513fa28cc3e890070dae0e7c16381dd064640648018875138219e433b80b9127623bc42f853b007e3e4a097c7450e9601c4040914b087e046c539849320861cac3b8410f8e8a29cc3a2874b00e2020421f872b0926046c08786f91c7e1a7c0cd812f05cb0e4c82284b8825f1cac3a584932296410c3b8410fa296043c637411b87f625cc2ca833f17aa2162087ca7714ea492422e914b208601bc8e188230dbe43844dd8777023502060408379025e0e8c038880910a21d2c50c8a7524921cac249810f1a960c84532806f09c229ac66989b705ca068434f83d719c6299c7048059071617ec21f83b3007200d43d084cc8767080466b84ab10960ecc23e84ed82b204f2255c71d09550e8e1bc812f01021d2c2498851021e01c421f81110e8a1cac37c8cd31a96299453a8a6b0dd2394c1d1437981020de434a851309d90e8e5358a730df20e8c53745138a46144a1d1c01b00de29a450c8a6513fa28cc5318d2f101e0c8c0ee87fd0a02270480183a30d4e24ec33c867705760f847508b028dd329d4355cd4b14d601bc5348a191a5e2e6415a44ed86f2043c42884930e961d146a586f9043d0de60978081021e01bc428807109261d2c395837909da1a7c1eb83f10a2629a453281ef14d51a4e55286d7140507be53a8a6703de34ba30eca7514ce203c3038f0a8a2714945778f0f1eb113b6249874f087e1d1434c81cb190e0ebc3cf842316863f9423543af800e002c787803b166a1e9a1bcc74500e20204097880914e60c843a5849310a2043c6a5806f0e9a1cac4338259000e002c6438f0f049629a41bc80e70dd22d0a1bcca6f14ea28644fe8a3314c6335c3fe8d2f101e0b1c162856d1376400c355808520b5096637a83cf1c7d04be0388259025e164405d412f84b204ba14bcad715722b1455582df1511087e10f8a6684b3043c2c686f90ade1d2c24988511a9601bc038872b190e38fc1eb8a650a6624ec5348a6b138234bc53a40818926043c038808104b21be42c68c871c7e0fc40068055100a3cb212cc071045e04be087885109261d2c3a2822c81031d2c2498851021e1d14040812f1f8e08b2097c85101021d14249801714ce29cc0978a6f14d2277c53589fd06f2298a097c493021e0204643812f0df22144038874f0e8a38fc14b80390f3e367412c884b0e52233c7f28472825f1be4040810f10a201c424987450752321c71f8297191242c2040c10f10a201c4249843f0e961d141178aef1f8e1be404083a9209502062928081002e17ec395838b06fe00dc905847507ae352c53a806f0f66270449d8512821f1464097885100e2124c21f874b0e8a1cac09a83af0b2e147c28e853d001a1874400800d10a201c4249843f0e9a1d2c3a2872b0d3e0ca453381a10336043c276461d94ce29cc3f384ec875f1d14428874b025e04d40388493087e1cac28f851d001a0ebc34985410a8a202419a8a6714e613b43f3861d0ec30ea46d6461d87163c0430e83b106fd1876425831f212a139c6df43af825e04d400d8851087e0ebc03b83350c390ebe28e851f025e1d343a28851026a145c0388493087e1d2c39583af0a3a10cc28f800d14ce)))) (q (q (ReplayFast.packedGroup 6 0x8341018a750c522a742e281751575080e2b38d6f0b162144101879d0f361aec14a803a8c5326dc6b7885504121b3419d8a7314da299407f822d0e6a01bc65c89c112f224ec0378a6307ca3a24606853a84072bbc12b82031b59083610480ff136e35bc366885514e6214431491f720862b945688ad90b8a2aec33685cd1e8508264db8d6f0d9a215419d8a7310a2292c12982090e0a18a44fb914b0d5a0b3c5088ae515a22a2c56c873504192846104885523ed27de3dd8aee8413214453b89b71ade1bbc00d856710a2162c42a8253149601bc366833b14e629b453189fd146629d4532873507ca284449d88ef041227dc70c4a1194ea01bc4e088210a4208b2104ca6507ca01bc4bc893b11de3a24104830d13ef021429080dd045a3102095c12b00a512be3bd84ae93eb08ec38b8a7093bb0b8451949c9855e47224dbc64d0495124608284909313268c761805121523ca24bed223155125ee2538975007200d40fa8711092a0f2c71f49759c4a129a4adc5cd18c1252e8b9894080b725e449d86890a72016c338494191fe292a492c6ef172523fe41a8a191bd20002343ce9b1e0a3c9c12b8687218a00ec8748d0691f7171c7a5870f2005057661d8ac9225a2a04568815d157923865198597066a3e144048ccb109e215c61d86cd14c629bc5388a6b14ee16163c085851d7923562e68002865b0cb42064151835e24bc0a8456b8ad6335a05bc32f016d233e6238bc691972bac577415d8b0a2a8a029c05302ba001a029c05302ba002245cc8ff062d22c619a841a915315f465948a5851a325a450c6e50b2a0fec2388475084a206234ccc771ef118b62cb862c887b164c17981c90d3241242a54281978a1a720bfc32f133203542cb8079057e10f400d80dd05022ca4635809d005605fc42a9156913b0a6c483488f865e0c5c5aa8163205d220e19781f7062e2d54438c1630155072e0cc81ca90df1b947c840a58b220292418c57313290b7e2e182de90371be43ae4819a4161d72409c5c7101b181c63e8eda8ff70ccc30041918c16170c3678561139e24ec0c885328fe70b1c22047ef8c0e17341348d3c8fcf37fc08447d18b2e202239cc6db0e7206b474447c18b1a2e0400b86ed084e11c428c886e8c632084252906e8a0b0fac69f8504895b12b48374543978a150a2c4c631013e16223dbc6171ea5000e5b3800317e91ece33e8716817f02fc29b47a790163b622eac7f70ba9136673584d8808f1fbc02347959fe2289a3c9d101166d1cc661c87308f1f18445e64785903e3fa2052c567014915a63fc85688ee31fdc5b043038ffa0c0a3a7c7eb0f6d1bd60378cb0848f424412346e986023f22220c7f308811b7e3ff8fee8d5702f445c42599e0a0962315c54d0c550fa63fd83e8899719b426546a9906a3e82347c6750d1d1a9e03789248d2b1fac6fd463f8ff21aa231ec06f2341143e3f7850e8c4f0c043ca461382c233e22fac7f90f8117a603791688b1f01bc76945618fea20c208cc00b02310e6616783988a4b1ff4591451f8fee39f2289c7f71aa113862908be889bb1fbc66a42418fd60902266c7ff0c2512ae3f58f488897040422544398d9e46b21bfc5711a8d0d6e3fb8ebe86ab22043c242e58a364482085c7990e4103ee9948b1a801b03ec00640f581ea0032080c1010019015e02b800c80a30144006404f809e003202ac055001900f601e800c8013002408540ad801202b2003c007021502ae00380aa815f001c057429793c6279c5fc89f2845b1f4453441498a321494577852302920c6c18c8d7903d24ce45ab8cd7045a3b0c12d801b10a21e3a12dc4230b1e15b2119c43f1c4508b669c822e845301c471141498ac22bbc28c80a11f8625c4117412fa2920ee415784cc823715b431f863d0999025e01c80350c860d52038c4930e961d14395870700e2020409a811b012e087c53a86fb025e29cc432806f14ee29bc3bb8a3314d2299c3e88619203104be0978599024228645328a771466277c5348a670fa221da097d0430df604bc090856f02922a6454a906d151d05260a4822914e627d44f089ed132a279a114c149222601bc53485cd045a208451789c1127608a2116c5cd0c323e2c7b080671d3220e20a4ca1f153e2ab44f280671f1504be821812f153a2a5454689e314f215ec12d412f9e3205240978a9f13ca3e2c0338a1e82932b6455d8aad0b9a052210fc72b0e8a1d2c2498071010204d4383811b10a2025a0a4ca2f14922a2c4fa8229082224dc5d88cfc812f025c534880f14e9025e5328d4b00de025c07e8821138224ec0a48263043d052603791070a6e2cc41b58e4f13ca0dac727860713cd03f655c8ac50c0e2aaa04bcd4b00de131c5398d4b138224ec07e8097145a0a5c131879281fb27144b589c1176a440407e8fc71bba313453d87fb150503f64e0893b1cf6423a04bc9c1176a24ec5398d4b00de08b407e8537012e288c6ee806704c627a204bc06f01fa0c044e2896b0ca613e44e0893b0a6627144b584a50caa14dc4dd88fd176a29a45338f0b0b52358476283bf1c8212140a48097114224b2116c9c1176a08b4131912882371d2c53a80810df63274395874b092601c409a86ab010204d4249843f0e961d1439588510b16410c0908a7722962bbc53a823304ae0b9408d4233a086452c22e811a82f7) (q (ReplayFast.packedGroup 6 0x293e391872709d2125a524c93f145d28f677a883894770d74371834705561b12517d0c506b926064a58a768c9700e401a864a85c3311c29241d794ee0b84296898103ae29dc53982e10a5a01bc4c08fc70b3a1be413186a30906084c12d8a6901fe2502351c00f0411075e037859d086e075c55c87f9001e03fc2418ec9232d0b8653a88590b3a29942958cc512e60cf42ce8a731f8e28cc1fd852b14ee1be409387f9145e415c525875d1c7e1a7c28c85eb03360b841a386e30d4629ba517c52b1431279e1638e16930314b40378a7714e629c453a85cd18fe26ec5af851f13023f1c539859d1d92080a4c0c59d0df2084c12d8a6692c301fc534896112ff3f1c531496194d629dc4b0892114c525863058205134a273c4c28cdf14dd24862ce86f90b8629dc30582db040a14b4037807f05a2049c109832104b6342c00088391496273c4e68c871276242c71f85a907ae338c4908a3884b7109c3a1865f018e0e4412d492181c61be41638a67084e15a457786c707263d9a349c6932331246619c8d7e91a3005c26f47a9811a022457a4449890618ba168c97f03df07bc1468a6683df3a0453b81ef0892260448c85c514661db448c89810892248440f81ef0f520ce44b0833d01e629cc53584370d4a049c4688579248629a41688a7092c301bc3b9917291a31ffc4f789e713b21cbc30388fa8f53260422489991232260422481ef0b8a03cc4908a6b086e1a94093924314d229c44b08a328b8b234463d41ef9242490c53589191d0229cc4c0828d089224844fe81270b8a29c43b687a914ee01bc40f80f314d2300c2c788b10c5229944e089c513be441c0f7893b176a25ac1eb85371ff2195427980b3209a101c2aa47a9903e26643b9832f10b241c45368a1901e61ea45348b27138634ba2e2ce810736248422489811232049c5348a3314e2207c21b86a50eda171c51787732232171453689df0fd215e41684a2f886e1a944b0c06f12c2299247dc2c711f525862b882d08ee71dcc8124921924229d23b9c3fb1e0a066434f45b194f62aac5468cb3154511261468a670eda29cc4c085b108922134079877285a3181c3ff8d2f11f63d2c4e082d305a22ed46e985528ee729c45348a6b14c629d46018a330c5215dc43587ff12ce25945da89bd0aa632f42038e0714d91a664ef869902a5143e55187f1143d11262d8884d051a11242d880f314e629ac6a5806f14e2299c5318a750c52312c6318c7e8893298c535876d123226042d8884d0d4e24944ef8a7313fa1b8453887730eea16c407989810eda049c224850f12c1285e3978d2c8d4f0cd43e8455f8d3e066471f428d930224643b6828d0d86157c404428d930229cc48c876d024e29c43ba8773051a24842d880f310a214640378d4b15de1b1408f81eb033202ec7478f4d17ba143c35384c79276270426349219d020cda146ce81066e3a0453b876d1302047c19e833b14e22464539812701e6214453589fd12421b1428c828c942724dc5d88e568417016410542bb8dc20aec39e8c1a92333a0448c41258b860492508c7a914e1246653b884d123127de5438ad507d22aa248cc9191d020e6a39cc58107ca1fa480d85df0bc227dc4e0897900b61ce443d49f78fee1fa434a8e61110e016c70186231a2d246648c897f90a216c248cca7113021b94377897f024e29cc48c8a6b12c327f4490cc0314da29d45318a190cde258248cc9810dca25fc37786cd0ee61dd4535850f93fa3d3453a8ed500361a945368a6914c619bc2878d3d0a0229944e089c5091624844b589df10d63944725860d1231122e19d85971652122a4c0c98114e525fe5398a710dda25fa4b4c0a11c7a3cb412b90c504b642fc27387288b771b942dd48e78dca1a6a430c05906ce40ea3c7c57b1ee11aee3de87c504ca0a3c43046298c0e184447345618ac2311468944df87f61be42ca847508e2137c40c4621882215ec6d4461d96c628cc4e78de914ce29dc16d861d14d2186440a835b1ae6363c3b6839300e629d43c78a6b10ae384464a8dad119a05340fd461d94ce29dc30e8611203a0c3230ec9cf1b720794525430d9bd2299c53b8a730c2218843118a6b10aa29d40f28a4b061a27044e78ea5110e1a5472e430d8c2229ac186832f10ca0b92186cbb511de184453581e5149628cc30e88090b32166c53189df19fa023c2038f3b06191876190833b0bc70e644ef45c594da29d453980f314d234f44dd88fd138225e440786ed0fd2047c53386070c3a16a423b80e30d8a1b0c212848314da36bc4fe8a7514324a1453882790e5226bc6f0893f166a0d7a2c5ce3f0d3e1a6c0cc87c7192d112653580f314d229cc280858313fa004405884370036381c2038449124625a40a98a6701760c4e372851921010a564278a7284670b3c0ee863e841b171c9404175965e149206bc519136e162c42a833b14e621440ba910320fa4d4400d800f01ae083453a820900e2148c57781c105ee455c61f420d867602845bc8fb3229235ea06bd07d001e162c8818d6f0d9a215419d8a7310a208340508b79074e3ecc06b8f2d0726001c0ce836306ce08cc5728ad700ba2b72119ca7721fe01bc8ed822d12a50836007820d041229d2106caef0382095c2f18da504661eba104c06f045a080e1898a6e82eb01bc4db8d6f0d9a2154428820901fe) (ReplayFast.packedGroup 6 0x5c53b81271d0204ec0078a1914ea0c045398a7114d229942e6806f0e5e31fc4e089bb130a2d7c4fe8a6f0fea1b5c3c1803281f3075c07a801701221be40378a7701f20c4407f8177027e28ac50e8a1f144240ac514851f037f2ef4803417795722b8454d8aab13e62b7428f8575139e24ec5da889120e6144c6a583d7080e33ba09fca6714e608b45348a6513be29c461a8b1f0a3d03e607a81d701221be407c800f01fe124c1c5810917a23b2c58d896f037e37fc1fc8723005616f42d9879d027a21640bb863281f303d40378a771282024482180f90602075c07a83290df229dc64381ab1c7e1cac038843f07ae0fc4006803d00aa234c319813f074e0d941af871d06ce04cc7038169080e181410187df0fee37ac5558a1f21962792101c32900de29941018a2d13b2287c51085750b9a30da101c06f040620e414d8209104627045da825b13ca27c42ae877d1991096e49d806705c6370429d4209955627cc2ba8bb305d9080e03789cf139a26f4411829715360b8c55540f981ea075c048833f1e6e216207ac1d7002e024437c8a7704ea03d474080f9001e03fc09d81c9949634344e78bb5001e0c3489440f981ea1be4048827503ae005c03780f90276080c0e48a750d462ada101ca7504122a620e4ca750b9a080c539413b8df21d0a07cca771dea03d453b809103ae1be413a8d0b053103d604888590df2024413a825b03ae005c53b8599083e03d40e08eab0c6600dc07c86c71c0e0a74330856d03a61db404286e9146503e637c81c10d3a03e42138c8681eb1be40488275083e117452581d7002e1664229825b1e6e29dc58d870b080e1084213842501ce342c09d82f305fa11340e4802b01ea00ec3ce814d192e1c8c0e9872b14ce29d4116845d020a01bc5328cb9138226ec47787710c4e15d44ed42f385e6423421f869c889b005c22984948277342c0378a7706ce0bbc09d869f0d3a1134395843f02661e343028e9f0d923a7454d85751555125617e81c91bfe00ac2d686670cd204f220fc6f903ae005c2cc8453012209d412d8a7701fe3c8c38d870b15de10840288057083d114e28683f908e9107e685904306820b6c0378f2317ca28ec78a835f005607ec1c9871f022240943b3813d0eda1c742e0883b17a2273c1eb893b083e23cc4a9873b20dd107e0378a9b155627cc2ba853284eb3d545d2425b81021be434e869b0392070413a83f900560fc409c825b1e460ac6006835e84b7075c0828091001e410c53b825b149509d60078dbf1945096e22e823393fa28cc5378e0b0465075e46e809103ae1be412d885904ea142c1c88509084a1e6c278427584b63f1c048827503ae1be41588c970abe01bc53b894101fe321c6df8b6f03f50ac612d86f91f8e02440eb827510b20a74210859d00de1e7401d8179062203fc1584311928229da158cc8700a238fc04c845301b10a7638586c71c0e12545d09141190d09d60eb86f910b2047c21385890f36430a12dc09103ae073637c8081001e06ae34e869b12de0fe41f88a4e81231be40378a77039a09d442a82b114f202440d58fc704b6286414e8a0b0a9e27e44f38a0c853b29cc21b8a6512c229c212dcd390df2096a0d5cd390b1a1be453c8e81024e215400b833f18aa29ac14e8a99152e280454a81ab130a0c4214ec9fd0df2215453c81271d02163469c801718aa29ac19f829d127626141f78a73211e0c463fa86750dae1abc2038e770ada11cc6e5831109e6141c589835d12de1a74395898d17850a764e78a6f0fea20e43058ab50357273c14e8a68812329dc37c81cd04ea29e4740812710aa1a0421b806f1b6a24848838329083e29345578a07152227a45508a2316620d6c5e985cb0b9e1fdc4e780891276238c5da81ab01220bb2490c27510aa1be40e68a79086e24845458a6514e6170c5028ab512c22882545ca8b14e5248642a86f9039a09d453c8a7714e63a0421b8921151729945608a0712c2288a53cc9330e9625bc34d90510e4d24867e38d0b14e6167413a88551b6a073437c806f14ee38444e789d312762ed44c2896b14ca14a450f8a9f14062484349452999c615c41eb86531c6e154a036c9d312d6273c5da893b19c615c477083bf1d4201b46fb441f9b6a005c20f8aaf152227a45508a2306b62c7c61a441f9bd220e458f910700de20e44e789d3176a25ac53386530aa613cc203846f07ae14cc53242b180de073452586f904ea297c158801710aa29dc00987f5083e3154537441f80de23fa158ca770562215400942b19f8e1be48ac8d0b04b62f2a13ac1cd00de29dc07f85211281073637c8073039a086403f41cd8df24214830838705623064039869f07e2117417e908d00b20f5c53b8a5f1d02237400b8855190e315413a81cd05210ac637c908520c2009c46e8017038214a442a8ce105622e941978f691e5a163481742b190aa1be40398a5f11ba005c20f82b114ed107e2c6841f191514a603986f9210a297c0e09061070e2374846903b038229dc039885515de0ac622e85291b6a342c89b82b094bf24cc3a58a5d9bfe1a6c6df83f907e200e47588a4e94b71be442c874b0eb9296669e8ae713810886372822091ab23544a2486197f221845fa4a5580b240ea524c51d1e0a095c5278e231491262619788831311294e0af800694a33c1412b8b111ea1))) (q (q (ReplayFast.packedGroup 6 0x1eec366885510a6224453987d10dc22286037859710a60fec26f80cf0a9633c49928f04912335c444887ba8dbb228436e89aa9143283c3698ad4912301bc4298a6d1122165453186db14e52246366885316c632123ddca750f76494a438cf050a3207dc6d046f78dee3c123ddc7bb07ba46ca3f2c0cf002d1eee53a87bb0fca20de53986e194c61b844fe47e594ea1fb43dd87df9432020c53789fd0db2298a3edc8a11a8a005c26a80cf0a951eee3f686cd0f751f3e3f687bb8f3a2862195c32b18d91bde0f58d1889ab1d7482484d51dc5151e0e38f1d06722dac2a382fa83c71f643eb87d31ab6078c358432b8dee0cac82e479d80de0fec3c7c06f0f1b3c140e0869e8f1337fc35047838a8601ba1a9c03b074e0d4a374d1df1041156616391e683531fd418d831903a61ba2074c91b122e10e40d4802301d2217a181c3030ab11dce4b58528888729a44a18bb514de29ac22187428cd3171c53784431431179604785791ac22ed43a144438fda0b1c70b808f0af23de42218bd3128a19b43bb89bd12161872221cdd9125e22cc1d0894512ca27347bc8668849329dc6da8e2d139e2ed45338773010a01bc45989d312d629cc1248e21242e37742a984430b8621ac14e8a1b139e24ec6e88df688872acc2218a7c8493092401985e514d91dce2ab8a6b0ae22992124c33d04911dc6429881f15aa19b438f476791b62a521cdc39b15491ba61c986e88d47406c564421d81f22b2208ec1dd00220c9c49d88c9130a086c10e81e104ca256a05fc327133e27044e78419104a2bec351811d00ca02fa3a1c9551382273c2d485a71b063ffa1f6c6d907d91c7e5668853159d1c6e539886714de1ddc5338a6913fa298c532861903ba10442b98bec8de3287c51089d90f1e286a05ac0b51cad0fb620881dd011e15ec1938cfd07da25343f288de817b282c05e8a088dd347947c14031993618640188ab68d9729ac3148a66832315c40c846c98de61d645bd44b59e4e12d40fa46bb863621c418b46af8e52139c69846a3904a09041bb46698536340c66c40f98b9a202c39a8f0b104226ec5af88fd185e03e42d446678de2198621388ca86630cc43dd463b812a0ce40a441c59d760714678461d901e171c69788250b4e16a413784a3022e3c22304c32f131201347964607951a170c55042a7a2920ee415782a68b7b3a840498a128b5b20dc53a43d18d864c1c1e889ae86a32bec1a888388aeb16b4523422d845a106e7fa8cb8879728f407f8290821721340798a75021629a2138c69f07962d22085c6ef01e621443cc89250d8a07ac577857501aa21346a5833d083638844278a7304e235ac36180e702161cac533806f080e203c41089c1138a2ed44b58a6b0b57181c4358f1b0aa509c671080f31a961e6436184070b5609c22dcc9230c7516ce0378553186e25145da8af9137a259c6258a7d1a7a2a02138ce211a9601bc55580fd148e2a6c3ff8271186d16ae2d58a9f101e16c22d5c0f31a961e6436184070b6616ac3148a6a8b5716ac2a945b38fb61ffc51b85ad9f9628fa2d5c949176a248c4b3863b171115d64268a7501e629a43cc89251466277c3778799109a1b140f58aef03a61b0c203885101e629ac5338c030c0e3de42ba8945176a28644de89671e3a22045398c4b1a7a298c536845704fd15d630385791a91153e3f485df1b91147e0e382f683733eac0dc8f048a1b006c245450b865e3c82284c6e70ee61f1c70e44f9909a00ca272c6e50d3913563b9879914b50866429884d043229e428d8033044108663a5869b126601cc10c90aa892b42f4365444d95de0f4c21784e504f2397a15ec69d03763c12072c2650d760af446c8927110e1214072860d0b55107e3368735114d105e1eb854a873719b4551438d9f1e07ea00ec26d118200721c4c2e314ee0e244de881f10a2352c63c438985c60e6a1b6c23b033a32641a5432585c626f4408836d0fda207c53b839b104a21447e0430d8ffa14940ee88bc85c70c94171830d0b262e144de87ed14e63e9c39a872b14da0e24190821314de1fd46bf800087131fb416d8b5103421a7428c86fb11fd0c9642b830d94d626f43f6836d0682230c534851b05c50bce1928e651b050bb62eb8c7885c70b8c41a89bd103e0b6c1a08d4d05da47fc1c442ed801e1a945c289bd06da1fb41a08a6d1c6a215c5398fa71a9e1cac53888e70d3a06846ff8cc7232a0c8479b42e394d229944de836d17f10076342801c853b13e4304865285333d94577429796ce3a9a13ac69b13961da212dc3c107d5082620b84d109aa169a101d17d1db907d60058a4e83af18fc519417782ee21620e6c59d0a5106ae3e7918282ef05dc01984830f82005c37682750b3229dc0d5876d1d021b140e680ff16360ed43c481f5212a18cc1c685bd0b7211d43348168839b29dc0bb803309061f0437682750b32073430e41ab82ee00cc24187c10dda09d468580f514ee06ac51e89cf039b2ed40e4ca671dae44a20d5ca7701fe07220bbc03324e904be7ca812f034500c664d8031187a186405e8ab881f31cd465c89bb16be270449d8839107a0a6c3be814b15e624a407c84a107be121207cc9c70a76010474a40f5a08603fc12940338df2075c07a80f91a720cfc0198565039904fe37c813b810206aa019c09101f203d40eb8d39067e) (ReplayFast.packedGroup 6 0x176e3f485da8fa705fc31747cf933a266c4de8b5f1cc62234443479d80e61a1c782875303ee1e5612b8f808ee724ec5da87728f0741bc41246e1867a1f42134c73504d232e2238c9cb0d3611d42388bf10ed111c634d847508e21d3471d40d18232071c48c8239003203447d4468f8df6042c15ec1350579190e7e3859102421464052461190ae00cc2a2c6f90b2a150628c8188853f02045244239838e1bec19c823504720a7c13f8eb718320b9a287c1d910a614640194503976a3a3224fc039006a190a181c7d90fc62d3c5d88302881f44f48ad8aa687d3103c34e438b8eee1b5481c4327864e1492174c72f0a1d06ee17489f6836b06e43174197958a1fa455e4087832e29d4043925281fb1f5c3ea8611236a4cd41f44087810e28cc3c18197037611dc037849f0a3203f40388f2720121c8490487271bfe067470286a107fa15142a0802b036a0e2c1b5831f1d263bf4055436b928e0fda0dac32f214903f6037849f0a32146c0da8783032e06ec37080fd06d6331419781c1214a0bdc03d85450d42427c78f84bd0d1e0cbc1c788591f6e0ea40ce85028d1f01bc03d800b037606d42198783032e1b8423b885114ee17fc1c7821103a6067428190c509e218145e745039abe2de21b5c6f300de215c24f8519036a1e0c0cb81bb0dc2213c1b5832f069903f64f98ad715122b74555928d157215ec3478a7710a203f442781ee893f3c1403740fd8fae27cc56b8a89155603f4788436b91221f5c53b836b0fda27cc56b8a89155645b487d8f1086d71f5c50d836b0f2906d60cb8a75036a494a20cd1711ed240ba0dac6f90f9d06261fd83c6810f021c6628188810f06d404382b98df21e72043c1b5010e0c043c181bb003231b44fe41b5a4a606260cb8a74810f0c043c181bb040a021c0828a6f10ae077442e8a6a810f065c53a8087040a0c043c181bb00de1f643eb87e914da01c440d85191055021e5398197050a065c53a88a10f06081400b89df0dc20b443eb8c4f130a267c20c898b11ea07743ec87d3064e1494184814f14e21cbc91687bd0572132444388bf1262132424f81dd0fae1b84627898b11ea1f643e983270612023c3f686811306263c03787d50e2e062404385030c9a1f9428c8a7a831306240da48a1837629ba3f2c4df00dd1eee12b8f048f07065c142806f043646ca389cb57108e2124278421b86761eea0cbc19704361bf6037824d10aa102e03c850d03af121c782419790a629cc42a81970376075c6b8839300de1f4c3ea80731496213453b927114de29b43bb81a303a6344c4c389d112b220e20ebc85514d61f4c10d884d14ee06ec53787770dc21f5c3ea883b139e261435881d3176a075c4608a6914ce277c2bc8f7917a622bc51943f7975e0ee20bac1751bdd09362ca83f68437065c6b841e38e5a2b2a0cbc853037611dc03787d51182213453b81d710aa36d40cb824d043641644e7898503c620b4888836d87f625cc37c83c70a9609cc3f241e38faa213453b819710a6075c0dd8477118201bc42a8db5049a41644e78985043620cc1b6880903c6022c26f88a1002d0db637c81bb22210936037874b1dca1c9c678824d1e09086e037859503c736d453b81bb03c5065e1b381d7109a11dc460806f10aa36d453b87830fb21f4c3ea882f032e1bec10d8d250e421c9c40183fd0eda08ec41c8b131e0a273452588f906da11741a5421b832e075c42688c110aa36d40dd88530df229dc0f1c7d5038b44cc82c4197905e11dc03781c50eba1f544268a7710a6075c46088551b6a06ec3e981971c59071690487271266230c7584197837644ca045c6fd0bf22ddc0e240878022077419386e10fb21f5c3e98b830436022c04388c7118a2d3c4759027189e078c389819708151e3e3eb8e1a83771e3c0dd86a51191232e54087f1143523266958e348fb70ea45b48b908f7701e48528f048f1f06ec372828503761bbc03786ed00361f643e987d500e6213442a848b14ee075c29e810508ba28cc4608db51b1e273c47783070cc63af229ec8831e09075e28c806e8377075c0dd8285a4a629d20ebc7db03ae01bc29e878e83af01bc3ed879d0a321eec04181bb08ee1f643ea8809174a0c847828da10f1e06640e983fd0a8a46ac17e82850ed242543b6879914ee11740eb4891958a1fb451145e38bc601ba388c039006a1c423edccc5037629d22f1c4a707f616543ed89728a1f14044d08c16837706ec03788550fa61f5478285190bc61a9c44181f71846143c3628407109a1db453b89591072273c5da8553112222f62bc89de91232af43f88a228bc701bc28c85e30b2a1bdc2cb81051b42074c42a8a6b1466217603785190a361f643e989df14d2303c53345e380de146c0dd8855109a202453b8959064235c4039833b149636f475e89cf11de178c519462d9562217451f41bb90a601bc3ec87d50f0623040dd83fb10e23c1428c853d1b421bdc0ce884d1012074c0cc8a7914ee0c8434e82d1105e12e40eb41bb8f0601bc34f851911223c1428e81bb0332384c4b9862d067d2246037885510a61a9c4388f4f11a11eee140806e8dc3224403786e104e61eec45e86e0918701bc3a58f271e09230628d806e917b01bc28c86cd10a629cc53186d50dee29ba453c1d319291b8603787bb10aa214c44886e1002e137c41b46e180de)) (q (ReplayFast.packedGroup 6 0x452c21b881f01ea175c3f58a4b017a27044dd89c516be23f44b58839107a0a6c53685a70b5229bc269814b0cda2bcc45988ad009203c400f8113099e195a05ec08114d606c40d580450a5a003c534881f01ea1fac5fc813b0f62452c53b8a6d14de02f450c833b199504ee29681ab001e29a45358a7717f20d9c40f80f50102175c3f586e900ca182c8a58829184e286441e8951072612e41af824f208e3aa2040c06514d606c40d580450dfe1ec453b852d001e29a4305914b103e03d42eb87eb02761c2450c8151184e324c41c883d134a1db41c98293010245dc466845b04aa0b020a8c52d0dfe29dc0078a690c16452c4b881510ee6299a0a8cc93107a26944a88393052638141f882ef00ae0d7a09dc0450dfe29dc296800f14d2182c8a585d70fd6167446e8a670ee604ea032ca6b036206ac02286ff0f6229dc296800f14d2182c032868102a235bc0b3813b827626920b3c60b0fd627344de890b146629bc50c89e70c390546519881f00ca06c453581ab008a1ec43848a770a5a003c534860b229603d40a88a4b1b1e117453782cf139e277c4fe88ef064d054630585d70fd60d040a889cd137a32e45fc89df139e24ec2bf8237095a14ca0a8c9a512a22bba032ca6d035629bc53581b10356054453b852d001e29a4305914b103e03d42eb87eb0cda059c16d8a3313be27f43a1857f0e8224ec2a78537008e019443f41678cda29ac0d5852d2296207c07a82ed1431054602286ff0f6229dc296800f14d2452c40f80f51ade29bc536866d0fd6286405e8bf905d6270205ec66d06e628cc4fe82c706460542022ca770a5a003c534860b2296207c07a85d70fd600cc0bb86ad202e0b1c02280b114e602f4191821d0eee07743c28167107218fc39e873b06ea274c1cf83a11bae36ac700421d8fd60872022c81f0d5a0b1c305914b0bae01141a1857f00ce393c2208cc31f1616dc49b8b670d0a09b41ba8b5f12ca101456641cd833a34c20d5c6ed036229ac53b881f0a5a03d42eb87eb035600cc1aa81cd0d96342c53387310ae21d3c07f8f61128a29a4134c8391a66144a0e6c6ed084e3b9c38586c70f8e2e820d5c6ed14d629dc3f5881f0356109c42c8521023e3964534876d23be085c51941ab8dda1a940d8843714d629dc40f852d01ea175c3f586cb1a1609a40d5817701fe299c5368a7314d215c469e873513823d2c50c837f039a3e2a134cd0b0d4a29dc40f852d01ea175c3f5835514ce29b4398857101fe29a43e68513080e39648ef86e91e9628647c589c1039b01840ca8dd2836306c41348edf105106c629682690886207c07a87eb0cce452c0e689cf14de28cc536866d03610736333914b14d629dc29681cd01fe29a430582690886207c94a881f0a5a03d48a58a6d14de19b47af82ed8bae277c3f98a32839b09a45358a77103e14b407a8a4b071227340e68ef11fc50736535826914ee0bb44e0893b0a5a0e244e68965128a0b6c38185d70fd61b2c6858d832632073451c42698886207c29680f514ee29ac76f85e5001e03fc52585210d96441c685826906aa2862134c5d7118a09a44ed8d9913d60b3c34189cc918b2aa451c8aa31b061cd464142698bae1fac4628a4504d228fa462cd8316b230c22f2c81f143221645358a7714d2182c76f8703103e14b407a85d70fd60d545b1914b0b1a277c51985e514cd110e13191190f621c245358a77103e14b407a85d70fd6277c5198a190afe1fe41aa800f012a1b2c2218a668e131a045358a77103e14b407a85d70fd620a42908a690c16277c15a8a330afe019c49b893b058e1fe47c58b5f11fa270422088390e121872414c2db14d6175c36584da880b0a6c202413f81e604fa16ec66d0e6a24dc49e893b134e2c9c4e08c2105ba20a2212c10b084908d639a87eb139e27344bc893b176a26f43448539046a1a523f2c4930fca465447348c3957e230653f8e21132a2a8245fc60b1902360a457c7fd112504c60988182914311740baca7114e628cc53789fd059e05d2436c66d10d91f363fb8945176a2d9c4e785330a6e0f7c3e64773939e1dcc4e945cf8eda1b0a11bc9cd1216273c49d85cf0a6e04542d442359d8a19c20e7cf4f001d05be199854d0d7608dc11a81cf16aa068c1c9816e899f133c44392b490bb233c70c45318b2a14c2415c1391a610db62ca836c8fcf16747b641e18ffa1b3c4c1899d172a078426592e4884b03cc3cc86c50d8610942108d310ed70a9452b44b78f82314c78b8c5484ef03cc25b8c1905f609dc09b83a91f6e2de40fe805323dd12de7d187e70346211c3948723096e1daa3f3c19903f909de0798c1905f604dc8ab9303071e3c7c3cf82771f761c9a24fc49f10950f361e6869a8fcb124c3f342798dca1e6486d8da31c0e325c6b580e70e4209e43949087207a426c0fd47e388ca152a2d1c72f101e26444e08d890b4620823ebc12d00a519fe10f869c863b2a8452c8aa8825740ec1d48b9102562de213fc1c70dde2d8c13f869f0a8e118c06841f18dde213c199908b03e2056c2e28bad003203244928847063917de81791ec84cf020c929826684fb021c13e448f891e42522f6ca7f195e2afa13dcde51b762982086c5f719e217b4589810d0cfd013e5558aa31552326c69e8cba801300240274237846a09ec11b47d5849e3aa223cc77f08f1) (ReplayFast.packedGroup 6 0x26ec47e85a90fd6269c02480bb0b4e27044bc83010a5a28641978ba50d9a03a42b88e21154a2a8c609831d0e6a3fac7178a03035a06941e080eb05b103a62eb8bf9138224ec3f5853700b206c417d40bb800603cc534880f01421b2c53585d7003e2fe44dd88fd0b52169c4e2896b13822ed449d82db14e631340a48bf314960ea405d80e882930e6c2b885531ff23ad46f3891481d3203c2eb8bf9137623f42d485a7138226144bc87eb06320c5c04281d3029215f42b8839b154a2a8c5f186911c5e29641e280e90411052640785d70fd62fe463289c1137627144bc893b176a261447e896b0a663a847538d610b4e16a414e84a507820e6c5528aa317c6050421c81de81770ccc0c740a18006213c0018149014202ec0798a6914d614b40b38c13031e0cbc7d881b1834206ae5398a6d14b229ba0c7c00301e629a45358a7314da29bc50c89fd035e29620b3c003017603cc534880f014a29aa0a4c0bb000603cc534880f14d6163408dc84f014b175c5398a6d1152298a050c52d014202941988aee8143000c4278a73066a37542c880a101763b7c0a4896919d6037422c811b108a15b20a4c003109e1b340798a69101e29ac2eb87eb05a230ec37491df1382270c43a8979130a32444c984f30f7e29b4345884f05a229bc4fe8a7118b2081c59e8a190d6611dc5bc84070e2502ee321801f000603cc5348a6b017634e4197833314e6277c50c813f219a29c449d89c1095502ee00180bb065e05220a5cbe714e5051e299821f1ec5007e427800394ee000c3fa8a6f003e4464375814b0aca051a0a8ca4b173628620a3c01f0296051c117414b9bd2000a0a3ca77003e446400187f5016e29ba081c83d10720e4c3b690211b5a1d14149872315e2015c12a80551b19000e88c801f0fd614b40018a69001e03fc1aa8a4b039e004a001d1190f6229ac53b881f0a5a03d42eb87eb0b42182c001834102062d7c47e883d10720a6c44685a70b52134c077834915e6269c38783c9090219e442f4103803e29ac40f852d01ea175c3f589371376209447483670205000e5358a770c16007c180881f0a5a03d42eb87eb008a24dc4dd882506ce000c50c8103865e0be402c85370ade15f47f08a62800729ac2eb8a770fd626ec65c881f0a5a03d4412826f12c624dc30591190f62007c86682b51aba0cd46658a630afa0f840018655139a051c6eb404596be23f441e8045107102f63058b5f11fa20f414d8fad0b52052c48340458536169c2d4814b09a6241a01ec9d312d6313453d806d1435007e00f8d0b007a371200fc52d14d600f453480ff1496003c53b881f01ea175c3f5801f06aa004c398924b2492364436589c11376254c7af88e311ee107426c8a18803f14b400f804514d600f4534811701fe003c3728a770bae1fac40f82d1017a06f422e88f2817b0544365852d003e0114535803d14d2045c16887eb001e1b9407f8a4b017a29dc2eb83d70206004c8e08c9d138226ec49d8b5f0a6a2bec86b89da820729ac53b81510c2a1b2c302852d003e011401e8a69022e0b4400786e5103e2ffc3f580ff149603d41ee87570b761c2c1ff8beb085a12742df810300760a1c0b38e8b15f628d452191c713f21f3c72441678c2e18542eb87eb139a26f465c88250bba09bc58441518a5a007c0228a6b007a29a408b87eb01fe29dc2eb8d8b04ba273208bc00f01fe1f9205ec56f1c42390c8818d6f002500f640f8859007a273c49d89cd008a007c53585d70fd6054437985d714ee1fac4de8f5d197100f65358a770c16011400f881f0bae1fac05e803d1ca614cc1eb81170526269208bca7722964a5201eca6b003e011405e8a770c161a0440f852d01ea175c3f586e5022e20e43b68e070d8a101c1388199007a1cac47383d702a3394c299403d94ee182c40f852d01ea0a6c41c883d0bae1fac6978f4b06fe27044dd89c509a623f44b585a90296221c579890d115a00f46c1813b0a7614dc1e084a10afa0faa09dc041022a03c201ec76d0d4a29dc305852d146a28e42be8c4d09f614cc5228481007a0f641aa870f10be063c50a4117808a1b945358a770c16007c2eb87eb0a5a1fe46858a350afa14cc1eb869b0e5634bc4e2896b189a29141aa93191ebe162a05eca770c16207c29680f50bae1fac49b893b11fa270465c882506ae09bc2d481170b4e128c41e88390536052c2698b08810328d426e8a3e80cb0b4463386e8808b007c5318a6d14d6175c00f808114d201944e0893b0a5a207c07a88a90afa30cc5358a770a5a007c0408a6901fe117440f80f5008a20f436582910bae01944dd88f71382238c525800f0fd628cc53986eb06aa49240098a1909b232744034081808a29dc40f852d01ea175c3f5860b14da298c2be84dd126e2d9c49d88fd12ca27042d4865519722094040814104de452c5a940818d4a29dc40f852d01ea175c69e8cbd1466182c3fc8d590902298c49b84dc808b175c4e689bd00ca011453440658fd6207c29680f5104a003c07f924906aa460a022c81f0a5a03d42eb8a770fd627344de86e90e0e209465c826f13a625ac48589cf1276182c2d385a90946045c02284dd14c501165408c4d1e11007e5358a770a5a06ac0078a690c160194040801f1b72299c53786ab14d9007e0408a6b036206ac02287b114ee14b40078a690c16))))) (q (q (q (ReplayFast.packedGroup 6 0x29ac3d8800301e629a440780970006028402080f3013e042c3cc90db0d861b141c880d909f6335c0a686ae81b3127c1c6409f800629ac0798a69101e175c04f8c9d0d960364533874f203d03663d880f0813f1ec4168800314d602840798a690fd614b404f80d91ade375445280e081b30104001852d093e04547038c97164a09c204fc00314d61ec405080f314d2203c2eb87eb0a5a1e8c3d288450076027c0b5815702aa03643658e2118ca19541b3896506be097206cc7b105a229ac050800301e629a42eb87eb0a5a16446b78dd50ada0c8406c827101c103660d0896f06ca054204fc0030f4a1e8c01d801b0a5a04ac2c88d6f013e036469d870c8257000c3d280410a5a04544ba833b069a07ec6d041158f6229ac00180f314d203c640780a48143010400180f30a5a211c05086ed023e3b7c074c6c5190e433a050c003109e29cc423804101e629a44078a6b0bae14b405080e9193a1b2c71086c3080e03c4533874f128a25942d540f18a5a388440f85750b621ffc2d940e98142000c42386c50006213c2968041108e028406282d114e603cc5348a6b0fd6433c1558b25190e3a3c070cbdd23be0b1453140c581e61b0c36290cf190e06742168dce8143000c42780f314d2203c53580978dca0292020c0030142212400180970142211449280970082159c29688b11c42000c42780a1108a1b2c19a80f314d2203c53585d70fd6006c10184eb09ce381c3618fd91002163c4e089c5127625ac29b865500b205ac07040a1812e010419a800301421e8c5ab82028143000c062909b012e422c53585d70fd6213c0f880a1138a25ac0208003109e29cc53580970ace1b2c2eb8c4d0762100c53140c59096000a020c097000601042b58003012e010407480c5109503a63d190c916ae42e2062c8a315dd02860798a69101e366c13c91828083025c00180f314d2203c53585d70fd601045fc882106ce1cac42780a11d0630640958eb11b361e6439140a18fd629ac2eb8003012e010442780f314d2203c410872b17f20d9c539817d11d234f4199820f14da25bc2724041938a25ac00180f314d229ac40f8a670082054c14a40418a5a000c04b80410d0229ac2eb89c512d6441c3658a6701e629a440789bb11fa169c32984c909e619543f589c1127614cc1e084a10a0a03143d887dd01d202ea020c003052a29ac2eb89c512d614b488386cb14ce194c2798655000603cc53487eb138224ec29b880f137623f42d481150b4e14cc1e084a107ae01045da8979012e140406287dd01e202cc53180a10aa903c64f589e10e6a1bb42e28c9f13ae3a8c34540c5927614cc1eb8bb51c82154c4f080a1880e1bb42e2904c812f0c0400180f314d2203c53585d70fd6028436580970ade063c0d2884f018a03c44e089c31376271449d8bb511fa25ac29b85a90caa299c539829d008205047208557199227b44f58735051503c60628003109e03cc534880f14d6175c3f59182818b025c40281a50142000c0798a690a5a03c47e1814717f20d9c17c80c51e5a3da42fb41478d02025c001884f01420694296859f086e063c2b786cb01e629a44078a6b0bae1fac4e089bb138a24ec47e896b0a6e14cc2d385a90caa299c53980e9008212841e08e41017637d433c89ec81e31a0404b88051002000c05081a50a5a167c21b818f0ade1b2c0798a6914d6175c3f5817d138203c449d814682fb03cc3f58bf911d20d9c1d4817d172103c640785d70fd614b44e089bb12762ed447e85370a6629bc1f785a70b52010425083c107d619d408a8df5121a22cc45582cb05aa276450f861b01e1069604b859d14c60284365800301e629a453581a5052a06c62eb87ab1899069604b859d01421b2c00180f314d2203c53585d70a5a207c1b3884f14e631344b389650dea242c02c85a92076038c5c89248831f028466040bb901e175c3f58bf918ca27044dd89c5127623f44b585370a66169c2d4829d094a313402083c102820fac6fa890d1156249c443813b090a1dd41218b3a812f028405d8cc1012d02ee00180a1003e1b2c0798a69101e29ac2eb8367017605249248a6d1722038c2d488fd14e626ec69e414986ce03cc53481b1183102ee1b380030d9603cc534880f14d6175c3f5814912ca29cc0748c4d126e23f42d480e3172202ec924414986ce03cc534880f137a242c41085a70b521cac23b80e3172249246cd8ba518321a5c3c440e986ce1b2c00180f314d229ac2eb87eb14e6313407490cd12fe277a074c0e90afe14dc52a8a1881d3063c2b8853700b240ec50d8fc713b1025e00f800301421b2c0798a69101e29ac2eb87eb17f227044dd89c512762ed447e896b0b5229cc626809701d2269c02481a5017605220d2c6810d96000c0798a6914d64334165818f0ae2354c1df84a51be903a604b8681003e000c05080f314d22fe44e2896b14d61b2c2eb8a73189a27045da893b0fd603a40a490cd02ce063e4f28fc714f5059e2b88553122a3fe20a4ca1f14361be429440e9800603cc5348a6b0bae0284365801f17f227144b58a73189a02ee197897114c5025e53585d701421b2c00f8003103e03cc5348bf914e627045da893b0fd602ec074931718760e6c1978ba5012e15c42ab853704ee021402c91bd044a30a2074c00301e629a440780a10d9629ac2eb801f17f2) (q (ReplayFast.packedGroup 6 0x87c04f869b06be0f3c0804097800601843d0879f00760eb429680f3002a321c02086cb14d229ac040809f09ae0d7404b87d4813f14b440785d70fd60d9c0628824812f04c48238169015a47b2040c52d000603cc00a8c87003e020c0208a6914d61674539833b1d92268c02c80810ae228e45528aa30736013a040c01500060d0436582db01e629a44078a6b0bae1fac296853712762704681858f17f2090483740618eda007c40f80150006010404191010d9603cc534880f0a5a17ec53585d70fd64c4c030859d11ba0cec76487630dd230ec8ef88090c0627048018f4b0d9a3ce449d898508ee466423284690ae213147918b2a80c3007c00a8003010603cc5348a6b0bae1fac2969107008e14dc02c806106720bec0d081c70355018600180f314d214b488387eb14d6175c00a80470a6e016429983d70082020c88086cb002e211c6938061190e33cc35c894512ca01a629691070ca6299c2798c2b0aa5018629691070082020c88086cb002a000c0798a69101e29ac2eb86f9100630ec3f08096808f14b43658041023100763f58a671466277c5388e0d1815005650c8003109e02840348015008e000c0798a6914d6020400e80b10b2229cc8818061013e02ee19189fc813f203c2eb87eb013e3574106824114c627f443e857d0a0222dc05d85330a6e0f64582818515dd02ee0ee82c7126e2d9c47589650a4a3e4c32d814f02e1027e163880f0bae1fac4e089c3127622cc64886770cf2298c4fe857d07c20aec5828536803b02040508069002a010400180f314d229ac20e8a33058e007404f89c0803b14b4721880f0bae1fac6ae882114c629cc4ef82b50e561cec28086d50882330c49e81a1003a248c77786a0810302840348015008e020c020800301e629a44078a6b0bae1fac69c832101020cfc1028a33058e027c4e08d5d1042277c2208cc314e61cec00e409f94d6175c2968650810303cc534880f14e6098c09f89dc80d3020c53787fd00c301045194015808200547e880a0802b020c5378a6b000603cc53480410106011c034801f14da203c2eb87eb0a5a19b404f80610e06163404082c7059a12fc5228a5905ba3d0c0d09319031a0cf400a811105ce3e6c30f4081800603cc534880f14d6175c3f58ffb2005018640785d70fd619b404089c11a7a291454382c700c1020649d88b3058e020204fc041000603cc5348a6b0bae1fac539866d101e1cd452c8559200501a6023854d0106010400180f314d229ac50a8a27262e2894027884f145501862be8892809f1ff440785d70fd634f445487350d9e29644e089c3137a400c7a1818b130a324414582d307be0f9c002885f099607844968af30ede18342428f4a808f020c020800301e629a44078a6b0bae1fac40f86cb2202027c0588069022a1ec4027857100c228545139317144a34f439a841f0d9e27044e189bb1e962ed4023828b06061344266888a80c315c440785d70fd601844e089bb138a24ec5da88fd12d614dc6a98ea11ac2169c2d48c4b0caa0efc05d814311662fcc6f6813a817715c42a98ea11bce059a030cd3d15920b7c030404fa20228e450f804f07362f62034ca6700d202860418a6e80d32864535809f0162010404191010d96000c0798a690142000c14a86810162000c0798a6914d601862b8880f0bae1fac0308b67137a242c14b8533120209042d383c11d5901862b8880f0bae1fac4a2896500c214dc49d89c11a06240477c40618ae2175c4b28655128a35840a18553082601a40308ef902e20dcc45a80bb0cf2216a050c5710fd63b6c16f88d4813318b45514097928a44a2041c083000603cc534880f14d6025c37586ed0149025e04180f1013214b404b86cb0082000c0798a69101e29ac2eb87eb01c203cc3cc80e901b1020e07880970082000c079852d0dca020c3cc827910920362041c0030dca028404180990a5a025c88386cb008203cc534880f14d6175c3f5810b07ae14cc08cc937176244a2085c81f0a5a175c3f581bd018a2082078c099012e1b2c0208a6b0bae03c426d808304fd03c6001810b013214b404b86cb008203cc534880f14d6175c3f580e18dd2031689589c08143026404b809f8d96010453585d709b5025e04b8a6b0006199c04f80f314d2203c08d409f812e1bbc33080970a5a046457740978006010404c8017013e03cc5348a6b109e025c16880e10dca03c204bc0030082026400b809f109e03cc534880f14d6025c00187990082026400b809f0a5a028427d86c31d72031486d40f18142000c079811501e21e6413c85630d85045614a800281e3000c0208099002e027c42782d101e629a453587eb14e21cbc531883705890286050842b085a000c07980f10f3234c4362819d15dd03c600180410132005c04f884f10120cfc0798a6914d60b4418980e1903e203c2eb87eb23be2f7437484c71386049464887968143010404c8809067e000c00b809f109e03cc534880f14d614b42fe87570149027e376858d084e213c64540998006027c241884f0132199c2d24099813e3b7c04f86cb14d6000c3768041084a120c05080f314d2203c2eb87eb0a5a03643d187a5007603c42fe842108960264924924b14ce26ec2b888fd18ca16a40b580e081e3000c29680f3190d0386071870c81b303cc24f86c5190e07ea04fc003052a) (ReplayFast.packedGroup 6 0x214453b8005002b199c8fb400d83fe08041f982ad1b59001640f852d000600144288a77001a35d42cc88510dda109c2b28c530a46197c19f8fdb018e3daa006c81f0a5a000c002800d0dda109c2b28c53171a1b1c19f879b0b123d6a006ca7314de000c4288b5a800b16644288b8110ae05da001c115001a007c00a8083000603cc534880f14d6001400e863b014900760068003003a0014535801f002a020c02080f314d2203c296881f014a087c0238aef0016070461f802722ae3acc19d82f6808f2bbc12b860f0e460ab4100401d800a29ac00f8083003a052c569401d803e0b440028a6b001a00540418041000603cc534880f0bae1fac39784ab1386324487e801d150622a41628ac9012a219a00eca6b000603cc53484ab13822614002800d0a9a005404180411e8e37bc00e8a81012a27fa002c00514d600342a6801f002a020c020800301e629a43f5858d170229bc51989fd003a1ff436b81dd14da237437c80171916011c20382d114e21adc4c285a2808f367c33f4005808e02c400680610b1a00545c0801714d6000c002854d003e020c02080f314d229bc519801d14da1be469c8c8b08462cd40358f2305de0fe434f406b8a5a0d7c823829880c3011c0588015000a000c535800d003e020c0798a69101e14b45378a63014a052c0d8836715de0a648238f50808f011c4ef404fa09e2bba023c015000a000c006854d003e020c02080f314d229ac5378a33003a29b446e85d914c6052c01381b115de0d9c69082570047294c1b1401d8cda013a002ca6b003e005416d800301e629a440785d70fd6292c002857d0afe007439a873d0e76277c011918311ba298a011c9c1137624ec47e85a70b522bfc077886910fe226c488806b04b614ea00ec00514d615fc4ef800301e629a4525880f14d6175c296858f137623f42d480ed01de2bfc4e2896b138632444e0893b0fd63d2c002857f0afa003400a82db1ade1b3402380610046007478986570f8a0a3c6aa40618fd6175c02384a109fe14ec43a87c500d60a3c44c888a808f13242698874804700540068d6f0d9a0cec00180f314d2203c535852d0b1e270c4c989c112760b6c04185d70fd6018429d806b112a226c44b888710d20adc1b78d1d004612bc541401d800a29ac00180f314d21fac4078f4b099213fc52585d70a5a163c4dd88fd0b5203b40778aff0afe007443d8dab124e19c47a183c1090a1dd46f8401d800603cc534880f14d614b42c789c112f21a0449d800d003e005416d80830bae1fac1b7801d112a01ac29d83c1035609940d38d1d10c60a344958707090900763388f430d160f040d3885a800b292c535800d003e005416d800301e629a440785d70fd614b400280b11ade00743668c4d0ca60a7427f80470b1e3d2c4e089c3137625e449d899311fa14dc29985a915fe0f0407780ed00d6018444a889b0ce2216c43481a70d15011e53585d7189a005419d873514c6008e5e58a6c800b292c535800d003e020c00180f314d2203c2eb87eb003a3134329829d09fe011c4e089c3137624ec4c988fd0a66169c2d48aff078203bc07680610e6a02041468707090a24b400280228103203c2eb89bb11fa16a407785a70fd6270449d853307822bfc04084fd10f619cc4938df10909020640785d7137623f42d480ef0b4e1fac4e0893b0a660f041b78005125a12141229034800b1a042eb880f137623f42d387eb138224ec29983c1000a069c0d5406187820fac6fa890d1226249c4438023090a1dd411f873d0f65011e53584ff09e6292c006801f002a020c020800301e629a440785d70fd629bc41085dd230639845198a630f721ed443e8095059e163437c8395002e04144fe8473080e0c3200ec80f0fd6259c4b2893b137a242c29988211b36460c2d383d70e5611dc3c4400d94ce14b404091070fd629ac00180f314d2203c0208083003e00345398a4b220200740238a6d012e1fbc167841f13d9011e00a83390102010404181c709ed00762968081220e011c535800301e629a40208083003e1b2c0068a7314964404030801d0df2087c52e867e8103011c3f58a6b000603cc534880f0082020c00a801f0d9644042eb833b0b3a2f2c8c18a67138227142b8893b176a25ac040404794d6020c00f86cb008e29ca030c80f0fd6025c03089ed0fde2b2204bc7eb147e1fbc4ed4061859e107c4f58a09046218b2006c01f14e60034365808314d6011e2eb8f3f14cd003600f801500060d0436582db008203cc534880f14d6175c3f5852d001a018446e9107008e14cc8938945176a26f44b38d030c6218f2030c01f05a2010404191010d96005400180f314d2203c53585d70fd61ba44e089c512762ed44c2896b14e601842ce833b1d921a4c2b880819ac214dc32a808500b205ac06d4061901e175c3f584510dd10036030801f002a000c02086cb01e629a453585d70fd614b4643800d0102441c04f80970a6e14cc02c83d705f23aa417e8f170052093c14187251fca039c2368634812f007c020800301e629a4535893712762ec44e080991a7a29ca006c52d000603cc00a8c8700c2207c02080830d9617ec5348a6b11ba1be410f8d6b013e45dc390802b079a3eec028800d006e09aa030c0150006010404186cb01e629a4535852d00c2321c3d0879f00760eb404b88dd0df2))) (q (ReplayFast.packedGroup 6 0x1400e8bdd0a5a003c02080150006007c02f4061837e35ca00fc01b065e214402d89890b36007a02fc015065e007440f852d0006214407a8a771d0220ec4e68f7d14e1016e1538b1b03ee068a020c031002a14b4001804100b6166c19d88090d9a017c0078b011466207c296800310a203d407f8a4b08ba299c685800514ee29b43f5873514c627f41f28573203600bc23c85e10bbe01841b7887b110e3404311823480c33a7c2188623035a2c2202fc05f14cd00fe01f830680bf29a42e6800310a2001440f852d01ea16b202dc041000621440188005103e14b407a8f1900b629a42e685ad0b61016e00188510062207c29680f50fd603fc22e805b0182124202dc52d01fe292c0028f190082000c4288d0b0062207c07a8a770fd629b44ef8a6314ce1cd436d83e5005e017c1e589cf139a016c4de869480bf00c4536800514c61b6c39a8a670a5a03fc525800f003a207c001885101ea29dc3b6877f00be1ce44fe405f8dde017c24783d0808300745394031803a29cc00a800500c20104372852d0eae2bbc533800310a201846858005002a010483e852d103e0074068810501ea29dc3f5803114d203fc08b8a4b08ba3a046868a33139e273416788ef137a22cc65b931f0d2a19f433d809310b500c60018061000a0054020907d1e321b940184041802a0014296801d01a2000c4288a77001e219c534804114e6035c38d8a35148220c451c4061800a0054296801d0006214453b806120fa29cc06b800f010229a2030c015065e207c296801d0006214403086e50366020c5348a670006214453b87f700d5020e197837080d7005419782130ade1b9440f852d0006214407a8a770b9a013c30c8f61128a20f472a8e5680c30074539852d001e29a400a832f000a3f0c001885114ee2bbc040404f802a2d9c4de886080830014020804786f2277a020c52d001e29a42e6881f002a001400e80d105b6000c42880f514ee1fac4fe89df14c628cc5378e0b14e6004408e80be8063000c4288d0b0a5a00540028757103e007406880f514ee17347b083cb0eda0b4464b81fb05560a94466845d0ea9007e0bc809d01bd005600e8015000a000c4288a770c9a14b440f801f006203fc125894a806300145318a690b9a007c0188015000a000c4288a770fd614b40208d150b0227644eb81b714e5010653485cd003e00c400a8005103e14b4001885101ea29dc02085cd144a32cc51540418fd614b440f85e7045a32cc4e089eb12762ff200fc01f002a000c4288a77103e3d3c8fb4031803e0054002881f0a5a000c42880f514ee166c42b8a7301ae00c40e7815b14d21cfc33285cd0ae626543514031800a000c42b80d714e600544288a77103e011c4a5401f8006215c50c8015000a207c296800310a229dc3f58a73003e166c06b8d0b009e03fc534822d008226ec19e8b5f160200c494a404f800a000c00a8a19003e035c2cd881f0a5a214407a8a77149626041c4833d139a2c046c7800f0061007e00188510a5a29cc53b841d009e003c07f8a4b19a611741c488ed139a01843fc830515f6007c82b4061947e276c39a80671c11013e002881f0a5a000c4288a770fd629a411685cd138224ec4ea401f8eda074c02f4015800a000c326824b003a013c00f8a69002a018453340158006214453b82a300290186041804f003e0014296806100d5020e002918f14cd01ae539800514d2000c4288a7714de2654531404f8006214402786e500d61bcc00f8a69000a29dc539808194c6299c4188a6e80d700144db8002809f0014001864d0496000c4328301003e29a4002885114ee013c42b8a731082298c4ef8a67017229ba027c01f0652286400188511bd229a42e6881f0a5a000c42880f514ee013c4ef8a670c3230d40228936809f0014296881f0682061a00fc0030a5a013c00f80ff1496214453b885722d50186372897a809f007c296800f0dca00140018851103e013c685885701ae0cfc0d9404f8a5a003c372800509c1007e00188570a5a03fc00192491496001408b800f10a229dc168801f139a2104148401f8fd614b440f89bd07123332002c81f0a5a000c42880f514ee1664002897110ae00cc609801f009e29a400780ff0a42292c6858061079627341c48a1880c31db47408de30926088c084404f903e000c2cc8851000a215c296801f0066304c5398a771dbe1be43f585a10b9a0054030924d197231fc395804f14e101863f5800310a2207c29680050df2166442b8033003e173476f8a1912e20c844e0893b11c6018416389df2646019c1d14061800621442cc800510ae14b40198c131465005650c89df0b9a299c43b8a32800b000c42b800300c221440028a4b14ee1fac035801500021fe43fa8a6f0dda159451940158006018440f8851002a29da035c0030a5a207c4288599003e2862030c81f0a5a000c4288599003e286440f852d000621442cc801f000a492452589811d92277c53982c900ce000c4288a77103e14b407a91f714da056c39a841d129d00160018851103e14b400288570b32007c53980478006214453b852d01fe29a42e6881f01ea1fac20d89bb16be23f453386190fee35cc1ad80650b4e16a41c9876d08ee038c390835f206621ca020c7eb14ce342c536861901f227f200fcb8102ed0016002801d90ae000a002c81f0006) (q (ReplayFast.packedGroup 6 0x3b34296806f14d220546da8e2102e62f4c3fb835b139e273411b897912762ed44858c49024a144c2e1803d249e13742d485a707be222450d40df80e6214c3728637012208bc643825881b315dc36a878e81af214c168812700fe20cc39589f50047008c1ae40d194da2d0453840cb8196213453b8853103e3b342d0807300fa14646da8eaf2226382c40a8839139e26142f685c901a22a044658a1b14f62a0c39b866d082a22cc0ca82cd10b5034640a8839139e26142f68a6f1072033e4e7850314cd032e4268a7710a6207c76685c10b42002403e85191d5e444c6da8e0b102a20e44e789d1130a32443cb85ec80fb3d3c3ce400990a629cc53b88150b42214c004807d0a32033203ec83307062c4c1c0885305a229dc40f8ecd00e6273c4e689d1018e26144c78c910a32041c71887bd1b6a3adc279807d01aa30ec8899131226a1c543f885b508ee0f5c262407d866629dc00c8f4f1eea444c03e9131226a20043f884170b69002642982d114ee205440f8ecd0b4201cc28c80cd139e27344e880c7130a263c6488e3100123d3c61d8bc30726032a004c81f1d9a14646da882f10a634141688a7700e603542cb8c3b222644c489a871717861fc42da823b074e0f5c1b1854b14a60022066c2d114ee0d6c53340cb93a2324416887bf0566273c4c2897914ee0064718827d018e3d3c1998c3b22621a2c0d092dd1e09031e4e88c91139e25e43cb843a80fb01f478240c58b862992021c31b1f2a3cb201fc043007d030e57782571c4502fe2fc810c817b34848f78161025a001a056c4ef175e191a052cf2307fa2f1435040a1945e027e3eb836480a70d741b2838300a5025e15482ad11a60d743eb831e810329940018a7480ef0fec6a286e700ee14242ca84d50a9501de13983fb1a8a1b9c34f8097039640941db875d0a7e0284040809f00ee48fc21f8b570c9d027e373875d04e60fec6a2869f012e072c812853f0142020404f8059076e25bc782801700fa3bac23a813706c6206442a83210e56240c53a40a187f61d643e480770a91020629f827307f61b9c04b875d014217c404040a18a7e09cc37383fb014211c400b80cf17950286373809704e61d74428897301420cfc06780cd0186191421f40a18a7e09cc1fd8d450dce1a7c04b81cb204a0edc28c851b1e0a1d743d688e504ea192c03e8453019617ca04fc6e71e0e22e204bc3fb0f1902563938723175e13a47ad4093802e1512041c81f1d9a214c26f4081867e2662035c80b12ce27044e78d030ca6208441287a7095241ba031cd090c86456202fc47b0b96169a027c00314ca3af40018a65103e00040208015109e11fc1908a6f14ee1fd440586ff0b2a10dc3d88a6b0a9a18a4027805f0ff60cd484989fd13be06242bc8a6d0cda1b4c0d7806b139e27344e9897911c626144de896b120a018c83b8f890bb624d2035c579060218a453787f5174e0a6c41e89070a3629a460187b7017a258a02fc001000629940208595002a213c5378a770fea29ac314804f1496202c3f68a33058e017c4cb806192a23c1202fc54d000629944278a77101629bc4e689bd136229b41b683970b821cac65c404f94ee202c40f87ed05b60d0400983250ff627346c740418082011c5344041809e29dc40580010006299402085871982299c365859713be15bc5318a6f14d60b6c76d88130cd246d45db8945176a05b419289cf1139013e427801480830054427804113fa298c00a87b114de000453587ed103e29dc405804714d2300c305804f0e0e007c53385771db6204c8da894512922ed40a289bd1216261c4b3820d104a187483b84f4809f00045358a6f13fa1b640018a6514e219d42c2404780063972020c00314ca247c0018a650002207c00a8701109e1fec5198a6f14ee1fd440586e113be29ac16d860b0cd23af200aca6f000229ac3f6881f14e6005453b80f314d2300c4078047008229b40d58d3d0cda1cd43678f43035e270c4dd89fd192223f40278a630a020b1460d83e307b633943bd877901c9013e534880f103e29ac60187ed182628cc16387fd2005011e0018a6514d616542c38a630d96111c5334041903e0004535801514ee03cc6018a6914e629bc0018a65003e1b2c533844714c60db41fd86f91036272c09a84c2803f000c7e94015903e000441a885880031fb416d881f10a229dc002859314de1fd400a885714e647dc09080011496146c534829f14e2007c0188519222100c62c9812110a225cc8498610803f1fd440f8987130a27442d186a8802b215c519801513fa0c8c53781dd058e214453b87f5000a202c3f682db103e47dc70580010c7e292c1c9851b14d2007c09a8f05005b095c690893f03e9005651982c7000a214453b87ed103e215c8fb8015123e007e5388a6f005a385a00ecb590a25005637d82bc800b2994001c0151b8a001400e8003002a035c0188a6d0b9a0074002881f0a5a000c42880f514c629cc0238cb2802b299c00e8a73002a01041978031003a0014001852d00be0e4c0d18319010a013c534800f01fe073c0fb8a6d003e298c5ee8a7113461cd42b9866f0415013e001885114ee1fdc00e80050fd6207c30c804f0ade15cc540873f01f2056c4ff404f8006214453b8e57009e251202fc03114da000c4288a770fee0104296873500c229a407f81cf0062) (ReplayFast.packedGroup 6 0x29ac532804900563abc429881f1d9a07bc0938073004a03fc534806f0b86012c4268a771b6a444c41c8a6f1716299c0c8806d007a00cc512404b805603fc42680df14ed00ae07f8049103e3b34429802514d2012c0158057190e014c04b87e7109a29dc6da801714d6299470580e6812f207c766885301fe29a4710809d07260ea404b8a771b6a017c00e8e85223902764298025103e3b3403980ff109a29dc6da9113013a028c18b83351d0a048a051c0250cba07f204eca6900be20547108bd3107202144e78319063e2ed419a81d325ee048c2b08a6e80a703fc0248c8700ae012c42980250eda01a40fe8053012e0c7c18b8335109a01545d7902e812f207c7668e2110a603fc534806f07260ea453b8db5107e017c4e7801d176a447497b8ddd242e0644537405381fe014c034c3a5012d014e012802b0fce005c024881f1d9a441c3b680ff190e015c0398a6900de07f40298393074e0ea467a803b14ee36d4271883f08de273c1eb893b0bd23b445324053863e009401587e7002e015c0248e9323de014c02a83cf100a0f1a02bc02b009603fc024881f1d9a29a46438057109a29dc320881500d222c4883809d0eda03c440f8ecd005603fc0248c8700ae2134320804b14ee01a4458809d0f36009400b885306320c7c36088051b95027680986c317ae1084080805506be05a41c1818280d3207c7668e2101fe321c0398853004a29a441a8db50c82017c04e80a31f4a01a419a80c5137101a60348318814738cc535409d8fee20544b38963176a2d7c134405f95522a845518a8d0c0e29ec25d84dc80af03fc024802b103e3b345348393074e0e941d4852f0c6629dc3cd8e210d86101c533801d803a35ca015c04b0092017c01286ed003603fc643881f1d9a01cc4298a69109a200c4008a771b6a190440a806906360c6435e86bf07260e9c5c3891d03aa32d476581811ae62734485805715fa358c0154057804e0e0c28b84f108ee0f542d380570b8204f2034ce2100aa0f4c1ea8069013a125485e83150e42080c3a8919a80d3021440a8cb51d2640bc5e981630eda0d7c58a872080bf009407f8049190e017c4018f2c80bf03fc0248c8700be200c029c02501fe014c18b825503f9017e07f8a69109a29dc40a8049103e3b34042885300960e4c8aa89cf14e62ed402f80688137170c53540719c462c541b14069957e499454a405f80de29945368a67032229aa025c04900e6009407f8c8714f21d2c40186e516ea0c6c02a83d5079e3492024c84d009201cc287822e8093153440f8ecd10a6009407f8a6900de01a421b80e50096049c0f78c3b109a29dc535860b15de061453285c314de1fd441c89cf139a2614459890b0b52169c0248a6d0dba2e5426883c525c9012e034858d01ca207c766807310a6009407f804b10a6030c5778f9f218a025c42687ae80971d4c58a81d115de148c12b92d91a4243141078315084615b405686ae804b03fc19981070102207c42980731d9a012c7a7884d00be03d4400807103b23f9c64e801901363ba441980251a223dd204dc3811d6e3dd2038c0811e9e03fc426805f01ea200404d80c90146321c0388d1f00a9028e040809b1dbe03247498085103e3b340258f4f01fe213402f80f5100215bc532807310a6041c1998a6900de03e41c98f9d1aca0d7c1618f7516262c54231846701c22d9401d848d014503e653b881522aa26a44e789d315522a84552896b01d10326040809b1dbe207c766804b1e9e213407f8db500be03d4400856f14d2299453b881500e6214c083833300de30a418c81d307260e9c8aa81db0302273c4e6893b130a242c08780c901c22bf458a80f90a6e16a402c80e3027903e653485c31f4a344c56140e190660e045898eb71eea141c244846316c9026e040881f1d9a012c7a7884d01fe36d402f80f51002299453b807310a6041c199859f01360c6407080c980e2459c34d409b819242cc0f483151aca0b0c7ba8071013503d6040881f1d9a3d3c4268a6501fe29dc429833314d235fc4048c130d9a01a48898db51c42038404280f511862b0a07ac81f1d9a214c53485c3077603d41c9831703a603e43b881bb155103e62e1881517161ddc5e98a7a81eb170c40a91551352274c5548f4114f503867108a69102a0ccc614831903a60e4c8aa89cf176a4bdc6ee85c314e63e341dd406980e608ba02fc06f14d229dc40a881f10a601cc76685ff01c21a0409081d90df615bc6438db50c82444c82c805f14ca274c4b589cd1216273c5da893b0ade041c53488150b8629cc2d485a70a66194c01e80e308ee0f5c2798edf06a601a422b84f080bf20544299059139a242c4e78bb51276207c766806f1586288c55f8ac1152223045508d3700be10dc76f85531a1e0b2c2f484131be9038640f8ecd14d601bc5328a7714d2182c42982d100e6205453787f51072273c4e9896b14e603a411780e081d329dc3fa85c30c160ccc76f8c130e06314c2b7865514ce39040c889ea81bf000c53a885305a23b34534852d102a037c45886ed01ca36d488380e90666425c078c08517a6299a074c00314ea214c1688ecd002e29ac073ca670b8614b4883806f0fee0d6c4e789d312762ed44b5853307ae01a2072c6ed0ac9037e296800314ea037c42982d11d9a2bda070c00314ea214c16880730682)))) (q (q (ReplayFast.packedGroup 6 0x27044dd898511fa17b473a85a8806b146c5348a75101e3c142ca853f100a0a1424382fb10462f740d089c112f229bc1448a6c800f009c7828d2106f6015c28c8a750d96146c534880f23de04b4003803701c614740048f27014a11dc2d78955176a00d42b785950b2e14fc4028801085e121c17d8f7b0d8e18ac5334035804e3c148f780e30a3629a440780570a321b2c79384770b5e235c4e28955130a2ed4690812d000e00dc6df8053014a00d4015876d0012152c178807905ea202496c87cb0d7a08045c085ed12fa34f404c4057804e3c148f7851b1a4204b4003815500a602f42c988550cd600b479184bd09623c9a016d1ef1a4204b401640318612198c533402b804e3042014c8bb0aad009e782802906b2146c28e8a53004e293c0af8009004a34c43578139109e213403e402987260024519851b14d200ac78282571ea21464029805703ea3c9c7cf91531c4600a425984b10eda42fc01d8b3502b224fc53b8d0b0062214c40a8db5194e1ebc42188e7139e23bc038809d03a6286416380bb060901c628c800b167e07ac377842f1aae4b642ca822a80af3c147a88b150e560d9c28c8257001600ac28d8a69072621cc02b8071166a1e7c357884f00fb40cc10f868f04f101c653a86cb101e002453b8d0b12a23a7c4e6806d1121015e7828f51162a00ac43983b3127e146c0298257001600244288139092e34c434680250f8e00c45d7903300ee1442029c25719d212d2025ca750093013c50c402b8a3629a40398a75101e14741c980091e0a14643dd8f5106ce3c8c1be8a510eda42fc1578025006e05641d68a771a1610a44e789cd130a26f4485802b096a3c9c0528477096612c401886cb0b4e171c4df81971a821cd45618267086a17b42ca91a908d500c62c9866a805729d4395874d050a3502012cb0b16d90026012851b00120ea4426802b00621d8469091ef04ae2c2c09690e916f200b6439802c80633c14012402b804a3c14004884d109e0ea40158031063e35e469a8d8d025a184c00340318012213c1d4802500623edc19a80490a3202aa024d31302ca426a018c19d013e34d2015c009109e21440f78a6914ea203c1d480251a0e07dc28c8fb7034641d4539833501421f6c11d819b10060d9c2f5869d20e245744e1899301a100260128f05005629d44298ecd14d229dc40a8025017e00244ac851900960db40188257045201243b2403194ea214c0e28a76801300c4012802b14ea01cc4298ecd14d2002403e82d10a323d3c02b8a7310a62f740294057804a00ac53a800900fa00c442986ed1e1a0e741d2814d0142486a029ca6710a629ac53b881510e2015c4018a85063615dc83c4009806200940158a75017e214c7668a6914ee2054029851921220ccc8898db5062e1aec04b90c50d4e29cc4e789cd0d9a2614485800904ae032c62d8070801329d44298a77004a0b4400481e32261014e0158ecd14ee29a4535860b00a629ba04ed2d912da33740e84053806200ac53a807310a629a453b88150fea025c4e6805312ee25b496c8a6d13fa29cc5088a1880a727344c78025017e01cc41980530ea61e5204bc95108c1014e61d8025017e214c4198d0501ad00c60158a7510a63b345348a77102a00940e981f7033a07a44ac8519222600c4020804512a202544e68b15121634847a88315061e038c2d784770e521db453781a914d901167ee804194ea214c36e871f15921b5c504403180563b340128a750a3219040ce819903ee02fc005885300620db483d85ff086620bc3af8a2f0a2e126c2784031804a04d47828257012900ae018881f14ee01048fb8041005600c401283010682014c4708519008901b64de890b00d901168ef881f14ee29a440a86cb008a27344de890b00da065c034406d8b8e34bc030c0870b4d0116365911323be207c53b8a69102a20e441e8455089e0e4c2e38cb9008a27040428bb500c20cbc23f81930e3215dc2c189e480c329a453b8815222620e40279330808b1b2c88991df14ee20541808b7920e201a44dd8b5f1072011422a4053903e00940298a490082014c8388025005629dc0188a69102a1cac03489bb16be14640128a7722261b2c0304053804a0cbc02987471e4626b2029c0250f76388c86280a116f1010640f802b10b200ac018802500a6010453540538de625cc2ca90930a81010601286f30062014c2c38ba500822862029c0250de6014c197834d1e0901764e78bb51ac2299a029c031222629dc534860b0082009437986a714d22054513810316b21bc2018c053006100f63728870806329a453b802b007a00c4838806913760c041a0805d0d9629ac022c8150b8e37a402240699a5e29aa02ec5190049015e0f780c7019900c6015881f016e2162015c02b006229b4029c02500971b9403b8870806300040258a19004a164c09088570062219c5348a77065e086c0298f05214a1464108805703a618645e740579552009410d832f1e0a146435d8aa5154e067402e90e90155014e01281350f763c1404a819e809700ac536404980d21eba01ec0250e561a1c8ef402b804a164c53b8a6910ae29cc833815b1b5e1464012859302b61cd43f48a7714ce37a430c8f0503ee00ac50c853d034618e4196402b83ee27f4340802505b600ac538868712ba4b62015cec125090096040881f1d9a) (q (ReplayFast.packedGroup 6 0x1cac01c800b0dca002403b88e707ea146401dc3e9094e1c440fd4039804600c40068007024e002451991df14ea3b34429807f05a227ec534884d14d629dc30587f91072273c4bc803b14e5008e02986e5001600c400680770a3236842af83fd00121dac28e8f0507d2079401c8057000e018442688e50bd6008a030ca3b1626216201cc00b0a32002c02986e5001a00c4004858b07ea29a44298a75109e01dc00d8057094e1c440e9876b03f62c941f48b4b0f8e381c2178037027202bc01c8645025204cc1b04039998a00e403440538016247c00381270062014c429917314ea015c0048a33109e29dc3fc8a7114d6286430588fb042d014e030884d000e018403f802d05a2015c018800d024e002453b8d0b1b6a014c41c40618016146c534802d00ae29d40189173000e049c0048a3314ce01a43ff89c114320b1c93b88b280af002442880070016215c42a8031001a015c03b86e5136e129c3b5855f07ea3c1438883e90bd60d1a02bc00b0a3207940048a3310a229dc3fc800710ae0b44018800d024e28f4029ca73139e25e450c803b93fa3cf453840318016001c0398a75007600c448f403b8e56477c372828080630024519803b10a229dc3fc800d00161124082807310ae001c168859314ea0b6c093834100a638444e789cd11de26f4485806500c217442e9802d00ae1b94109851d0502384c21e81d30d3e00c41fe87d90ed2208c12f837680af001c039803b10ae214453b800914661fe409380531c2227446488a7505a2273448580610ba617444de82db001a0d045388a6d00ae2422030c061203101960038073001600ec42b885114ee002451987f9024e014c70889d1192227344de800d05a2164c53a82db068214ac9298065104617442e9805793fa29cc64281e680a700ec4288a770c3200b453340518c1601b470a403b80e600ec53a826710b100ee0068009001611240398a7501e629a44278a6b007614642e3800705a21b2c41b8a6314e229cc4ef858305d100ee5358073000e03cc5348a75001200340058449024e28cc03b87c123be1b2c0368945075d00d67bc89de801b002c003800d00e63c742a38957110229d42c991df01820b445348a6d14c629ac53987e90db60b12016c519001500360058519001900963e18652801b002c377802d001200344288a77000e002c42b82d11a16049c0f28a3d139a26f40128a7523be41c46a083670dde3c1451d81eb04a234a2006c00b0a36002c06a80091466009453a8cc5000e29a401a91df00d227045da800d1446287c7bc89d8801b0024519800b01aa009453a8007024e331453491df00d200ec02881d313822ed436586ef14ce1b1c203800d0ab900ee0038127001228cc53a8cc514d2477c03489c1083a286401d80518ffe299a01dc8ef1f2600360069219154100361638bb5001a29a201cc9c111de002420e8a331a1628c4018403580161bbc01640258016035437788550a320094016c0770ded00960048a33109a29dc003885305a201fc6858127147a273c5358a19058e2ed45348d71001b02645338f79116619bc4f7400b94ca000c53a884d001600245198a770ff229940018a7500e6214c76680ff14d2001c0938a1914e229ac53989fd004e0b1c30582151c2229b44e9809105fd002e0048a3314ee1fe40038a65000629d442982d100e63b3407f8a69024e002c0ec83cb1b6a009c012400b94ca000c53a800914661fe4003885305a201cc76680ff14d2049c50c8a7114d6009c57b8a6d058e3b7c337844113bd001e00580071d99002e0058a75000f000c0038a64801700340058aee8057143c536400d800e03fc534800d004f026c53240258012274c4b58a7314ca29ac26d8c4d1dbe298a006c84d000e03fc5348a77102a00246858a33005a0b1c013802b004a002c037834114ca299c5358a6f0ae216f474d8035128a273428983cb080e1db400640358ae220545b3892f19c63a9c1eb83c311ce29b47e687cd1bf900b60398a18804f00ac00380ff00e6002450c885314660b1c42680268057001c07f884d1b69009e51987fd0d4a29a40378a77004e205479989cd1c5900964268b150012009438e86e2804b002c58a8afd15de21343a5807310a6001c07f8009004a00e409c802b056100964168afd0e962c540058007004a095401d80f7005a0d7c02884ec805b2134039885301fe0024577802b877a29dc534806f146636d40158027058e391c50e8a1f1446289c0c88a2a8057003420384211c42017c28989490b722992013cdb514d229dc40a8a330ff209247169107083a273c49d88ef176a043c53380310aae2edc5994025800e03fc69883d50e51003648786c28017001c07f80090016095c0068b1515fa34847a880f7109a0094415400d800e03fc534884d14ee38e400380ff14d2095c4268a77102a002451987f91e4e11dc7118f9f190e01cc4298951139a242c53985af01c647bc8a990bf13921ebc00680a90b1a0982006c59120d215b4213830a800f0024013802b0eda146428d8a691e0a34848f7812d01c6015c003884d15fa29dc68589591e4e205451e84771de62732003c0271e0a146c01680271e0a348479180570a3229d4365851b14d2203c8f780e300a604b41b3802b0eda0024003872b0e9210fc26088590f3200d42a582f525b200345c082851046) (ReplayFast.packedGroup 6 0x194000854d090638844298a73067600dc534800b0c52001c525884d14ee016c22e8db9003a26a44e98407010a25ac039816b0112173c03e8c870bfa4174587407d8676120c01b8a69109a29dc03280010a9a3884003805b08ba26a4042800b0c52214c5398a4b1b72274c4b5807302d602244e6890b003a101c1da864100f902263778e7880fb05ac0038a4b103a00046d086c30f363d6c0b480e3004e16a2039c6590caa170c935405b909a29dc03280010a9a120c710833b10a6001c525803714d220746438f4f0036016c168835b17a6273c0428bb516aa2de428981f922920ee420393011002197a02dcf4f09060cec0038221134601d43c58afd07aa40fc6ff8385183100de032854d000e03cc0388073090600dc040807f1e9e138402d801b10024c04654403780ca03cc1aa800110b2002c31480f314ee1fdc0038a4b000236e44e88c91139e2ed4032854d00e6120c710835500e201fc4378b1b01f6149c2a985570802101c0428b3f00362f7403e880103aa037401b80750a2a2bf4805407d96362cfc03f80fb14e6120c000800b101236845f785cf0d862c943cb879b01a61cac66d407381e601c453b800b0c52001c52582e51b72273c5da854d00ca002c314912880e329dc005800714960c8419d832f1466198c42e40658a36001c039800b14d201c403e8a3300ca02242a386e500ee0864539869914c5022603e8a3314d2001c039800b149602244268a77178e00d44e7408980fa28cc0038a4b14d22074039800b14ea171c9299183138200d65da803480fb001c039854d0a7901c600380730a9a01c43ff853d146501ce0bf80d5089101c600588bd0a9a14f40388663146501c60038a4b14d220740058d61128a2ed44de89cf00e222042a382d114e20d6c53b884d14e629d41428a1680e3153429e8a69001635845da8967129a23d44a2898f0c52001c5258a33020a386453b8a7113be213c53982d100e229b42a1807702f501c640e866f1e62021c36f406590a6099c53a4051934610647964047864a2732016c24d0a1900a635385970002001c2458079057e006c81d90530fc500463fa8007149624e4532800f14d2182c2e18b8a801b214c011400b94d60006766800314ca215c0004009800e292c51982cf1c4e38647368a6680033af4766881f10a229dc2c980090002246478e91f6800300242c9885114ee3b340038a4b001a00047a78b0101aa28cc22e8cd30642002a006c0090b26214453b8ecd000e292c0908b0d14661174669841d0017146c5348d73139e273447782e30c4a2762004c00b0d0200242c98ecd10a229dc5318a7313fa146c53480110fda286410d89df1d7a001c5258619071615ec00640118012298c005859310a229dc75e89fd0d02001c525854d0c3223fc10d89df0af602e4006c34f1c6a2e94519400b8012214453b8ecd000e292c28c8bdd001a29cc5338a6313fa29b46f48d750fd21cd447f84790fa6277c008857b123e18641a78a33065e002c441839313462de402c80850169002e2bd800714963b34408885114ee00bc30c87e9003a26a42048089011a1ea4579800b1d2a0b54808400d8012164c19088090e0a14640038a4b1d9a214453b8a6d0fd223fc3e9853d0209002e76687e9000e292c408885114ee1df428d8a69135235cc3d489cf05aa19cc45940099d9a207c4288a770012002c190800c80170024766881f10a229dc005800d933247da005c00b000e292c766881110a229dc197833b146629cc28c8a6713be0e6447789cf0baa247a005c0091d9a207c42880070a322602000cecd103e214400090168013164c766852b00ee0032003c02900a20024023802d0016001c5338a7114de013c5358a7510a629cc66f898713a221347dc8a76805301440048a33008e0b1c16d800b005a4404003802900de03fc53486cb14e229bc0278a6b14ca009c69b8a7509b6260c4298edf222100a6023800b0052013c53a4029805216542cb8051005a002c003885300a7299c3658a7114de29cc4ef8f5714c500a602880091466011c16382db001600b48808007024e014c53a885314ce1b2c5388a6f14d629cc33a8071067a277c2bc808f1eae00a453180651ae101c6003802d001629bc53880510d9600245198047058e0b6c6bf884d1ae2117a029c053008d0146023800b00023b32023c00b001201444288ecd14ee207c0018a1914ca01c4023821b036a0cec3e886ff23ed01c60288ecd000629942c98a19103e214453b800b10ae24648fb404793be0144766800314ca164c50c800b14de00b4533885114ee00248808007146627f40ee804714d218641f68bcf14c61b4c2958a6c808f01440238ecc80a301c44298a750006299428d8a6b1432002c537800714e200b4533807110a629d43658127068229a4601805114c63b6c2bb880d128a26f4485806d0b52169c3998113010e1e0a028c85314ea000c5328a6b001629bc0038a71001200b48808127109e1bfc2ca8a7708fe1e040288f170312477a038c02d0016001c093800914e61b2c5388a6f143229ac0398a7500061cbc532888512ae3b3c66f807114d100ce2ca803280e301b44c140698b2a1be40c4406581160db2030c07b0d91015e429808080a7002c02740398a3207640404031942e31cc6f74023803e29d2006c0011431002e00680310046))) (q (q (ReplayFast.packedGroup 6 0xb440208c4e80130024532801b0016227c00e8009001e29a401680250036008c040807d00de00fa02ac7fd14da21b44fe403f8016170c0038a4b14660b3c40e884d14ee11748a5860b0bea22fc41e8771139e274c49d88ef12d614dc29986271c321ad414e803f01660f0c59689ec805b0074004800f004a006c011808100fa28cc534806f001600040038a4b0642299408285c31fce441c4268a771b6a17d4536839b0f9a19b49134025800e292c0118a33059e0074004800f14d2207400d800b1c8600942e1805500360064004801d001e008c0408007149629a440e8001054231b44268db5005901565378a63115e29b2012c00914c9008e004805700460074004801b00aa00a40078a690002009c012405580460cbc00e800900363f0c1ee80431ed20204150902f00a90096005800f14d229dc3058e43000e292c40e806f14ca0eec3fa847d139e274c49d896b004a0492011c32f000e292c00e8009001e29a440e801b001600040408853004601f4044884d14ee444c6da847d00ba02145b98b7903da45241fb8ec30386378404a87511f761ca202ed10700b902260078c870c1101f600386f914bd008e00d8009003a0cbc04080071fce34e44268043014e04bc026400980360074003802312ae165400b851900d200241978ba500a21bfc35d8199033a07cc17d8c1900f62c441b58b7901562ebc426827680130074011801b12ae005c28c8069006a006c0118957020a146400e8001000e292c429884d14ee117440b800922a900d60058001000e292c53a88110d9601e40798a69109e171c533803512aa27042d38087230500d65198035001501e600086cb000e292c408802c80eb001c22e825314ee292c51982cf020a002c534860b14de363c17089fc8047146400e8a6f001600740118853109a001c5258a77102e444c000895914c6033c23e407180021b2a035c44714e5008e000802310b200345338007149629d4408802314ee007488980010d96216400d801900d60cac02f86010ade01c44e78985176a1c04039c019001629bc4ef8a6314da188420886d1146632ac0b74071803a001c6c7883d14de299c5318a6d072610443688b79034602140e987910ab501ae53a80010d9600748898a77000e292c408801b05b6002c537802d1d9e29a42e389fd14ce277c53186d90af23b6c07e8bb500d501960058a69003a29bc031c9cf176a299c76d8a62805b29dc003845d020a00b2004cc470011017e53b80071496204400e800106420ce4197800d08ba1b2c016cfdf0011008e00e800b000203cc534884f0a32298c5398a670d96054c2bb83ab12cd006e0008023005a122c03c884d00b2075c00d405980f2165c19d87d10002122c0038465081a0bec829854a805b008c014c84d0101008e011821b0102008c10d8a65000e292c005801d14ee000401188dd0436045c4298a73102e018c534860b08fa274c4b585c323ad008e0038a4b14ee205c00e800b00463b3c76f8a690c1600a45198d8f139e274c5da896b005a214c37e8a73037217d4019c7670b8631341dd866d150100b60058a77003a3b3c534860b1dbe0cec0008a750c02000c2c88597242d00a600e8ecf14d23b7c0008007044e3cac02b80011c4201bc889800b14ee182c0038a4b102e29cc23e805f139e2ed490b92f70b8606441dd40238676007400080070066008c7678029005a01d46438afd16ea3da496381a2805329d4014800480470cec0118a75000600dc665862f14c900de00088588047001c22e8a33003a00cc5258a77102e000419d800b10a61bf40168a7322aa003c4e789d314d236d449d896b0bea008c1cd85710b8631344d485370caa298c042805902d6167406d4033800e292c53b881700020cec00e800b044e003442c8a3308ba29cc01682cf001e29a43058d8f139a23e4485807515fa008c2e185a708ee01c439340239afa2a5200ec00b000e0074429803300461db416880650dde00dc372833b0ace2134290845d14ee29a413d860b1b7a273447c80731fae01d603a85ee80e7001c5258a33059e01c611d8fa318120d2a01bc01d109a0074019802300ca1db442982d1023e146401b880110061484534800b1c8601bc0038a4b14ee205c3058a650b8600944b389651276242c29b85a700b211dc17d875b0e5101963b6885305a2047c00385cf09f61b142168521039a1132011c033003a214c00080230dca35bc25b85430f0d016e0058a690c16390c0038c5113a625ac53285c31c65008e00e8853004629ca01bceaf0039008e019801d0016001c525802300de00dc6b784830ace1b344268a3314ee2bec4e689d113a6242c648896b0f2e14845348a650b86182c40b8c4d0b5217d457f8a8101de19c439b4037806600743e0802300161484534884d14ee182c53289df14c6387c53640238a3200ca00ec01d0046299a019ca67003b0194040854d00ca000400e8853006e1b9484280730b3e19241c3884d00e2147c019403790a629cc0328a6500ca016c2a68001003a441c003803714d201bc00586290b8629b403e8f17002e213453b82470f9a072203ec03714d215340328001003a441c03783370016170c37686290a9a00043fb87cd01ce34cc2a9407390122134038405b8a9a0194000801d220e00dc534806f001618a453285c3004a259c49d8550803b) (ReplayFast.packedGroup 6 0x29cc5198a1913fa29b419189b32461004653780050d4a2134025400f80de00a400d400d800628cc0028001000e292c28c806f002a1ff400680110025003601c8011000e292c28c80150d4a003c534881d000628cc3fe806f001a00146698009001629dc3058a731b1e273c4e9896b006622ca00aca6f0a3201bc00a80110037000c51980050002001c5258a770ff2004a00ac51900de0034002800300161bbc008801f14ea07648348e43083a29b45328a1914c6277c1f28067002a24dc29c4015800628cc53b87f9000e292c5af88eb1a1a229c31340118a3200a2006c51900521464008800d00560202008c003000a00040038a4b146629dc3fc806f0026328420e881708ba334c2b4400d8012001c0028a7300de000c5198a770ff2292c40b845d19a6002c0078a690c1629bc3bb866d2021000e0028001000e292c00680110a5a01bc00d80150b1a304c0018c1514ed000e0018010802b0054006401b801a0014072822e802b0014117401194ca1464006c0110002001c5258015001e29a440e800d059201bc004800b003629dc8898db514ca478453785c3139e22cc3368df714cd006e0088028802b0044532801100de000c7a780148007000c91840158012001400383108023001450c80071496006c0088f4f21220024005801514ee444c28d8a691b6e018c8f0401580223d3c004884d002a29d200dc0111e9e29ba00bc0d514dd00460088017001229cc002800b0002001c5258a6f1432299c66086cb009e29d44268a7700261ddc06c897f1ae1005e008800514ce28640278a75109a33040048a7314de002c3148017000a00040038a4b14ee0064009877700d203645314011803600f400880188037004403b801994ce001c5258a77000200143fb8d71002500460048005000e292c00888b100ee0ca44268a7514e629b45ce8a188023001c52580f314d20024002800b10e21b94539884d14ea171c4da8a67138a25ac4358a628013213c4298a75000e292c0028001001246c44298a750006299428c8de88013214c53a800314ca00247a78a7710a629d428c80050002001c52586cb1432011c6dc400d800a2862004c85314ea0124002c00d067600244298ccb14ea00640024009801a0044004824d00b10026006801d00223b7c19d8bcb001230ec093800b0002001c525806f001e29a4532800314ea213453b860b0bea28cc113804520b2074c4e78b55176a02146568a66802300640408a63003229cc00e800b14de004419b4019801a0004205400d8032146400680090042008c060801d0036002c0008e4314d229bc5318a65004e29c45368a730e5a257a010c019001a214c22280808033003400d80190012049c00e802114ee444c0388879139e2ed44c28025202a1c042b7832b00e6299a012c009003a0084889812714ee01c443c89cf130a006c8884023801a0ce400d80190df60d3411c40218036002400e8001109e014a006c025109e007400d802505b600343ef8bda801b0074004801b004629d4012800d14ee000402f80792226001c09386cb10f227344e7898514e200b4537878100ca00842078f7d03a605745aa81a3111e01842858e93229240ec6d3905322ae12642df402d8d9a1bcc7be9130804b008c0008859003a29bc0118a750006006c5328a75001603cc53485c71d7a18a40358a62804721340038a4b00460414004801d10a62282011c01d14de002403f8a69109a008c00d801d10a6219c2a180248047002442982d100fe006c00e8853109a29dc87f805a8037006c0168023065e25cc040885309f100b600d86f90672255c28f81c71ada0202011c01b003a008c42980930101008e011801700360ae4004802d010613e2016ca33024e002c53a803701e629a453989fd006229c2011c01d14dd006e00e8a6f003a002461d81270016001c525802314d2006c29680030b8601bc53a885305a200b419780350086010402681851f2a068c1c98163109a0ee453b82870c161fd423e9011139a0b5c67d890b0b52169c07683c509a22bd201ac32f000629d4429852d00de29a40058009024e007400080071fce21346da911314ee11f44e789d312d603a4539402d8012008c534801b000629d442982d10a5a01bc00e8c3b024e00040038a4b14660b3c3fe88b3139e00b419c8fe7109a0d4453b402d804629a400d852d00de00240938a33003a001c52582cf000629d442982d100820152011c009024e00740008007149603cc010807f14ee255c23f8321065e28cc22e82cf14e21e048d3863e803700740048c3b024e002c00080071496006c197802314ca16545d286cd0dfe00944268a751e9a171c0a48827138226ec4bc88fd14da1fa4345868903420bec60c807b071e146412f8f050d9616a42d3818507821284075402580120b44197801d1876049c005800714ee182c3fa847d139e261435881d316aa068c0b1851901560142011c95714c9006e2d08009024e0074000800700360ce44ab8b811fce278c2b78dc30f25006e4fe85a1003a008c00d8853109e01d200dc087146600740048c3b05a2009400d8c4f0dae4642012c009024e260c4c78a7114e64c6c53640239466001c52582cf0012049c00e802308ba29b442786dd05a20152011c105000e292c51982cf0012007429288f1130e006c01a800d02e9006e61d881f10a6)) (q (ReplayFast.packedGroup 3 0x25ac0048a73001e001450c89cd1dbe298c28086cb0aee196477b88f9139e2ed422e80b119a6004477084cd005e375c6aa8369047a0d2a009c00f067a004c53185310051004e079884d001600345338577001229cc28080010d96001450c8007149629d460183448023001c49c8a4a801f00340078019000e292c0078a77102e006c001800d1a1611740008a33001200140058a1914ce27f45e38323139e08cc47786e51f8a074c2f1400f801e00340018009000a002c0008007149603cc5348a73103a004400980770dca129c426855f14ea0fd436585c700761cac036896514c621ac5334013800e292c00480050006) (ReplayFast.packedGroup 2 0x1c5258001001600140018a33001a286453386cb0ffe00244ef808f0af20bcc53b80f314d221346b08a75064a2512004c00d14ce0024539800f0016004c53b8edf14c615dc0088a650a36005c4ca8a688023000c519800b001a299c0038a4b0002004c53b8bc713a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1822003 : (runProg 6 (evenMask 217) (s1822003,get4 s1822003 0) p1822003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h60 h96 h105 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u124 := (R (R (R Z4099 u32 32) u60 60) u96 96)
  have good : Claims4 f s1822003 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 (R u124 Z3095 124) 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z949 u67 67),Z4037,(R Z949 u67 67),(R Z949 u67 67)⟩,(R Z1743 u66 66),Z2380⟩,⟨⟨(R Z471 u66 66),Z3376,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u70 Z1100 70),Z4106,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1869,Z2541⟩,⟨⟨Z618,Z3602,Z618,Z618⟩,Z1322,Z2028,(R u124 Z2691 124)⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3784,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1516,Z2238,Z2817⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3179 u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z978,Z4054,Z978,Z978⟩,Z1775,Z2399⟩,⟨⟨Z510,Z3430,Z510,Z510⟩,⟨(R u71 Z1144 71),Z4124,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1912 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z650 6),Z3654,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1375,(R u121 (R u105 Z2102 105) 121),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z845,Z3829,Z845,Z845⟩,Z1553,Z2276,Z2847⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z3236 u64 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1013,Z4071,Z1013,Z1013⟩,Z1812,Z2429⟩,⟨⟨Z554,Z3491,Z554,Z554⟩,⟨(R (R Z1210 u72 72) u96 96),Z4142,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,(R u70 Z1950 70),Z2639⟩,⟨⟨(R u7 Z688 7),Z3715,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1428,(R u105 Z2148 105),Z2771⟩,⟨⟨Z880,Z3876,Z880,Z880⟩,(R u1 Z1647 1),Z2329,(R Z2883 u64 64)⟩⟩,⟨⟨⟨Z431,Z3320,Z431,Z431⟩,⟨(R u6 Z1060 6),Z4089,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1839,(R u128 Z2469 128)⟩,⟨⟨Z579,Z3564,Z579,Z579⟩,⟨Z1277,Z4163,Z1277,Z1277⟩,(R u71 Z1993 71),Z2666⟩,⟨⟨(R u71 Z727 71),Z3757,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1478 u125 125),(R u105 Z2200 105),Z2797⟩,⟨⟨Z913,Z4020,Z913,Z913⟩,Z1704,Z2348,(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z953,Z4041,Z953,Z953⟩,Z1748,Z2384⟩,⟨⟨Z478,Z3384,Z478,Z478⟩,⟨(R u7 Z1113 7),Z4111,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1881,Z2562⟩,⟨⟨(R Z627 u69 69),Z3613,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1346,Z2039,Z2701⟩,⟨⟨(R u1 Z798 1),Z3791,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1528 u96 96),Z2254,Z2823⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3183,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z991,Z4058,Z991,Z991⟩,Z1784,Z2411⟩,⟨⟨(R Z521 u67 67),Z3439,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u71 Z1152 71),Z4128,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1921 6),Z2600⟩,⟨⟨(R u70 Z661 70),Z3663,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1389,(R u121 (R u105 Z2109 105) 121),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z854,Z3835,Z854,Z854⟩,Z1573,(R Z2299 u41 41),Z2854⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u128 Z3247 128),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1027 u5 5),Z4076,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1824,Z2433⟩,⟨⟨Z562,Z3510,Z562,Z562⟩,⟨(R u57 Z1223 57),Z4147,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1962 7),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z697 7),Z3721,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1440,Z2161,Z2783⟩,⟨⟨Z889,Z3880,Z889,Z889⟩,(R u1 Z1659 1),Z2333,Z2888⟩⟩,⟨⟨⟨Z440,Z3327,Z440,Z440⟩,⟨(R u6 Z1073 6),(R (R Z4093 u32 32) u96 96),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1844,(R u128 Z2481 128)⟩,⟨⟨Z587,Z3570,Z587,Z587⟩,Z1293,(R u71 Z2000 71),Z2677⟩,⟨⟨Z735,Z3761,Z735,Z735⟩,Z1486,(R u105 Z2211 105),Z2803⟩,⟨⟨Z926,Z4024,Z926,Z926⟩,(R Z1715 u2 2),Z2358,(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨⟨Z161,(R u57 Z3112 57),Z161,Z161⟩,⟨Z966,Z4046,Z966,Z966⟩,Z1754,Z2388⟩,⟨⟨Z487,Z3390,Z487,Z487⟩,⟨(R u7 Z1122 7),Z4115,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1889,Z2567⟩,⟨⟨Z633,Z3635,Z633,Z633⟩,Z1354,(R Z2060 u72 72),Z2713⟩,⟨⟨(R u1 Z806 1),Z3805,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1533 u96 96),(R u124 Z2259 124),Z2835⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u128 Z3200 128),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z999,Z4063,Z999,Z999⟩,(R Z1795 u67 67),Z2415⟩,⟨⟨Z527,Z3446,Z527,Z527⟩,⟨Z1158,Z4133,Z1158,Z1158⟩,(R u70 Z1935 70),Z2616⟩,⟨⟨(R u70 Z670 70),Z3689,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1409,Z2135,Z2758⟩,⟨⟨Z863,Z3841,Z863,Z863⟩,Z1579,Z2306,Z2859⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),(R u128 (R u124 Z3296 124) 128),(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨Z1041,Z4080,Z1041,Z1041⟩,Z1828,Z2450⟩,⟨⟨Z568,Z3519,Z568,Z568⟩,⟨(R u57 Z1231 57),Z4152,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1971 7),Z2650⟩,⟨⟨(R u7 Z704 7),Z3733,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1454,Z2188,Z2787⟩,⟨⟨(R Z897 u66 66),Z3884,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u65 Z1679 65),Z2337,Z2908⟩⟩,⟨⟨⟨Z453,Z3335,Z453,Z453⟩,⟨Z1079,(R (R Z4097 u32 32) u96 96),Z1079,Z1079⟩,Z1849,(R u57 Z2496 57)⟩,⟨⟨(R Z601 u5 5),Z3577,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1307,Z2005,Z2683⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3767,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1491,Z2224,Z2808⟩,⟨⟨Z933,Z4028,Z933,Z933⟩,Z1722,Z2365,(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u57 Z3122 57),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z974,(R (R Z4050 u32 32) u96 96),Z974,Z974⟩,(R Z1769 u3 3),Z2394⟩,⟨⟨Z501,Z3415,Z501,Z501⟩,⟨(R u7 Z1129 7),Z4119,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1901 u69 69),Z2586⟩,⟨⟨(R u6 Z642 6),Z3645,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1371 u89 89) u123 123),(R u121 (R u105 Z2093 105) 121),Z2726⟩,⟨⟨(R u65 Z821 65),Z3824,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1547,(R u124 Z2266 124),Z2843⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3232 u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1003,Z4067,Z1003,Z1003⟩,Z1800,Z2422⟩,⟨⟨Z542,Z3472,Z542,Z542⟩,⟨Z1170,Z4138,Z1170,Z1170⟩,(R u70 Z1944 70),Z2620⟩,⟨⟨(R u70 Z677 70),Z3708,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u124 Z1416 124),(R Z2141 u41 41),Z2766⟩,⟨⟨Z873,Z3868,Z873,Z873⟩,(R Z1584 u96 96),(R u105 Z2313 105),Z2871⟩⟩,⟨⟨⟨Z421,(R u128 (R Z3314 u96 96) 128),Z421,Z421⟩,⟨(R Z1051 u69 69),Z4084,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1835,(R Z2460 u64 64)⟩,⟨⟨Z575,Z3545,Z575,Z575⟩,⟨Z1237,Z4157,Z1237,Z1237⟩,(R u7 Z1978 7),Z2657⟩,⟨⟨(R u71 Z720 71),Z3741,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1468,(R Z2194 u41 41),Z2792⟩,⟨⟨Z903,Z4016,Z903,Z903⟩,Z1695,Z2342,(R u57 Z2918 57)⟩⟩,⟨⟨⟨Z463,Z3353,Z463,Z463⟩,⟨(R u70 Z1093 70),Z4102,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1857,(R u57 Z2503 57)⟩,⟨⟨Z610,Z3591,Z610,Z610⟩,(R (R Z1318 u89 89) u122 122),Z2019,(R u124 Z2687 124)⟩,⟨⟨Z772,Z3778,Z772,Z772⟩,(R Z1505 u32 32),Z2230,Z2812⟩,⟨⟨Z942,Z4033,Z942,Z942⟩,Z1731,Z2374,(R u57 Z3012 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u128 (R u124 Z3096 124) 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z950 u67 67),Z4038,(R Z950 u67 67),(R Z950 u67 67)⟩,(R Z1744 u66 66),Z2381⟩,⟨⟨(R Z472 u66 66),Z3378,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u70 Z1102 70),Z4107,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1874 u5 5),Z2547⟩,⟨⟨Z619,Z3603,Z619,Z619⟩,Z1336,(R Z2033 u8 8),(R u124 Z2693 124)⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3786,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1517,Z2241,Z2819⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z3180 u64 64),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z979,Z4055,Z979,Z979⟩,Z1777,Z2401⟩,⟨⟨Z512,Z3433,Z512,Z512⟩,⟨(R u71 Z1146 71),Z4125,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1915 6),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z651 6),Z3656,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1377,(R u121 (R u105 Z2104 105) 121),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z847,Z3830,Z847,Z847⟩,(R Z1555 u32 32),Z2278,Z2849⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3237,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1015,Z4072,Z1015,Z1015⟩,Z1817,Z2430⟩,⟨⟨Z556,Z3501,Z556,Z556⟩,⟨(R (R Z1213 u72 72) u96 96),Z4143,(R (R Z1213 u72 72) u96 96),(R (R Z1213 u72 72) u96 96)⟩,(R u70 Z1951 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z691 7),Z3716,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1430,(R u105 Z2150 105),Z2776⟩,⟨⟨Z882,Z3877,Z882,Z882⟩,(R u1 Z1650 1),Z2330,(R Z2884 u64 64)⟩⟩,⟨⟨⟨Z433,Z3321,Z433,Z433⟩,⟨(R u6 Z1067 6),(R (R Z4090 u32 32) u96 96),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1840,(R u128 Z2471 128)⟩,⟨⟨Z580,Z3566,Z580,Z580⟩,⟨Z1290,Z4164,Z1290,Z1290⟩,(R u71 Z1994 71),Z2674⟩,⟨⟨(R u71 Z729 71),Z3758,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1479 u89 89) u125 125),Z2201,Z2800⟩,⟨⟨Z916,Z4021,Z916,Z916⟩,Z1705,Z2351,(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z3106 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z956,Z4042,Z956,Z956⟩,Z1749,Z2385⟩,⟨⟨Z480,Z3385,Z480,Z480⟩,⟨(R u7 Z1116 7),Z4112,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1883,Z2563⟩,⟨⟨(R Z628 u69 69),Z3620,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1347,Z2042,Z2706⟩,⟨⟨(R u1 Z800 1),Z3792,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1529 u96 96),(R u124 Z2255 124),Z2824⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z3184 u64 64),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z992,Z4059,Z992,Z992⟩,Z1786,Z2412⟩,⟨⟨(R Z522 u67 67),Z3441,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u71 Z1153 71),Z4130,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1923 6),Z2606⟩,⟨⟨(R u70 Z664 70),Z3665,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1403,(R u105 Z2112 105),Z2753⟩,⟨⟨Z856,Z3837,Z856,Z856⟩,Z1575,Z2300,Z2855⟩⟩,⟨⟨⟨(R Z391 u41 41),(R (R Z3263 u123 123) u125 125),(R Z391 u41 41),(R Z391 u41 41)⟩,⟨Z1035,(R (R Z4077 u32 32) u96 96),Z1035,Z1035⟩,Z1825,Z2434⟩,⟨⟨Z564,Z3512,Z564,Z564⟩,⟨(R u57 Z1225 57),Z4148,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1965 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z700 7),Z3722,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1450,(R Z2169 u122 122),Z2784⟩,⟨⟨(R Z892 u66 66),Z3881,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u65 Z1670 65),Z2334,(R u128 Z2890 128)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3328,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1074 6),(R (R Z4094 u32 32) u96 96),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1846,Z2483⟩,⟨⟨Z590,Z3572,Z590,Z590⟩,Z1294,(R u71 Z2002 71),(R u124 Z2678 124)⟩,⟨⟨Z739,Z3762,Z739,Z739⟩,Z1487,Z2214,Z2805⟩,⟨⟨Z928,Z4025,Z928,Z928⟩,(R Z1716 u2 2),Z2359,(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u57 Z3116 57),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z968,Z4047,Z968,Z968⟩,Z1760,Z2389⟩,⟨⟨Z490,Z3410,Z490,Z490⟩,⟨(R u7 Z1124 7),Z4116,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1892,Z2579⟩,⟨⟨(R u6 Z635 6),Z3641,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1356,(R Z2061 u72 72),Z2716⟩,⟨⟨(R u1 Z809 1),Z3806,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1534,(R u124 Z2261 124),Z2836⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z3209 u122 122) u125 125),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1000,(R (R Z4064 u32 32) u96 96),Z1000,Z1000⟩,(R Z1796 u67 67),Z2419⟩,⟨⟨Z528,Z3456,Z528,Z528⟩,⟨Z1163,Z4134,Z1163,Z1163⟩,(R u70 Z1938 70),Z2617⟩,⟨⟨(R u70 Z673 70),Z3690,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u124 Z1410 124),(R Z2138 u41 41),Z2761⟩,⟨⟨(R Z868 u2 2),Z3854,(R Z868 u2 2),(R Z868 u2 2)⟩,(R Z1581 u96 96),(R u105 Z2307 105),Z2860⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u128 (R u124 Z3301 124) 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1043,Z4081,Z1043,Z1043⟩,Z1829,(R Z2456 u64 64)⟩,⟨⟨Z569,Z3521,Z569,Z569⟩,⟨(R u57 Z1232 57),Z4153,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1974 7),Z2651⟩,⟨⟨(R u7 Z706 7),Z3735,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1456,(R Z2191 u41 41),Z2788⟩,⟨⟨Z898,Z3885,Z898,Z898⟩,(R u105 (R u65 Z1681 65) 105),Z2339,(R u57 Z2914 57)⟩⟩,⟨⟨⟨Z457,Z3337,Z457,Z457⟩,⟨(R u70 Z1086 70),(R (R Z4098 u32 32) u96 96),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1850,(R u57 Z2497 57)⟩,⟨⟨(R Z602 u5 5),Z3578,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1309,Z2011,(R u124 Z2684 124)⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z3769,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,Z1499,Z2225,Z2809⟩,⟨⟨Z935,Z4030,Z935,Z935⟩,Z1725,Z2366,(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u57 Z3123 57),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z975,Z4051,Z975,Z975⟩,(R Z1772 u3 3),Z2395⟩,⟨⟨Z503,Z3417,Z503,Z503⟩,⟨(R u7 Z1130 7),Z4121,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1903 u69 69),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z644 6),Z3651,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1372 u89 89) u123 123),(R u121 (R u105 Z2096 105) 121),Z2729⟩,⟨⟨(R u65 Z824 65),Z3826,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1549,(R u124 Z2268 124),Z2844⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z3233 u64 64),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1004,Z4068,Z1004,Z1004⟩,Z1801,Z2424⟩,⟨⟨Z551,Z3479,Z551,Z551⟩,⟨Z1176,Z4139,Z1176,Z1176⟩,(R u70 Z1946 70),Z2626⟩,⟨⟨(R u70 Z679 70),Z3710,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u124 Z1417 124),(R Z2142 u41 41),Z2767⟩,⟨⟨Z875,Z3873,Z875,Z875⟩,(R Z1585 u96 96),(R u105 Z2315 105),Z2875⟩⟩,⟨⟨⟨Z425,Z3317,Z425,Z425⟩,⟨(R Z1053 u69 69),Z4085,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1836,(R Z2461 u64 64)⟩,⟨⟨Z576,Z3546,Z576,Z576⟩,⟨Z1269,Z4158,Z1269,Z1269⟩,Z1979,Z2659⟩,⟨⟨(R u71 Z721 71),Z3746,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1475 u89 89),Z2195,Z2793⟩,⟨⟨Z905,Z4017,Z905,Z905⟩,Z1696,Z2343,(R u57 Z2919 57)⟩⟩,⟨⟨⟨Z466,Z3372,Z466,Z466⟩,⟨(R u70 Z1095 70),Z4103,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1860,(R u57 Z2505 57)⟩,⟨⟨Z612,Z3593,Z612,Z612⟩,(R (R Z1319 u89 89) u122 122),Z2022,(R u124 Z2688 124)⟩,⟨⟨Z778,Z3780,Z778,Z778⟩,Z1512,Z2232,Z2813⟩,⟨⟨(R Z945 u67 67),Z4034,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1733,Z2376,(R u57 Z3013 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u128 (R u124 Z3097 124) 128),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z951,Z4039,Z951,Z951⟩,(R Z1745 u66 66),Z2382⟩,⟨⟨Z474,Z3380,Z474,Z474⟩,⟨(R u70 Z1103 70),Z4108,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1875 u5 5),Z2548⟩,⟨⟨Z622,Z3606,Z622,Z622⟩,Z1344,(R Z2034 u8 8),Z2696⟩,⟨⟨Z792,Z3787,Z792,Z792⟩,Z1525,(R Z2248 u60 60),Z2820⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3181 u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z981,Z4056,Z981,Z981⟩,Z1778,Z2404⟩,⟨⟨Z516,Z3434,Z516,Z516⟩,⟨(R u71 Z1148 71),Z4126,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1918 6),Z2594⟩,⟨⟨(R u6 Z653 6),Z3658,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1378,(R u121 (R u105 Z2106 105) 121),(R Z2750 u125 125)⟩,⟨⟨Z849,Z3831,Z849,Z849⟩,Z1571,Z2280,Z2850⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u128 Z3245 128),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1022,Z4073,Z1022,Z1022⟩,Z1820,Z2431⟩,⟨⟨Z557,Z3508,Z557,Z557⟩,⟨(R (R Z1215 u72 72) u96 96),Z4145,(R (R Z1215 u72 72) u96 96),(R (R Z1215 u72 72) u96 96)⟩,Z1952,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z694 7),Z3718,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1431,(R u105 Z2152 105),Z2780⟩,⟨⟨Z884,Z3878,Z884,Z884⟩,(R u1 Z1653 1),Z2331,(R Z2885 u64 64)⟩⟩,⟨⟨⟨Z434,Z3323,Z434,Z434⟩,⟨(R u6 Z1069 6),(R (R Z4091 u32 32) u96 96),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1841,Z2474⟩,⟨⟨Z584,Z3568,Z584,Z584⟩,⟨Z1291,Z4167,Z1291,Z1291⟩,(R u71 Z1997 71),(R u124 Z2675 124)⟩,⟨⟨(R u71 Z730 71),Z3759,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1480 u89 89) u125 125),(R u105 Z2207 105),Z2801⟩,⟨⟨(R Z924 u3 3),Z4022,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1707,Z2353,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u57 Z3110 57),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z962,Z4043,Z962,Z962⟩,Z1751,Z2386⟩,⟨⟨Z481,Z3386,Z481,Z481⟩,⟨(R u7 Z1118 7),Z4113,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1884,Z2564⟩,⟨⟨(R Z631 u69 69),Z3632,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1348,Z2048,Z2707⟩,⟨⟨(R u1 Z802 1),Z3801,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1530 u96 96),(R u124 Z2257 124),Z2829⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u128 Z3198 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z993,Z4061,Z993,Z993⟩,Z1789,Z2413⟩,⟨⟨(R Z524 u67 67),Z3443,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R u71 Z1155 71),Z4131,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1924 6),Z2610⟩,⟨⟨(R u70 Z667 70),Z3670,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1404,Z2117,Z2754⟩,⟨⟨Z858,Z3839,Z858,Z858⟩,Z1576,(R Z2301 u41 41),Z2856⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u128 (R u124 Z3291 124) 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1037,Z4078,Z1037,Z1037⟩,Z1826,Z2435⟩,⟨⟨Z565,Z3515,Z565,Z565⟩,⟨(R u57 Z1226 57),Z4149,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1967 7),Z2647⟩,⟨⟨(R u7 Z701 7),Z3724,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1451,Z2170,Z2785⟩,⟨⟨(R Z894 u66 66),Z3882,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u65 Z1673 65),Z2335,(R u128 Z2893 128)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3331,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1076 6),(R (R Z4095 u32 32) u96 96),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1847,(R u57 Z2490 57)⟩,⟨⟨Z596,Z3574,Z596,Z596⟩,Z1295,(R u71 Z2003 71),(R u124 Z2681 124)⟩,⟨⟨Z746,Z3763,Z746,Z746⟩,Z1488,(R Z2221 u123 123),Z2806⟩,⟨⟨Z929,Z4026,Z929,Z929⟩,(R Z1718 u2 2),Z2361,(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨⟨Z187,(R u57 Z3117 57),Z187,Z187⟩,⟨Z969,Z4048,Z969,Z969⟩,Z1763,Z2390⟩,⟨⟨Z493,Z3412,Z493,Z493⟩,⟨(R u7 Z1126 7),Z4117,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1895,Z2580⟩,⟨⟨(R u6 Z638 6),Z3642,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1365,(R Z2062 u72 72),Z2721⟩,⟨⟨(R u1 Z811 1),Z3817,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1545,(R u124 Z2263 124),Z2838⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3211,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1001,Z4065,Z1001,Z1001⟩,(R Z1798 u67 67),Z2420⟩,⟨⟨Z529,Z3469,Z529,Z529⟩,⟨Z1164,Z4135,Z1164,Z1164⟩,(R u70 Z1940 70),Z2618⟩,⟨⟨(R u70 Z674 70),Z3696,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u124 Z1411 124),(R Z2139 u41 41),Z2764⟩,⟨⟨(R Z870 u2 2),Z3861,(R Z870 u2 2),(R Z870 u2 2)⟩,(R Z1582 u96 96),(R u105 Z2309 105),Z2862⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),(R u128 (R u124 Z3302 124) 128),(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨Z1045,Z4082,Z1045,Z1045⟩,Z1830,(R Z2458 u64 64)⟩,⟨⟨Z570,Z3524,Z570,Z570⟩,⟨(R u57 Z1234 57),Z4154,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1976 7),Z2653⟩,⟨⟨(R u71 Z714 71),Z3737,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1457,(R Z2192 u41 41),Z2790⟩,⟨⟨Z900,Z3886,Z900,Z900⟩,(R u105 (R u65 Z1684 65) 105),Z2340,(R u57 Z2915 57)⟩⟩,⟨⟨⟨Z459,Z3339,Z459,Z459⟩,⟨(R u70 Z1089 70),(R (R Z4100 u32 32) u96 96),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1851,(R u57 Z2499 57)⟩,⟨⟨Z607,Z3579,Z607,Z607⟩,Z1312,Z2016,Z2685⟩,⟨⟨Z766,Z3775,Z766,Z766⟩,Z1500,Z2227,Z2810⟩,⟨⟨Z937,Z4031,Z937,Z937⟩,Z1727,Z2368,(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R u57 Z3124 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z976,Z4052,Z976,Z976⟩,Z1773,Z2396⟩,⟨⟨Z506,Z3425,Z506,Z506⟩,⟨(R u71 Z1139 71),Z4122,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1905,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z647 6),Z3652,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1373 u123 123),(R u121 (R u105 Z2098 105) 121),Z2730⟩,⟨⟨(R u65 Z830 65),Z3827,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1550,(R u124 Z2269 124),Z2845⟩⟩,⟨⟨⟨Z368,(R Z3234 u64 64),Z368,Z368⟩,⟨Z1006,Z4069,Z1006,Z1006⟩,Z1802,Z2425⟩,⟨⟨Z552,Z3486,Z552,Z552⟩,⟨(R (R Z1184 u8 8) u32 32),Z4140,(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩,(R u70 Z1947 70),Z2627⟩,⟨⟨Z682,Z3712,Z682,Z682⟩,(R u124 Z1421 124),(R u105 Z2145 105),Z2768⟩,⟨⟨Z876,Z3874,Z876,Z876⟩,Z1640,(R u105 Z2320 105),(R Z2880 u64 64)⟩⟩,⟨⟨⟨Z427,Z3318,Z427,Z427⟩,⟨(R Z1054 u69 69),Z4086,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1837,(R u128 Z2464 128)⟩,⟨⟨Z577,Z3559,Z577,Z577⟩,⟨Z1274,Z4160,Z1274,Z1274⟩,(R u71 Z1988 71),Z2660⟩,⟨⟨(R u71 Z723 71),Z3749,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1476 u89 89) u125 125),(R Z2196 u41 41),Z2794⟩,⟨⟨Z907,Z4018,Z907,Z907⟩,Z1698,Z2345,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3373,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u70 Z1097 70),Z4104,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1863,(R u57 Z2506 57)⟩,⟨⟨Z613,Z3596,Z613,Z613⟩,(R (R Z1320 u89 89) u122 122),Z2023,Z2689⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3782,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1513,Z2234,Z2814⟩,⟨⟨(R Z947 u67 67),(R (R Z4035 u32 32) u96 96),(R Z947 u67 67),(R Z947 u67 67)⟩,Z1736,Z2377,(R u57 Z3014 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R u124 Z3098 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z952,Z4040,Z952,Z952⟩,Z1746,Z2383⟩,⟨⟨Z477,Z3382,Z477,Z477⟩,⟨Z1110,Z4109,Z1110,Z1110⟩,Z1880,Z2551⟩,⟨⟨Z625,Z3610,Z625,Z625⟩,Z1345,Z2038,Z2700⟩,⟨⟨(R u1 Z795 1),Z3789,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1526,(R u124 Z2252 124),Z2821⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3182 u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z987,Z4057,Z987,Z987⟩,Z1780,Z2410⟩,⟨⟨Z519,Z3437,Z519,Z519⟩,⟨(R u71 Z1150 71),Z4127,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1920 6),Z2595⟩,⟨⟨Z656,Z3661,Z656,Z656⟩,Z1383,(R u121 (R u105 Z2107 105) 121),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z852,Z3833,Z852,Z852⟩,Z1572,(R Z2297 u41 41),Z2853⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u128 Z3246 128),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1025 u5 5),Z4075,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1823,Z2432⟩,⟨⟨Z561,Z3509,Z561,Z561⟩,⟨(R u57 Z1220 57),Z4146,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1958,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z695 7),Z3719,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1433,Z2158,Z2782⟩,⟨⟨Z886,Z3879,Z886,Z886⟩,(R u1 Z1656 1),Z2332,(R u128 Z2887 128)⟩⟩,⟨⟨⟨Z437,Z3325,Z437,Z437⟩,⟨(R u6 Z1071 6),(R (R Z4092 u32 32) u96 96),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1843,(R u128 Z2475 128)⟩,⟨⟨Z586,Z3569,Z586,Z586⟩,Z1292,(R u71 Z1999 71),Z2676⟩,⟨⟨(R u71 Z732 71),Z3760,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1481,(R u105 Z2209 105),Z2802⟩,⟨⟨Z925,Z4023,Z925,Z925⟩,Z1710,Z2357,(R u57 (R Z2929 u41 41) 57)⟩⟩⟩,⟨⟨⟨⟨Z141,(R u57 Z3111 57),Z141,Z141⟩,⟨Z964,Z4044,Z964,Z964⟩,Z1752,Z2387⟩,⟨⟨Z484,Z3388,Z484,Z484⟩,⟨(R u7 Z1120 7),Z4114,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1886,Z2565⟩,⟨⟨(R Z632 u69 69),Z3633,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1353,Z2049,Z2712⟩,⟨⟨(R u1 Z804 1),Z3803,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1531 u96 96),Z2258,Z2833⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u128 Z3199 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z998,Z4062,Z998,Z998⟩,(R Z1794 u67 67),Z2414⟩,⟨⟨(R Z526 u67 67),Z3445,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u71 Z1156 71),Z4132,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1925 6),Z2615⟩,⟨⟨(R u70 Z668 70),Z3684,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u124 Z1405 124),Z2130,Z2755⟩,⟨⟨Z860,Z3840,Z860,Z860⟩,Z1578,(R Z2302 u41 41),Z2857⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u128 (R u124 Z3295 124) 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1039,Z4079,Z1039,Z1039⟩,Z1827,Z2437⟩,⟨⟨Z567,Z3517,Z567,Z567⟩,⟨(R u57 Z1229 57),Z4151,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1968 7),Z2648⟩,⟨⟨(R u7 Z703 7),Z3725,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1453,Z2179,Z2786⟩,⟨⟨(R Z896 u66 66),Z3883,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u105 (R u65 Z1675 65) 105),Z2336,(R u128 Z2894 128)⟩⟩,⟨⟨⟨Z450,Z3333,Z450,Z450⟩,⟨(R u6 Z1077 6),(R (R Z4096 u32 32) u96 96),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1848,(R u57 Z2493 57)⟩,⟨⟨Z599,Z3575,Z599,Z599⟩,Z1306,(R u71 Z2004 71),(R u124 Z2682 124)⟩,⟨⟨Z752,Z3765,Z752,Z752⟩,Z1490,Z2223,Z2807⟩,⟨⟨Z931,Z4027,Z931,Z931⟩,Z1720,Z2363,(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u57 Z3118 57),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z973,Z4049,Z973,Z973⟩,(R Z1768 u3 3),Z2392⟩,⟨⟨(R Z495 u3 3),Z3413,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u7 Z1127 7),Z4118,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1900 u69 69),Z2583⟩,⟨⟨(R u6 Z641 6),Z3644,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1370 u89 89) u123 123),(R Z2063 u72 72),Z2722⟩,⟨⟨Z814,Z3823,Z814,Z814⟩,Z1546,(R u124 Z2265 124),Z2839⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3231,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1002,Z4066,Z1002,Z1002⟩,Z1799,Z2421⟩,⟨⟨Z533,Z3470,Z533,Z533⟩,⟨Z1167,Z4136,Z1167,Z1167⟩,(R u70 Z1941 70),Z2619⟩,⟨⟨(R u70 Z676 70),Z3707,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1415,(R Z2140 u41 41),Z2765⟩,⟨⟨Z872,Z3866,Z872,Z872⟩,(R Z1583 u96 96),Z2311,Z2863⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),(R u128 (R u124 Z3307 124) 128),(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨Z1048,Z4083,Z1048,Z1048⟩,Z1834,(R Z2459 u64 64)⟩,⟨⟨Z574,Z3534,Z574,Z574⟩,⟨(R u57 Z1235 57),Z4156,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1977 7),Z2654⟩,⟨⟨(R u71 Z717 71),Z3739,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1462,(R Z2193 u41 41),Z2791⟩,⟨⟨Z902,Z4015,Z902,Z902⟩,Z1693,Z2341,(R u57 Z2916 57)⟩⟩,⟨⟨⟨Z460,Z3341,Z460,Z460⟩,⟨(R u70 Z1091 70),(R (R Z4101 u32 32) u96 96),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1852,(R u57 Z2502 57)⟩,⟨⟨Z609,Z3589,Z609,Z609⟩,(R (R Z1317 u89 89) u122 122),Z2017,Z2686⟩,⟨⟨Z769,Z3776,Z769,Z769⟩,(R Z1502 u32 32),Z2228,Z2811⟩,⟨⟨Z939,Z4032,Z939,Z939⟩,Z1730,Z2372,(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3158,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z977,Z4053,Z977,Z977⟩,Z1774,Z2398⟩,⟨⟨Z507,Z3427,Z507,Z507⟩,⟨(R u71 Z1142 71),Z4123,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1909 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z648 6),Z3653,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1374 u89 89) u123 123),(R u121 (R u105 Z2100 105) 121),Z2736⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3828,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1552,Z2271,Z2846⟩⟩,⟨⟨⟨(R u1 Z370 1),(R Z3235 u64 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1008,Z4070,Z1008,Z1008⟩,Z1804,Z2427⟩,⟨⟨Z553,Z3488,Z553,Z553⟩,⟨(R (R Z1187 u8 8) u32 32),Z4141,(R (R Z1187 u8 8) u32 32),(R (R Z1187 u8 8) u32 32)⟩,(R u70 Z1949 70),Z2630⟩,⟨⟨Z686,Z3713,Z686,Z686⟩,(R Z1422 u96 96),(R u105 Z2147 105),Z2770⟩,⟨⟨Z878,Z3875,Z878,Z878⟩,(R u1 Z1644 1),(R Z2326 u125 125),(R Z2881 u64 64)⟩⟩,⟨⟨⟨Z428,Z3319,Z428,Z428⟩,⟨Z1057,Z4088,Z1057,Z1057⟩,Z1838,(R u128 Z2467 128)⟩,⟨⟨Z578,Z3563,Z578,Z578⟩,⟨Z1275,Z4161,Z1275,Z1275⟩,(R u71 Z1991 71),Z2663⟩,⟨⟨(R u71 Z726 71),Z3756,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1477 u89 89) u125 125),(R u105 Z2198 105),Z2796⟩,⟨⟨Z911,(R (R Z4019 u32 32) u96 96),Z911,Z911⟩,Z1701,Z2346,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3375,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u70 Z1099 70),Z4105,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1866,Z2511⟩,⟨⟨Z616,Z3598,Z616,Z616⟩,(R Z1321 u122 122),Z2025,(R u124 Z2690 124)⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3783,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1514,Z2236,Z2815⟩,⟨⟨(R Z948 u67 67),Z4036,(R Z948 u67 67),(R Z948 u67 67)⟩,(R Z1741 u66 66),Z2378,(R u57 Z3015 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1822003 ok1822003)
