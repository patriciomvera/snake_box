import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2456732 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139104127639781) (lf 286725) (lf 286725)) (node (lf 29139809902627) (lf 3473719) (lf 29139809902627) (lf 29139809902627)) (node (lf 105015911276699) (lf 123157785346106) (lf 105015911276699) (lf 105015911276699)) (lf 120960574849172)) (node (node (lf 647215) (lf 1007715) (lf 647215) (lf 647215)) (node (lf 128104447402121) (lf 3359079) (lf 128104447402121) (lf 128104447402121)) (lf 12819341473) (lf 123709890928845)) (node (node (lf 87421443301523) (lf 2089087) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040468655) (lf 12214902838) (lf 16040468655) (lf 16040468655)) (lf 1892551) (lf 6913024035)) (node (node (lf 10805813403) (lf 3260685) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579116744491030) (lf 14630469649) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7449731147) (lf 66527500738601))) (node (node (node (lf 1597587) (lf 61030076833839) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 3350935) (lf 125905692598437) (lf 125905692598437)) (node (lf 11658617006051033448476) (lf 125358956118106) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 189124053827608)) (node (node (lf 663569) (lf 2040055) (lf 663569) (lf 663569)) (node (lf 102816082665643) (lf 3309935) (lf 102816082665643) (lf 102816082665643)) (lf 17248428193) (lf 53332690034719)) (node (node (lf 3825410071) (lf 1153061708849987774) (lf 3825410071) (lf 3825410071)) (node (lf 11879686313) (lf 16644087928) (lf 11879686313) (lf 11879686313)) (lf 127557309087880) (lf 57731139264549)) (node (node (lf 6375596059) (lf 3227927) (lf 6375596059) (lf 6375596059)) (node (lf 31339772715033) (lf 92369177608216) (lf 31339772715033) (lf 31339772715033)) (lf 1712209) (lf 2040041))) (node (node (node (lf 1122439) (lf 140203773485287) (lf 1122439) (lf 1122439)) (node (lf 88858040197222780681601030) (lf 3178833) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 139100905971885) (lf 139653278580836) (lf 139100905971885) (lf 139100905971885)) (lf 121510733373595)) (node (node (lf 12013707411) (lf 1153058410315186360) (lf 12013707411) (lf 12013707411)) (node (lf 7315234859) (lf 3187075) (lf 7315234859) (lf 7315234859)) (lf 13624713411) (lf 17114587355)) (node (node (lf 1269787) (lf 17249067233) (lf 1269787) (lf 1269787)) (node (lf 12148170915) (lf 12482723847) (lf 12148170915) (lf 12148170915)) (lf 129207314800843) (lf 130307497435301)) (node (node (lf 53328528793629) (lf 3522851) (lf 53328528793629) (lf 53328528793629)) (node (lf 101717107875993) (lf 116559507521576) (lf 101717107875993) (lf 101717107875993)) (lf 5704933395) (lf 109411845445267746617638954))) (node (node (node (lf 1417361) (lf 16040730801) (lf 1417361) (lf 1417361)) (node (lf 8486322024707362447494) (lf 3277149) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 17114325179) (lf 68725718605853)) (node (node (lf 99516071190675) (lf 70926889492541) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906218149) (lf 3178881) (lf 15906218149) (lf 15906218149)) (lf 125907840311491) (lf 123710025113761)) (node (node (lf 120409073901723) (lf 3293443) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464594523139899412) (lf 16912449543) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 13758980293) (lf 128108608643271)) (node (node (lf 2886000675) (lf 3244331) (lf 2886000675) (lf 2886000675)) (node (lf 33539064487963) (lf 128654940913716) (lf 33539064487963) (lf 33539064487963)) (lf 5704933397) (lf 1062978719843958954)))) (node (node (node (node (lf 548871) (lf 139104127639725) (lf 548871) (lf 548871)) (node (lf 55528357437477) (lf 3277113) (lf 55528357437477) (lf 55528357437477)) (node (lf 855787295844221082) (lf 136351925076026) (lf 855787295844221082) (lf 855787295844221082)) (lf 16577716375)) (node (node (lf 1695889) (lf 811059) (lf 1695889) (lf 1695889)) (node (lf 8560081976655523119240) (lf 3539303) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 17248542905) (lf 139103322218653)) (node (node (lf 10671562903) (lf 14093889002893577404510) (lf 10671562903) (lf 10671562903)) (node (lf 12819226791) (lf 14228168788) (lf 12819226791) (lf 12819226791)) (lf 15503843527) (lf 15504023779)) (node (node (lf 10805813397) (lf 3211535) (lf 10805813397) (lf 10805813397)) (node (lf 135802505322663) (lf 15301640209) (lf 135802505322663) (lf 135802505322663)) (lf 100949364644900102929465414) (lf 15638257893))) (node (node (node (lf 73733) (lf 69826438291503) (lf 73733) (lf 73733)) (node (lf 8412490009117514285188) (lf 3227973) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12685107357) (lf 138553095848026) (lf 12685107357) (lf 12685107357)) (lf 51133398278219)) (node (node (lf 1712273) (lf 17114783927) (lf 1712273) (lf 1712273)) (node (lf 129205167038635) (lf 3391859) (lf 129205167038635) (lf 129205167038635)) (lf 1153025970829394080) (lf 69825364451359)) (node (node (lf 84626873552489231146975240) (lf 70927023841401) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1466419) (lf 17046741118) (lf 1466419) (lf 1466419)) (lf 58829979623499) (lf 59930430971941)) (node (node (lf 10805829787) (lf 3195163) (lf 10805829787) (lf 10805829787)) (node (lf 66524279119913) (lf 116558433779736) (lf 66524279119913) (lf 66524279119913)) (lf 123709085573325) (lf 1925227))) (node (node (node (lf 1122313) (lf 140203773485231) (lf 1122313) (lf 1122313)) (node (lf 100616656707747) (lf 3277139) (lf 100616656707747) (lf 100616656707747)) (node (lf 34638576148527) (lf 139653412798566) (lf 34638576148527) (lf 34638576148527)) (lf 999920078253801626)) (node (node (lf 14161240211) (lf 8523849851) (lf 14161240211) (lf 14161240211)) (node (lf 4094009381) (lf 3416479) (lf 4094009381) (lf 4094009381)) (lf 15235375299) (lf 17114587343)) (node (node (lf 50031738740763) (lf 2105597) (lf 50031738740763) (lf 50031738740763)) (node (lf 12282388627) (lf 14630469639) (lf 12282388627) (lf 12282388627)) (lf 1053962173398212802) (lf 1062975421309026468)) (node (node (lf 10805829789) (lf 3211559) (lf 10805829789) (lf 10805829789)) (node (lf 16711622837) (lf 126455112319016) (lf 16711622837) (lf 16711622837)) (lf 1745107) (lf 131407546245323))) (node (node (node (lf 1417373) (lf 17248919761) (lf 1417373) (lf 1417373)) (node (lf 57728185999397) (lf 3408225) (lf 57728185999397) (lf 57728185999397)) (lf 17114325167) (lf 68725718556749)) (node (node (lf 117110136283283) (lf 14020102025499227553852) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719399) (lf 1106053) (lf 3288719399) (lf 3288719399)) (lf 15369674949) (lf 1013431976714698912)) (node (node (lf 981886983952629915) (lf 3449251) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 846777897163571364) (lf 10200743953) (lf 846777897163571364) (lf 846777897163571364)) (lf 14832771277) (lf 131407143297191)) (node (node (lf 87650737709102135901454371) (lf 3178801) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 94905178124558541550665770) (lf 102266795671606) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 6241820741) (lf 59930565189709)))) (node (node (node (node (lf 9518817198302440767492) (lf 16980484301) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 3506491) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548349) (lf 123159530176596) (lf 1548349) (lf 1548349)) (lf 135254024700054)) (node (node (lf 1433759) (lf 2023635) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 3441003) (lf 1400875) (lf 1400875)) (lf 12685090993) (lf 8265136760400524181660)) (node (node (lf 12282159251) (lf 141304358953199) (lf 12282159251) (lf 12282159251)) (node (lf 1450033) (lf 15033475168) (lf 1450033) (lf 1450033)) (lf 15637995657) (lf 15772475619)) (node (node (lf 14832345237) (lf 3326223) (lf 14832345237) (lf 14832345237)) (node (lf 9076653869361651925142) (lf 15704342545) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16040730831) (lf 15638257833))) (node (node (node (lf 1122437) (lf 17114718443) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 3227975) (lf 1368103) (lf 1368103)) (node (lf 139100906021045) (lf 128657893703776) (lf 139100906021045) (lf 139100906021045)) (lf 104576584825608357357961290)) (node (node (lf 5570207763) (lf 2039929) (lf 5570207763) (lf 5570207763)) (node (lf 129205167022243) (lf 3252619) (lf 129205167022243) (lf 129205167022243)) (lf 4765294659) (lf 140202833862875)) (node (node (lf 88520954929289) (lf 1729453183732744288) (lf 88520954929289) (lf 88520954929289)) (node (lf 3557187603) (lf 10200743943) (lf 3557187603) (lf 3557187603)) (lf 12175328513094859710530) (lf 13134568226422340206628)) (node (node (lf 10671579287) (lf 3522845) (lf 10671579287) (lf 10671579287)) (node (lf 11511308765289616048152) (lf 126454038577176) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 15101206735) (lf 59930565173323))) (node (node (node (lf 237585) (lf 16040960233) (lf 237585) (lf 237585)) (node (lf 127005875314855) (lf 3424597) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216705567) (lf 138555109113976) (lf 69823216705567) (lf 69823216705567)) (lf 53332555817045)) (node (node (lf 29139004465171) (lf 8523833451) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686315) (lf 3539325) (lf 11879686315) (lf 11879686315)) (lf 55531042021443) (lf 6510338141)) (node (node (lf 10404369013426501156891) (lf 17249018081) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1482805) (lf 15301640199) (lf 1482805) (lf 1482805)) (lf 6241755211) (lf 61029942616103)) (node (node (lf 10805813401) (lf 3375401) (lf 10805813401) (lf 10805813401)) (node (lf 16711622825) (lf 139649252048936) (lf 16711622825) (lf 16711622825)) (lf 1794259) (lf 130307900137643))) (node (node (node (lf 253969) (lf 17248886961) (lf 253969) (lf 253969)) (node (lf 89464347826474012186542088) (lf 3309923) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200551866551) (lf 123709890977997)) (node (node (lf 117110136348821) (lf 141304224653533) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243499) (lf 1187973) (lf 4228243499) (lf 4228243499)) (lf 56630151012419) (lf 1153045214430625952)) (node (node (lf 4093878299) (lf 3383707) (lf 4093878299) (lf 4093878299)) (node (lf 846777897163456660) (lf 12080021521) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906611405) (lf 8781695141208057757862)) (node (node (lf 15235063971) (lf 3375413) (lf 15235063971) (lf 15235063971)) (node (lf 94905178124557991190806554) (lf 125356540198966) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 12544200348022960848916) (lf 68726792429645)))) (node (node (node (node (lf 1204359) (lf 9298226494919463764140) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 3162431) (lf 99517413499043) (lf 99517413499043)) (node (lf 68723570860077) (lf 136353669906516) (lf 68723570860077) (lf 68723570860077)) (lf 6510256153)) (node (node (lf 1187857) (lf 1728691) (lf 1187857) (lf 1187857)) (node (lf 10994520702001000833058) (lf 3309933) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 17248526513) (lf 9298167940976408625308)) (node (node (lf 13745439023113) (lf 141304358756543) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879702701) (lf 15436128358) (lf 11879702701) (lf 11879702701)) (lf 127557309087940) (lf 15772442787)) (node (node (lf 4228128799) (lf 3195157) (lf 4228128799) (lf 4228128799)) (node (lf 1515577) (lf 16912449553) (lf 1515577) (lf 1515577)) (lf 14966972615) (lf 1908965))) (node (node (node (lf 73735) (lf 16040911055) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 3293515) (lf 56628003282983) (lf 56628003282983)) (node (lf 12685058205) (lf 126459138850916) (lf 12685058205) (lf 12685058205)) (lf 104576584825607806998102042)) (node (node (lf 5570256915) (lf 8121032761) (lf 5570256915) (lf 5570256915)) (node (lf 1053944579064422562) (lf 3449251) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5570617411) (lf 15101321375)) (node (node (lf 828750302635278484) (lf 17249067257) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3959840803) (lf 12080021511) (lf 3959840803) (lf 3959840803)) (lf 129206375243971) (lf 128108474425541)) (node (node (lf 14966579351) (lf 3359011) (lf 14966579351) (lf 14966579351)) (node (lf 136901614297269) (lf 139648178307096) (lf 136901614297269) (lf 136901614297269)) (lf 1843409) (lf 61030076801067))) (node (node (node (lf 630813) (lf 17248936169) (lf 630813) (lf 630813)) (node (lf 127005875364007) (lf 3359067) (lf 127005875364007) (lf 127005875364007)) (lf 11732696719070832476190) (lf 51133398294605)) (node (node (lf 46732801187861) (lf 8255266875) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686309) (lf 3441023) (lf 11879686309) (lf 11879686309)) (lf 13758931139) (lf 123710025212113)) (node (node (lf 120407060603027) (lf 3195139) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538930286629) (lf 15704342535) (lf 33538930286629) (lf 33538930286629)) (lf 7315497029) (lf 13208364209916567371814)) (node (node (lf 1335331) (lf 3506473) (lf 1335331) (lf 1335331)) (node (lf 1531963) (lf 119858847760436) (lf 1531963) (lf 1531963)) (lf 14698569875) (lf 1071986469458690250))) (node (node (node (lf 385031) (lf 1071986469257216176) (lf 385031) (lf 385031)) (node (lf 101716168335525) (lf 3424613) (lf 101716168335525) (lf 101716168335525)) (lf 140200551833759) (lf 139103053766869)) (node (node (lf 1237015) (lf 140754468700348) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 11275378728) (lf 7449600047) (lf 7449600047)) (lf 1630403) (lf 6778806339)) (node (node (lf 4093878293) (lf 3293449) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579666835947558) (lf 12482723857) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6376005711) (lf 1908841)) (node (node (lf 12013887651) (lf 3522869) (lf 12013887651) (lf 12013887651)) (node (lf 103916399648939) (lf 138550679928886) (lf 103916399648939) (lf 103916399648939)) (lf 990909030104334484) (lf 15906726117))))) (node (node (node (node (node (lf 548869) (lf 130307900350669) (lf 548869) (lf 548869)) (node (lf 55528088969251) (lf 3522871) (lf 55528088969251) (lf 55528088969251)) (node (lf 105015911211163) (lf 125356808634426) (lf 105015911211163) (lf 105015911211163)) (lf 14161600663)) (node (node (lf 9961593105864873607174) (lf 1007699) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 97318121808009) (lf 3408231) (lf 97318121808009) (lf 97318121808009)) (lf 17248542909) (lf 139103322218709)) (node (node (lf 100615582834835) (lf 70927023726655) (lf 100615582834835) (lf 100615582834835)) (node (lf 11745452199) (lf 12482723845) (lf 11745452199) (lf 11745452199)) (lf 13893165251) (lf 7181459523)) (node (node (lf 10537361557) (lf 3293453) (lf 10537361557) (lf 10537361557)) (node (lf 101717107957911) (lf 14630920282) (lf 101717107957911) (lf 101717107957911)) (lf 6375989319) (lf 1621361843598295080))) (node (node (node (lf 1597603) (lf 69826438324303) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 3547567) (lf 125906229469349) (lf 125906229469349)) (node (lf 11658900734477227884572) (lf 126458467762266) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 1794139)) (node (node (lf 1187977) (lf 16712130743) (lf 1187977) (lf 1187977)) (node (lf 129204361732267) (lf 3342703) (lf 129204361732267) (lf 129204361732267)) (lf 855787295642878112) (lf 69825498701903)) (node (node (lf 1677893641) (lf 1153061708313116862) (lf 1677893641) (lf 1677893641)) (node (lf 11879686313) (lf 16912449541) (lf 11879686313) (lf 11879686313)) (lf 127557309071496) (lf 59930162520101)) (node (node (lf 4228112407) (lf 3277079) (lf 4228112407) (lf 4228112407)) (node (lf 66524279136297) (lf 98966247473176) (lf 66524279136297) (lf 66524279136297)) (lf 53331750412365) (lf 16712016041))) (node (node (node (lf 1237127) (lf 131407411994831) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 3211601) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 139100905971869) (lf 128658296356966) (lf 139100905971869) (lf 139100905971869)) (lf 122610245001371)) (node (node (lf 10403111059) (lf 140754200477880) (lf 10403111059) (lf 10403111059)) (node (lf 3288703013) (lf 3219847) (lf 3288703013) (lf 3288703013)) (lf 15235326147) (lf 14967070879)) (node (node (lf 32437673631771) (lf 17249050873) (lf 32437673631771) (lf 32437673631771)) (node (lf 12148170899) (lf 12483354682) (lf 12148170899) (lf 12148170899)) (lf 129207314768067) (lf 1062977070778040516)) (node (node (lf 53328528793625) (lf 3178789) (lf 53328528793625) (lf 53328528793625)) (node (lf 136901614297241) (lf 119858042454056) (lf 136901614297241) (lf 136901614297241)) (lf 6107586627) (lf 109412288176133265261412394))) (node (node (node (lf 1679505) (lf 17248919785) (lf 1679505) (lf 1679505)) (node (lf 8486322024707295297670) (lf 3318163) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12819292335) (lf 68725987057749)) (node (node (lf 117108257235091) (lf 70926889361469) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906349229) (lf 3211649) (lf 15906349229) (lf 15906349229)) (lf 125908377182403) (lf 141302345490593)) (node (node (lf 120409073868947) (lf 3326211) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464596172608667668) (lf 16912539772) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832738507) (lf 131407277777063)) (node (node (lf 3422871587) (lf 3260715) (lf 3422871587) (lf 3422871587)) (node (lf 34638576115755) (lf 136351522422836) (lf 34638576115755) (lf 34638576115755)) (lf 51132995625029) (lf 1071985919098699946)))) (node (node (node (node (lf 286739) (lf 16980484325) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 3359035) (lf 55528894308389) (lf 55528894308389)) (node (lf 855787295844155546) (lf 138550948364346) (lf 855787295844155546) (lf 855787295844155546)) (lf 135254830104774)) (node (node (lf 1302663) (lf 679987) (lf 1302663) (lf 1302663)) (node (lf 8560118005452542083208) (lf 3228009) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12819243169) (lf 139103053717709)) (node (node (lf 12282175639) (lf 14093889002893577404478) (lf 12282175639) (lf 12282175639)) (node (lf 16040452263) (lf 14630469637) (lf 16040452263) (lf 16040452263)) (lf 14027382981) (lf 15772459235)) (node (node (lf 12684894365) (lf 3244303) (lf 12684894365) (lf 12684894365)) (node (lf 135801968320663) (lf 15302008932) (lf 135801968320663) (lf 135801968320663)) (lf 14027448523) (lf 128108608659625))) (node (node (node (lf 172037) (lf 13503516619794991923246) (lf 172037) (lf 172037)) (node (lf 8412526037914533249156) (lf 3342661) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16980091067) (lf 139652607492186) (lf 16980091067) (lf 16980091067)) (lf 51133398278171)) (node (node (lf 1204243) (lf 2023655) (lf 1204243) (lf 1204243)) (node (lf 102816082649251) (lf 3424627) (lf 102816082649251) (lf 102816082649251)) (lf 1153025970560958624) (lf 12913153249393756454942)) (node (node (lf 88520954929301) (lf 70927023841377) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691421747) (lf 139271) (lf 3691421747) (lf 3691421747)) (lf 58829979639883) (lf 57731139018789)) (node (node (lf 10805829783) (lf 3244315) (lf 10805829783) (lf 10805829783)) (node (lf 66524279119897) (lf 119856968712216) (lf 66524279119897) (lf 66524279119897)) (lf 14027448525) (lf 61030211084387))) (node (node (node (lf 9739988966106397196292) (lf 140203773452495) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127004935774371) (lf 3342675) (lf 127004935774371) (lf 127004935774371)) (node (lf 34638576148511) (lf 136355146301546) (lf 34638576148511) (lf 34638576148511)) (lf 990912328639266970)) (node (node (lf 7748434236364146507923) (lf 8389615723) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315234853) (lf 3441021) (lf 7315234853) (lf 7315234853)) (lf 8338874188302428700867) (lf 17114587295)) (node (node (lf 50031738707987) (lf 17249050849) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550824099) (lf 14630838362) (lf 12550824099) (lf 12550824099)) (lf 1679437) (lf 1062977070777794724)) (node (node (lf 10805829785) (lf 3227943) (lf 10805829785) (lf 10805829785)) (node (lf 101716973658265) (lf 128654135607336) (lf 101716973658265) (lf 101716973658265)) (lf 14698586323) (lf 131407546245291))) (node (node (node (lf 1679517) (lf 17248919729) (lf 1679517) (lf 1679517)) (node (lf 89462576903014139050622984) (lf 3440993) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 17114325151) (lf 68725718556701)) (node (node (lf 99516339658901) (lf 14020102025499227422780) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228259887) (lf 139269) (lf 4228259887) (lf 4228259887)) (lf 125908377247941) (lf 1153045214564941984)) (node (node (lf 981886983818403986) (lf 3482023) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 846777897163571348) (lf 10201735192) (lf 846777897163571348) (lf 846777897163571348)) (lf 15906513101) (lf 135805189808295)) (node (node (lf 11208532131) (lf 3211569) (lf 11208532131) (lf 11208532131)) (node (lf 94905178124558541550665754) (lf 116560447045686) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6241820693) (lf 59930565189677)))) (node (node (node (node (lf 1204357) (lf 16980484269) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 3522875) (lf 95119098552483) (lf 95119098552483)) (node (lf 33539064504365) (lf 125358553464916) (lf 33539064504365) (lf 33539064504365)) (lf 135254830006422)) (node (node (lf 1695903) (lf 2023603) (lf 1695903) (lf 1695903)) (node (lf 58827831877675) (lf 3457387) (lf 58827831877675) (lf 58827831877675)) (lf 12685090977) (lf 9298167940976811344028)) (node (node (lf 12282224791) (lf 141304358953151) (lf 12282224791) (lf 12282224791)) (node (lf 26941189365801) (lf 15301640197) (lf 26941189365801) (lf 26941189365801)) (lf 15638077637) (lf 15504007363)) (node (node (lf 14832607389) (lf 3391763) (lf 14832607389) (lf 14832607389)) (node (lf 9076626847213796245654) (lf 15704662122) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 13893198023) (lf 16712016103))) (node (node (node (lf 1220741) (lf 16040943823) (lf 1220741) (lf 1220741)) (node (lf 30239321546787) (lf 3342663) (lf 30239321546787) (lf 30239321546787)) (node (lf 139100906021037) (lf 136354475212896) (lf 139100906021037) (lf 139100906021037)) (lf 104576584825608357357961242)) (node (node (lf 1812127763) (lf 8658034793) (lf 1812127763) (lf 1812127763)) (node (lf 837765199746654370) (lf 3375481) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033730115) (lf 123710025195679)) (node (node (lf 88520954912905) (lf 17249067261) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959873587) (lf 10201653272) (lf 3959873587) (lf 3959873587)) (lf 120410416455883) (lf 13134550210374361710628)) (node (node (lf 12819095707) (lf 3178785) (lf 12819095707) (lf 12819095707)) (node (lf 12416639157) (lf 128653061865496) (lf 12416639157) (lf 12416639157)) (lf 15101206733) (lf 59930565173291))) (node (node (node (lf 368657) (lf 17248936173) (lf 368657) (lf 368657)) (node (lf 100617059360931) (lf 3473749) (lf 100617059360931) (lf 100617059360931)) (node (lf 69823216672815) (lf 139654620758136) (lf 69823216672815) (lf 69823216672815)) (lf 53332555817037)) (node (node (lf 46732801122323) (lf 8523833435) (lf 46732801122323) (lf 46732801122323)) (node (lf 11611234469) (lf 3359103) (lf 11611234469) (lf 11611234469)) (lf 55531042086981) (lf 6510338129)) (node (node (lf 102815008792731) (lf 2105569) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661834789) (lf 15301927012) (lf 33538661834789) (lf 33538661834789)) (lf 7315497035) (lf 61029808365607)) (node (node (lf 15100813469) (lf 3408169) (lf 15100813469) (lf 15100813469)) (node (lf 16711622809) (lf 100067638165556) (lf 16711622809) (lf 16711622809)) (lf 1728707) (lf 131407411962059))) (node (node (node (lf 385041) (lf 15638077617) (lf 385041) (lf 385041)) (node (lf 89464347826477860678582280) (lf 3342691) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200551866543) (lf 139103322218715)) (node (node (lf 6641530511650192507012) (lf 139104127525053) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468971) (lf 10200743941) (lf 7449468971) (lf 7449468971)) (lf 1468216364241534982) (lf 1859683)) (node (node (lf 6241361947) (lf 3178761) (lf 6241361947) (lf 6241361947)) (node (lf 1499191) (lf 12080783412) (lf 1499191) (lf 1499191)) (lf 8707854109071898132676) (lf 9076843046387410583718)) (node (node (lf 11476983971) (lf 3391797) (lf 11476983971) (lf 11476983971)) (node (lf 105016045559987) (lf 126456051843126) (lf 105016045559987) (lf 105016045559987)) (lf 121510330785989) (lf 68726792429613)))) (node (node (node (node (lf 1335431) (lf 1957999) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 3211583) (lf 125905692565667) (lf 125905692565667)) (node (lf 68723570860061) (lf 138552693194836) (lf 68723570860061) (lf 68723570860061)) (lf 8120868889)) (node (node (lf 139273) (lf 135255098540210) (lf 139273) (lf 139273)) (node (lf 10994736874783114616866) (lf 3342701) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 17248526497) (lf 1826911)) (node (node (lf 1677910037) (lf 140203773386943) (lf 1677910037) (lf 1677910037)) (node (lf 11879702697) (lf 15704342533) (lf 11879702697) (lf 11879702697)) (lf 114362498449544) (lf 8634112179769926238370)) (node (node (lf 6375612447) (lf 3227925) (lf 6375612447) (lf 6375612447)) (node (lf 31339772813353) (lf 16912621692) (lf 31339772813353) (lf 31339772813353)) (lf 16040714439) (lf 15638241449))) (node (node (node (lf 188423) (lf 16040911023) (lf 188423) (lf 188423)) (node (lf 56628540153895) (lf 3342667) (lf 56628540153895) (lf 56628540153895)) (node (lf 16980091061) (lf 128658162139236) (lf 16980091061) (lf 16980091061)) (lf 122610379350227)) (node (node (lf 82814444134824463330082835) (lf 1693423836756508728) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1417261) (lf 3473785) (lf 1417261) (lf 1417261)) (lf 5570650179) (lf 140202833862863)) (node (node (lf 828746454143238280) (lf 17249067257) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3959840787) (lf 12080701492) (lf 3959840787) (lf 3959840787)) (lf 129207314784459) (lf 130307497681093)) (node (node (lf 14966841503) (lf 3391779) (lf 14966841503) (lf 14966841503)) (node (lf 12416639145) (lf 98967321215016) (lf 12416639145) (lf 12416639145)) (lf 1728595) (lf 58830516477995))) (node (node (node (lf 630829) (lf 16040927409) (lf 630829) (lf 630829)) (node (lf 6715398561535624495238) (lf 3391835) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12819325111) (lf 68725718605909)) (node (node (lf 83417800140907063963435012) (lf 8255135803) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685025453) (lf 3473791) (lf 12685025453) (lf 12685025453)) (lf 14295802051) (lf 141302345490653)) (node (node (lf 120409073885339) (lf 3219847) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464596172608782372) (lf 15704580202) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7315628109) (lf 13208337187768711561254)) (node (node (lf 2617548835) (lf 3522857) (lf 2617548835) (lf 2617548835)) (node (lf 34638710399019) (lf 123157382692916) (lf 34638710399019) (lf 34638710399019)) (lf 1744981) (lf 1071986469458690218))) (node (node (node (lf 647175) (lf 1153052362329948336) (lf 647175) (lf 647175)) (node (lf 92919941079177) (lf 3457381) (lf 92919941079177) (lf 92919941079177)) (lf 9371806279240076607646) (lf 121510733455517)) (node (node (lf 30238247673875) (lf 1153060608667254972) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702699) (lf 12080021509) (lf 11879702699) (lf 11879702699)) (lf 15503777987) (lf 6778806307)) (node (node (lf 6241361941) (lf 3178765) (lf 6241361941) (lf 6241361941)) (node (lf 11437260579666835947542) (lf 12483436602) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7449747535) (lf 66527500755045)) (node (node (lf 15235113123) (lf 3359031) (lf 15235113123) (lf 15235113123)) (node (lf 103916399648923) (lf 139650191573046) (lf 103916399648923) (lf 103916399648923)) (lf 120960574963860) (lf 16980484331))))) (node (node (node (node (node (lf 155655) (lf 130307900350637) (lf 155655) (lf 155655)) (node (lf 55528894275619) (lf 3178809) (lf 55528894275619) (lf 55528894275619)) (node (lf 102816351084699) (lf 126456320278586) (lf 102816351084699) (lf 102816351084699)) (lf 16577716423)) (node (node (lf 1302673) (lf 1007667) (lf 1302673) (lf 1302673)) (node (lf 6789194545579406164104) (lf 3424615) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12819308721) (lf 123709890928797)) (node (node (lf 10268893331) (lf 70927023595583) (lf 10268893331) (lf 10268893331)) (node (lf 12819226795) (lf 12483338298) (lf 12819226795) (lf 12819226795)) (lf 127007486173379) (lf 7181459491)) (node (node (lf 12684861595) (lf 3326221) (lf 12684861595) (lf 12684861595)) (node (lf 105015777091735) (lf 15033171985) (lf 105015777091735) (lf 105015777091735)) (lf 7449731143) (lf 15638257893))) (node (node (node (lf 873787397950718084) (lf 69826438324271) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 3178821) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685107381) (lf 128657491050586) (lf 12685107381) (lf 12685107381)) (lf 52233044189259)) (node (node (lf 1319057) (lf 17114783975) (lf 1319057) (lf 1319057)) (node (lf 102815948431523) (lf 3482023) (lf 102815948431523) (lf 102815948431523)) (lf 1153025970829459632) (lf 69825498701855)) (node (node (lf 3825410069) (lf 1148553160883421374) (lf 3825410069) (lf 3825410069)) (node (lf 1450157) (lf 16912523388) (lf 1450157) (lf 1450157)) (lf 1663051) (lf 55531981545509)) (node (node (lf 6375596055) (lf 3490073) (lf 6375596055) (lf 6375596055)) (node (lf 66524279136281) (lf 100065759117336) (lf 66524279136281) (lf 66524279136281)) (lf 1513254010252525584) (lf 1908905))) (node (node (node (lf 1368199) (lf 131407411994799) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 3162451) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9298010295745849426076) (lf 136354877866086) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 999920078253867210)) (node (node (lf 12013723795) (lf 136905708339384) (lf 12013723795) (lf 12013723795)) (node (lf 4094042157) (lf 3375485) (lf 4094042157) (lf 4094042157)) (lf 13624729795) (lf 140202699612367)) (node (node (lf 50029859676187) (lf 17249050873) (lf 50029859676187) (lf 50029859676187)) (node (lf 12550856883) (lf 14227767303) (lf 12550856883) (lf 12550856883)) (lf 981897982156300482) (lf 1062977070778040484)) (node (node (lf 53328528777241) (lf 3195173) (lf 53328528777241) (lf 53328528777241)) (node (lf 12416622761) (lf 123156577386536) (lf 12416622761) (lf 12416622761)) (lf 6107586579) (lf 109412288167125515646877738))) (node (node (node (lf 1286277) (lf 15906709713) (lf 1286277) (lf 1286277)) (node (lf 1384489) (lf 3342687) (lf 1384489) (lf 1384489)) (lf 12819292319) (lf 68725987057741)) (node (node (lf 99516339626131) (lf 68726792364093) (lf 99516339626131) (lf 99516339626131)) (node (lf 8707709976289488486564) (lf 1105925) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14295867589) (lf 123709890896033)) (node (node (lf 837756402579759250) (lf 3350935) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916265447573) (lf 17046683655) (lf 103916265447573) (lf 103916265447573)) (lf 15906480331) (lf 131407143526599)) (node (node (lf 6644097059) (lf 3309867) (lf 6644097059) (lf 6644097059)) (node (lf 34638576115739) (lf 138550545711156) (lf 34638576115739) (lf 34638576115739)) (lf 51132995624981) (lf 1941613)))) (node (node (node (node (lf 548883) (lf 15906676941) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 3391803) (lf 55528894341157) (lf 55528894341157)) (node (lf 846779546229620890) (lf 139650460008506) (lf 846779546229620890) (lf 846779546229620890)) (lf 122059885166742)) (node (node (lf 1433735) (lf 1666398938913718322) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123400) (lf 3359083) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 17248542897) (lf 139103053717661)) (node (node (lf 100615985488019) (lf 14093889002893577273406) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040583343) (lf 14630821978) (lf 16040583343) (lf 16040583343)) (lf 15637995717) (lf 15369789635)) (node (node (lf 14832378013) (lf 3260687) (lf 14832378013) (lf 14832378013)) (node (lf 7010591510958326464662) (lf 15435874321) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14027448519) (lf 16712016103))) (node (node (node (lf 303109) (lf 13503584176538449985582) (lf 303109) (lf 303109)) (node (lf 8412526040113556504708) (lf 3162439) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 103916399665325) (lf 125359358771296) (lf 103916399665325) (lf 103916399665325)) (lf 52232909905995)) (node (node (lf 1543675923) (lf 16577781943) (lf 1543675923) (lf 1543675923)) (node (lf 129204361715875) (lf 3473779) (lf 129204361715875) (lf 129204361715875)) (lf 1153024871049330848) (lf 15101321435)) (node (node (lf 84122774184073) (lf 70927023808609) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959857203) (lf 1187847) (lf 3959857203) (lf 3959857203)) (lf 58829979607107) (lf 59930162274341)) (node (node (lf 12819112095) (lf 3277083) (lf 12819112095) (lf 12819112095)) (node (lf 66524279021593) (lf 123155503644696) (lf 66524279021593) (lf 66524279021593)) (lf 15101206735) (lf 61030211084363))) (node (node (node (lf 11342651529) (lf 140203773452463) (lf 11342651529) (lf 11342651529)) (node (lf 100617059377319) (lf 3375445) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823216705591) (lf 138554169589866) (lf 69823216705591) (lf 69823216705591)) (lf 999919527894007962)) (node (node (lf 1220629) (lf 8389615707) (lf 1220629) (lf 1220629)) (node (lf 7315365933) (lf 3473789) (lf 7315365933) (lf 7315365933)) (lf 1613893) (lf 9371954918371161129118)) (node (node (lf 10404224882845128286226) (lf 17249018081) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550824083) (lf 15033171975) (lf 12550824083) (lf 12550824083)) (lf 5436448843) (lf 1892455)) (node (node (lf 123705863954585) (lf 3309863) (lf 123705863954585) (lf 123705863954585)) (node (lf 136901614280857) (lf 136350717116456) (lf 136901614280857) (lf 136901614280857)) (lf 14295916739) (lf 130307900334283))) (node (node (node (lf 1679533) (lf 15906513073) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678582308) (lf 3490145) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 105015911309487) (lf 105180088500219139439820828)) (node (node (lf 117108525703317) (lf 14020088513050138345532) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449485359) (lf 1187845) (lf 7449485359) (lf 7449485359)) (lf 8412670172895966150788) (lf 9445746397716005126304)) (node (node (lf 1286173) (lf 3514795) (lf 1286173) (lf 1286173)) (node (lf 828761849185206420) (lf 11274616849) (lf 828761849185206420) (lf 828761849185206420)) (lf 14832738501) (lf 9076870068535266394310)) (node (node (lf 11476967587) (lf 3244337) (lf 11476967587) (lf 11476967587)) (node (lf 94905178124558541550600218) (lf 119858981978166) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 5704818709) (lf 68726792478797)))) (node (node (node (node (lf 1335429) (lf 139104127590605) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 3178813) (lf 99517145063587) (lf 99517145063587)) (node (lf 33539064504349) (lf 126458065109076) (lf 33539064504349) (lf 33539064504349)) (lf 1108007568218308758)) (node (node (lf 1695919) (lf 1859795) (lf 1695919) (lf 1695919)) (node (lf 58827831894059) (lf 3539307) (lf 58827831894059) (lf 58827831894059)) (lf 17248526521) (lf 9298167940976811278492)) (node (node (lf 6715326495144419672198) (lf 141304358887647) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1369121227842879504) (lf 15301910628) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 14027366537) (lf 15504007331)) (node (node (lf 8117414157133615939732) (lf 3522835) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9076653869361651826838) (lf 16643981329) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14966972619) (lf 15638257833))) (node (node (node (lf 1351813) (lf 16040943791) (lf 1351813) (lf 1351813)) (node (lf 56627600613411) (lf 3162443) (lf 56627600613411) (lf 56627600613411)) (node (lf 139100906021021) (lf 138553498501216) (lf 139100906021021) (lf 139100906021021)) (lf 104576584825608357357895706)) (node (node (lf 5570224147) (lf 70926621024313) (lf 5570224147) (lf 5570224147)) (node (lf 1053937981860438178) (lf 3408249) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5570601027) (lf 15101321423)) (node (node (lf 6789122479188201341064) (lf 141304359002337) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3691405347) (lf 11274616839) (lf 3691405347) (lf 3691405347)) (lf 129206509478091) (lf 13134568224772871192612)) (node (node (lf 14966579355) (lf 3211553) (lf 14966579355) (lf 14966579355)) (node (lf 101717107974313) (lf 136349643374616) (lf 101717107974313) (lf 101717107974313)) (lf 1712333) (lf 59930564976683))) (node (node (node (lf 630801) (lf 16040960209) (lf 630801) (lf 630801)) (node (lf 127005338427555) (lf 3490133) (lf 127005338427555) (lf 127005338427555)) (node (lf 69823216672799) (lf 139654889193596) (lf 69823216672799) (lf 69823216672799)) (lf 68725987057755)) (node (node (lf 29139004497941) (lf 8523833403) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992683) (lf 3383707) (lf 12684992683) (lf 12684992683)) (lf 11953868503918561476612) (lf 6510321745)) (node (node (lf 120407194837147) (lf 3162371) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661834773) (lf 15435874311) (lf 33538661834773) (lf 33538661834773)) (lf 7315529805) (lf 56631493189671)) (node (node (lf 15100813465) (lf 3424553) (lf 15100813465) (lf 15100813465)) (node (lf 136901614182553) (lf 102266661453876) (lf 136901614182553) (lf 136901614182553)) (lf 1728659) (lf 131407411765419))) (node (node (node (lf 647185) (lf 1153052362330144976) (lf 647185) (lf 647185)) (node (lf 89464347826477860678565896) (lf 3375461) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200551866527) (lf 123709890977949)) (node (node (lf 7822122132367603810436) (lf 140754468831452) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243495) (lf 10201636888) (lf 4228243495) (lf 4228243495)) (lf 1468229558381068294) (lf 6913040483)) (node (node (lf 2214830101) (lf 3211529) (lf 2214830101) (lf 2214830101)) (node (lf 34638441930791) (lf 12214255633) (lf 34638441930791) (lf 34638441930791)) (lf 1695823) (lf 9076870068535266164902)) (node (node (lf 12013854883) (lf 3424565) (lf 12013854883) (lf 12013854883)) (node (lf 105016045559979) (lf 128655075131446) (lf 105016045559979) (lf 105016045559979)) (lf 121510330671253) (lf 13429720636300764741676)))) (node (node (node (node (lf 1597575) (lf 69826438324327) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 3277119) (lf 125906229436579) (lf 125906229436579)) (node (lf 68723570810925) (lf 139652204838996) (lf 68723570810925) (lf 68723570810925)) (lf 8120967193)) (node (node (lf 270353) (lf 17114800375) (lf 270353) (lf 270353)) (node (lf 10994736881380318609451) (lf 3211631) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 12416589985) (lf 53332690034767)) (node (node (lf 2214797335) (lf 1153061708850118878) (lf 2214797335) (lf 2214797335)) (node (lf 11879702697) (lf 15704563818) (lf 11879702697) (lf 11879702697)) (lf 1044949476048404616) (lf 1876069)) (node (node (lf 2080595991) (lf 3277077) (lf 2080595991) (lf 2080595991)) (node (lf 31339772813337) (lf 17046683665) (lf 31339772813337) (lf 31339772813337)) (lf 16040845519) (lf 16712016101))) (node (node (node (lf 319495) (lf 17114718415) (lf 319495) (lf 319495)) (node (lf 56628540137507) (lf 3457357) (lf 56628540137507) (lf 56628540137507)) (node (lf 16980091053) (lf 136354743648356) (lf 16980091053) (lf 16980091053)) (lf 122610379350219)) (node (node (lf 10134659219) (lf 136905775456441) (lf 10134659219) (lf 10134659219)) (node (lf 3020251173) (lf 3506553) (lf 3020251173) (lf 3020251173)) (lf 6644392003) (lf 140202833862815)) (node (node (lf 828750302635278472) (lf 17249067233) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12282405043) (lf 12214255623) (lf 12282405043) (lf 12282405043)) (lf 120410416439491) (lf 125909316706469)) (node (node (lf 8191210140627843104918) (lf 3424547) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12416639129) (lf 100066832859176) (lf 12416639129) (lf 12416639129)) (lf 6107603027) (lf 109412288176133265261609034))) (node (node (node (lf 9887797121271134814212) (lf 17248936145) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486285992611741450374) (lf 3440987) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12819325103) (lf 51133398294557)) (node (node (lf 83418980732527781374738436) (lf 2072701) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906250925) (lf 3506559) (lf 15906250925) (lf 15906250925)) (lf 15369543875) (lf 123710025212065)) (node (node (lf 102815008776339) (lf 3227907) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464596172608782356) (lf 16643981319) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 100344827939109294114947140) (lf 13208364209916567142438)) (node (node (lf 2885984291) (lf 3162411) (lf 2885984291) (lf 2885984291)) (node (lf 34638710399003) (lf 125356405981236) (lf 34638710399003) (lf 34638710399003)) (lf 6241820755) (lf 8781713157805590528170))) (node (node (node (lf 385055) (lf 1153052362061512880) (lf 385055) (lf 385055)) (node (lf 128104447402149) (lf 3506533) (lf 128104447402149) (lf 128104447402149)) (lf 12819341497) (lf 139103053766861)) (node (node (lf 30238650343447) (lf 139104060407996) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702695) (lf 12080685108) (lf 11879702695) (lf 11879702695)) (lf 1695943) (lf 7181492323)) (node (node (lf 6241624093) (lf 3195149) (lf 6241624093) (lf 6241624093)) (node (lf 11437233557518980268054) (lf 14227767313) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5302214727) (lf 57731273498665)) (node (node (lf 8338730055520019054755) (lf 3408183) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 103916399583387) (lf 116560715481146) (lf 103916399583387) (lf 103916399583387)) (lf 117112082825364) (lf 15906726093))))) (node (node (node (node (node (lf 286727) (lf 139104127639757) (lf 286727) (lf 286727)) (node (lf 29140078370853) (lf 3211577) (lf 29140078370853) (lf 29140078370853)) (node (lf 855787295844221098) (lf 128655343566906) (lf 855787295844221098) (lf 855787295844221098)) (lf 14966907031)) (node (node (lf 1433745) (lf 811091) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123428) (lf 3457383) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12819308705) (lf 139103322218701)) (node (node (lf 100615985504407) (lf 69826438225983) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452267) (lf 14227767301) (lf 16040452267) (lf 16040452267)) (lf 15503777987) (lf 106993846205060452603936802)) (node (node (lf 14832345243) (lf 3162383) (lf 14832345243) (lf 14832345243)) (node (lf 105015642742935) (lf 15033573472) (lf 105015642742935) (lf 105015642742935)) (lf 7449862223) (lf 136904835916005))) (node (node (node (lf 1089541) (lf 69826438291535) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 3195205) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12685107373) (lf 136354072559706) (lf 12685107373) (lf 12685107373)) (lf 52233044189211)) (node (node (lf 1450129) (lf 2089207) (lf 1450129) (lf 1450129)) (node (lf 129204227498147) (lf 3359091) (lf 129204227498147) (lf 129204227498147)) (lf 1153025970829459616) (lf 69825364451407)) (node (node (lf 2214797321) (lf 2105473) (lf 2214797321) (lf 2214797321)) (node (lf 1450153) (lf 17046683653) (lf 1450153) (lf 1450153)) (lf 58829040083011) (lf 59930430971973)) (node (node (lf 6375858207) (lf 3162395) (lf 6375858207) (lf 6375858207)) (node (lf 31339638497305) (lf 102264782405656) (lf 31339638497305) (lf 31339638497305)) (lf 14027448525) (lf 16712016041))) (node (node (node (lf 1630343) (lf 140203773485263) (lf 1630343) (lf 1630343)) (node (lf 96218610196643) (lf 3227987) (lf 96218610196643) (lf 96218610196643)) (node (lf 1564735) (lf 138553901154406) (lf 1564735) (lf 1564735)) (lf 999920078253867162)) (node (node (lf 12013756563) (lf 140754200363192) (lf 12013756563) (lf 12013756563)) (node (lf 7315267629) (lf 3391869) (lf 7315267629) (lf 7315267629)) (lf 15235342531) (lf 140202699612319)) (node (node (lf 50031738724379) (lf 17249050849) (lf 50031738724379) (lf 50031738724379)) (node (lf 12282388643) (lf 14228185172) (lf 12282388643) (lf 12282388643)) (lf 1053955576194228418) (lf 1044961022799544484)) (node (node (lf 10625473221738958618640) (lf 3227941) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12416622745) (lf 125355600674856) (lf 12416622745) (lf 12416622745)) (lf 12470404363979179180050) (lf 109412288176132714901618730))) (node (node (node (lf 1679493) (lf 15906709681) (lf 1679493) (lf 1679493)) (node (lf 31338833174565) (lf 3375457) (lf 31338833174565) (lf 31338833174565)) (lf 17114325175) (lf 68725987057693)) (node (node (lf 117108525670547) (lf 14020102025499227553884) (lf 117108525670547) (lf 117108525670547)) (node (lf 1433647) (lf 1089543) (lf 1433647) (lf 1433647)) (lf 15369609413) (lf 1153045214564942032)) (node (node (lf 981871590655615122) (lf 3416479) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103915996881045) (lf 17046757502) (lf 103915996881045) (lf 103915996881045)) (lf 14027432133) (lf 135805726941351)) (node (node (lf 6644129827) (lf 3522861) (lf 6644129827) (lf 6644129827)) (node (lf 34638576050203) (lf 139650057355316) (lf 34638576050203) (lf 34638576050203)) (lf 46734814781461) (lf 68726792478821)))) (node (node (node (node (lf 548899) (lf 15906676909) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 3440955) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 855786745484361882) (lf 119860995244116) (lf 855786745484361882) (lf 855786745484361882)) (lf 135254830104726)) (node (node (lf 1695879) (lf 2023651) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034107016) (lf 3391851) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 17248542881) (lf 9298167940976811344076)) (node (node (lf 10671546515) (lf 14093884496544365527102) (lf 10671546515) (lf 10671546515)) (node (lf 8781505959783715651750) (lf 15033171973) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027382921) (lf 15369789603)) (node (node (lf 12684861589) (lf 3293455) (lf 12684861589) (lf 12684861589)) (node (lf 9076653869361651925158) (lf 15436226662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14966989007) (lf 1908967))) (node (node (node (lf 565253) (lf 16040943847) (lf 565253) (lf 565253)) (node (lf 8412526040113757855876) (lf 3211591) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 103916399665309) (lf 126458870415456) (lf 103916399665309) (lf 103916399665309)) (lf 52232909905947)) (node (node (lf 1812111379) (lf 2023607) (lf 1812111379) (lf 1812111379)) (node (lf 129205167055019) (lf 3539315) (lf 129205167055019) (lf 129205167055019)) (lf 1597507) (lf 123710025195727)) (node (node (lf 101715094462613) (lf 70926889590881) (lf 101715094462613) (lf 101715094462613)) (node (lf 3557187619) (lf 1187975) (lf 3557187619) (lf 3557187619)) (lf 12175256455500821782594) (lf 13134568226422340206660)) (node (node (lf 14966595743) (lf 3440925) (lf 14966595743) (lf 14966595743)) (node (lf 11511308765289750265880) (lf 125354526933016) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 1712335) (lf 61030211084331))) (node (node (node (lf 6198790635083801870468) (lf 9372022478413690945710) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338443943) (lf 3391829) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823216705583) (lf 139653681234026) (lf 69823216705583) (lf 69823216705583)) (lf 1810525)) (node (node (lf 29138736029715) (lf 8389615675) (lf 29138736029715) (lf 29138736029715)) (node (lf 90673421238059478307651620) (lf 3506557) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 55530505150531) (lf 1843297)) (node (node (lf 10404368998033204142098) (lf 2105593) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 6863008549520194945170) (lf 15033491552) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 5167996997) (lf 61029942616163)) (node (node (lf 15100813471) (lf 3326247) (lf 15100813471) (lf 15100813471)) (node (lf 12416524441) (lf 138549740404776) (lf 12416524441) (lf 12416524441)) (lf 14295916691) (lf 130307900334251))) (node (node (node (lf 918828892453732484) (lf 17248886993) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347790445215167578120) (lf 3514795) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 105015911309471) (lf 123709890978005)) (node (node (lf 117110136316053) (lf 14020102025498287898684) (lf 117110136316053) (lf 117110136316053)) (node (lf 3154468903) (lf 1089553) (lf 3154468903) (lf 3154468903)) (lf 1630279) (lf 1153045214564843680)) (node (node (lf 1946378261) (lf 3547567) (lf 1946378261) (lf 1946378261)) (node (lf 846776247694688404) (lf 11275477032) (lf 846776247694688404) (lf 846776247694688404)) (lf 15906480325) (lf 9076870068535266394278)) (node (node (lf 12013838499) (lf 3309873) (lf 12013838499) (lf 12013838499)) (node (lf 94905178115550791936065562) (lf 123157516910646) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 51132995510293) (lf 68726792478765)))) (node (node (node (node (lf 1597573) (lf 139104127590573) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 3277117) (lf 125905424130211) (lf 125905424130211)) (node (lf 68723570860085) (lf 128657088397396) (lf 68723570860085) (lf 68723570860085)) (lf 8120967253)) (node (node (lf 927837191354318982) (lf 1859763) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831861283) (lf 3178861) (lf 58827831861283) (lf 58827831861283)) (lf 12685025441) (lf 9298154428528259072156)) (node (node (lf 1253401) (lf 141304358887615) (lf 1253401) (lf 1253401)) (node (lf 11879702701) (lf 15435874309) (lf 11879702701) (lf 11879702701)) (lf 15637979273) (lf 15772442819)) (node (node (lf 1302559) (lf 3178773) (lf 1302559) (lf 1302559)) (node (lf 9076653868811560468630) (lf 16644186232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040714443) (lf 16712016101))) (node (node (node (lf 1613957) (lf 17114718439) (lf 1613957) (lf 1613957)) (node (lf 30239724216359) (lf 3195211) (lf 30239724216359) (lf 30239724216359)) (node (lf 12685058221) (lf 139653010145376) (lf 12685058221) (lf 12685058221)) (lf 104576584816600607743361050)) (node (node (lf 3422773267) (lf 8658034745) (lf 3422773267) (lf 3422773267)) (node (lf 1053944578930204834) (lf 3424633) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5033746499) (lf 17114603743)) (node (node (lf 720660063086346376) (lf 17249067261) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3691405331) (lf 11275395112) (lf 3691405331) (lf 3691405331)) (lf 120410282221763) (lf 13134568226422339960868)) (node (node (lf 12819095703) (lf 3277089) (lf 12819095703) (lf 12819095703)) (node (lf 101717107974297) (lf 138548666662936) (lf 101717107974297) (lf 101717107974297)) (lf 15101206733) (lf 61030076801099))) (node (node (node (lf 368669) (lf 16040960177) (lf 368669) (lf 368669)) (node (lf 127005875298467) (lf 3178841) (lf 127005875298467) (lf 127005875298467)) (lf 11732412989545260630046) (lf 53332555816989)) (node (node (lf 46732801155093) (lf 8255266907) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218155) (lf 3408255) (lf 15906218155) (lf 15906218155)) (lf 11953940565910645915652) (lf 106390194929471084095471648)) (node (node (lf 102814874558611) (lf 3187075) (lf 102814874558611) (lf 102814874558611)) (node (lf 29140480991253) (lf 15436144742) (lf 29140480991253) (lf 29140480991253)) (lf 6241755205) (lf 13208364209916567371846)) (node (node (lf 8264866511433774596240) (lf 3457321) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 9150418326558640242840) (lf 116560312827956) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 14698569923) (lf 129207851638955))) (node (node (node (lf 253959) (lf 1153052362330144944) (lf 253959) (lf 253959)) (node (lf 97318121824421) (lf 3391845) (lf 97318121824421) (lf 97318121824421)) (lf 140200551833775) (lf 121510733455565)) (node (node (lf 7822230220957683957892) (lf 140754468831420) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468967) (lf 11274616837) (lf 7449468967) (lf 7449468967)) (lf 13893165251) (lf 7181475939)) (node (node (lf 4093911069) (lf 3227913) (lf 4093911069) (lf 4093911069)) (node (lf 34638307680295) (lf 12215001142) (lf 34638307680295) (lf 34638307680295)) (lf 5436465227) (lf 9076870067985174806694)) (node (node (lf 15235080355) (lf 3473717) (lf 15235080355) (lf 15235080355)) (node (lf 105016045559963) (lf 136351656640566) (lf 105016045559963) (lf 105016045559963)) (lf 120960574963908) (lf 13429788191944845393964)))) (node (node (node (node (lf 1335443) (lf 61030076833871) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 3309887) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723570810909) (lf 123159932829786) (lf 68723570810909) (lf 68723570810909)) (lf 189124053729304)) (node (node (lf 401425) (lf 16712130791) (lf 401425) (lf 401425)) (node (lf 96218878664867) (lf 3285391) (lf 96218878664867) (lf 96218878664867)) (lf 17248493745) (lf 69825498701915)) (node (node (lf 1677910025) (lf 1153061708850118846) (lf 1677910025) (lf 1677910025)) (node (lf 1450159) (lf 16643981317) (lf 1450159) (lf 1450159)) (lf 127556637982856) (lf 59930430972003)) (node (node (lf 4228112411) (lf 3211543) (lf 4228112411) (lf 4228112411)) (node (lf 66524279136309) (lf 17046839422) (lf 66524279136309) (lf 66524279136309)) (lf 8781650092566125297862) (lf 15638241449))) (node (node (node (lf 581639) (lf 17114718383) (lf 581639) (lf 581639)) (node (lf 56628540203047) (lf 3490127) (lf 56628540203047) (lf 56628540203047)) (node (lf 16980091037) (lf 138553766936676) (lf 16980091037) (lf 16980091037)) (lf 122610379350171)) (node (node (lf 10403094675) (lf 140754200477928) (lf 10403094675) (lf 10403094675)) (node (lf 4094009387) (lf 3539321) (lf 4094009387) (lf 4094009387)) (lf 13356277955) (lf 14967070927)) (node (node (lf 828750302635262088) (lf 2105599) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12550840499) (lf 12214919222) (lf 12550840499) (lf 12550840499)) (lf 129206509461699) (lf 128108474179749)) (node (node (lf 1318945) (lf 3457315) (lf 1318945) (lf 1318945)) (node (lf 16711622839) (lf 102265856147496) (lf 16711622839) (lf 16711622839)) (lf 5704933443) (lf 109412288176133265261609002))) (node (node (node (lf 1286289) (lf 17248936113) (lf 1286289) (lf 1286289)) (node (lf 8486322021408760414342) (lf 3490139) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 12819325087) (lf 68725718605901)) (node (node (lf 86321931657363) (lf 70926889492573) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992677) (lf 3539327) (lf 12684992677) (lf 12684992677)) (lf 117111747289283) (lf 141302345490641)) (node (node (lf 120407194820755) (lf 3260675) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363446580124630417428) (lf 16644104312) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027432139) (lf 13208364209366475784230)) (node (node (lf 6644080675) (lf 3195179) (lf 6644080675) (lf 6644080675)) (node (lf 33539064487979) (lf 126455917625396) (lf 33539064487979) (lf 33539064487979)) (lf 5704933445) (lf 1071986469458493610))) (node (node (node (lf 647199) (lf 1153051262549885104) (lf 647199) (lf 647199)) (node (lf 101716168335497) (lf 3539301) (lf 101716168335497) (lf 101716168335497)) (lf 12819341489) (lf 139103053766813)) (node (node (lf 10256524826167014998022) (lf 1153060608667254972) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819243183) (lf 12214255621) (lf 12819243183) (lf 12819243183)) (lf 15503843527) (lf 6913024067)) (node (node (lf 85837127663781805736280084) (lf 3244301) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11437260579666835849238) (lf 14228267092) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6375989323) (lf 66527500754985)) (node (node (lf 1351717) (lf 3424567) (lf 1351717) (lf 1351717)) (node (lf 105015911276715) (lf 119859250413626) (lf 105015911276715) (lf 105015911276715)) (lf 990909030104334484) (lf 15906726061))))))
set_option maxRecDepth 524288 in
private def p2456732 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x30d446b8c1f170e2d3c4888917199e165c32483f711f1244648988491862234461b88cb186a235c60f8b871622332c63b843500de334444889110c8a334e2b288f499a3212461888d1186e232c6628c349997212461888cb186a10cc63bc913109230c44658c771869244e4248c3111a230dc4658c3511ae307c5c38b4f162219f433f806f0866244c4498ccb199e3344666892099a31b1c31f82a10815333e23a8473012d33364248c31119630d44688933186d332e489834d169e2c441a580251132224c4248c3111ae307c4658c3511a230dc362853d0c9a1004662c9331241244e4248c31119630d446b8c1f0cfa2e1c588867f00de10cc4688c371226101c16b8c9a9227212461888cb186a235c60f867d170e2c4433f806f0866234461b8b4f08ea11cc04b86c7198a244c664c81311ed331e387889a998b232c61a88d1186e330e4998cc1907a247265fca77197b2b2455a4cbb975a035c5ed4cb586f21d64658ca0119272a945434c91847a08fc633cc670021322e0ff87489093212465a8c36909332c461a884919160abc15882a9170e2d3c58888d31926307c2a185410a763244012809700de058c1a6867f196532d66588c35191621243e882a9170e2c4465a843500de158c64b4cb5996230d464588490fa232d449988fa997303341af4cb5996230d464588490faa1f4415782a9170e2d3c588856300de061c65a8cb908ea025c2ca8933123932e664588490fa232c461a82a9170e2c442b1806f030e32d43ea8cb79266247a658c84919160abc15882a9170e2d3c58888c9119a30dc60f85430a8214ec6488025012e01bc6588163069a11d40c98408996b224c47b8913081132ce20481bb0c8d32c64248c8b055e0ac45c38b4f162223244668c37183e150c3638025195f058c3234c9d88be1022424cc8b05622d3c5888849112a324460f88cd186a32746584cad92d629ea64fc23b06f132765888b4f19160ac44248c911959212664582af05522e1c5a78b11193a212461b88c911a630d460f816102c6056c04b8c85100e01bc3ec867d0b3a1912424cc9d19160abc1548b87169e2c4464f8c35119a307c0b0816302b61b1c4248c8500de1914655c5710fb1327e64f8ca3193a322c5c38b11030e100c4038caa993b32743268c1f119a30d43fd8c9f193a193460f88d3186e233464d8c34995b307c4698831186d327664f8c8b055e0ac41548c9d183e234c4668c37186a32b46578cb18ff61f62657c7cb122a23da656c8970f9e23dc48c8408994b1024449891e993b2e1c5a78b110c961b1c61b88c9186a327433f806e993f322c15782b1170e2d3c58883fd193e30dc6528c35119a307c648864d0d8f1b1c3628096994b327c61b8c8b07ea2e1c5888ca5195724cc418891f111e1f62654c9590021329e4b88a4c990300441068c80993f322c1fe82b105522e1c5a78b111192234c61a8c1f086a01bc64ec67d0c9632462ec85d70049322e5c38b111916324444a8897081a327464f8c371192234c61a8c1f086a10cc3258ca18cfa01ba64fcc9d1916324444b840d081e22545c38b4f162211d42398849012e1f7c6528c35119a307c362864c993b322c6488897081a103c5c38b4f1622324c61b847508e6025c29a8541193932466458b87169e2c446488c37194e21243f18c9f081a102c1a5834d1942009264fcb4f170e324461b8ca710921f8c3ed8c8b1622329464f8c35119a307c2a0809708e632542074ca7992230dc6458b87169e2c4423a840b081e22641a5834d004a327c3f08ca5186a233460f86c70c99329621a8806993f2e1c58885430a72327660f88cd186a10d4219806e9923322c5c38b4f162223244698c35183e32442a18c93081a32561a5834d0049324e4648c35086a3252648c7e1100e10d433f840d1132192a645cb87169e2c446488185191605840b18c851932212461b88c9192a30d44038c9299331f6c3f182e30aca01ba645cc91030a2e1c5888c1f193223346454c91970e2c44648816302ae307c46988cd186e30d44038c9b926623da648cb87169e2c446428c9b02c2056c64880250696101c64e87db0fc6201c2a08c35012e232464f4c9b9936059c0c38c1f119a30d4651c7fb11f9326e60f88cd186a234c61b8b11169e32145c38153100e326a648cb87169e2c440b0815b190e150c40387e3186a23246484ca1970e2d3c2a1853f183e025c4698c9f88e630da64ec1b3170e2d3c588830d012e211c2cb8c37192623244698c35183e056c4034c99983e233461a8c93170e2c440c2843300de158c64c4c9b90621f6a64ccc1f119a30d44698c37192f24cc47a4c95970e2c4446488d3186a307c219853b00dd324e5c38b4f16221f843ef87170e3200940b1815d183e234c648cc37109321244238096991f2624646c05d12b625f2645c807186932264aa8010990f1c5c2a187e0990b1c5c38c802499070044640c05d12aa2b044bd4c7f86f231f65598c7b95aa27ea639cc73130d31e6409806e98ef23444048c3698eb28d4639cac11481202649988f8900f2024403806e98e31504362864498df0cfc212840898db225c4498c5898d711344854c698a02182a633c08312b22b0c4c44c659312020a631c9691595318626184c10fb1317e2e985d500493176125877298b7042c3084c5984a21dca62bc0ef0bf9) (ReplayFast.packedGroup 6 0x20dc67c881910f1398e195837a9cc31f1c3df85530a5d394605380a5073e394272fc0d506b933e605480a7126633e24bdc97b00b939763bc887e9cb71a6c4874e59909e21e2644c4610951255e4ab8c889caf111c72ac411095139467288b769ca71f9443f4e1f814e387a728c4670955393e06b835c9acb17446b24e4d810620ac4c78a631541392e14982970c6618c40a3814b0a5a14a46414e499a621cc251acac11469391e260856109d939162e586469ab725247218d331022356a721c8f911ee1a346d44e418dea1bdc622882f189538fe46488eb158a25c45698c6a9b5716dc6d540c5818a0452699c43f1a6538f62b585670e8538ee2e885c90d2d38e641d82550edd38de1dd838e9c6338c471ac687102a23d2718cd611c6138ce0e986890dd538c647a88f70d1234ca717ccd30a8938b648e892108d6244a6f3c5091bcd38ae2b8806f0d122062714c8ab0ba6141c713876d0c2a20ec41c8113012d389e01185070eda1dcc41d825a9c4b15b42764e23907621f2710c0a501521bbc5c34e1f80c2018c054881910fd386670a8815102e386270ec7090e8d386e70a881310223866650806f1c2f10fc47c4e1591ea23dc21e8ca09c271a7c6134e11835606dc2544ca18cfe3282546c5970b1621f2316c8ed158a25c45468aa70f7a18b44464e0f907a38362d7887c9c17119c4904e09879e381e0ea813c9c0b10ec1b54e0389fe1db2700c6b50dcd37fe41d8cd693af275c4b58abb117537f60ea8d3a9bf7138c012496f93f225bc45d4c79831a15c463c4df9864e12926fbc4dd0e8d37d6185828c9be716e43734df1848e0a2a6f7c1eb06d137b612483929bd722641c84de98d6a13f43094de790721db26f2cb1b0fce2c4a6f1c2df00dd37861e688c29bbf239c6eecd2b1589353e6a789089bb72b5453a4ca7994e24226ecc94f1185375e6728a749bab2c5c6d78b12943b020c22b898d153e28726e9c2310eb93746111879b0e8915ee385889a8af315e42bd4dcf878a355a6e6c5010a41372e1e28d3a92df25bc55f4d59867e10941b44991878a35624b2c08312ca26426e4c41707d5371e69a83629b8b225c3ed4d8b8ba2362a6e1c82712113706195835e9b7f10c447e4dbd901a01ba6ddc43b11f1276e4b789da9b731fe443c4db7877e36526a6c8a11a99275655c89d49b6b34ac53a4db39142360a6d8cda511d536be017802d1a3d36b627487429b57203443f4da9902231e26d3c8a908ce350a6d2cc6313e9368e37a87569b431bd43ad4d6f88b635ba6cfc2510edd36766c389d29b3714043b64d99929e23026cbc9091a56299a6cac8af1185364e1848096994f329c56943b98772230a2bdc57b1211364650a84229b1f0f244614d8d959227ca6c5c6ad0c1d3626280861091831e8c4604d87959229da4d2ca6f134936164508cde9b071e8445f4d81903a1d7a6bfc6811afb13942fb496992d22ada4d3cac1134d35ee30e8b1e9af324342c3890a9aef020c0a7898913532b0c4d44d75868a10ac2044d7392120be422b4d719a5a24326b7c3450721330e35d8cc29adb1e5c45f4d6b89d601ba6b4c96b13ad359e44689f115aa2a9a6b2c6bf0a8219326b1c4df0bed358640b806e9a7f229c69f4d5f87a223026aec837123d356e34588f49ab30c9c2514d57864e12aa6aac8eb1aa72ad46a8cac9158d353e69589f09a9b1e3445f4d4b88c231ba6a4c9671505351e496869f1219351634d860e9a870cf41d983909a8316e43774d3f8b921adc3074d1d9a3a275a69ec6c30c2934ee19384ac9a6f172c69b4d398a86193269bc66f0c8d34d64b789f89a6710f40374a55956a2b244f9835e92db25b452a4a4f9592293a698ccad13ed33c64508cf09a5f0f1411182869a5b2acc695cad515a534a619382869a4f33945594d258d821852691c65511d53486193828c9a3f1bd43994d1d954a2aea572cae5004e0d241a3802493972ac44e54d1b877e230268cc3e9141725c45054d17901623da68ac02d00560d7a689c3bf118534462808cfc9a1f13bc67e4d0d8f32342e27485229a13200447b4d0795722b62682c3c9129e2302681c6b90ddd3406280877294632ac45184cff8dfa223267ec5c90c2133ee40588fe99f320dc43e4cf792821adc3774cbd997a27ca67ac5bd160d33ce21d84ac99e3253445f4cef915614043c98773112a18424f1ca9f13c533b6196841706b533ae49488ba99d30cac1cd823b06be1d6c673c9f119cb2b545404ce38dea1cc2670c43700dd334e2b18cd299bf17243074cdd946a2b045124cdb8e8e1d142b7880f00dd244e2cd891299b30ac43f14cd79072025a66ac82f0fc53346494890a999b1bdc3f387bc98ef2b545464913861a025a488c89d12722472424c7150049202637b87c68d8f212461888cb11a230d461b891310121b1c4888913109230c44688c37119630d446b8c1f170e2d3c5888435086601bc63b86470c9222442998ccf124931de4248c31119630d4363891111a230dc1fb893312451b1e4248c3111ae307c363815b170e244c4658c35162231dc219806f199a332e40888f48d8f212461888cb186a234461b8b11170e235c60f891312222d3c36384731266329448f88f5086a10cc448806f0aca192a488c8491862234461b8911169e2e1c46b8c1f107e1b1a488c913109230c44688c371196)) (q (ReplayFast.packedGroup 6 0x294043808911e61fec256884f07a223c45b788bd1dc53b3605480a7103621ec76687fb171e20745c94e77814e029473b4f3d92863cda79dceaf12113ce6125876e9e6f259c02f80630d2a02a405289530ddd3c9e6a988ba9e2f3c5c02f80631e4e1a5a79ac7791a153cce2e48f31915631a2752ced11d4a2dda797c94d0ddd3cb6223838e9e5724f43774f298f3a342a793c7991a153c963fc87d89e2f3c5c3cc88f09e4734b445d4f21992a0aca78fc8a70c153c5e4b380a9014a017c031880b1e2e1c2c78d86911e3b1e646d64f1b928e1bba78cc80b0152029c4a1879710fd3c5e40580a9014e017c0318f170e121e143a1887f128e13a43484f17901602a405380870112213c4998f109e2b17243054f13914e2472679c0a7014a0f246794f118f3221fa787c6f70e613a9e1cc8e511d4e2dca4c5c98b01053c363c287429d2f02a40538e969e1724dc7054a6d94de29b2784c0cd0bf93c1e01081631cfd3c1664a84059132150c64384050c993c0e453860e9e03229c4924eff8fca1d1277ec93b014e029423383bf09553bee5b580ef078e04fa775c8cf082e23aa685c0a90146342a76fc7a3117d3ab63d28b6e9d472e4c418887a92e320dc4188b8f0dfa2e4a4b5c78f0f322e3c37a8b8a92cf25ac5cf8edf1736259c49389291d79259e751897112ce2e5c750c8a11185259e7518ead16ee25ac76f8b9b173e3a8434d864f1da2259a4b8cea312d63b7c5cd8b9f0d36193c1cc8db3172e259e46480a9014e3bac3bc88bb15662ad44b8896715a62b1c48488e71df3206c3f2887a9dd7232405480a71dd53bde37a8e6a9deb0214597812f017a0452751cea3129e2e5a779c33f08113a8e4b58089010a1b6c366863f0c7a2e1c7568b771dbe2e6c5cf8ea10d36193c7688ea3091212547798ceb0c3a2dac1e78ef116dd3bce464808700c22acc55a897112ce2b4c5638909121a239c40d844d0fca2dec204840b112e0d2c3ec82b49de302a405187790f02148c2748b8a9d4718747518b6a9ddf111c20884a29da302940518399073e0e945b98b6b01de04fa756c96b173e3b7c5cd869b0c9e37645cb89291da20e6475688c9014e029425584ad088e10444868eed9bba23aa768ced112d63b7c5cd8dd9172e2e7c49488c90d36193c05480a719d61de47568eeb90fe21f43f2881b1dd3239c773cddd12113ab66ec8b970db62e1c7568ee58c3a2daa768c96b1dbe2e6c6ec8b97173e24a4464869b0c9e02a405380a5011202145598ab512e2259c5698ac71212243447588e71036111c20887e510f61b6c36684a30c7e0ecc5b984171da22dea6ecc8af077e3762771c0a9014e22fc3bc878d10f61e5c5c787e51d222e2a770cd5114d13b7e7508089010a19e434186cc9d473a8405480a501463a8a76ec345080d3b6e223891e9d1b13bc7464ed9819a3a4a76bc10b19f93b2e0778b6a9d4704f409f86070bea146a749c4cd0bf93a461058ce292d7018c360805f0d6e1a544998e8f1726229c05480a7014a3a44478887b123e1f94479880b088e119c23084ad16ee2dec4b5878f171d376e6ed89fa92d70ccc5c586f707321e945c587790152028c5b7823b06f227ec500897112d629d45438e930e5d3a46360805f00c61adc34a89331d1e2e4c05480a7014a206c48d8837095612a45c78399082223cc215843b0dfa21fc5bd8b73065a1e943cc8a7b97161de45c780a901462dbc105835b13e227dc4b8896b150229ec3ab8e910e65339e3bc83990f461e5c1df8b6f17162ddc105823b06b6339c3ac4ea180c6017c75086b70d821a42750cea116fe3a8c7658b869dab0e644614ed384161cca768c34508113b3e30b8b9691e302a4053887d11e221e2766c0a9014e250c3c6887c9d97185c5cb8ec9928636ca763c8a1117d3b163f2872e9d87035c1af4ec18ef21e743d38b8b16de1bd475fc23b0eb13a8e36d8ea31d7b36cc5cb4ebb8656352611d888d0eb235245544eb986f23ade56c8eb3957227fa757cad91d532ae45424ea396fe3a845cf86db0d5a2e0c2de88d31d522dcc7518b77073e0cac30d8b6b1d5e3acc3c787a50f322e3c5b78b8b0dea082c75ac88d154e25c44f88a7506be17b43994eb38152029c0518089010e148443f887d0a023ac63fd884e9d5f02a405187790a4214043038b8f1c121dfc5b74ea39d463ab605280a31d57042c1de813c9d4b0294051839907563a92754cb7f0db63a8405380a5087612b41e38ea29d4f029c052839919e53a965b5810b02793a8e30d8b6a9d43018c02f86990d5a1a5a74fc80b0e891c6e00f80210e353a763ad8e9b84762dba74cc4c709861472424cb2f15e21c4c4244e978ef221f443f883710162e3c3bd8b8a9d2b082c1b14d1f8416347a749c75b1d231334277851a8773228c1dc40c98192059a747c0a9014e20c43fd887a9d1b206c3ab4e8b877e2dda744ccbf0e613a1e12b87769d0b095c3b94e838ce623e2740c5470c8939fe2a3864c9a4b229c6924e7d814e028c3bc8781051e2dba73dc81d0ead39e6199837a98c7318c53c4e77888e1134254842b16f539d640e87589ce70ecc2564e7190361d62737c8cb1cdb1f9c4744e6b84761d6a734c5bf0b82320a733c34106860092654c0a9014e1f943f3887f12922e6a4accac312b1256e4ad84d11951323e64780829ccb02a4053806300c2) (ReplayFast.packedGroup 6 0x2cbc733496b905e1db2488c0a9014e20bc6dc4849957229423d3c3451135100655c8a7887f718645b5438592d62e5c1c2894312d63af21c2c96b172e22841c285d112ce0214597808900c62e6c30783fb124e38844958b9f1e263bf4461883107a639fc08a43fb9da62ddc5cd896b172e22841c285d112ce018402f864f0c1e03e47828d8f16e61e9c1fd8b7b088a3bac5658ab913fe10045cf8849088e24ec490484986560dec1cc893b118510065bd8eeb15962ae44ff8b770656029c0528087010a2404226847b06f60e6425143fb870a25ac5cb896711421744307860b014e02945788b2f192a131425f864d0bfa0fec2008ef509451e9e327838512d62e5c5cd8ed312ce22842e8860f1e0a363c05480a7010e01845788b2f0112018c4888105113621246428b8f17263ca44658b8b10321f9c4738acb15721e9c42787a110f11e9e4b58b971142259c49f88bf1e26206c3d34a03929e3532488cb7716e60cac45085d10c1e03e4043808500c22bc4597808900c62dac08a839d018624445cf88c91e560dec4fe8a031592288c5638adf1dd6239c475890b16f61f94208881b1e0e3d147904f2b8112018c79549119142174430780c31221363e4b58d8f172d244644d8e7f0c9a1f4c4884f2b888e11347958b7a9b1f22844a78d8e9e573c1c207889b0fae1932782c96712d62e5c05480a500be018c79786989da725ac6ec8b969d3b1e5c4624dfb8dea1df4769496b9e5625ac45783850ba2259c307810b16d6187430d8b870cde2dfa683c08700c22bc45978f3e92d725c45cf8b9b12ce02a4052805f00c6193c4b58e9d1bf62e3c7828ceb1e6a341a782c8c9125202a405380a5156a2adc5648ab9158e2b6447388eb0fca104443d881b19a2111c2544e9d92d62ddc4b380a9014a017c0318ed11a0d37ee4b38f3312d6259c05480a500be018c683c6ef0d3125ae1c285d112ce3cc45bb8e9d12e22e7c5cd88c912520e142e8896700be2bc459780630c9e2e3c4b58447089a2dec4a98b870d323cd445d8ab515762adc5648aa515722b1c5438a6b11ce23ac3f284111bf63d445c58f531a0e1bcc37e889b1e0a2e4a7a9c08700c22bc4597881b103a2e4c3858f209ea30b342088b77089a2dec2298455088e24a4596809915da1bd43f88d07104e241c0418989130e2b0c560897d148201740bb85a50dad341e05380a509462ddc3ac8757047613bc5b78615079e341a6fdc7e5070a2e3c5bb80a7014a028c043806115e22cbc44788930812101c32081631bf62e2c37a87e717261f64158881b10b2098c3ac823b16de264411682889bf72e3c5cf808715e22cbc0448f51109e21641588dfb0e853d4605480a710f21f643cd8b9316de3ab637e881d1d7d3a7602f80631da23a724b5cead01f22ddc5cd805f00c625ac74ec9530d3125ae5c78971173e232449483850ba2259c05480a70c9e3cd445d8ab515762adc5648aa515722b1c5438ad911ce33443f2881b10f2183427787a512d63a72756cb8f16ee25c45cf8b9b119224a405480a700be018c32789530d323b4479a88bb156a2adc5598ac915722b545638ad913f6239c668837f0fca206c11d8ead10f13d3e074836a9e573cac1c24f4d9446280a790c89b0fb21f6c2a181f91e4125c61c289711e5719cc33c8b871d17185c5bf497197363a2c5c3892f12e13a2e4b380a9014a3caa4b8c8a7070a17444b3805f00c62e1c34c8f4d1e9e2aec5528a871ea2206c41b89711d162e3a73fc021018639fa7a8c9671e913d3679a8f4d171d3cd63bd8f3517153d3e45388bb0c3a3b443078b6b02162dda7a6c9671e9720dc7a4c93f1e253d1e468890a9e8b19347a1c7d708193d063eb840e9e7f07ec64282b49e7b24fc49040c7810a017c06381649e6f0eec2564f178e123b8e19e889a9d83206c3ed4eb1879e128a73bc37b110a242a683c085165e337e08a80c514f7030c204438592ce02a4052805f00c60e143488f1b0d2d23c62fa8136870b259c7998384917b20dc452891c870b3cdc1c288f1103622f45cb8b8f1e2e2e2c37a877b12ce02a405380a30b9229ec4998f1f10fe13bc3f2875715062b2453b872f099a148a53dc3851e6e25246834385917a2e5c5c78f1717161dec79b8683170e2e0c53d8385115e229c5bb8b9f1da239da542cd2d121129ee4a48f36870b22f45cb8b8f1e2e2e2c37a877b1e6e1a0c5c38b8312ce0e145428b9f1242247440d885111ee104421d846716e62ddc728832b0f4a29ea542c8d3125a1a7c66f890915b22ae45428e8b8eae13bc78a4cdf8152029c66f4385917a2e5c78b8b8b0ef63cdc3418b87170602a40538399070a2e7c469892d0d3e22ec55b8ab915b2242466fc81b103a21ec3fd8b92870b3a2c5bb896712420e1466f4e8b873222f45cb8f1717161dec79b8683170e2e0c73b8e8b173d39de469892d0d3e22ec55b8ab915b239dc4864e8b9e6e259c7458920917b3cdc4b38f3d117a2e7c44e8921118622fc745c91d10a211f447b47a78f4e2dbc3bc8a79150a3a445b983b91d822dda683c0a9014e021c04488f11d6221fa45ecf371e7a1a0c5c38d4d1d9a2e0c34f88d31202339c4878d071179339e05380a5088e39dc74584aa917b29e479e8f3719e62dcc78b8b8b0152029c5c786f5117a23dc43f841108562dec1968ce71d4122f66798b73014e))) (q (q (ReplayFast.packedGroup 6 0x2ad45648aa90dea1d5c44684b909e537166e284069f7f017426a897f14532ac45144a279586289a7dec42b11ed3ee60f6822c9f6f013409a4f9d83ea07cc2034f85809a04f27c1c8cd0caa239a736cc9509f61db2667cac9158e23a24f9c2d3080d12867c58beb168e2dfc58484a1182a14043ca88ab14ee27cc3848e771f4e1dcc5eb8c1904620cac1cf8f85199e30747c18e6c9f0b249c736c8bb15662b544fd837d01f218424f9cb09168e128460a85010f2a29dc45589f30c21317e25284ab085206bc0eb49f393e62dfc5a384a1182a3e2c58483270a021e5453b88ab094a12ac3ee84250852109c0d5811503ae007c116860b050e1ad4127809693e70c9c4f94a779156225462e8c5e93e7249c60984a1182a22ac3ca8f8b17d62d1c5bf8b09127e30743ee8ba913e6231460c83a514ee22ec60d8ab511922b2456389531bea104424d8e6d1f0a20bc60b4df58f2a14042518fad1156225c44c87731bce185412781af012d29de5d4894b1f3d27ce5848b7f168e128460a87dd17523e2c5f58c1d124e1e544f98c19074a29dc45d8c1b156a23245648ac71f3a3e14251882f082239b460b4a7788563e7425149f391561e5446247dd91561e54280804d051e0a3429081eb049e317c308860b0212163c04b44a19f162fac5a38b7f0fba29dc3cf8e771f4e2f5c60c832b073e12846678c1d1f0622ec55a8ac9158e27cc6fa8df89f5708f438087589beb2dfc5848411085610a4213835b183601bc0ff88c909ce23a43f2874a999f229c48f89211f721b240268ccf063637d2250c79f1cee2f5c7c58beb06563e9c60c839f124e22ec55a8ac913e612847d04f9396122d1c7d58b7f080e102406488910c1a13bc27e8757012e1bf41578c168193362c064860e8943013409d813d019a12841af81ff051d29de7c58beb168e2dfc5848a7717523edc7c98c19074a3ee460e8f8311762ad419387a5159212945638e53882210ac2148427183601bc46485b51ca623a27ddcf8f08113ee6453891f1242167436586b7199e0c6c25284ab0852075a7dbca77129e3e8460c4fb5903a2422639c5a518e6020a7d9c89918be3ec615884069f57224c7d54faf912218327d6c4091f1e128a7d5c899192a13e43084fa38d36242253bcc130fba2c240268a771f453e4e45088c094ef013409e8f8b17d61d345a389270942126c7c98c19127e1e944a48c1d051a0a3c60d823103d6098c0ff830314ee0e7c5eb8fa5867e101a53bc6f519d63d9c55a84ef1592147c53b84cd0e651f767c58beb01f21f743cf8e7717ae0cac7d28c1d1f4e30647d5839f1f0622ec55a8ab315922b544f989fb06fa08c419384a5050e10440ff835a9f571e7c7d38c191f162fac07c8fa1124e39dc5eb879f009a3e9c60c839f11760cac55a8ab315922b544f989fb06fa08c4146828b094207fc65c813e9f4f22844624fa58f3e2d1c5bf88a7127e247c49086cb0d6e1b24667831b06161294255828d085204c40eb4f97992a13743a14e77844635623eec0f91f162fac5a38b7f18261bd47c98c191f2e30747c187dd1f4a2ea41d288bb156a2b245638fa71836232419387a51cee12940d58411085223a40eb87e51f5316e443f4fa78856129c53d81ab02293e963ee8b09009a3e8e19387a5094a0a3c1468425084e07ac11647dd9f2630643ee8fa19752254c7cfc61d182139de3d283271f063e2c5f588bb15662b544fd8ab715722b6455d8aa5150e2ad456489f3158e3e14251881b082210943ac8e7717ae08c41bb835b03fe0a1a7cec1ab0936337a53dc34d14f53e6e2dd8a818d36182a3eecc131f2e30747c586f50e9a2d1c584804d020a0c9c3d2828f051a07fc11881eb004a098c27c83030616147c29084cd1c8e130c43487330fba29d460b8ad5103a2a043ac4f9989f2182a7cbc8a7168e2dfc49f8f95923e2484364883f199d3e4e4508d989f2316e40e98f809f1f06a40c081d69f1722bc7c54f8d809a38227c5c3bb1f16366460c4f8b87760d141c78249049a35bc5a38b7f1612317c085811302222ea404b80250c3a140c60886b50c153e2629f84ca9f0f254c2dc887c9f0b2dfc58484ab094625242088429084e306c474806f0fca16d443c4f83924e24a460d8327085612927c0cdbd10fd3dfe0ab84089efb139c3a14f7b881e101c0c28c989b7b203c6de4f79873e116c5f54f7791fa218c47c4a2d958228b27bac251071d3dce199844d07d53dc612b83969edf172c33c88f91c8a0e5632282e3030a334c037438d872a224c1c64d9f915a367a742c715115a3a127b6ccbd06b53dae346868b00dd3da6343868900dd3d9e3bd88bb1a4e1d6a7b2c36d06d2063c07a4f6388ca041c1c84f61806e1d1a7afc8950e861d1401b821718bd24e649c8db29ebb24e47634f5b955222327acc23b196b1bf465a4f57842e1d127aac23b19693d4e0db860e9b2701146c94f51907e11cc48f4f45863a20fc43e4e438b92390c79fc033006e17f2797c32d06562fa2795c5c90bf53c862b488f4999f025c66786cb12413c161058ebd1d213bf65af80969deb1bd437b8c429da7367413849879582261a75ecd3106b53a9e26085469baf1d5c6eb872e9cff00cc0c78da89ccf00cc01b85fe9c430cb41ad4db9926e3a9a6c7c8cb0fce239a642c7e514f323244734a518152029437749ff95e2) (ReplayFast.packedGroup 6 0x12843bc8ac71832145460e88c91ca616d4562887f15aa15bc2b88ad30fba2424249869b0dd63f9c60847dd93f229dc45587dc94ef32542138b7f161210a403789f909421de42d989888fbb126425589f9192a10a42508779168e2dfc58485010fba29dc0eb8c5f0356185228ac9f9106e145264ac32709421de44fc84990a2a12a45a38b7f161237fc70881af1156140453b8614893332544fc84950932253c60c8b4716fe2c244a98c110fba3f9264ac94f1832254c6088fe716fe2d1c4fc85151bfe0c9c25181cb035637d253dc04d027d27e6250877916fe2c2460a89f914f610a4213806f158e30643bd83270b6a3e046094a7b93f23054250877916fe2c2453d8c190ef60c9c60984a509520f3c5d48f911f3d2a1e25283cf1f76225c25283cf09523e3c7dd840b06960c1c64a87cb1fad29ee1e88df893f33e2c5f58c150a2a3e5c250877916fe2c244a78c190ef624fc4a4895310a6304c60e8c1b18222a1c4648a7b08221094214842717ae01bc19584e70e9607fc1ad89f914462b4456f88eb0da2242253dcc150942253c60c877b182614544298779168e2dfc5848a7b111e325253dc4a1129e306449f8c150ef6304c28a88530ef22d1c5bf8b091ebe325444b870f0e161c342038025060e29ec427859d0b36185264ac7430e8a3254273822100dd2a3e4558de68a2b0c9c547842716fe2c24214806f0a2a12843bc856a9b3722ac6cd4a8f864e14542508779168e2dfc58484a507a20f3c60c8a8f1cda3fb2547c4a90ef230543bd8f8710ee304c5478c108a2b0c9c28a4c958e861d1426e8217192a3dfc0124a8787320e7c5434515929e3064250877916fe2c2428a8429084e01bc7e78fac93eb2ae44fa4fcf8b6a21e42b789889f5b1de45bf8b09182a1dec2da8c131b7a21e228ac94f183214544a98c1109421de45a38b7f16123f9c73684070812128c7f58fe90302093c12588791fb63f5a7d0c8ab113514564a78c1912a630447f38f8b094230543bd8c13094630443bc8b4716fe2c2454788790b6a3e8428a8221112e01bc0e88fac951f2dfc5848dbd03a23f923aacac9151d145625188791f42088403781d10eaa14543a14fa1851e14543a54f97864e3e5c40d84a10ef22dfc5848fa10852109c2b5806e9f432c245a384a10ef2206c7cb84a507a230641e78fa1183a3f3c7368b7f1fdb3e1c7dd4e6d912e224c7364fcf90361de460a881d0ef621dc60b87f918253e86254877916fe32947c38f8e9f2f12843bc8b7f16120c9c49f8c1d1f2e10a4213806f10362dfc58485b510f23f6c2b78c17103a30544c4c5010a3125f64648fd31046020c4c48ac312fa3f3c3f787ed00b93e5e4a98c11129e306449f8c1d064e206c2508779168e2dfc5848f97182e207460a8fe71fd221e47f58f9d049e3f5c203889711263e827f5c28d009a3eb444b88930edd3fa619385af09463fa444b84091f5a06a40268097049e0a327f4cfe9049e1dc4287828c9fd33e8404b88931fbd3e5e4a78c1912a63044193881b09421de45a38b7f16123e5c60a8fe91fb63f9c38884a303a206047d6840b11260abc7d04fe98e2221e46e285b50b5e0aa4157806f012e3e840a9889308113e5e49f8c1d129e306419384a10ef21dec7cb8c129fcf0f3c7f2c61d17513f8e26e84ca9f431dbc3b68f9d09fe13ec7d04fe189ce1d2a667cccf15693f7e0d484089fbb06d42044c7991ee31e447c4fdb8ffa1ffc0374987930e020a7ecc5350fb13f5e16b82b49fab229c35b89209fa7199c7e8c41f11d53f3e47488e7083e1074332805c9f9b0be417b83789f9711547e4c6a512193f1606a841f06b93f0e0bd835c9f43025c64a8fa10811260e02e8a6313053e860ae80249f2b1f943a44f938caa303a66bc94f158f1e8c463c3d1118d15ae43b856b10f92a1e73b8bd68eab3eb4251828d06963e3c131830308151286250839907a230641e78fa11f2a30745a38b7f0eaa30543ca8327150e24a44968c1b182210ac66b84a8950f2d1c5bf88bb156a2b245638e5309522a1c66bc5b91f0e073c7118cd6950f3e7c5d447559f863e2c250839907a230641e78fa11f2a30745bf8b090eaa224c19387a5150e337e494892d183630442158fc511ed2a1e5bf8b0911762ad455d8ab715922a9455c8ac7151e2a1c56c8e53080e12a47dd82910b723e1c66f887f18261f947e287cb0dea306c60b88c90f7d337e5a38b7f1612073c0e98e3118362324484869b19be3e4a3aacfc31f162fac250839907a230641e783c517ae3e8419387a517520cac7ca875518393f1e25c87569ca72dfc5848e528eab2dfc584861d182216e443f8fc5183624a43aa4fc5885636a44fdc1d309511d563f288bb13f62ad455d8ab715922a9455c8ac715522a1c56c8755082210ac60d8fb3919223a23aacb7f161212a43aa81d30eae36f47cdc6f518251d5627787551f6622347cd89089f672d1c58488d111a6305c6078fb30d5a182a4fdcab715722b6455d8aa5150e1d644fd88811f453f0e25083d118320f3c5d4881b064e1e947c38f9e92b325640084fbb9f7612a27cacb4716fe229c7ca49fb95662b544fd8abb154a2a1c1be875d01f213bc3094f9790362d1c5bf8b09103a305c38587f90fb60aa443c82af0b6a16bc037809702a63e5c2044fa189420f4460c83cf1f413f0655d8aa5150e)) (q (ReplayFast.packedGroup 6 0x2a9e5808aa6954b2c945524a9f96222a7a545cb21151529ce5948a7294e32c745384a6f95fa29ba531caf514c5297e58c8a5e94b72c5452d4a5995f22962525cb05149529265868a48955f22b47484aad88b635d204bcaf1012d28865788a20808300c40204aab806a391a027c031009d00a604d80390051025e5748096803b007404b401b8036025a00cc019012d00965a38024954f2cfc0124aa596c6009254fcb4f00492a2e5af802494e72d9c0124a7196b60092537cb3b0049298e599802494bf2d5c0124a5b96a6009252ccb370049292e5a1802494932d2c0124a21965e0092046c08d0049022e0458024808f011c0124045808a0092020c0410049023e04780248087010c012405d94420172008ca210021273e51089ce8107298c041496194c6258251cca63147125e6531897893032a7c4c04963953e258a4afca9f12bd26c655889b092bb2ac44ae4a4795622a2a4e3cab1138d268655889a093372ac44cd4977956225da51bcac3146d277e56189de938b2b0c4e24999958626624ddcac1137528665608a1893bb2b044ee49e79572279a4cacab9132929165648f5a935f2b244d740bb959202ea51fcac914b528365648a0c93832b544e0498f95aa263a511cad514b10b3e51182ce9327288c4c9417f944605fa4c2ca231309284e5118a128b1329bc2c44a3d94de297a2aecaa50ab907a655281e8911b2abc44649e7955622324e0caa7111926fe556888c8e0f29cc38349bd94e21c1a2e3ca490b8d26ee52285c69373292c2e349b1948e171a2c4ca3f0b11157651e855c859f279c16741e9937e07a24d7c9bb03d126564de81e8932727040f4498f937207a20bfc9b102fd26364d7817e8177264c05d4985932a02ea041c98f010526064c6808280bb261402e497f92fe01724b1c98100b900464b1801092c32584008495f92be00424aec95d0021336638c8cd88c5b232c3164e4b91b2392a6ebc6f51bad38a600e8e289c4f00747134c91807a324263cc0a518f13a9e2ec8f069c5b011c7164e1b9292386a460c02d11813a5e37a8f669b031bf46c04d5d914a3572748c3471ee11f7645687dc9d1f22b47ba4e83877a3d8a73bc8ad1e2d394e3be8e909ca324cc74b4e398e2a38e2719c94b1c6533561cc8e5081ff00ec07f4315813e0c52635c71119a9071e04e81c681bb00ac06e44f591aa31aa107c02d041d08460168210848700f41214241807a0902122c03d048913ce01f84f289af00fc27a44d5805e1352025c02f09ad00a6014804a8b4b02842d240db8056036a668c8c919a133364658ccc8f3b1e747d34e4785a63ee2712c3c51ced33ce4a28cf292231e144884e0d92663a3a688c8a91e15337e01b8e24818b010c0624ad391563442079c03301e503d601980f481ef00cc07b404f8082013a0ebc0a503ad244e0238912822b010c08a4261808a098212dc04504b508be01a822e84bf011412f4263808a098a12ec04504b913b601b84ec845b00d41164229806a08a2115c0350455089e01a8226956f02947c74a878ac23a9a4aac0371c8d230637a86ff0e02004410889551582270a3eec3451ee912665bf8b090932118460e88c1124e0c9c3ee8c1b085623e447b8cdf1b520f443448c19125a30423eec92712521f72460c49919ae306446083cf1752121c2448b4716fe117422f80970c3a304453bc5b115a523064608a771156305253bc49919ae30645a38b7f08ba117c04b8a87156e29da6ffc5410fc1230624c8b4716fe117422f8097150e23041938dff0f22383267fc5090eed27e60ea86f0918312642308c1d168e2dfc22e845f012e27e446083d1090e3064494892d183630442d886b51e352aa65648aa919fd23064fc8327150e12642308c1d168e2dfc22e845f012e2c244608c110b623b7c7298c191252306c6d48e6d8f4a21fa460c92d118230624fccc15150e12645a38b7f08ba117c04b89f9182216c476f8c19156e121c569c6b50ddd2ade7418b4716fe126422e845f012e16c41938461183a111c7298e6d1ebe22ec55b8ab915b2242c4648c1b08562b4a7afcb7f16121de43bd8c5f1b7a304a741c49908b62fac7bc83a517ae2ea421281d51b9539b65bf8b091036207443d8fdb182d394e2148df583a612b24fcc9f907a20f3c7f28c189bcf1fec47b4cdf885631e425649f989322d1c5bf845d08be025c66f89f89abf07442564cdf950e230264ac59d0b1e21f262fc8770b2221fa569c90b11a63a0c6074ac78a821c4442187d8950f12644a78b4716fe117422f809712a629de60889f998321e942d7861d09fa2ea4463c04d0a4112862a0859e89330c9c24c892716fe2c2446384a1114a227c60e8cdf183112864638499124e12843bc8b7f1612357c60c8d5d19be3072463c499124e12843bc8b7f16122a1c44989f9118e306456383cf14ee16e47c8887f095210a46de4a77924e2dfc6088a771f752b1e4938b7f16121294255842b1f22306c4978c10918f126449384a10ef2231a4fcc9f918292a1e60a8499124e12843bc89f91abe30645438c1d1252306c549c42b1a2d2a1e25087790932249c6af8c19168e2dfc584891f107e20f449080970d7a30445438a77925e10ac60d49f98932249c2508c130ef61f765638c1889330c9c24c4515954a2a4a24ccc950856306c2138b7f161210a403784991f2e) (ReplayFast.packedGroup 6 0x1fdc02e8a9aa12f30fc843cb8b162a409461d5035a06a2e0e34f8b0d170630a48128c24a06b4074843903518a235346235035a06a35348205087a096421c62890939b6e2fe2843cdb32069413e8158bcf16de2be48128bcaa057342c34e901d20562f1c5b78bc3209e1de47638bcd0ef62f247998ad320e206e438987150d9a421c52c504f8d3e413c5e688a11186424c6a68bc8a1270e6445086f7065a172440e890915b23acc754875709de184407c9047077e2ef2827c69f0dee17248278bc91a5b424c6965095852e26ba849c61d174242360858ad29a5b40345de88bb1a5a3c6a827c69f103a242456c861d1d5225a45d08757117613bc8068c5b915e316a815cd0b0d3a40748158c29187e1a7c82787790f023b1c628504f96462e645b0903918a222846a688c3188e0efc827503984161bdc1d488bb156a2acc6c38d8d1a561cc481c8e20a05740ac6d9908ca1232e345aa8c8ea11f0c5413a508d96422e5c6ad502ba0561de43c0877f1de230e47998ad320e206e438987150d9a296c843cfff020a013a815c3a9065a172445d8ab520561bdc1058e2ea057172479f8b8b1ab53b6632786349a171a745f38c550b92342c6d98c529c5f361c6c687331db20d7a685c32d18822f441058fed075222ec55a8d871b1a0d7c81580cd0dee3a4c399469da03a4184685869b0d3a30dc5a68c35161e2e145888b87178a307c6198bdb1c5e0ea435386a918623ccc8438c2ea1171724844c10b0c1d1a76685869b20c21a7434f8b0d17862e0c5ec8c29184e0ea47178c251e66308c3bf881d0dfa22ec55d8ab3192634ac3ab84f509de2fb4350c8af1e291a76685869b20c240745948c53164e2d945ce8b9f17a231546158be71c5e0ea434e86a1189e3ccc62490878efe22ec842cab520fe2aea841c7032103170c522507f99260cb437e8a450b8a170c83a87591042262c4ae8297040207a283ac239046a319a685cd0b16522e7c83a8c54a0fb104447b5079903a2a1654288ba9a17418480e8d0b17ca2f3c62883a920f2311c3bf88bb156634ac484881d189a41ee38587f91e3941e6384878520e13b5e4578ed6a0ef13a456985010bfa04b428f4d0b8f32342a83ac5c909d217dc3458f6b1a66205c47b4d0b8b923cfc2748d0b0bee3dac40b874b05be23da839c70920e33ccc5698d9b0b3a06e4366506f8e8e1d0c836c2e1044d41ae4058874a0d30ef4833c10b07214196209820706b5418e13a827303b60912830c8a11ad938be4008e2f1ed623d282fc5c50b8605246334e2f902e1c2c47b82df05aa1d243ed87e109c6165c717505d8a62416e51a897aa0b31e5c68d50578e122fac456880b10ee1dbc3a2832504ae089a828c70b10021f6447a88f719a6414282acf1b1a362f4a829c70b100223d447b87430ada41460c98690a09f2fe4825cf1b089a0e6c11d904aa09b3acc804504b9d6e4022824c787113e22fa68dc8a31a35411e226837aa08b1bf440e8a4515ae2422821c81b10e9410658c8b8f204a310a81fc7850ed940f63c2903b8e1236b281cc90d1212208c3f487eb082a40de228844f191d40d65908b97204a312a819cd4d185d40c645183c3118540be0a58c82a05b266c4bf502b96522e7c8128c4ea0532a8441550278ff623d2812d01b0d1a1a2c4038d3311ed408e5c1801d0032006c5245021865a291280fc3d31185403e807814ca03b235446d8c2aa03723d447c843f100d26864d0898aa0330d1c12e50179e36291456b5015838e258c4db50138dea2912808c9b5038d403e4d48c64a01b40341d183a917a540365dd839f1779402e46a88d317fd40261998378a00f0a8c3ef50058bfa12fc30850039866195461350018d921b2c00e4fff8b1e16642904ffd9f1e131c3084ffb85623dea7fcc0f108720daa7c5cf8b17713fde7fb8bbd075a2e927fbc3a507462e827fac4c10c953fce5fa87e717e13fc661b865518553fbe04480850d993fb6620878117a13fae183830b03f93fa612a87769fcf2fdc6048f1b18a53f9661e8e6f18953f3e1588fdb0fb53eee7ed87d89f731e643a14fad812a16547cfc7e315e20aca7cbc78f0ed93e4646788cb180d3e3e02380430c213e2e5d38f1b17493e062ca85489eff23344658c249ceb1bf473a4f79986219546124f679ece3dd662787e718813dc60da81649ecf313c7af8c409ec73bd47b0c7e70e5d3d7e37b872e9eb700d47b04f1b889a243277bcc4117a2312477b8bfa9e2f1c641a0889a9e17216443187d89e0f233c4648c0c9e0b173438b889a9dbf139428d4e918e261db2723c341113607c41b44e3186d60dc41a082289c5307a45004e278b9617ec2fb80f1150e05943254d75985a18745d74b67985a19546104b5397e22cfc5e94ad5969e2b545a988e696c700dc271834e96bf17f40c885f696b70d0c2e7889a9677259c33b8b3a96af04441c84b5391d2105c5ed865517b12d3e46688cf17fd2cde00f8343166d0d3e1a78043008a0e325a5c06b02c92d1e02380450eed2ba60f68ae896871c2c3ed874503f22ba259fc20b19d92cee31e867b15e201ba59bc0e916670db41b582df04512b5656a8bff119a239a597c70b0b96138c2a184ca95e31f6416b87e295d30b4c1134ad5980219545ff4ac98412338a561c77d1e092b063898e289573252c7184ab18e26389a012cb090049)))) (q (q (q (ReplayFast.packedGroup 6 0xa8c1538af1173619042a08543154a0d2485750b997362c9440e8c471b7a42de384909b8f0a1d1281ccc510b960ea483b8ab31a563c6c5fc890910362ad46c68d8716462e645b0832d04161e041af9039019a313484d8c47115a1c4444d834706922a942a187d90fca3a4c39b507791761de43c0877f0c3a30fc6239077176d42d645d877f21573ccc6234fa3a1563e8a859c6f70fd21efa851c20b0dea394c41490a2a15f006470880caa157172c33c8e67215642c41d490aea16342ac33c88f9082223d4858896f1016172c33c8e671716386a4b7c20b0f0225bc71050b18b9619e473390af972e386a856c20b0e6d42968528ad8a15719e42e58e6721532dbc70d50a593ea41fe1ae9051819a17ea80fca4f183940761798d76872b23e447a83950c8d3e8e5848b7f1c353dbe40388f6970716545434a4f8cf223e447a82e30b96399c7b7869d031e01bc669864b017e3dc234ec5cb0cf217ea167c69d059e2f5c520cbdb1b66185c5f1431394821692167c69d203a0cb41898c11186e30d45e28c1f0b7a407c61983a9214a30b416789f11a6a34ac4e08abf0de622ec3bc877f0c3630bc5d68d9b2152206c7d142cfa03a30445e28c1f214a30b41d485bd170a2c3c5a68c37065a2e0c167869b0d4e1aa4828835f06ba07fc2088d091862186c5d690a911762ad455d8a4f20fe17c461784cd20a71e2470e5051983e1aa4353869b18222f148528c2d075216f45c28b0f169a0cb406980d7175a42ac56c90a911762ad452290ad18624144829881b0f12242c617844f0dfe1c0463350ad8d521a9c8418ca6a1532f143bc877f185e22ac38490a8a1572f144b489e711761bcc3bc877f185e22ac854c5011b36202c41d87730c261d140f5810b04b5329e382895921523192167d01d1822307c5e290a5185a2e0c1d485bd186e0cb4167835f06ba07fc2088d091862411461787090f0a38746cd84cd1036329c2f842cfa03a304460f8bc5214a30b45c18c37019a035c5d682cf121a3c6c2238bef115e0ef4085838d072204ec44c83470692413c02042cf9822034c06c83a9183e16f45c28b0f169a0cb456c8ad712d2279c51f88bb0c6618c43bc8149059e414c6184b83978a0cb45c150a9889e20944854b838c9e0ea42f58b82a14b0ea42de832d0f0222ec55a8a450de61bd437b8c2f186222ac280878f12d5407e34e83131822307c2de901d203e40ce8308c2ca03f2f14196901f13e2270437a9032a03f082c67d88a1065a0d7c06b901f175933ee4508ed497070d742088cfa86271a741898c1d1706427630b8c5297072e0c60e4d6da0c231025c1c8a10c32407c5dc43138d3a40745c183131ada1a7c84bc617181d41961d48fe7865a41926b6c6171ad93e2e1af85e7910e179c3994d6d97060ea46078c1b0aee2ad45598d871b1a28fc695890d1e3624247c58d6d182523ee3ec90a511f53e2e40d9051182e207460a878520ad35b65a28b7d160e2c245bf83a904161e04710903908220f7460b901b11ee193c3f28633110e1cc22bbc8bb0ef21e043bf8c13182a22ac38485011b36202c41d87730e861d1426e81eb004a096c2ea834911350c4e80e8313183630a4628869f114215dc78d8d1317f115de450869f0ca216f45918b61065a2b6456b8add13ce28fc53686190c6218cc0a3814b029215dc6b68c3e862740741898f8b0d3e303c7f38c269cd308041038e689fcf228434f90969f174074486844707b23e2c60c8b211fce18644578bb502160ef41c8838d11320d1c1a48045209f184430785070a061b34048825c9f1740741ec904f1142230c30c8db707a63e2a827c8a11e36344c5f5431395ba29b456b8a3f15b20cb41ec904f18322c7c5ae8b95184e16f4328869f13ce186431986310de6051c0a581490a4a15dc61e82cf1896414440088f711ea1f840c982d5060e1a44159856d03da1d22167c4bd15ae28fc56f8e4b0e0a14a429587b112b2255c4bd8c650826081c18982ce8aef12f437b86fb12b200444da8a3b038e1b5c2a685770a61413e827869f2139413e827909da13a303a853d061184142862df85c112ad427645090978c32407c5d5504f9142413c84b909d0c32427e45f88c31b6e0f4c5d78ba50f0e412c5d8509d9826305c3cb9052a12f228419688bf1186425c2de90450c320f4c5d787871761425e6098787077e30548258beaa09f228476a820b11422b644fa8e210822425c8278779117d425e45086f515b227d4196835f1186425c06b83d31a9a2ec284bcd4d1829413e56c8401213a1cc25c1cbc1170640d630b8bcc9c5f042c09c4b839782228446183d30c322e8234ed01d0b921a745c18c3516222e1c5e28c2d17b6082c196903518660ea43c088bb156a409461886f71c5d40d65c38b111142230c7639035204a30c281ac77907320cb45e2820b186e172437b8e2f13fa2b5c1df8bef1e3611341bd869b01f236125c1cb8317ca2dcc57e8d5aa05717144ae4d0b877e2f4c2269009047635345ef4b839a161a7480e902b209e40d484b8b8304160ea4196878111762ad46c6835b156634ac2e4890d07ba427c8508c28a14b149476c50a38e6631942ac8c8ca14336341af80cd147e17ec717864f110e18ca84fc20b075236341ad84110f0217246c6835f019a361c2fe84cd0e6e42763f288f6a137082c37a8e2ea133) (ReplayFast.packedGroup 6 0x105c87d839b21e143ee17989f5065a38847f3835d21e608042f089ad13ce278c87cc7b9053543de06c8360a06b1a8c352869b206a339e3318eeb159627d431184170c2e18642e88b5d172a2ed463289a921e60e6c67350f3865a407c1ae80d3029d3b361ec82cf1e0e113476690f31b6e2fba87ad0cf175943ce22690f31b6e2ef2879d0f3074e0e6422690cf1b2a2e92879c6631dd62b2c4fa844d065a105c1ae80d721e3433c864cdb717493b36766903517893b36227844d08a2188c7668b4d161e2e145f78c33075243bc675861b0efe17444578bad219230ba877c3a9065a105c55a8ab31aa236345068eeb11d24194710901f06ba156c10080d30bca25ec4bf895d1382269c4ee8703029e0a6c1f74ecd889a111c1ec8a4f07320ea41d38bf71d9a2ed2876c5d11639293e3318eeb159627d42268447065a105c1ec835d01ae185c5fb8807976a0ef476642cf87b20b3c4038b7317ca29045278bd6a1d71bdc5f050e98c2e2f6a873c78f1b35439651b8c6492b743544e087330672256a86ac6fb0df22562403c2cf100e435461a50e38e121c2c6178a65903a30c2355c96514ca1aaa86acb871622386a792c23102160e32403cf25100e435430c8bb6a1c316fc2e08958a1bf1c2c3a250d783e60aca86ac617219e314270ac9fd15ae0dec48688f381f23512403cf25059e23cc46a88d9189e2e7c59490d5100e3852479c8f321ad43768678bb8a1b70d7c37b8d66a1b3270453a8730a1af2e7c5948e1aa1a70d1c1a48a72a19722b4864c10b1b11431e45785d12096095c30a86bf1f81412e12b85091f813b3659085d1115e042c82548f391e6185c76650898136027c13a504b872218447d1c347069213e41a74ecd972e2c8470d42ed85da0bdc1364d1b85e6323a4d0c37b1f9a268407f4ce797ee2c76457908891e723cc7d1839b163a36dc5bb4b1d9f460e9c8688e1a91e723cc7668e1b219e186457a48f39f460cb4825869b21ae432448584f5088e339c47990c7077e346c58e90d3072a1e5c58a4b1d91ee23d458e843d006a3282479d0d90fca432c4fb8cad1ca623cc5808b190f1a346a479d0d9072a23cc65082dd094a186486d50cb865a38841af841101ae23e486d84a505ba432a86dc3d3077e2e9286cc8f711ea10f4865cca11b6e2c02864cad913ea388420888f911ee0e148648ad913ea388420888f70fca23e41c28401065a432c1af50d7a0961a6c7d1832d03fe082c86b890b09ea111c67390c7077e346c58e90d321860e52869c8f310ce129258ecd1b0ef20efc45188f711ea434c21e89f71942324c01b8b150e921e1c44b870b16320e3c58e82311ce9435e7d1820b20961a6c1968ad915ae27d450690d32186386c1c288f90ba21044323814119ce0faa86ac67f1c2d434e47b88f5082210f41c2835d1942035c868d0cf15e90e562e88394a19f0f4c75050cba19e432a864c80b162a386a862c19d06f5412e7d1890915b227d4196904b082238841ae820b01ae228484f504b9f46242456c89f5065a23e447b83850cfe43241af90c50ef2346c8678da9006a00dc58a8b011c3a412c58c50cf8efa386c866cd4d163143163f28ad908024314865c5ed0e6d432610590c4a18f2fc45808e18a18b36a4861c80b162942be2df870313cd42a638c82a70fb5407e196841501b20d727d1caf921513c9616783d91e4a23545cf901f18a93c961678db31f463c9462a5039835e12a27e0c01d00320112792d03918362f3c6288fc10d461a9434d85cb075241dc55a8d8d156631ec506832d2186241c792841521570d740b783ea9e4b36345e78c5107522e645b08c1b215e0d7c7928bf906f63f340568c651332187406e4f259036306c2e588af21563134385889b068e0d2455285431e4942ae8558c1aa15f2f3c62883a90b9607fc8578bf906f60de407c823b188e22ac30750af8b9622bc85790ab903a42aa861cbcf18a2306c2e583a920ee2acc69584f517f222bc84590b98c3a2eda857cc4d0e16226c1a38349154a426e27190bea0db1efc2a987c69f831a8c352869b179e31442e583a920ee2ad46c690651b0e2c8c5cc8b61065a30fc3c0896f082a3f0485190aa9f831e045598d2b17322d84485844f12ca28cc7e090aaa073306c5e78c510b960ea483b8ab31a56242478d881b17f240e461f909b0ef21dfc6238709115a13a43b787470e8607ac836509b98362f3c2e583a920ee2acc6958f1b17f22434227845112122ad46c69065157a29b455d8d69141a188c5cc8b61065a430c857835b06ba080406690c52172313438590bd18ca370c84d8c46a17b26a44ef829b07de02bc0a750b99836172c85c867b217a17fa862c90d089e11444848b9916c205b40bd816f02ea42e41f786d7053615e44ef8c64a15f3c6c5fc890d089e11442088415215d430e40d85cb179e2e6c59281ff06be03348618c4d0e162ba43f187db0a7620143a0806f0cf617fa861c81b17322d8440e8823188e261c3c28709115a27a43b78315218308c413650af921242bc6e18823188e313485dc70921371fe484d50af98362c8c5cc8b6118ca323485790bb189a1c2c85e90bf8ff21d2285ec4e9183542ee40d8b25103a42e462380e70e121e14456876f0e8e095c2718044a15f152c60d85cb0bf6206c2e58b9b164a19ec03790b9189a1c2c40287db05a2)) (q (ReplayFast.packedGroup 6 0x36dc5f5910321573f4c5658ac513ea282c855510396fa2c1c311832d082e444c4868ad915ae27d47598d51141a0dec77583eb033a19948815113968a2df45838623065a443c6a885d111423852888c6a30d4a0cb420b910f15962b144fa8a0b1a560d741f583e91216033c80e510f8d461a9419684171dd623a43329101191a260c6328a99221e242c56c8ad713ea283488183eaa21f0cb420b882505e60fa43fa8a0f13ea2cfa880c32d220140b681680dca1e32df45838b0916fe188c20b8c19075225bc609910b19d618743bc877f175217448788c14a2170cb420b8ab5156635446c68a0d1a563bac7e983eb121a1994352910298e73b342268c73177a442c886cdb71799442e5e09109889a2ef422390bd8c3a2be41ec8ba1077a3e8e457810b19fa3e8c1c84c739d9a0f641678f0718e60e6475090bca20f433c5d45105a0b2304a85ec2cf07b23c1c7668c73074e0ea41cc844d088e30645fb8bb51af642f45628d2b12122cee59d85cb17ee2c8480850f3864a21fa59dc81b16421b54457810b19fa0e341c88897068e0d2459d80451896141c86ec81d188942f660c844d17ee2ed42e58b21088e3bac3279010a11724246e1881b188a22b43c7871110ee1dbc3ed82fd064a095c1595011915e042c1c88cfd071a0d1c1a485f7097e01126bdc69b0da931ce6d981e496c703347954527889e114419684170d46241c4c58c6512ba323485e85270fda1c0c3de49b58f660a6a0f2c44d03ca2b2c4b489b5172a2df45ba8ceb0c3a172c3bf8b6921962e324dac417065a079456589f506ba0334710820103fe2cfc7f38d15159e29b45628d2b141625a4227844d08a2188c2d18ceb0c3a012c3bf805902da199c068817502de0fbc3698b4516622cf45aa85cb21951b4e36986d70af231ca369c96919d61de430e869b0d46020c4c589e512ba0a6c38189e70b761b4c4da86d51e662ec2572c4e90e9526d65bb8b0117e22fcc3848cda8dab22bc84546d397d62c745d445a3983230f42e5855d89d217f226bc10b0275012e5658969089a33ac30e877f00962d145988b3d211a2d52025c417159627d47108201167e0cb41ae8fe71a2a2b3c5368ac51a56282c566844f08a2012c33286d1220632344bd890907de31944ee88230535012e30e844f08a2012c64689b518ca071c35185790dad012e30e844f08a20cb420b804b1212135c2d188230dae42f480844d7930231944ce90bd01ba02c405789e70f720fba025c61d089e114419684170d461b4c4c0896518ca267451590bd01ba1fb400680b1015e012c4f383ef0f7615720f2c44f08a20cb420b8eeb1fa623a43278665139e07944fa89691a2a38847f3835d167e0804646898312c60334517899d0da21b544de861d01ba003405889e7000a135c63249bd983216262e585fa89af33ac3bf84d7137a25f43d889090b122b724e7c417172a2df44b785cb12f22e220f2c1e51af607944e7861d16b9273e0f28ad9082e3bac7e9844f089a1144332864f11d218743688c1917ee24242e88979115e206c61e8fe50fe632346328dc3188a1c442808f9683cb3bac327841703ca2ed45d4896f0b962ebc4bcc4e90bed1d4e7108fe70e0f080464141e59dd6193c2268447082e0f642e8870703ca2d745a28b3d12de0ef4457810b16a20e441a3834916c617da383cb1f160e2bfc4b783bd115e042c589839115ca0b1e27185f683cb2b645078eeb0cca105c4748fd3089e1144311832d21e61b44484897d03ca0fbc160898313ca2a6414d87f503ce359c59f41e59212113c2268451065a105c88189f713e235a44e09105040e1fcc16381e5029e002c00687531b8626f43838979139e091486e47538106262c4de89770ea643720f2c9ab135a25dc4e589811b8643740f28244a20b32344c18963139227ac6328a99135a370c0a783150fea002c105871f048a09b2881c32d1fce0d744b180af135a053a879cad9141e3bac332841711d23f4c2278451065a1b44484897d21e60fbc160898312c6279414d90f58016003c2e350f3889e113422880b9029e26ac4d68977139626c44c08963001e370c1038fe7058e09144fb8d6921bb00a41354ecd859e3b3461b8bd11adb35b476ac3a9074e43746294d6d8cc63bac56589f50c2e2cfc6b68c529d9b0b3c1ec8f071d9a3b545e290fd21e643d419684172206243456c8ad713ea35441ae85eb1dd5440e196841703420fac50789f520672cfc81950f3a1fa2f14311910321ea2e14587832d082e3bfc879890a9dff0cb420b882510520bcc6188c2f07d21c443c68a0f142627d45688e21167e23a40ff8eff1859440e87e8bc5170a2c3c5a68623220643d61d390f4a2070cb420b90ff1af243ce56c8ad713ea3544506901f1fce3bac1f5866921e6269c4bd50ff865a105c4c08987135a43fc77588e90cd219ac4bd91019fce0b0468ccd1913e143fe1968acb158a27d450590f307d543f65e2832d082e30cc1d4896f185a43ec55a8ab31aa2283469588e907d2242c3f287af0522206c87187db186143ee6198bc5170e2c4467587790efe186c2e88c2f175a43c638488ab1b122a3c8658d9b02120414558883b0036010a76ac623065a105c3318eeb15962b144fa8a0b1a560fac1f4890b121a0bcc35286a3206a18648788b6d166a260445089ad1daa43ca878cacb0c46) (ReplayFast.packedGroup 6 0x2d745ca85bd0d3e3bac5658ac5159e279c5118d2b14da18c431989090b021edc25e814712ca260451d89b70a62071c2a686d68787002416783d91e0e0f0c5e28bc31146111c2268bbd0c4e4432766c5bd01a6279c31881df1d99189e5e28617217a2f021e1c009065a0b3c20b83d91e0e0f0c60f90a7206627c469a8a0b1a562b441f5890d0c4e3baa819d0a72066438a882c64f1e55438e60f832d082e0f647838c3312de30b488790e31dd644744f88a0b2231438e5658ac512d234ac675890b0ef21dfc40d90e32209447620b832d06ba033471081ff07b22b5477587e50c9e446c67587790bf622543a2511b956a2acc50691199a560fac313890ca21f30cc1968c110cb616f47758acb158a25a44f38d2b19d61bcc48587790efe206c882cd9b185d429e1ec8f07089a2fbc6db8753983e105c1ec8c3312de30b485387531a6a2b4455f8ad519d61f943bc877f207630ba3a9c417186625bc6168c1f214e38840ff8753159625a467587790efe30bc530c4e91c391d4e20b8e21040207fc196835d1fce30cc4b78c2d183e113c2288b85161e2d341ec8ad51dd61f942ad8661191a260c63289e515321a9c8828a610ea6420c3fa5105956a2b5c67589090ef2438c3a24a61941a2982853cc33089a2fbc223832d082e304432d8eeb159627d44b4835d19d6035c457877f175a30bc1de810b1bd6432a1e1c00907b20b3c78383c3220a273c4518b0b16922e048859117184e429c4f88d351a562b44887890ca14f228c59f90a6a22f105c4b78ceb18421de43bf9073184544166d9844d07860cb420b804b0caa3bac56589f512d20d7459f80cd213e30f487fc4e9219317242fe509f99d618743bf85c90aba0342369c3bd02eb042c457839081a32ebc5f890cb1871012e227844d08a2176c196841716162d245c08c2712de427c5658ac5159e27d44b48a0b1a5629b47108fe706ba33ac0ff820100961dfc02c816d0cce05d4068816f0da60fba84fc44d17da2c342238eeb0c9e18745d585c91c270ef480843c3865a105c1e188a316162d245c08c0f0cc63bac5628a0b1a560fa4485890d1af20bcc35290fe9147195434f8eeb1bba2432293c6631dd62b1469586171c2624321e1c44d222a0f0c6078beb0caa3bac56589f5167e44121e1c44f089a114419684170cc63bac5658ac5159e27d45118d2b14da3454710901f1fce0d7459f820101a6035c293869f0b7a242431889e70b021edc25e88a307864322451c531147601745958010878701542a686d7038e26cc4c38b3d16a20f0c3ce452781ae034c3318eeb158a282c5668515089a2d245c08bed0a4e228c84f5115882e44546078c190caa1a7c4b78eeb18262b2c56289691a5633ac48487790efe206c60a87091b3544562278451065a105c3318eeb0c2e2b2c5628c27163e2d745ca89f5144634ac34f85bd1c420d74484863113ce08040698ecd8b0212f4633400980122f4476a8ecca2070674059814ea0ff193c2fd4ecd9d9a002460e85cb17a20cb4167841720fe2b2c4fa835d167e3104066855d183941fe60e8bd10b9631cc62984171dd641fc4fb8cad183a193c2fb84cd12f235346208dfb1891440637a877d0e6541fe3278d7698e73074196841712de3104881841712de31046398c1c9aef0cb483f4a61815e02c41f78a4505e226d2004cecd0c460f641678f0700122f1460885cb14c235dc1cd83a9074e3bfe88a8bee9aef2e145878b4d065a105c80e8c3322022b2c56289f5141634ac1ae83eb121624346bc816f015e3bfc0d08d76a2030cb420b8eeb11d2156c880866d02e605ec1f5835d13ea283a530c44d17de29841d483a7222b30cc8188bac94c311345f7901d1b6e30ca336c66d12c6298280ecc11065a105c4b78c2d203a440e56589f506ba4296066855ca03b304420b896f185a31ce775864f12f100267668623059e0f647838c7300122f0480e83992206243456b8d511dd6193c852911187322f042e58af916de40341d58ba10daa404436186bf08c6007400c910780362962881c3991af642967508bcc9af740341d58d7b1741407657b8b6d065a105c4e7901d121a2b6456b89f51aa22834710835d1dd60fac1f482bd03ba02bc332897f1306258c4e389e5135a08440a78e6f00fa0a6a80ec9cf166a2db419684170d4a1a8c8838acb158a27d45058d2b06ba0fac1f4890b015e407268dc32d156a2acc6c68a0d1a5638841f4890b0596346a004c3d91e0e440c004839907360ea41d390a5121a2b5c6a88eeb0c9e3a84888511383fa0244130511197ee2ed477ecb971642172c36a90110d861afc2318efca157006c54550a59d4226c65fb8d7b1769002688185cb0c460cb420b89cf0b4642945658ac513ea282c6958d151c423f9c1ae8b3f07d60fa4485890d040202bc17986a5029e26ac4d6899b13c6037414d881d0f72279c4d8800922222e248248b8ca14b0cb420b8eeb0c9e441c852890c939f0cb420b90aa8b47188c19684170b462b2c56289f5141634ac68a8e211fce0d741f583e91216243410080af05e61a940a789ab135a266c4f180dd05361ee44f389b10012444430e8b948b470cb420b8eeb11d2193c3329101139e441c4868ad915ae27d45068d1506ba2cfc1f58963019a02bc4ce80dd0c3a168a883c6d11dd5440e8789103074e441a881c32d082e))) (q (q (ReplayFast.packedGroup 6 0x228c7758acb158a27d45118d2b19da0d7459f89090402033461e855d0b7627043188633097a16040a589591a15189e06690fe80970b3c20b88d500962d345878b85178a0ea44b78c2d0ea6188c3138c1121f643f4228844f21dd1d4e46a875321c5189e2ed83a90b964072025c04b0752189c5024a4f85e640d2313c04b07560ea45d08af9201a0e6416788d507b2189c5e189cf9146111c82746278bb60ea43138ad71aa23bac32791108c4f172c1d48d7b07562e8457c8b6f201a0e6446a890d1212111c40d88b91a5a22bc08586d520222f241c8867b0c7a207444b8fbb1795012e167841711aa185c0258ad915ae27d44b48d5119da33ac47481ff0e521de43f2862717822b945e34627859e012c56b8d511dd6185c46a862703ca43c47c94627859e012c56b8d511dd6195456c89690b46445a025c2cf11aa012c4e78bc30d3e228c78d84470c4e2ef24e7c61717822cd457b8b6d11aa172c884890b121a35e434d86a5139e187467586d117422c747998eeb177a2f2456587512099273e46a89cf082e2ad46a88eeb11d2199468d404b859e185c46a804b03ca228c8788c0e83cb235488a8a4f03c9012e16788d5208e1a7c2d1804b222e2c2c5c0910a8b47176c46a81e5139e176c46a81e50b45411e2ed841712de23541968f1b121a079402586551dd62b2c4fa896906ba033484f42cf80120b3c82348078e922ba43f0457795d21d12167c80720e6002416785770c2e306a2bbcad912d228141d486170aed41ce0049073059d3a7e3c287091d3d443e32b910ea0ef312c37b8c3c9a1f343c3ab5073a0ee201c56c896920762f3c1d488bb0ef21e043bf8c3f20e6311a696c8d51a5941de4038ad912d2172c81d8bcf18a20ea483b4d1f8bee25e42668d1f1879201e403903b186944761a391198e32226a887c1470c65416631985510c71201e00482cf11aa416478d880720762fe430e8bb7077a1b545db88d51e362fe4592890d088e0f648278bb711aa3c6c5fc8b9b164a242440d890d088e0f642e588af021640441a783910cf618f462388971f762074626510d836a192a4dbc1c7130226da85ec253071d429e0c180bf01e5416600482cf0c3a1a6c403903b179e2edc1d486d51e662fe46239055889a1dfc11d88bb18fa402272fc32d1cbd201e0048807208f252461a503b929200227e1c7891b3537ae457810b1bd62c7272fc4151f85201e403800895ab185c5f5480795aa201a689c61717292b5630b82ce94830cb420a8e5e940b185c5e043bf888e0f641df434f915a17440858391071a2abc1a48259069e431c2838d3c900f252460d43c38c2e43b45da43bf8c2e201a167c94918a100261ec82cf1e0e00245f38bbb077e0f0c5028bdb17b21a7c68943c397b629045eb8bbb07b22f8c1e18ad915ae25a46a88ad50fca40c4675861d07324034819c8af17463bfc36a810b19fa118c23285991ad90f0e5ed8bd90d3e24342238f1b17a62f8c1ec861d20662e8a1dfc00917ce2eec1e183bf140b2b647598a049c27106447482c107d1342e228844f18c9281645088c30732342a1dfc009059e0f647838be707862f6c1df86d11a250efe5208bd7140a2b2c75983bf1a273c6c6894d858fe62b221dfc69b1142361446180f907320efc5e98b438666411a502cb7116722bec47588e70832106c5a18f1b121a41545e98451089e28146468c650f1a370c5ef4b43968613d4689c8a11a262f4a1e1c009059e0f647838be714822f5c5ed8be307862b6456b89691aa240ec3278e131f4718745d14e1397c6172c5dd83d91f4633ac1cc8e1320193e8e3c08fa2a0772f8c5ed8bbb07b2239c3f2903119d618741cc900d1746384e77f86d508c6119435f8d6c878700245f182cf07b23c1c5f38bdb0c3a2f8c5208bd70b960f645d183c3159635444b48e131e3624345e9844720670ef477f4fa392f22f7277fcafd1f45384e5dd869b0daa2f4c8068333089a33ac70a877f1dfd0f0e5d18a4117ae172c57e8bdb0786193c3688f1b121a2f4c2238e129dff22ac5ef43c397462f8c5208bd716e62bf447584111dfe3c6c4868bd3088e0ef4457810b07860d1c1c850318ef21e043bf8bdd20762f7a77fcba317761a6c36a8bd3201a0ccc2268f3317be3b563bf823b18fe33aa5a1c8eb11ce106420d8b429b2b17448654d6d96e6006400e801b14dd2d0e5ed88a10ba21a8c35287e516e22ce457d881b1ada319464687f10fda2f745f087970e162d0c44d4d6d903620a44128bdf17c21c443c68d9a940b1fc482c8bdc8787042c1de84a7094a0e340e582fd218e0972004c2cf00120f0c5e88ed517a2105c7f88eeb140a3074565896913ea388459f81ff188229848308c5294c322ec3bc877f14c23122502cd6d186d0f0e00483d9059e3c1c1e183991dfe2f145b68b35178619544518eeb088e1144226844f158a2ef45118d2b140a2f048188d95179940c657c83990756413c5d04a058d3e24242de86190c62160430b8987140a0eba77fc3c300120b3c1cd83a9074e40cc77f83d91e0e228c5f69031184d40ce1e183a707520e6c77f83c307323a848195031a0622eaa819c3c307320e6c1d483a7059e0024819844707b22c845fb8bb5209f1724457810b071a0e441a38349209e0d3a819c3d91e0e3a842a64f938cc63e4a2a6c44f08a20cb460c8c272006) (ReplayFast.packedGroup 6 0x1134223832d0822105420983dd07b640c4820839512d222ec3bc877f0f0223ec5bf8577182a045c2dc804f1b9923ee818905120ae235440d890915ae23ec4da90590a5240da47dc8fb188e20bc62648fb8d0623ea82cc52b1369415e7f88c471f8630fa828d12d225e44da820c3a916462c1c68a89470d0634d447f8abf101622ec3c08b12a0632d845a28ff1928e41ca76cc4a910da1bc2551c20b20a20d7a47dc94711fe202c843457798362ea45f5894720750e5646a8ad91212206c5488a5d07b60f74209841508220ea4227844d08a215dc45d87790efe1e041ca90311db240dc4b290591546221c47d4ed99036208c2c08ed91fe140c660d8c151826251c82b4ff1a266251c8208ff1210d0e561ca912d216115de46a8ad912122a4452e83db07ba104c20a844f08a20cb455a8ab31b1a44c42bb8d0b206e25945519059110e17142e189590402263c83a88fb905614a43e2855b0c6915de46a8ad91212206c52e83dd0822209c41185810c7218d42dd864f0aee03342fd8c1b182a305c4a387fb0e2223ea2bbc3a9065a0d7c10590311836305460b8577182540c689983a9128e40c2898c411072a44e40669130a2730e548968ab51b1a10441d4832d06be082c858d137128e23fc858880b184144de6148057187d0e5660d8b7f1612303c4a386ad072944d6122831504d944ce6238ff1187d44c689690fd185244be4a388f8a25b1a0c3378c28a25717ac1ae4cbd997a0d72894c1dd057a0a6a893c6ad21d944960ef8210a2471724808512181a6257288fc95117d9445e4a88beaa22323545078ad92221445637f89e692a325446db511187d21ebc485510d83aa38ba885cac5144618c2884ca1315a138be1de8e2ea1fb172c33785faa03725445288801070a23d27b7d01b0d123dba87dc6b90d6a3f0287bccad137d358601c803d16a2082c1384815902a3582878d08904162e22877cba9207707541de84a694a340ec3858801006a00dc3a4496792ce2942871c033006e2c24341860092cf029405489670de142f63418f2aa13f075475543958ce60e527b7d01b1ede10f47b450699c66004c58686730ba241a432381cf02c941ce34188f885d309d413882e9062941a633986ad0dd5418e196841521ed03465d780d117e2224444c9068a0773424819c43f157140c634190411fe2421c4b7841111f13fc627489790e121e2470e906f112207ac3b74fc38e123f0a792c1cf09513bfe3418d1a80af19bc7f840098012253c02b4ac18cce298620d88ea869f0d1c85e4057a07629845f38bdb0012015c77f869b0d3e2f642e88be311aa2f6c5dd83d920620d3c5598c7b1a56242c5608bd3201a402411d8f249583206c5608bdf103a2f846e988af1e2a183c27c84fd0222044c5378d6d04a60c7c23182ad061d40c65dd877f1e4b2f7c7998dd29dff015c46a83d9121a2b644b49031069f2f8c5ed8bbb19d6185c1cc900d075a40cc5eb405797c62f6c5dd83d9088e11345e980570d361a7c5ec85d11e4a3bfc55d8c93069e3e8a827c2cb11d12b064578b730f1e2b02792c8af16e62eec3bc877f17be2b062808ac11d0a18540888a6e80af11345e9844711aa2eec1ec90311dfe2acc695805712113bfe5f18eff19d5015e2268bd3088e2f8c1ec80571dff0e641d68ba317c62f6c30b8eff17ad015e2268bd3089e11442238be316e22ce45ed88bb156a2aec6a88d690c3a2e8c1de8057104e261c4b989e900523c94823c27304e20b0c18a4f2597463c945e94057974611345e9844f08a22dc459c8afb17be413c4c3898b12e627a44e5802920c60c5402b805b208d413e456878f10362dcc57e857510462f84388876f1f2e095c12c84fb168e3f041a48e82a09b1e643858daca08f113c22888d512ca40dc551841910561fbc474503197c62f6c5dd904710a640c46e9504797762f8c3bf8bdf0f022f7438487791b3540ee530903b17c9374e30b8bd6869f174434d8b7315fa0f64223844d120e2f4c1de88af02160d3c30a838d17be13bc6e950358476402280ec701046a1d622bbc71110021e242bb87da9a3713a46734a618012012c5308d1a9dc33b8436b4a6197a229844a78c529fe3172c4bc4efd837e31ce53686d694c3105c61b83a912de185c6208c1d18e63bac56589f512d233b40ff8a6098e730dc1d48617183a3fc42e58c729c9f185c60e4d7b8e062572696c61d186d346e025903b18a9339e2e485f6967702b407f4af985d609ca4dac755147e18e444387c683cf079c4da4a4f9b4a3baa502c3a71c9d273e6d2835c8ea718645be454d805600b41b04527a14e3caa025c009129e012a1dfc6d5176d0b3e2c9854683cb4434322404b91aa0b3c0258bcd186607941d3839b17ee149c60c83bf184e153445143bf9866198c7758ac51a56282c20b88d5065a0efc486890b07d60fa46bc869b0d4a0bcc67343bf877e30ca293c04b179a0b3c0f2839b17ee0e9c5da8399164230cc46a83d90a4e273c61345a38ff21d0a293c04b059e2f340f2839b17ee0e9c5da83990b462b5c6a885271dd5168e0258bcd059e07941cd83a713622fdc5da839911aa243448484471675149e3278efc83cb30cc5e6841711aa0cb42d181e51832149c3318eeb158a282c69583eb07d2242c527890c8b472e545ae8b1f18662f3420b88d5065a168c61390030d3e)) (q (ReplayFast.packedGroup 6 0x247008afe882700241ec80d111ba0e544a9844d088e104c2bb8bf71a2e2ed22bbc41301a20e541d4800907b223744a9896711aa16e43cc894d15962b144b48d2b19d61dfc2bb81d50de21bbc0c9869b088a242440790428aef013c6e68bb08a9b075409f4413801203444a98967082e0cb408b804f0a9a281469a8ad108251536004895312ce045c027854d0aee30622f3c6a71b851536068800912a6259c08b804f074e16e43cc85770a42104c565896919d61dfc2808c148827105c46a8db700110e561ca80d1082e11342238009082638042f3896f0a99179e4a985e69c03105c22688d5065a0f6430d8a05163e2d745ca8bf7187a27c469a89531a562b442dc8eeb11d23f9432786690cd61f943f986e7206e1a6c8454413872a113422380091c02104c2a6c9532075104e1d480d1082e113c2268451088e23541968009129a2b2c56289f5144634ac2a68ced06ba44ac2f089e70de607fc4a989670f3216e43a28f5b082636f40c68675094e1bbc34d890920660ef459e8b751d9a2fb2819cb3116d23b345d5494d8012254c4b385b9082e235477588e90c9e1f9437881d5009e2532700c39501a2105c46a832d0012045c30d8a05172e34d40278e009c672ed45d7896f875225ba68fc82f0edd0e56004895301a2105c2268447072a2bfc2f3903312de40ea57fc00912a6259c0688417022e0e9c0278e330b722bfc68f864f15963baa719cc1912de304a68fc3a713ea25a459f8c3d19d61de43bf85210a0230e257fc5b9074e254c20b88d50dce1a6c57f89f713e234d46568d2b15a22afc48488e910361f9443a87790f1e33ac62285c91a3d2bfe1d39030872b00244a9844d088e0e5457f8e32a0772fdc81d8bb4a0670e641d484a703aa2ed2818c32d082e3b665b1835c8c0300cc01b86009c6743bc5f54aff8f3216e44a989670aee00c40278aff03aa21fc37883250d0a1a0403743958012254c4b38117009e0e542bb8b08872b00244a98967022e013c068841711aa0e5469a8e0195a236de77588e90c9e1f944a64d4f8b621b9a686c5b11c01329e456889a929b254c4b385b90f321484378887f10ea25342cd81cf063e0c9400d8226872b00244a98967022e013c1d380d1082e0cb4676854d06ba07fc10080cf07292bfe4a989671b7a1a14209439592a6259c228844711aa16e43cc85770a422df45a2894d0fca1fe46de8413072a23a460b867503a6193c5658ac5181e1bbc4f38a231a561a6c381863112121604653494da16e21fc43a8745063e166c385884e872b2d145be895312ce111c46a87e50ff236f420988e9182e19d40e98ac5181e1bbc69585c30d36256448488231a15034600480d1072a25342269092872b0e5422690e315fe445a67dc4cd0bed2bfe4a6905687cf0d7c6989100872b25346a68967089a23541968db716022cf457f8b7517e6386c7b7911f17ea16f437e881d208a27044f386a713e229745488d0b19f63f9c80f8c8d0cb214a483683e70c6d0346226844711aa0cb4004839501a22c845cb8c51128e34342088d330d0e16dc40886e70de21a6c24b81d510f62ed440d8d4f140934365fb894720762ed406b83a7172e2c8470d8f6f184e312c2de89b5187a082c86d40d1889a111c1ec80d10c3634345fc8bb712a6345e0ea83bd09560b6c22281930b721bc2686c3a90822186c4b7844d1a1a251c4b38b15175e10f468b81d51ed238662db86f09a1b251c4b3861b089a34343438d179a6600c40198b0115ea34560ea83bd027d34364058b0d928e23d24adc4970de103461d4844d088e03444b7861b20a2251c4da85e797e240ec5d740d1889a111c068861b20a1104e4a9895b1b79034646a844d089e104c2f380d092b7074c76c45e787520cb438e820b0f0222ec55a8abb1566361c6c68d691a2a0d7c6b080d30bce256c52289c913d61bec37a913481a3251c4b380d10d3626d458a8e331b5223da1eec61b175d03461d4844d088e0f7445d861b0efe03444dac9471a2d0f764a383dd088e235455a8a3f11f2193c3398ab91842202c4da4ab98b7a18ca4dacb0d1a190e561ca8b21172e31446ad8c188c4f02f4079439580120ea41ca869b0c4e306c5bf8b091c6636a44da896f1572304a528c5b70dcd26d660d83a90822105420983db136a304c3c088bb156a1d544a38b0916fe2c1c5a28b7d120e235470d8f6f181e305c35390b3206d26d64a38b0916fe2c1c5a28b7d0752114422388d514a2386460b8c0f11fe1a9c7b4832509521b9443f87790f0a22ec8428c148c4f1a6c1d489b512de416461f90b507520cb455a8d8d0c4e0d724dac69b07521134223832d082210542099031208226d4105878111762ad455d8d871b1a35a41af90891fe241444a980cf1be644b43538d0b206e435439885590e6526d62088ff1173630fc4da9050872b0e5457780991732356c5be4b25956a22ea1cac3a9088e2354004839512de2c9460d8b7f1612304c40590331a1b251c47f8f69064a12a4372887b10fe206c3bc8a84964b1134223800907b2343482c8b2517f2254c8398bb703aa0ef425582db088a1a148915073875225bc61f8b9b136b045c4da5059928e438c82bc9671ab5343622684471a1a3fc4828cbf9176e254c81d4d0d822e0ea44b78ff1173630fc4dac04f0aed23ee192887a8aef16e468643958752) (q (ReplayFast.packedGroup 6 0x1e046758ab51b1a0d6c20f835f07b2269c30084bd19e302bc0a644bd919224a41cf8ceb156a354481d8027065636341ad841f15de239c3f8897f13362acc6958abb1926005c00a80130fce29c489e87e508220d7c63d8383006e00cc6788b110c2e009406e80b1015a291425e837b0de6292422387d90b96102432085f899e32bd40ea8953026d18061cf820b06561e046758ab51b1a18041af498586562b9c0138a4520661be44ab80fb019e2612677c45501fa0dea018c017002a004c3d2912b079e298c01b80310c3a43da582c037006619e44d4c5cb0bfd251634f88d3121a18cc2238141081106762118963142d019e4a48df880cb01940338013002a005c552819d15ea2a2c4618617162207544a58137806e00cc01881370b7244d428d48c3802a004c00b854c833b005c00a801315162a940ce861d228d06760098015002e186c54540678026005400b8065154a025c5948b0100ce2c440ce86190a9b0094179c5c91e7d06760098015002e0194552894521a1019e58288d5089a0ccc03380150026005c8a58a6f135225140ce8a4513fa0dec1bc80f90462228446183d114b233bc11d8a5e833b00540098017128a0674538901b162a1bd4866419d8dee1bf458a90491631019e8718945002e005400985bd14921ab48344065960a025c58082f3033a2bf40329145164101965808097033a2bf4594806507320e942a68af480cb24a446e8383006e00cc00b8015002600d40328ab311761de41b68067078a225452c87470f022c52033c3830066005c00a8013006a0db479f83c71e1e2c22032c8d5089a0ccc1c18033002e005400980351a5631ec78d837b06f21a6c07c80650c1e22ac1b68a5f078a44b2032c38300ca00cc03380351c760db41b7915309261baa0cecb2911aa11341998aef15ce005c00a80270026105c4d48ce9151624a40ce835d13e227d46958c7b14162b2c6688f1b1af20dec7e683eb1c263bac47481a5130e156c0b9897a833b105c46a844d06662bbc57386011dd638fc5658ac51d6634ac505837b1af20fac056811b033a2682300c017002a004c32785eb0c020092674c7a119e1153601980310a9926a6019803107320e742a68af485e7025c5948b0511aa2c04226833315de2b9c00b801500262c444958f4914de228c20b8a491cce3bac71f8acb158a27d47598d2b14163f2c6bc83eb07d20bcc2e88c65135233a4590915d073a253c868515d86ba0dec0b791029ccf005c00a80130cc6399c2e580249e930e0c0198017002a004c01a914506da2a2c1e389438c3a298a04bcf49012e250a23ec36d08fa0dba8adc4b30a5d250e49f894322b3229c48f5157863e12a27a4c9431e9133a600b8015002633a28aac963142e10828a9c383006600d41b6849506dd250e4a1846b114e1b2c79e51519c3a2c628a2c383006600d48a2514f88c245362158406a2970e0c0198035229310ec1b75147a1c62c428a2c3c906d9450e21284069f9323542288fc8a283093c18d830ea26f0934231838c870744dc1c18953162144e62dc9138a27f114c7e6890a8707005c00a8013070544f65778017002a009c009881b105e242c4848a5f08a63f943bd8da2a2770abc3ed4e67802e0054009864f0cc6399c012438387062a2c44c8ce98c2e33a289cc0370062148a2f7c5ef06bd44ce3c09132a26f005c00a801307062a2c44c8037006600c42fe8b090c36185c57a8b110b72146c0ea8137226b181c37751338752082c37b873114ea29fc4e08d350bc20d7a898c8390edd44ae0188035226143de58885b90a453a263c0820b1d1222ea7adc1bb036a102a787c61b14c533a679f8024928720fc8954383929e0e0c78746df8eda1dcc41d825a87070e0c1e48afc8707005c00a801307062a944a186de918b1be437d8956917f082c1f346df9126360a1c1c7a10705025e36586c908d2025a26bc0330062135a1c1c89307060e644624383912e3d6c58a90f71612224c01b8031002e0054009851f0a4622fc46284ef0a02297c1c180d707a62bd21c1c6f5124e43dc58488930652226400b801500260f4452c820b0efa0d7c67489f5154e2b2c1a28383160a183c77586df0cc62c42898c327051d44b611d8a58a25720f404b512389a61344641511f93822b1288bc5950c9543de44c8f3e9e1f224c4614805841a3c3a401c805100601ba877c0ef06d5436e03580691031110e220844300dd378e47b88f50e8a064c6f150b59e9a2232859c15b0c9542c60c3840ca127102416a840e85df0bbc0f08298a117088c3a250878de6225467d872ea10b226c060834b008d41ce20089f520bb1cc482cc88906b5415e2388406a0a3153c26a46c78d8e236c6005043a1ee1cba820cb870036006454f44bd947e29143198637097a1ec4353855320b932061028c8092d71c444b5503b883a1fcc47450338df60cbc5224fe5807e32347004f9f878e356249dc93b219d3b364a08fd49c6706c408a4e018b06069c6324dcd86f60bd41be4db7819e0cc41ae4d6b8bf617f40c98d6a99c33fe46704d17809a147a57fc8971f3d25363c088ba8aef139467344138c9e1a6c37343958036007402140d180120f6406888dd072a254c20b844d088e104c4a6896f0aee2fda4a6c41300120f6406888dd072a254c20b844d088e2fc42bbc5771a2e38ca2bbc41301a2) (ReplayFast.packedGroup 6 0x3834724871b1a0e2e2c5c78b931ca2225c37980a90146021c04280891b7236ec8a78d6d16f623641968ac316de399439784cd0f4a148a732c8950de629d453f89c11a6a0d7406685e10bf62dfa724d19f173639447068927112e1bcc05480a7010e021403080890e121c54732883717160e1415a879110f623e45b787e5082236e46dd914f1ada2dec1058e491c41467e49391ad172e24bc8cf51ad924e36ca8d5c4ab08c211128d4cf9d04b5469e49e89668eeb223c3ba51a581de17ea8d1c73311120d7a8d0c927125a467e4b38b86a33b116c8cd818318dd466e1d9836aa3330c9c43b50d1914a43428cbc8811cd546565f48c0d1d5a301a8c9c39316120e428c8c2b10fc146261b68369031e46228c7c33f06d24636216842f00dd462e1a0870f06da0da43a28747031e15bc8c4c2e300dd461e1a5834d154d4616492888f0fb5460e20686430fc10b564498409081e064c16a806ea30328f456e4f8189923e028bfc70f0e9145f62b8819300dd40ae2e1902aa2f722ac2808ad321ce1dd474881050e2a011218cc5b90f1e2ddc4558501131245f418c917b22fe13b44aa856f2302460c8b586b90dd206ac309518390721ad42cf518190761dd417e8878a2ff2ddc3c785010b7226248bd8319115617245698f3303721ad48b58e39154e02f42fd4319a2fa2ddc3c785010b7226248bd856d19be1a145698f3300de06e436d86b522d60c64711517d96ee1e3c28085b9131245ec29088ab0e123f0c5478773107645ac35c86130212043c027824b008145ee45580230ba6130c748860b0ee620ec87d5177a2ee1a247b48da922f310cc47b500f8c7218c40cf8173201d45de47c88f5086a36a28bac40113ea41643995173849e1dba8b8c417083a115c50c897aa2df11ac4904937926e21348b6c469123d45ae5bb801b0032007455351699292459e193887e952b284c54a516586820d0c89a51638b72254c3784737805e00b439b516195e62da44c1515f80ba2a6c3fa515d8e46416288bc5cb222e39128a9cb6b0036007400c8a6299c3236c522401380263382221c013088543ee00990fa872b004c1ca481580262052401c0131005409600990249bc7004c6f14d6b802635aa842c013210940460099010a097004c8254fc180263f02863c013218d3f3e0098fce9ff7004c7fd408d802602327ddc0131f75022e009808a8087004c021408f8026023a022c01300893e3e0098f8e808f004c0234b4780262d1a7fec0131ff931e60098c789ed7004c7b54dbd802636f27b4c0131ed13dee0098f7a9fb7004c7ed4f6580263d92715c0131c5536a60098da89ab7004c6ad4d33802634ca70dc0131c3532860098ca099b7004c66d406f802601ba64cc013193145460c9818708152106449889710813efe6a88a4511ce3f4c25a86650cc63efa8a5c5610a89451e0c28164961b1a0c5865135802644d28a2c2d3056544f60c681d69edb0e7c1958f6d117544e60128617153d21064208776a26b22644498f8ea25b22ac3bb4f6f80263dba49ac93511e9320626984d11901230e6718ac9118544ae11c82ed0eb13dbe4a58f6ea1ef0824461c20319051f761dd845b0fb900d6102832f06bd009e1dd838c802f044c1c8401588ce3b32009c017002a004c01a8027151500d601a88c2949f293c67650e38e22211489d50d19082247a866c8e911021cc2861c8550dd942fe2dc851aa0d3111c4905053865a2b0a824c6a91219406e08983969fe3107c06a83629e7f129c43884a29d4320747a34b298b6221d2590c6450b3a1f620cdc1990336243258cc92510b2248258ac3bd1623042c6b74b098612097257ec1d509452bd61988a4489af232c47542f3927e2bf2013c02705e62c2430d8af5077a135a582c1a714392c063278a7895fb119c48f4aef866e17045224ae791962aa2524c65b119a23aa383c41108111536157840e897b160c3ab4383855e11cc20740978c9e1baa032c2070e0d016e2e485f8806f24346bc86aa804f005400980170a9a009c5908035802e004c00a803314c6186458887a1227100ce1e9894f1d4100c64e788e8804f01941c18033006a009c57e842506dd009e58080971652019400b8015002600c452c8027162a016c01b8aa4826f104432788ea815b208c4c34037806e00d40569053163102b61cf80ad19d62aec6498037002e00540098035047639d4538870b217d02b601b80350ef21dfc8a8405b802e00540098a59004e10ac4a490c311ed009e1ec8017002a004c25e8aa5085602b40138a1504161e041cf832b11762ad455d8d871b1a35a41af835b02f2108c02d82c5059a09d474490ad0df228944b9802901ae1352013c39f026e009c4408f3f1d1104de0098015002e2a94056c927125a2c447f88b090c362bd40ea8136804f004c00a8017154a082c3c0839f06562bbc573802711762ad45598d8d147e34ac63d835f1bf23cfc74488870df61be44ab80af01a602b401290e31b9a2c14588898714921a7c4848f498b0218e279fc013002a005c55287e5130b252447b44bd84161e041cf832b07b22bbc01388c9125233ac55a8ab3157e361c6a88d8d1a5631ec81d835f06b6107c300897b12fe269c5148df9097a035c067814d130a221c787c7331ccf12d426a4df988aa0dec0d2890c8c031fc4856855711cd12f61cf820b0656)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17e679805e814b0294051813e9a4b07b41144b6b92e600a413944f192ba13c43ab4aa38216369a4ffcd07170e193c33191ad16fe03bc2ff473985621f6a02fcaa3173e24fc5cb8aa3173e017c3bc8e511c3d017e5cb873916d627fc02f8d07170e185c1c28b7f19ab03bc7954c898ba2349202fcaa3173e022404380851ada33546838b87173624bc39c8b6b00be0f3c5b78c891649017e05380a500c2017c8d584ac991336346a88d871b722a8c5cf820b167e322486649ff93fe2e5a82ec249071d3cd600f80f699f3361c6c6905c93ff2a8c5cf89ff171e1e3c67c49ff95462e7c1c28d07170e04bc043808501121d3430b8b7f114e172479a88f9210e226c2fd8a7f08220ca44ff80cd1a6a35b466a835c9b732a8c6dc8b9e8e73341c5c3873919e72a8c67951ad9a0e2e1c04380850112198c32a91ad16fd46fe09785cb0a8627fc44d4f5d906224fc230891e9e6b46fc5518b9f12660e1447a87e5171e1bd405480a31eba148c5cb84cd1e6a1cba8dfc38515462e7c49988f50fca2e3c37a87790e5e13346734e1f95462e7c38e80a9014e21f44188e1e99132dec2088c88a37b007c0f58f64a37717542e98a20a36f008c27650878b9a3d0e26d85f69df70cac1be4eef8f220a32551cdb3172e341c5c38aa31dc93a9621591b69cfb20a466882f5235d2a8e73e8ab318f62ad46c68089010e021477d8d6d1b662e5c6838b87014a028c30b838516fe17247558ea516ee0cac77783cf15462dba777c0a7014a028c09e813f01f23d0c777837a9cfb022404380851df635b46d98b971a0e2e1c496861d16d639f430b88bb1d4a2dfa73ecefb1b662e5c38e80610ef21e045b783cf210e39f277dcdb3172e46ec5bf8d07170e0294051861d1df546ee6d98b970fa7341c3e951b99b0e1cba8dbc94911fd46d601080f29b67253c6d951b39dda242a8d8c66314f142366838b870c2e18745bf908d16d5421e843822ca35f1bd43ac51ad8b96408a8d3c5d10f4d46862e888af0c15467e3f386f71cde1cc420881ff06d1453e32a8d8ea10f029c051828f03d60a3280cc28f051a3fbe0f5822c9e8703341ae80ef16e51e9e45787a69da3007c0b24ecb8cd623aa74dc0a50146017c09f813d017a03da72cc39120320e32713c78f106e3e1a705c8a91c15360e1dd8e8e995f17646574d4d843a0dba62cc82919a1259e2a186448e371e2c62c412f825e2e6c38d8b87128e259a654c36d017a3d923e9c617170d1ce630e8b968e37360c5cb8e8b070a225444787d3098617ec6548719144202f467e8739171602240438085112a0e142fd87d3098632a438c8a2101d235b43798d83172e1c445c7877b099a1c6c0718b6b075622ec55a8d870e66082c5b78061045a029c05184ef0a1a3a5c118828899532e4c6a687391716360c5cb87d30152028c2908501171e1dec27784cd0de6389c5418d8719521cba713c7391716360c5cb877b025e2e6c37980a9014e39ec3ab8b9f103624cc43e4d4d912a0e142fd87d31b062e5c38d888f0ef2143467e860b017a1e945b78d4d195a2aec45d83a9075a3b2c5b94d4d8fa6133439c8b8b025e2e6c1c286f3010a022439787330fca082c47a88fd192e2dcc4a386cd0862389a3e9c385112a17da39cc7090e1604bc5cd87990152029c0438089101621e443f8933109d04be1c2812e898f058c206412f9b062e5c38d8895111e02a405380a501461ce43748b870fa6185c30e8b7f16d625e4799860b0c1e339c36a80e317162e3c27784c70a1a04bc5bb8a211da207c474b828f1d351f4e39c80a501521ba45c38d83172e22542fd8e8a8ecb1f9c398473b912e223c1dd83908e731f4c39c80a9014e021c044876517161c243cc873b1cb11d966838b870fa62e4c6c18b9711ba0184031871d0fce20643b28f431b062e5c39c8b9f11921a6c38d889514ea32b46958abb121a185c675844716fe18741cc8ed116d640445bb47659b062e5c05480a701461de43bd88790a421d945c74d0792a6259a3e9c0a522c61ce438b87191442225444780a9014e2e1c7f78d070bee17ec05f80bd0c9633f43e687d30a1a21e2683cd831d162e5a39ccd83172e237403080630e721f946838b8f0e762e2c40c877b234e2e1c7518d4d159610047a1d0871d151cee05480a30f321cec2914d0780c2018c388870910311ce639c8895234e2e1c6838d831d9d3c6652185a49d47021c04280890d821adc8118655170d353638b871914421c6c44b8895010e021404488e711de2334467841120462dec0b18f430c951ce635b8b87010a021c04486c12046195446684c3099a1c6c44a888f00c63a8c3bc873917163994286878f0bf6184405e8a210e322e4c3f38d4d1ec53a8e05480a710f2245443f4d83929e360a732c4c309d939260b1864a9c1b3abc4854d83911e360a6dcc0a9014e1f943f38ea29a9b32b456688e69913029c0528c888e37249c8cf8b9b070a23d43fd871a8f470e6c561471b8e362e5c3d18cf392722e7a3d1c71b172e249c6a68927233e2e6c38d8b9712023c645c5838511ea1f9447c80a9014e021c0448b8f109e21f43d18cf316dd341e2fb8b7e99e710444938087010a0224679842b219e35b45bd8b6b12e30cb41d38ac28e371c6c8d08b9e8e37467c5cd89270e36202c4b888f48e37249c8cf8b9b070a23d43f288f90822) (ReplayFast.packedGroup 6 0xc1415951cd80be202c7be8de2a397017c27489790e861d1c5af857105c201ba8e4c0230a7e0ad28e3c05f0a7601bc33a81550c8d34063ca8d00a38b04441cb51c3842e3faa8e0c84d12493ca60d88f28a37f1bac43486e8a377196c53c51ad8ef62f7a8d5c4fd0c1546a63d28520a32f1e947ff51918d6a45c627e8f14a28b20745f04e698f4a39a289bc3a517a5446e0ea86ee99e318dc31881a119e1443e36e84a8a1ef0c9425650d78c362e8a866c05f10ee21d419285b71ed234cc47f509b821e022a848cad709e9423622683330701421e0e786ea9dd32324774508380122f5283ac05f0dc2074c7ed887aa0af093471b40b7816e0532828c24b051541162269011948a2b5c4874ee791963b9c6c750058b32028a7fec2df080d3fa66958a23121a242431882f90b0239327b0c6f71ec13f065ea833317a53eb62b185469f4f447c4734f739806082c5df4b5396a62ef27b1c0690d313ca606181649e37017c4908e8112393bc602f801907293b967c98c110cb6307a767c9550c9a19140c38ea38ada1a6274ec1090c1d3a6e126838e908f1b24423891c9d17017c00d801d00322a92744c51f0a42159c2764e81836e244a73dc04d051d39a6026828c9ca30c2c0304e338226183a030c05f00c1387e02f86cb2002006c00c916b008a010c1cb40d186a20342451c92b1145012e1a8804a97171ea47b148058fd620125abc88f17151dd61a48b568ee3017c0c1806e8d271dd43b8468f8d1e01ac3494e13883e45c2068c26501a1380e46a911a9c0300b487b4c81805a32026dcc8cf1c25364e0168e689147233c451404b9202012a1e1c6190785362646890449b0b00f483a4d0787523a224dbc09d136d33ce2e69004999f2c5c8484ac1919e2b025cfc5c920212e6e46d910e95931df45644b9791ae420a5c9c59d1f592e3e37e8e7a971722547fe4ab191562ac2043c8cf010d2e1e3be8d848bcf234c2f34b7f807e38025bdc8ab1b112dde38a8fe896e7235478d4b57915e2d5a5b7c8d51ee52d1e38c9190965f0eec89b4b2d89664142576c34520ad079e16081e694430c0c86b47d383da45123cec0c31c65163628f858d0a450fee02f801b0032007452f412f9c06029a054c4ff1f2d029e02f8019003a006c5a340a380be364a030c01b1f81017e02f8b8b00c22e5c7948b7f1a0e2e1c05183d307f5028e0308b9700be1e745c540619a0e2e1c3e980a3173601843f28e8b00be2e2c0978dac81471f4c05480a70146252443f49ff86660df2477c3b308ce0e3a420c44d20111f4e02f879917151e5e00f821d1ec90f561a5889a879b0cf4457810b076e0e4a1c2c8af02160ef472c40f3803e03ca051c05f17161f9440580a2818f0cf47b28ca9003e464a051c06117350266010816480c301845bf8d07170e3b3c02f8b8b0132018405188a1018e087409791bb1135031e5bf8d07170e0e141e680c706d90f3602f8b8b06ca3a721c2cb7f1a0e2e1c1b480c7879a0fea04cc0c701322e5a0fac92b14f1031e03087d316fd028e0308b7f1a0e2e1c0518ece8063233c20b8030814b035c1ce835c8147017c5c587970132224c68240999a0e2e1c0308b7f07f601841e98e9a80c3017c5c580611e522e5a030cd07170e018477240898d46370a030c061079e017c5c5808900c2026410b8a2101c6029204cc061079e018402f8b8b014e028c3cd828e8113017c5c584e3070a339a043c41711d1018e1ea8fa680c32dbc0308cf31de22e5a030cb6f1a0e2e1c04c8aed19e62e5c4978063171e07d45bb823b074622ec55a8abb156635446b48c9318f6018404491970eb61d7447488e711120214332866706fa0de464681a3010e229c5cf40899a0e2e1c49781f516ee0e8c45d8ab31a562aec6b48ab51aa208ec596809915da229c5cf88c914f23f2c47486650cce02146468087121233442298e00810f2cb404c8829104e3192042c2c9058a09b2030ccf3172e17240318b8f1a0e2e1c4978b6f03ea2ddc1d188bb156631ec55d8c93156a354411d812f010e0214044884111d2239c44d864f0caa0ca48118379088e01845c986fd1cea1d645cf881b1d462492030c12f1136031c02f8b8b025e01841a6834b067e2884113909a9083017c5c5812f010e021404488cb119a233c8cb889b1726408c5bd84ef069a0d2c5978a2083eb22bc2e4812f03ea226c6838b87125e021c0428089068a0cf45bd8d6d0752105c66788ba80c733cc031908d172d07d602f8b8b010e021404488cb119a233c5c9902316f6172c1a2857a80c7341c5c38cf3172e24bc5b7805f1716021c042808916ee0e8c45d8ab51aa2018c5cf88a503ea23bc4738411119623344678b9320462dec2e588410af507d60318b9f106e021c8d68063173e2294097805f1716226c0fa89118f0a1dba0fac1f504b5031e5bd80c7082e192c8df8b729083021c230834d069646a451085071081018e6798b9716de2ddc1d18d07170e24bc45d8ab51aa2232453c88e9010a021c0448d07170e19548118411235a193c5cb8b6f16ee0e8c49788bb156634ac4648fcb156a354402f8b8b0f0a24445c9806313fe3b92031c05f171624443c288c90112018c484869b11562ac474049ff9a0e2e1c5cb892f00be2e2c59680a9014e0264576881b104a25f443c8b7301de27fc1e3874106e133ce02f8f291715)) (q (ReplayFast.packedGroup 6 0x12aa777c3271ddd33262208cc8a557172c88b8a870c954946928836ea55320cc41a8ef0a53f136428e855f09954a760379241248d414610a9050a4c715b4920525d86762702910c89706d947de384824b2539470610f8370a19303bc864517b8e121e2c3b7502f828e40ba80dc50124c54006184825a917b1b2c45e49178f1e45ea45ec6c900c1212e38492208ec30d241a39134872b1c243c491ca814f1d8436586c9072a246448a884b1c3e225c053484b8d961b244258259117a225c1a3928d0eed22f612c83972036181c5bb484b8692006412c91c4872b1d8436486cb072a04441a4801908ee47da1cac7610d921b2c41b891f08ee212c1ca8b57014d1d8648b87611179245e00f9287122e11dc23c9272922f4a1c1a489250ed247123b0c761124a470492e8aaf251a18548008899008a0e5a3b0c47708f2245c42592730ec2023c389929f070e1dda3b0c3950ec14a9e20b808722120faa952c34701154a8e08583bd071932de41f8cb6a5430c6c142529f803a140c800528d8a0e011a92ec11324b9406e80d8397238a497493392970085406e23c901aa5134a24946471b8e121c6a94ec78b0ee54a6e38a8777107220ec00d5299822611941cb52818a1211942319280a52f141c3bb529588b61022949cd3311fd4a46569928f8222499a917c2ff10f544be47a922f225d4a360dd859d061a4a2e00c801d14e54a262ce81bb061a006a943c1110baa1852942c46501460cf41d984631de20e4a941c5092503006c939527f907220ec778527d938e25fa93dc8371e0149e62a191d4a4ef24fc2535275867a0ed474752738a0e142400c80469097095c38a801b109633fa902c33d076a3eba3b0d205014e1d8444a8614a4e310e40eb526f809e1482936c33d076a3a6a935c06f24d313ac2fb52678e2a1c4c0214f659eca03d40348228a4cb35447c1412f8ede096409752638f2a1a4a930d1e10bf5497e10e836ca4bb212c4268ef0a4b708948c48748a00340042e98614a4b313f43095257a3de21e292ac4711249471e35991c6a4a70f3c0ea81389b2f365c36b525186860d04539524f8fbe1f640fd82b2815b2094056524d877a35ba925c92d009549267a8891f107a3bc2923c0eb06d53ebe12888ad0725184e7d7861284fb22ec30b8399185a09f45e383a317e237a619e88af079a042c8338e831bd2028a13ec399009a38240ea810914f603ac13e831b06423bc403784fd0d6a16b428d856d0dd109f60268e09020a075453d80eb248e427c5f880f912020a14118827d094610948468c02a48f087c10a806f14b616cc27c84d90a3509f60268e090212427c051830909fa16b423d852104fa3e7a922c8bb0c2e0e7c1d58c2d17e2449c5d7524390e2218c1725241887210dc037523f846208ec1e68bf0a47748ec323523d8b96391491dc64502b614ec0375239912a1f8c5788a20a46f236446b8bfe8d17390c91788f711ea1a2c2215235842e1d1a79dc81d1e7639d2919c6851fb548c610a8368a45f2044221522d843a1d22915c5b92453073c3775227855a006a912c6e910de1baa911c429084e01ba910c789025d10d621a843300dd487e47c88f5086a205290ec529191d45de4a39176a437116c1c74e4d921635e472651cf8806473a90cc39906da403290bc833106a006290ad2150e2e1c6452c52158fb21f841838833220d348e3118b4f1a45484e44a888f18d1484607185faa41f483c5e3877f1871483e3bd8781179145f661f8781179d017e02f917c85ab017c16a518980be46228c7c05f231d45de02f9176a317017c8c54f6f80be3dba009c05f0025110e02f8442a1f7017c87d439580be0e5240ac05f1029200e02f8802a04b017c8124de380be378a6b5c05f1ad5412e02f904aa18f017c8634fcf80be3f3a7fdc05f1ff53eee02f8fba8037017c00d401980be006200ec05f0039400602f90009ed7017c7b54dbd80be36f27b4c05f1ed13dee02f8f7a9fb7017c7ed4e7f80be39fa721c05f1c8538ae02f8e2a9b53017c6d44d5b80be356a716c05f1c5934ce02f8d329c37017c70d4ca180be328266dc05f19b5013e02f804e9227017c489406f80be01ba64cc05f193148361669154a41716fc2e08c9098ff1dfc11d8c7f117548261ad835f0e6605e42ac897ea40f1dec1068ce3059a0d6a902c05f00c2006400e801b008e1a4a901c6f50ef61cba900c05f0cf619dc03747658dee1d928ffc2df045947f61e09066a157017c00e90aaa3f3017c8fc86cb0d9200628fdc8a7124147e602f86cb0d92006c8008a8aa3ef247c7288396a117017c111908b0e8e15bc8c451f597de08ec61751f3911e22448e5518d80be46328f8c05f002643ba8f7c2e305c20dc28f6c0eb078e38c28f5c6631b1d430e42990c2a3d324ac8d8510780be00748834e8180be22b41c987731d021dba8f3c1871e5147967ee860f0b92175407a4fdd817a0452769c1bb1fb936467699100858b0e6c11d877d0dea082c3998a7514fe339463d89db1a6a46bc3ad837906fa44ac136835b06be16140d182c502f2261c6c851e39126225c3b98e910616096a8f0c05f0d021a1403751df9d5e46ba8eec6770c95476e8ec85d90bae2a944648a72a3b3475c62a88cd1855475e46488d3185147563f087d9060e0aca8e9c05f0036006400e8a4aa3a31f643ef8719239f) (ReplayFast.packedGroup 6 0x25542c58e4919124cfc9a0859d003a009404787a121561ab430b9040a6831f643ef88950806192a99fc30d18c20232644c6450c92225420187e097271e645c94c718366022c2ec8646972709849678b93265e4d1c9a08261259e2e4c9978c71267e11ea638d34104c24b3c5c9932f0b9631c400e80191de2011c64453478b964d1c323534184c24b3c5c985cb061a4c6c630888f011a14342fd80bd19f947465f883a5175d2e4e4aa858b26ca2d2c9a0864517261674732806d23a12d2e4aa8b4b003a192c276889500da47529b2c30d200e474289cd13915154d8e65793530c894d8600c85951c931764724535f98a64d3445d4013867a0ecc0098368a6bb3a84602832d082e4444043535b989a2fe46238ead179d4a9e19692a6a32b30148ca8bbea6874b44357928b003a00649a18e8aa6b33ca432452cf8f324b3a9abc8fb00dd4c8e920836ea5bf30245f1832d07d54b3e1308447099a1de496f85cb265e4c8c955816307ee23f49a9864508ba1184978869b0d5a1afc945801d1d162a7c5388a5b12564b3a9aac81d121d4d4e54384c1011d4d4619e836ca69f3dcc5ea5145a28a2f7a9a6cbfb073e2f9a967c6f70fce4b3a9a5c3b316654cfe2e586bf115e4cfa9a4c8af0c1e3c5477881110a06011a9a3d3110bf54d16626881d188d4c8e96f92ab03664c442c452dfa5be252447a530f8d7e0072979c22b05c94b7e13092df25e61e8498789550b16111c22d84cd0ef24c8c34d86bf2516006474590ab22d624a497787a50746441a9a1c92915154c8e4aa9322a61f25542c5850d26863bc464452f388ba4b7a977d2f1261e4cb44868ad912d222ec97952df84c24bbc4aa858b268a2d2c9a092dea68b255498b53438d8a19149a0c5d70bb2023a5a5c01d00322d2c276533f803a00647c751eb983230f46258c5123d630ca977c513061a0bfc977933d929221ea99dd14711f94ce699c88d511a2301a99ccc0d11b2313a977c95504c24cec32592ef0c894c562449338a62302fc9834f919f22302c46c8c4ca5df024428b933b05fe0c34289850d088e13343bc887b124e24643c787a50f424c5496a8db508c64c4c977848f09064cf4308889326224bb4004930d17a94cf6061879d260e04fa99dc5d70bb2023299cc4870de14cde60d93358c2e30d2996cf6718a94c9e60993258c2e30b2988d2d5088e13343bc851325de0da40ff932526224c8298cc21905c90986996931904c24cbc993533395b225a497a532d84c24c64997932d00354cbe0dd81b31c894cb6996932ea66318745dc532f81224c642e5801f0bf64c1c955532d8e324c6a98cc79926314cae15581fca65311cc23a801aa6334c641308955264606ec993c45d00354c966208c4f18a61bdc98853238ba21912990cbc7187230ec5f88ea11d5e3ab2978d2d325e14c663cc9318a63f002497a8c08a63b3c1c46a8c0aa6370c3418287daa633008c27689550b1601ac00f8165262f174432553159e0e4bc69788c54a627254c43d53118d361ccc53a8d2b121a4ad695a8c1c9b6b36d4629530f94ea32b46958abb121a22ec629458b837606cc324426184c2162c04985cb003e445c98385faa61b012c6058bbf18064bac603530b868e4bfc0789309843201ba983c18302c94b4696e8c5325a23152982cc55189a3cec6234dc9865a3722981c6fd0eb147d68fa8bc4a603174478f52ffa4824bf61d98368a5f71434305458b8f32162a968c92f186d4b2e9658c128b170984049801f004613b4035816512aa1afc3244261812a0d2c96891170b96100c2c5870f0e7e1e6c3c281fd11360e24130458b8f42162a97cd2d525ef1ccc5c58be104162f2a2c5c6bf0b154bd680688baa5e7312c61e8f6118a14bc646488d118994bbe244848510f54b7697492dd18a14ba6494892d18694b1e1e390ee8b174b4488b83f7258e056c20185cb0ef2191429985930a82165c2c5878f0f4a4ba44a986e6a5db314c5e88c4f18aa31045f392eb8fce341a974c06f11fa0d2c1ec84cd25d136d66258c3d188a31447508db517154ba696a80950126007c22391ab0c2617ec44788af022a0984077832503fa4b6496d887b03fe249c9748c4b187a31143998db51d414ba696a900d11762ad45598d871a561ccc9738cd0a1bb437462552e79876207461c52c78b96008c36292c70b263c7a970c93d0dcd4b4635f92d125c14b9662992e3a56e3072970c9550ba24b7a96dd2db18a94b1e362883d258d4b7e35f8644a5bb24ac61952db986e314c5e88c411eea2f9c4978d06a5b330fc5b08b99188e2f3c5fc8be5058b0cac16252d791a23cea96acef518761bf461c52d39192232c62752d18e7e1c3c1a580950ba21e9c44d86471156100c0fe879f04c14b3e4868db50e5d4b3612481fca597198c61652c9865631fa963c6450b9613b42b3850d0b3d4b164558610a58719bc960c9531be54afe0ad88a10ba2191c35686c30032410485580190c2e00942fd80ed0c3a454a95ec06f0a763eea95dc06b00da111288dc95322354ae63bd91af1a4e22ea95bc617186d4ad630b86ad186d259e2eb8966a56711242258c64a56308e44108758a513254c0ea83c7251212b418f8d41255f1ae435a928aa5130f1c0ea8953248210dc2db8e190dde017c35c86b525160c7c255928910f54a2e00d928a9c33254c70c52ad88c6))) (q (q (ReplayFast.packedGroup 6 0x5943c785130a1a4afc7e084e5268e17ec4388541244e3d843ed888f20ab184405e8f8e9ec317ec4388541244e3d8415182d105a64d0c00c928b07f6474c9898a591516002497f91a5154e3fdc82a537f889a31fa913c719244e1f6a65fccbf19d54c3638c82a70fc1057e0aa815f0d3b1a740374fc189da2554035864b0fb23ca44478610997f32fc8804f6180de0acc073808c923322bc9d0889b02221c6402148718c8a4c34325469da152022a15bcf2f1f8105962e8816484a70e441c7804304a63bc20dac44d17d5059648c937f27221a74276806d12aa192c0358f71003e0adc3c787a50a1a09847b0825f036a1afc0b288f510b221c298fd2b518a53d869bf8f610d3b4aac34e930d836a4c427b0d37f2745246648c86ad1ec147c60ea9162a1a73abc4874f6192321a6c95f933904c213343bc92d10a2e14343c787a525aa434c9cd930d09ca4e7c6da8f61263e22ec077839923e22cdc09d834100854e7e968932d0c9e4e7a986c4cd0d364e6c96a92d12672337c2768955273e01ac3258db51ec23dc479488bb017e0e6409d50d3a5aa1a6c9d290d327524b449868c0907660022986d2d525a24c349d353a98d7e1b0c45793a10eea3bc41a78f8ea74f4ce41cc88bb156634ac48483b32289434e96884cd21a64cb496d86bf2742193c1d98ff9150e3ca432553a599be4e8e27689550c9601ac79493a1915e18429cfcc5325b6469495a539ba5a24e6c629939da66230da9cdd3391b6a3d847fb88baa7333cec622539798662ed430c8c189ec32ad45598d871a564e5c7b0890ca71f302c2268bf89ec34e4c2268f6092334afc3c787a51232254c9089398923313343bc92d11d9e4e3c48c864f265a36d43bc84cd0c9e4cb4272850d25f6184c44980f927360e647fb91f120194e6e45d8ab515762acc6c38c9318f646549ad8b4327254cb66208c4f18aa4cb46318d8ea733144c37353979816311c6268bf9103a13d27b0cf6118054e4e9c98bf0a72b0ccc2268b6f09ea2d0c6fc8db91af2106c7e6803b191d3d867b08c06a7272fd47f98f5ea723191448c8954a71f14348d04db598122fdc2268db4a707082c5f2537f8cf2337a9b5c31f10f5059600c8164a42319bc66f49198c8a4d1c0498a8690e321c418746d9982e11ce30b8c3087e70fdc1f942618f4209821fbc33f270509869bf89190bae4dac90884730e7e098436c8ca108664e1400e84bf09821afc1fb5385860a0bfc17246d988e61cfc48c937f0bae4dac90884bf098209842b6938f0cea01bc36c83f78bae193420183f705ca21cc9c2538f88e609842b6891926fe13042eb936b2422138c34c815b0c9a1174987536b898613042eb87e126363184201864d03764daa9c6c8ab0c1511ce9bf84db08e54e2e5f8839f17b94e2615487e088e7386c23946c58c2e2f12239c91926fe130425f85130bae11cc76786c50c994e1692182e5245e216c896c59f00391b1622d911b270911ce48c937f098212fc289847304c215b428b84c3099a06ec362931b18c220cc00e46c583761afc896801c88e711cc23a801d0d8a20f42cf537f8f4a4dfa908c1bb24214e1e6218bcb25922fd29bfd37f09d209849bf86790cde4afc96892010bea24642b68447099a1de4286878f08ba117c22d8427064a4e1c1ec92d927120aa46ff92f2a7134b546da92ed25ea4c8455a92f99b0e4be29c3d201084e0cfc5c992c705a6103431f93858f3a184a9c1c34b04554e06360930112263c4a980c6c126012e4e19f8b92a6ff09849bec79919bd0ffe0db8ef087e70ffc1f982e4a6f730247758be2a6f30e8c63f537797a22f9c5028bb8a6eb002460646d98d5e1b6c36c922f00394dce33a806ea6e3224c1a083431f1d4dbe0c8819306dd4d860499360a6a30ed49a849198f322462244c48709121bba97fc33d25fd4db61db9350a6d7167400e4dff854e006c38c8dfea6cf0cf49a552ef836e06cc0458349019540d67598969117630245e68c45206a2fda48cc50d0ba2246445386c10c15246648c82610ada143497781bb0c7a1afc9b2847b003a3bc44578cfd09d94bbe2e889190a1a182c8d08613111e06dc967d31b08f53e46920836a92331e849b38261123219bc33c92bf25a21a6c90085f50b9615b43278447099a1de43c792ef0732136c3d28f9124822cdc1b8836b0432224c7c7522f861a48ba7c8cf910012301c6018c0b0fce4b3a9b3c2610a1a24642e5867b257e4cfc8d08613150e06dc9b0c09508f54cfe3098f290c994afe360850d2601484604981b3150e193248cc26112aa144c66f80210bae484448c864d0376328495f801d0b3a4cbe192933ca57f0c3417f933c923309842b685171cca337c289850d12aa133448c92bf03764c3c3d0912d86120c3434d84470ef21ab4896869925a206440c68db525de0e643d2813f08c63fda967d2d511ce2b2c56284011a564cb439792e712154afe1308cdf0bae255401092110c99246601092110bae19340dd891912361b14917801ca423061c0d98164a307216c17242618f3209825c9d18d06dd09869b3932f17264dac90885cb259e098427284db26c2010c0478f8f16ae224c95f806f0552109c8c15211a6ce4cbc2e58b93259e0984236931b267e223c28692110bf63f7467e536b97264b3c1308967195e4da602180470c254d9e5c992cf04c2) (ReplayFast.packedGroup 6 0x1cfc26c9222a30b0934187473f84c21cfc19f840709b24614037473f8f4a1cfa4a1c6631dd11cfe39f8023045613644a1518585424c3a8c1c20b17991cfe39f84e112871afc037801d0542490a358c1fb0982175c32581e502b60984358833f09b201bc8c6840705420b44321801c8d6307ec26085d70c96079426e815b0a2613643d2806f2446008c11586b1003a0a849d646b18b3a23ea321c58f0b3a21ea1fec5d703ca2c84954801c87f34bc498241fb8f420fe40fd85d1021e098432183fd084e48ea1fec261021e17440fd83f90c86249c7a086b11c92192c0f2808d07fa1f7c47a883126851ac62b092228c87249c7d888ff0c8632bc91d8a8b154a0aa4494918514e5190e7d886431c9207945458aa5011a24bc9a186b1153d190e7d889270c861024205834d055e1f540458ca526850fe63d2921504c2043c0fd91831e821e642e889430ef20fe27a0cb470c8627ca1fcc41107f2223c44b8f411c922a2c53780450086296452d839704163db45534f41912e190c7a043f9a3d6158421a83f910624b843ed43f9a3d6190c34d83f9081e4b86154842900dd48560fd810f04c23ec43d292149f630d2c7d852158ba2043c1309215111e225c20481631f1d48563cc850d230607ec2e8810f128609843bc88fd242a20c43ec8643127e329290ac69b242a190c4aa84090bf6224c82a52bf83a6458a90ace4903ca1f6490a8a8b14de29cc552881b27a10fe61a6834507f22a2c5398aa5201a1f6c46492e0a3d7192c1fe87e093e70d2c4f951838f4a1e640fd810f0ba248ec1548261084e101c6e283f723054616418918483f707ec49388f5276e07ec95f8b838d5a4b42304c247061d07ee0fd8ea5021d07ee3d292bf0f32250c08785d1276e2e0c0f2878f26c60d2c13087790a2e144c30484071f3a2ba40fd86bf265518265c1864b07fa104496a92ed25e2056c0f2869b0696007c1ec84cd084e08bc03784e501ee47ac44781fd046222bc3049399279d47ae34d801f113607dc9dd86bf00360c7c187881b12122b5c6a891eb12122b644b492f5150a0e6412953bb88221a6c3578e19092e124c989825310364b649e78909279a2b645ee8c3d182625a492253b7821e4d8c1a585d104c24f4c1528427080d486641f893f26d53fae60b861b1765182634d92f1069648649dd86090d7e3fac24d8495027a4f5c9db8a84a7af30749eac61b17714f4e32286470ac2056c03753638f1e1744087894304c21de49b1869b170639240f28a8b14de023452f8a7127a61b04539881d11a22a1449388f526854f4e021804507320e7c1c68aa6a7a323241d48a84a79f312c61d8be117962fd41058f6ca79716642ce8776a70724a434d8a84a6fb4e0c5e751398eaa1efa4f9c2b1081d250e0878261067e44e44a1856d0bea48048c689f31725250e3d08942a6a70cfc21292c6a5c3206c542507989d62e4a4a1c10f2272172c13091a50bf603c4074907909ca0cfc8c6806f080e0a945458943153d41e689c810f1b7e09843c785cb0bf603a407891a5067e1de428984e50f4a4b848c6806f080e3bcc15482a1054a05849788a8b14e24d8c5318a5f14b229cc34d9343075a41e289cd37d0f42043c13093531c920cfc9e591390ba219140f286bf00360aac8a153cd9716318c7374feb80364cac7f582fd10f54cae995801aa797043c130935327754b8635892e0a6a70cfc2b08955231a1cfc2038ef31726058c3b882a9054a4d4a9e4c259071d4c865f8844d26414f1e5dd8ebf17a54f162e5887125562a1c0499310a6b34d64307410f8f42043a9e1cf0711d54f060838ef0a77f3ab49deceaf09e94dfe6038bcb26fe2fd29ddc5d10d5a19129dcc1a70d554ede36c881d276b30549d9c617185d485e0308ef10719474e066836e8187030c0214d3d8ba234f276ac835242e45ac00d83fb23a64a2c745910715160e8c199844d1da94ec637084a8821f1e640874b218a822c829d7c2a3275b0c5c172537f86660e8c9bf402780860114013539598024e545f753ab87de0fa49d4c19f029d4e9e1f783eb05e20a6a7b0c8cf1ec14e964188922a747129425483cf156d4e7e1998bf6997b32f445d5391817a010a954c7d9060e1f82952c39f07562e92908cc0309ea2fc281acc0516e62fca803c3cf02752d2e1a492a495ff318c043469d843e0da2087ce1b0ba2043a0b2d03515b1043e0b28261099a1de495f869d0ada337c2fa9201242214343d2832525a21e3c65f924115fe043c42c84a91c2206bc309410f997e057c854808b0686043c0654aff8ada49043c78cdf24020c943d2921102ca098457f8859095212941e3913c95ff15b466f92010bea42a457f85410c7a2d2c3ed888f25f52d2e92082a305a6006494583fb23a64c8c1b892ff15162964194839926fe2a9a57fd0070fbe2bfc3e993228d3b4afc0b284cd0ef22d2c0f2853b12aa1e943c7869d10b61f549a38cbf255217ea9a3c1cf22c54aa607880e9248201bc98c808a8d3b05945a581e50f1e14ec3d28955257e13343bc815f1c8a17ec3598cbf01e203a434e4cbf997e3f069688008997f30246018bbf269e302c5ea8c05181a0ea465f4b4b8f4a2d2a7b0c41707dd2d2e95f816504c21de47b0881b106a485c4198e512552006c9458e8b14b22a2c5a5931d12524d1c34d8a8507320e8c1c6916a9ec3)) (q (ReplayFast.packedGroup 6 0x2ad4542890b0b06069c5bf8d8521c22bd29aec94711fd2a0670d8a80a667043c2fb52eb85de1f1a540c7990ef24bc45408b611732311c61f8c4d179e4d145f283a911762a1495c8abb156608e411d8c931a56500c5c74a81a5e21e6496a877915024bac61d8c4317c22f2c999935ca80b28ac26a537f8cde37ca999c20b075233ac55d8c931ad244ac55a8d511a0e1fc43f987e516362e4497b881b280230c47e9898312fe27bc4bb831504ea187401452f7950a4dfc3ab52eba5aa4bac99983730bb64bc496a8623103a5014a038d871aa21d5497b87651b5e363c7378ccd0aae0b240be8b2d144a28ac51a805d00ea456aa03c81d15062b5c5c7937f1211501640e8b8916a22f1c5ee83a919d62a1455d8ab3192634ac5c792b128073a842c181a701a22872540d2f125aa2a045c88b591876310c5f08bcb182e0ea4683820b19d61f9455d8d69192644ac30b8c31279f188ca00881b279d50064a985b90d5a23ec9a186e6a79f33ac5598d2b1576324c542875719a24e6e2c181a7270f185c355535d97962f841d48ceb1576324c55a8d8718764b5468387f318862c6c5ac8b91279e2fd49c3841f1d7e1154851c82721452a0696a8a8125d72f245ef92eb18714b2e5418ab515ae39d445d8ea104620e647964a81a6664bc496a8a809c271a6c693c5b922350f7e3f38d871aa21d5497b87651b1e39bc8f584110f7e178c1488a4506520d4c1ef8bd508b6101a540c81d0ba222bc6938a8315ae2e3c48484ef1501349e457881d06e6361c6a887551a4e3f0470987651cde1f9c9a784110f7e0d1422d939a9c2720745898bc717ba304c61692cb248a0ea455d8ab3150a324c69586a52562384c7504d278ba22074356860b276e13bc5ee8c13171e349c9225333a5e24bd49ae8ab51b0e4ccc5e48bdf18724ffe1058764a6674bd455d8c93156a1d546a8900d25aa207454293330d364ff473787e7276e10443df889927354ff65e38ebf17e14ede3aa8d511b1e4edc6664e1391ce135c6c787ed1712384c5ee53fb82224fe627c8046a7ef305c3568472a7eb0ecc5e79337075a37a45db53f3a50a0e4292dc06d24b54fc607489a8a7df145456d48c191822912306c5d10d5a1832081c1030085315e2e58c56991736346a8808719da1f946454ec1956a35444b48417010e1f9476053ed97ae0e7c5f553eba2362ee29e6c5cb01e24f32760ca0f15b20fa448582911d814fa620b832d07d14f9e1d483ad17452be611c8af89c0f30245e68c4b188a2fdc1998ead047611345448f4d06f20e041cc83a101f2381c5da53e58cde33529bfc4ef0d3646829aed2f5156a2aec55989691aa2324c695919526ba2f845ef8bd31d5a2eea9aed35d17924f94621535da6fe20749ae84f501a22ef29f2c0d126b94c5e91192948a27488c98b87d10a86145c20684c7088e0d2c289523ba476192444c87d108194f8e21382d7080d4f863aa87bca52b0d1494a53dfa40239129eec83f27b70c7c18753d9907a21ea9e8c5ab10f5131e1a684c6a6374c6c0dd93629bbf377c48553cda40217fa9ddc4f909954ede32785250c894eb60b18caf2126102432692012686064c2b18698a7370a442035399a6861baa374c6e709361ba2999c4471216116c999529d878e4a729b9c34d15154d8e00c90aaa27720d489d53438ce24dca7fecffd044d4cfe2a088330fb14cae33785cb0bed455e22e9156a5930eb45db5287883a23aa537c8af250e29ba896c98713d20c527b1c5cb021e19bc2fb498f84020cbc11a898e9d9f14f400e4e6580da3d8a537c88f097e185252fcef3081a0c1415a473f8fde323a289ca6f154e297c5458a5907464b2225fc70d0e1e010a130cc45171e312a0fdc5d7003a0584326410f821e1e644aa81fb0ada13b42eb84bf1cca19fc130850d267d0986087879912aa07ec2b684ed0bae12fc732864d02c2328421985130a1a09843d2873f11ed37ee6228bcd187a37ec5f1473f90b244b439f4e6583f615b4087879909da175c25f8ecf0cea2554286933f03f615b408787991cca255427685d7097e3b3c289850d234e184c2eb864d22361e72987c6e509514be67568bf6a5b32f0411d8bea821f136c087512d854244b2087c5cb097e07ec2b6850d0c16224c9008261021e0b540b19369054a488c2034cbfa4460aa47d8822b0c770c9491182e48a2f488c20544bf8f42386c0fd856d26861ab434c8193031a0644987932b097e008431f863b0d36193c13084cd0ef21b0436192d125e24d8c99685170f1e1e9465f864f07b20b5477984090c220d1408a92d9027e0e6497c8c4b188a30f440e8ee6a5f34bd45428ab525f24b9a9b1c4dd26554d0e26d932aa67722bc771530fa656130c0fd863d25524c3a995c1fb04c2043c2b6932b0f3213b2995c56d0c7e0b5431d92012656424c1a68f8ea6570d2c152840ea61f1afc361801ca60b1abc359801ca5c30cfc44d521597de198c5f55147880e0bec25246b18012302a0fdc7a103f613042eb86b10c893dc619383bb09451ac60fd84c10bae00843588f710c96079499d4f718d8209840fd86b10982130c1fe84dd0bae192c0108f71030207948a384cd197f1a6c3bc92151e7e1e3c3d28cbf07660f1c9cd521592a61abc254831f003947ae5eb820b17811cfe92183f7080d1ac60fd84c10bae079432586b102b6) (ReplayFast.packedGroup 6 0x1a2c37a869b04ce2ad455d8d871ad2324c5808a81225e4e1c97d93f78ef2254c92092451036216c41988351d7e3a2c5fc81cf1ce54fd611c8829235d4f3e2ad872ea773186c5db52fb8b7244bc97d53878b724cac1d6911b16d14cae04f809b0ef2422413981ff04764bfc5ba52fb956634ac3bc88c90d9e1a6c311847312164bde40d92458b72254c90b923f8ffe23ea90bc06f03a64e62904d241067a116c8ce8407234f0aa4037512f8ffa14ec33885729bd735446c387f12406155c53c4a818ef21bd455d8c9320da2ad46c38daf1ad21a6c7608a8117ca306c6f5912095031de4540506d807e00f43ad4a8191922acc69586230d9e11cc485881b0d362a0257ac6f5156a361c2698b871b5e2aec6498d5104163b2c3998c8d12f625fc2688a2f1e76428457a895c88e71bd45598d2b1576324c73e8907034e46bc3ab803d08e53b065b883a921e11a2e3cc826718722f1c70d87790d36304c82d8ab31a5630fc3458ec0a0b722ec30d83a3175e43b45f8468b98261de455d8c930d164c9446486f3234e188c82d912f20d9469e17388291216111c227845318062fc419f842518de46741d981611fb64cfc90b512f8b0e160c3ae85d104764cec5f8505b91921a6c0d3905aa0db1b3c5a88b890d551a2e60993250d3616e434583ad22362eba345c6230ef22e245a88c130d9e1a2c34d92cb17e2449c1ee468b9576324c3454ec1987e304c3bc8bdd20da4c943bc924511121bcc55d8c9316a22e2434d86230d9e3b0448380d1180644bc9dc8453234e2fc2765c41f1d9544be2c1875d234e08ec5f84ec1875223244858ec118fe206c6018bf112a60d1422d8f7b05524e640e992bca0db304c99292451576324c4648b5117121a6c31186cf0d16416e4858deb90362a064a985b928021b9c3ff93428d17241c0d387590eae08e4239c5830d55099e3cc877925aa2a041338c3b0d1611cc6f58bcb0ef222ec1cc83a3075a2fd45d9833d18ae48fc8774deb956a361c5808c5717664cac30e8c3096031de42668ec5021d11ce5e58c4325aa305c5808deb08e534961698d249603416c5598d2b182e4bc45808c4ca0b7305c45d93f70c360e8c8364b01921a111c55a86171862254c5808399075a2ecc0ea9163094e19c49204b0197222d6448488290d5a2c02345c26718861e6461d8a8125aa416c6f58c310d16185c60b505b8ef244bc55a8ab31a564bc482d512f8d362f2c89788baa0b7313434d8bcb0ef2416c90483a3075a2fd436a8bb2a4131a6c55d8c93179648242e58bcb0ef24b2c5fa88af23424bec30784f90bee17f408880430cee4c2a965cab318f62aec649823b0eb60dfc27780f90c2548263bc89071d7e4bdc5fa505b8d36416c897c3a3075a41b65fa90ed1765416e60b8abb192639f434d8b59172211cc580c9530b7235449e787e516021b9a79dc00f046a13cc3ad44d389a61fc4397437584760dfc0d2938684cf234454087990ef2099c5e48c3906ea416c79d8e1b188d416e3bc8ab515ae22ec486839907460eb42238bf317620cf40ba4f3b962e2d545c683511b0e35443b28b8b1b1e39bc10484cd0aae05f479d8ad912d222ec2f483ad182a315c5d84f3b92c6285c4688909121a208c81b842086eb30e43bc8623146e2ad41ba8c470d1630549d98deb8ce6251c897468b8cf21a2c431810f19cd28de34d88bb07460eb45f990ed17610dd634d8b1716aa2e346c38d510eaa1d945c58d8f1cde0b24327855702fa01744bd8a3b04fa333405686a5258230ba13ec57f22b5099e4688a810f321de4311881d04fa099c57b8b6d06ea242456c8ea9171e0efc70d8bce877f23444848ad70eaa354456c84011dce1d945c58e6f199a155c164817d0afa416c8ad43759c361a6c5b68af7103a2f3c1df88bb07321b445418ad71cea2e3c750837509de46845de46d1a33e22649db43bf956a2aec5598d871aa2324c69587651716363c7378b8f1cfa3a84164855702fa3f92133d2d52412386c1d1839925aa099c1df8b7525962e62133c3ad103a23444848f3b15b2099c2008ea90eca1ccc9ad8bb7099a315c9fa43bf8746207446892d50c461b445418ad7171e3a841df8a75195a31dc51b46d187320e8c34d83ad0c46361c6a88daf077e324c56d8ea1088e1b445fc8deb176d1b465c58b871b1e39bc2ab86d10bd205f43364a378b064ff4178880920da12dc279852f146e28ba9fec583007e069c041898b143e28c422b940909e626fc25b83e30f8d0efe34d83ad1cea099c3b2935b077e4fd2965c33d233e22bc965519f9b0e35448cf52099c3622ec5598d2b1d422aec6498b8f156a361c6d78d51103a4ae411d88d1150a4ff40d385830eaa08ec11c803d0106262c50f8a3108ae50249048a44a813160ca01c4b909e54ff65ba8b99067a0ecc8cf520986760f8c6c284b7101109f670d8799178e20744688a8125aa1de43118c3f04fa48241d183ad17e22ebc19e92c718ae48fe920856f021d48266758abb19264bdc9fe427d982648241d68baf04fa48fc73a539b83aa350213eca8919263d3455d827ca413304c61f8b511712207446892d519d62a1455d8ab3192634ac5c792b127363a82890c20b075222ec55a8d870e66134455d8c931ad244ac6c68d07203a500c4429207241244841af5403875222ec55d8c93203a1d5c3ac8ab31a56)))) (q (q (q (ReplayFast.packedGroup 6 0x2e342e5810f05aa30147e08ac118ae2d7c2fb8bb100de193c1d682bb11ce1fc4667903705d6242c0ff82f7002640245f942d5821e1a6c53185cb0e0e488c40d885910b620cc41a8cd107f6111c70881610c1e0b542fb4a638ffa14ec2da84e50cee15ca202c26706ea1a6c2e5840511fb1ffc90093df0ee217ea202c79904ce0dd434d810f080a4c744648707106620d4745845f02c2469c65f93de880b043c3cc826706ea1a6c9618779080a2f1447e88bb0c3a2e8453186d525e923f65e78bc50d4a1a8c5b68b3515ee172c55a8abb156635446f58c931a5639f463280831316287c51888fd177e2b046468b5f057601ba47ecd2b0dea0f64383881b235e242c3ab845728120ddc4e04405821e1e641ba869b0ef2101456c896911760eb453192f50daa4f9a202c10f0f32099c1ba869b25861de420288bb07320ea41d688fd2106298e1cc85cb18ae2cdc2fe8ff72616468427c8a6291fb043c91187071036216442d890b088e1292202c10f0dea1e6413383750d364b0c3bc8623156a2aec6c38d51192636bc83693f5080a23f448387571d7e13bc6518b871bd6419c8d08b74a0cf160c0d38083143e115c63f86aa91fb1bd455d8c9320da2ad46c38daf1ad2354448588fd00121ac47608bd518022e1c7e986a5214523f6485881b1576324c9fa86f520da2ad46c38daf156631ec34d8c5720ce193c90082bb2152441c47e8b85230f18745b4510798ae1a6c2e58bb7075a4b2c2fe8ca301d24fe247ec90b103635e45068d511bd623ac8838bad075a23f2883c6a518ca323456090b98c3a2e9a47ec69b1802106c6468c65032e06849fe9394880b1a6c91187071036242c75f8447225e0d1420291868e0f488c34d88fd07e648f419282a921524bca1f9d22324021c1c65f832507e5419e722896727e226a40af9306a0b742e461a4ca38d3646845fc48fda31a0cfc6738707a4020aa447e87de86eb099c1ba8c150e0e16d434593b28e0f30549d9870718290dd670d8374886b10d46514af58012300a540c019220d23f6320840c8887110c47e46c5840609d2239c673128e409a1bac3750f32099c2398c13187e4c944648bc70ef21b1455986ad20b51b164a985b90d1634ac97b447384ce11cc5e086c5178216e434587078c361ab497d447395024e1c540837504ce11cc60d870707320e8c1d483ad17d62f5c5d4833d115e05d457a90ec9603232455a8ab31b0e35446f58d2b170e2b046e1903712191c1e4648c11160e2d1437a877911762a1455a8ab31036209c6c38d511bd634ac5808b87121a111c63f8bfd20ce01ac03687fd0a7616d495e8573168e225c38b864f004a23ac0b18706a0cf2d145838c1111922a1441388bb156a35446f58d87170e2acc695890d18fe2ff4223881b2446469c5eb8e531fa61f948518dc508aa18741578beb070a2ea263fcac1206d11ce540847311924cda437d1a72412111c63f8bf888e72a04437839907460ea41d6861717b62fbc5d68473115e0cf40ba8af58d7e4a12437ca810dea0dd4133877911762a1455a881b104e361c5808af510de01ac036854b0ffa14ec2da92bd0ae6225c327863f266a2acc695890d088e1bd455d8c9320da2ad46c38daf1aa22e1c475861708221024600841b206d21be5598d2b121a111c37a8ab51b0e2c043bc932b0d7e1b0c745886f17ca1ac47299223055e1f946e2486f8d861afc745831f088e49048d3938f076622bc19e825320ce1294027886f0a352bd63bc879906ea2a0445d8ab31a56243422386f5156a361c5808a851036099c9ab806b00da1ff429d85b5257a15cc44a88970e321c5c327864d04522bd455293ad017e1ac49a5938e95eb1bd445d8ab51576324c8368a85104e354457a88eb0c2e10445ed8a9f017e0dba9abc77906ea2a0445d8a85104e099c99a932b956634ac48684470dea2aec649906d156a361c6d78d511bd62e1c57a861717b6469c60090370cd62982540c26715020eb4356932aa5ef242440d92f70cea4afa995c5b90d164bea540c6ad15014bde7ed9356a24320d418f845d20ea12a2540c7990ef222ec55d8d6904ce16e434583751502448460d88c925ed44863bc86f511762aec649906d156a361c6d785b90d164cac46493f7248a2f9440d9120a6571de42dc868b25ef4bdc54251a7a31a0cfc897c409080e056c8d34a818b721a2c3bc932b1d810dd670d82670ef20dd45e48c15188e28dc54093b285d70bb466882eb05ea09b2540c69b156634ac55a8d510b721a2c4648953248a206c42d8833106a33441fd8447039e12a409bc1370dd91a2e3fe810f225d0dd61ba8bc10d8a2f0434d85b90c36446c5d043758d361de4540837511760e8c1d684730c2e503a1baca810d160dd41d183ad281a503e34d8beb21da2ea2a06c69b0c2e11ce5f790ed17590dd699b9387156a361c5c387791576324c9fa86f520da35a434d837518221a8c352898712e627a418a861d00522ea413990ed25b10dd646487791576324c9fa86f520da2acc63d8d2b0d36188c30b84731af20dd43558bef15ea065c5ed940ba342094e1d9833d115e13f427c92850eea094a9fec5d1115e468430784fd09f204449139368a70f2df430b8b8495031a6c13387790b722a0445d83ad12a64bec33886e6a5f716e44a9924522361bbc4198835039e454a540c7990b72) (ReplayFast.packedGroup 6 0x2e5458f83bf12123abc130426798321e6461e8c5118961f9c5e68c450ef20f7c604826717c62bfc72942678d362c7c5ae8b95188a312c1338bf7103a0ecc19e86d115062b5c73a8ea10462111c42d43df8d362c7c5ae8b95188a2f346258c1904ce2fdc40e88c90dea0f6416a83df07661b4216acc4b188a2e545ae8a8315ae09849588ea10b062c12133c7e711921bd47568a831b0e35445778b8b09a6363c268866b1185036e0098c5111921e640878bcd187a036c5f1820b04ce172c16a83f318123f0420b832d0cde13c42fc8ad9019a27d41b043f38f32004c06d8bcd187a2f8c13382d514c6176c62888c9021e311437a8b95163e1de47b1922318660fcc56c8ad7080235446fd8b871fa6180402e8a2b09aa12d44f38329065644bc22d8bf685ab298c087869b258600246048443244611cc7d882d484cf004c06d810f04ce002460484a1086a0b562e882d5151617440b1834d275a359420786c3055e0062424c71906963fea383cc650b4a066c36b42678026099a278c90d09e2034460444f18b721a2c9118909121a206c2239313248a3d04897831f260a4dca133c9530b721ab4a00844304cd10d65a38fb1078714ec9114267906a48a49b140db8026043c06d8a632482172c16a8ce70bfa480407483251b5e2a2a06dc01318a21e640878c3d188a1bd45e687791832099c619843518121c1c1e183750dea1014331835111922e545ae8b1f0ba20b5436186bf26c620d49138a8b01562bd456c8ad710923aa46a88ac100ba258c4bf897b1466267406d8827203a13c206dc6f51e76257485084d10c32036c2f84af5921a2dcc2238bf707661dd21e1cc3306ea1bd420288c908862bd41e188271b862b647548ebf235e2fdc118833d0766216e457838e878730cc1ba86f5080a23245ca8b1f07862b6456b8d51158201744bd8a3310b50f0e6198b7307862fda57acc3311922e5458f8447121a2b6456b8ea91aa22b0402e897b1466216c4138ebf17ee22bc942485b9d5230cc5ae8b1f1e7642844f383c3273d1c1e0098c450f3230f45e68c5118321bd41338c3306ea043c21a8c090ef210143318b9516ba2c7c34d86a30d4a174416a84430e0e0fb4035853b0c9a3ca457a860f111e22bc3ec8f0b17ee3b5440d885b1c7e06a472a4af5a6ca06cc9b147078d462e545ae8b1f088e241c63f844d15962fdc754833d076622bc8d78231071d0fb646486f507da20a470693f487db31944c58a3107d90dd65c387f306e90fb64ef87a9191a05b4560841b0d322b2c56286471d52282c0a08f3b05360fb221ac33f084a12848d38c6f080e14ec21a8161055e1c5c99f801c894311cc2a08833168e4d043ef8e65239e3592239c45d08be4d8a221c8330b5e13f425042678b72099c4a98c0908861acc3579363106a4daa221c5b90d1649044a98779242e4914192881b106620d49b181cf1ce62fdc9de8ebe84cf16e4345918d234e099c35986af26c64c6c15787190e2e131c5454435968e058c54544058fe2134c1bacc632361099e8c691a7067e099c657896719122a2c2a08719056244ec20681612155099e9a182a9190e131c2068a8b0c822d1a009c7990ef2099c1ba8a6300262f1c20287e50ff61ffc7ed8c3f240232e45ee83a911762ad46a880870a26300a202c0130f32099c1ba8a63080a19e42398443086a2bd2202c10f0f32004c5e3837504ce1de461f84051192315c5ee80090752300c45d8ab31a560fcc3cc877900262f1c62b8bdd075222ec5598d2b04ce0dd42028009180630fc0878a630d361c1c40d8cd1088e32fc900923c98af004c3cc8375080a043c62b8d749b5f0a9c98c42d58e2e150c9dd401384ce0dd42e580130cf21fec999401384ce0dd453180130ffe218c4328fdb24020b5465c80091b5e144c6024daf9972002490087e50dea144c5ea8d07177d144e0ad8429252a144a65cd2011947172c59bc0f10bf50b56378818921f9004e16a879904ce0dd43bc810f080a004c5e48c4711922cdc0048bdf180a0ea445d8ab31a560fca59bcc2f021e315c437c61d1761004e1338375021e298c3bc86f50026221498e88d511922c8c5cc8bcf10de2f949be83a91a0e22ec55a8d871b1a4404903835f06b615640bc819c90df315c964886e80271de43cc826706ea298c16a810f080a004c5e28b3700122efc91183f315b225a497a845b068a44ba1f9c90910360fca59bcc57146f18745d040138ef21e64133837514c60b5408784050026002451b88bb25ea0ea49f38b0197aa2a7e4578b14946f00245318ab515762acc6c68d691a563b04484890d1036111c58083f3269e2f5435883a91576324c9fa86f520da2ad46c38daf1ad235446f58b87153e3f4c08b8983146e25fa1f9ca6307e6339a580cbdb1802082c1d49223225e0fcc1948cb91351004e3bc810f0b96315c00988bb07323fdc2fe88af166e0cf49858f051f1d004e37a8779156a2aec6c38c931b5e41b482d8ab31a56243422391a71b862ad46c38deb170e004c8c38a9f960242e2009c447234e2e146008b73206e2fbc0b683b3002601bc59b82d30432321c54f4a3793de25dc014908e91fb42e460044058d5a4b0a16ac26706ea298c2e5869b11fa1de43cc826706ea298c2028bc9146e2acc63d8d2b157635a455a8d510d364b0c61786a50d46311c4648b1716aa)) (q (ReplayFast.packedGroup 6 0x3c0e45492549633174458c447788ee247a58cc8a716324e0436081b71e0546c60e986eca34f0f3c25543fd8e2e150c1fe51a180d24f32897c89306d5441e23493dca16704140215075855241d46438a72a1571bd46718c810e5d428e8478ba90c2e2eb2847c61d0c3630427d1cfa317b5420e5ea83ab174d41d615484c6a0cf0c0c0f98262a0432354810505d9d5239d2820c0ed21f93fee10f806e9f7f354447483531f7d398e4378c2e9c87432472184db26e1390e86491a524c64b1a703c3dd1825371e12392a0850b2aac1424d2d873e398a531c71903f90b560c4818b06d5084e4498f9926e1004e16a82130026314c6ad92b485ab1e9416a450d8162037216ac0130426314c16a8c0d0d5a30dc7e092e50b96381a16ac79900262f441098c4118921bd4629877905aa4b446968e4317ce4b6c1d48d0714c622ec3f292231576043c649850d0d7e1b0c6e34e43986e4d4c9984d2d8426004c98f42d58d5a084e70d87a5002634b461b82d50b96084c6068c531f82381e70391a52661381e0098fc1240230dc629861d1772432407783c723de043a696d2c305ab004c60e8c5305aa4ada1efd0a124ba255a16ac01305a9084e109892725a24dfc009821325a20b5660e8ffb18a5084e00987991882312437a8d2d04260f7c16a43f787562ee21efccaf1c0e259c9118a730ffa0f7a109cd2d00261e646208c490dea410460e92010cee084c16ac7a525d9084e21387ff05520b54263863b1c8629cc10983f70819410600990409a5b004c629905d26a62ee49618d2ca0bb004c6298c1d0c362ee494492b6a083314c81cd2b71ff716e430d93ea9f6b0a9410c92429c8719040b1930d14e5381e657896714e60ac41a58fb1081a06cc0ad8fdb0bf1371e2fc928b14e60abc263486586961032009ce1b00250fb643283ed1b512e0e0dd9038860b0cac46886f504160e6c7568ec11505098618284088027004c96886ad04c111ce19689c084c309845c1801325a21e6461e892708e51a2e63b87bc88e7314462287790f4a4dfc5e68c190d16312c3f384730822109c212939917c607541058e53176a29fc06b83a71b8d098600992d10d5a09824b8c31f106a41d2130c01325a20984493937e84c3004c96886ad1706004c96889270f32390c61e82610ef21e94239cc09179a16e46288c4b0fce3114377911b039e013c5da84732816381a130c5b90dce314462587e7268619d43d28bcd0b72312c62287790dde446c0e7897117c6394c53a8ce504c23ab427791a117ed25c63d2804f067e3ed416b93e305c2131c24389709f6b043c47d851b09fa244c9b18e7f8542101a721c01325a21ab400992d11706249c345c68b248a20cc41a922b26c52e0e009892717063ed433c8e43204e23d46d48e7f030a4aac4d44fb59706004c49392d10d5a4dfa7c5cda91ec7074c3784f4198ee29d279dcf290c1d3c2e409843d11fd2e0e70d8b829c1b00748204b839c1a2e0c0094ed5a44611742544e0d9c363832760cd871b1a3e2c5224e55803e03d2706c01312524b4460d85b922364ee2650c8d11f6918f6650863d0c7e10cc1549389112e1032033c447089a019c5fb4775915e0eec013ccbf0eea009a6fdcc01065a2f6a033cd330776019a6dac7330ab21fda65fc34720b92c464578b108a1b172c2a1850d02b619ec3254cb9a1663f6a644d223225d31fe10293a698af216c63f4aff86462bfa582c327078a254c92084a48d1716dc3454aff878a10dc4a984a480271e940094af5900a318c81d4a8b8cca1fc453c4a43a35e0bd448540db8ffe036a4b8c0f506e1230e216821f067e0da242dc7f308323eca383d03b12f517e638c933f0bf2006a368c0230e2e49e22fcc835244d144e4a98dca8a1b1c5c2a184cb1d1a3eea278c213054e0b92250c3cf03aa12b2202c7170a862bc21f6c18b0dd90f7e29d8b46877f14ec0c8806e85ab1c5c2a1933f227607ea133c19106e1059640d8cd081b710b419182a9043e0b92009ce1b00262f343cc8c3d188a1de43118c5105aa036c1df869b04ce0f7c266850d234236d206dc01305aa3024628879901b6214443388630fca2f3461e8c45172a2c7c3bc87ff1fb61ff40b683ed094230cc0048165037e101465c8c18880b232437a91b10cc610141ba8ac5159e32346958a6d14861b5c6e185a489434d0c95f447397c6105c4b84165981210e473984ad09522fdc1cc844702ca2dca1f6c16d18122f3434d83ed19724b0c7e043ed8d36302462886f5172a2d7458f8779183211cc61986a30d4a10141ba85d1206e0fb2239c69b24890b560098c510f322f3461e87790c4611cc1df82670b960b52239c01301b6218c3ff8fdb0ffa11cc9008cb90a2511ce3cc8c45187a2f3462884a102da23243f286f5172a2d7458f8779183211cc61991b10cc610141ba8acb158a2b3c6468ea91a5629b452193f51b861c1a0ccc1990dad11ce35684728943056c0b687e50dea2e545ae8b1f0ef21a6c9ef8c1908e630cc35186a5236210141ba8acb191a3aa49fa8c6488e7056c9a19399031648ea06dce1b01b5110e6c683f38bda0d7a06dc10f00262f343cc8c3d188a1de43118c5101b60efc13383df989623243bc8ce70c9e363c5658d511d52501c97c42d58c460efc34d8c451896207437a83d9276e2a0c75682d4877f3114625881d1192) (ReplayFast.packedGroup 6 0x51be4188924a8db39a473d81eb04c551ae0a783eea8d31c54599546785a60ad28bdc25122f54c065fe86171801151e45385d12602183c27c8546a8cb336c110806e8f0f1e1c384942ca8c71294255922324820b8ca30c18b088911de4548476a8bf28b427954458f2a5112a2ecc2d125e30faa2dd20f117551663609262a8af1e3c58c540b87820134a0550f196e243c45b65185863a4612a2acc3f22022f3aa29cc3f1b46311a91ac79f246944de952913717455146099851aa88f098c143517f84420a1a7c2c3cf1f09456e10e917e8f87511c60247c18f821f0a66ecb2d19ba456aa27cc4d0dee30faa26c4fb0995512e17d87d292cf0e6c5fb415f92ce1914323853b02aa3f6c0af53ab85224eaa9d4d3a907dd086e387821b0e8951261e5908aa88f2f7c20b8c46a3cf30fc5f28d07179d1f0644087c084f30c84251827905c944d61a591349d63072c7584fad989630f43f38c508a8f479c2a38fad00d63ca2a22c24f0d25510e19f8b93085a0b4c2065441868e331aa1fc019003a01028b9c70b23952116422917298d3227c634542ba8561314a164f659eca2ccaa1ec09101160d349ef543b9c72006aa1cc6e11da93bb64648eed12110b4616882b4a86f1f9485b54358b3216743b653dfa7be103a922c30105fa1dba753c2a90ffe1f6a657c1631d4e32ba3b4c76910f13a9e9228ea6a7df23443de93ef1e8d50ce02280470ee550c600e801b281d3b3e04a80930bae3b3c322542f97ba0cac5f850cd89f64332a16c7731ca21db2a15c5970b261db2a14c5b10ddd509e37e87be898f0984263834b011950962d886af10fa0c9424593430dd9508e4fd8dbca84323244868ddd1f65507e449888f055e3dea8d9c8c923655076170822ca8370c5c76a4189831212b2401c70b0552200c3f054199192377a052c32b0149505e02f840ca82b11844905321a642300aa09c0d706c14c1e9838c1496372c6c5ac8b91191d50465898b511712323aa07c04700861852a06c39d1d8536661e88d98a8170c74126828c87ab1c3c1ea426184c2103225fc60b020a13e425f83d51f1d501e7c781050c2150063f38be0a7fb044c7785119869644627d6c64d1f5a191a261c51f09863a2274dc34508da3a6a9fbc2df045d37b60858dec9d733ae448549cf939e23aa9fac33712b94fc62da887e9efb20347be53eb80d2089466d4e49a31a01bc0ad8a5e94e7392453953e9867e46348c7836b044a03ac037410f8e92043c3a253dfa1260ad29eec47512414f3e4868909088e206c42453cd9fb64c4a9e4c8cf11aa315280bc8d50666405a2d1c70b0b454f164a9831f0ff220d443b5359907e247a925c321044239ea8e6c515137d4716273806e918f16e44634fbf805a3efa4bec82512f9401e0269006814f22ac053437592560dd21f6c86307d937ae4948deaa33b1b3c9254e878f32473270fc8a71c3d39f621c8e7c9c6b22b47434847914e211a1a4c349238910be217919c9993251c6648f691b7526d64a589b51c6a34ca7f4c8d31fd1315e4958c5692fb24ac4be53498ba24d626c8c77d1b21034648080d087db017c1f6512d813e44b28a3c45d228d297e19f8a5ea3db17249a44e1f8d92387a73ec06923d925c63bd8e7c8dc71b8c4b84af591962bd29dec77d27e918ee036863aa56317d49e24c71837631c28f1c6fd2561351e4698d469bd30edc6f450cd8046478a863c953219900c6196803084b3096486342139132084a721c5c91c8545be35e916ea76f22b49e4498f8e02263a537c89514dd4cbe409932e9ec30cb47b04dc9919e3722743c7151d0d24463848910a53322bc94c51c38e1e470a8fec8af23f947762e591dca38b22bc8e24d01915634028cec33d2339412e12c904a9f9f1c647e74f0b92923c2a931c93f24c54bb638792ec84fb153c13e471b915a1c6a957c6b7255d497e1a0925ea39302548e4515b8a9e456a49bc8a5126d4c76480931ca29713048a5405f85c6017a88fc32d0cc6233c88f8eea9cf70f3c73d53b39002437a9d6c821047e4c0a9ccc0af274d4e561ae847313e14e064d3814ea6ff3adc5a15373a316088c9ab5371852e39828c5c21d23154dae40e8ae715ae3d1a9abc28f05160c74131534b901e1d0a9a0d2a90fa61f8299fc87f0602213a07ac0bf030603d299ac77d0ec90c163be8304a66715c42b4887ea3df0b8447b40c185c247bc1b480c101e94cc61848262a4234844620479786821e5a90bc019242d4cae0f580448f431e8458c531f95963eca98dc021022906d60da8bfca63345145f3530da5ce3102983cc17103a3072982cbf9125e2fba97dcc0b125e300297ccc2f125e311a97bc39b17c5479e32291e70c994bd6234846b26c54bb640b821b0e914b961128748a5b7088c9a852cb830a01ba964c557279d45be4a0916ea38f4d0c8e38644a58739943234c8785a6321a95fc1ad036e04f2955c3c5042a0dc2953c3c51f2132ae29d8caaa5430c842515289914e46aa93cc8cf254d498e41f8469124549765af8dbca4ab12ac2538325088949162b1864ca4872ff496c900917d548f646793e8a47715bc2fb4fb5885a3ed23d1c333082e1e8a46cc7a5179911ce46c8472a45711a465b4b19802624fc58c42f391520bca913c3a9167d485e00d801d14b52c663608b18a39f1fac56449a993522ccc1b682192401))) (q (q (ReplayFast.packedGroup 6 0x45ac52c83a315090186778801d0036018400c8a5914b62a14493892911ea2a9252dc89911220e641d18393154d23c600d801d0032011c77888f10b924b12478c28926c6007400d8019163223c49b485c91f1e229c36648f18036007400c8047008242fc81183fb1496006c00e8019008e3bc4266914b11e217245ab93691f1e4e843cc87a50d364abc8b58a5b15023fdc14588d3047622ec54292d7156a206c5388d870fb235b63f2920291e30fec47885c91ad923c600d801d0032011c0208ef111e2184a6b6d14b204646946b68a4b0036007400c80471de22d5c9b48cfd27421a6c957916b0516234c2fd839f01da2a1452cc81b103a3eec53848f18dba23c2144d3630036007400c804700823bc4030851f0a4216e470686170c3a4da452c802522a60fec27485c919fa316c45382889497006c00e8019008e01043bc8dbf07f636cc52593629b7f1de400d801d0032011c778806114b32d5c455877294971dec90b851f0a4213a42dc80250c2e383231ec5b90f1e1482261c68312f1127e4a48de68517006400e801b125a24a47068aa51ede29c4145881d11560fea145c92d1c1a006c00e801912522a94664828b1c36408c01285bd1ada45dc525832d20163dbc53889b514b61bdc4f38ad9093e22bc553449f8032007400d80471de21134487869b0c250a2e00e801b003224a46ad8aa48513383494586cd26c6007400d801914b61dec8b5892d008e0a2445d83a3073e0e9452c8d6d0986454a144d363003a006c00c8a5b0dea1dec8b584cd125a1744023943f0d362ad45598d871a561cbc3998ca116e61f945388a4b05123a2c464890d088e3e3c744889309ca3222144c1ff003650fc00e8061003218f46df8d6d04162964144828b0856127c47f549389de184aa48c5fd0ada3caaa47c5010c2552362b3856d0dd9522e6d480f12179522660e866318a951b619e908aa81f22ac30381b9285937864508de0a4ff013c29151c3809a215442b85230e8239ea898cb7b21ce042493f4aaf91160eac1ae43498e36141c128878b11561c24898917b069250cc1a38aaf23864ff24c2c43b101626129fcc59b0a414d5e295881f0f7935566aa88baa63f173427185ff00be1d22461c3c5118529ce1fe8a72a57f151c5f68c2510620bca953cb810a8e2e72950c8cd17f6151c5f65245a0e64c7a90ac0690d29465e14a83e89ecb2ccc05e8f649a0b48545fc478d8f1a227c6824ff39fe62fe27bacf7518a944d66108c290fce3092711d2451c451e1e44f86c110721e1a828c8c914f223ac2a9817124193fee46888d318493ede34e806e9ddf2fec624823b1df53b96112806e9c1309446804df1869a44d208cc32b14ea29fc63d89db1a6a3bec138811906bd371e25884f29a433b946148c350ca2306a53dc6b524b110ce47b88f508663da23b4c8c50e061fd2301c7051489169e815898a89ef1c246cf871b04f31194489422d89f6137428e4135809a0f3c95383271dde39ec03081cb026a0b8416982df257e09e209ac04d00260c9c1e78eef1cf6092c27b81cb00de08b42d3932b09f6137428e86031ea612b40db818f0269180e4348f0c8b4f0f3c06f8fb689ef01ac03685b5045a139c6de87690a3909de44b8899099504061938e68808b0f3ca36401382020f3c026813b1f0a03840e58013008a169c30984f926d10116080804d079e04ec07087a5079e013419385af051a39ec29081eb09ee0112009c04d232e04047c281cb009a0f3c09d80e10b4e4fe402683cf02023e140e585a71c1204ec07082770026130a2d3c2151b8e006a261c04d079e040409d80e101de2d5c0228d01079a1e949b98e888027008c00e85d316ae2cbc9628611114e2284366801326ae4a7c7fd43218ae21a4218dc6c91e3d09de1e780eb03a229ea080c7a5021204042d3827709fa3bc213bc5a704ee0c6c73d8215020a13e43018607281d040608083cf009a03bc075812b09864e4419084f90a3d130e0118215231637c400d84fd1d110c869c884d9248201bc1908d2082030f3c026879520a24a9c0808ef109fe169c290851f01de4e442c884dd0986366a080c795079e01348288101036e072c0458a7b09f603ac290851f0ace4904950806ea54f093c18d828ca38324fc6e54d218ed60a34251838704c51dae04a809106360a3405184a28b4f0f3c0268a7b0a42147c0e88567071749048e0806e84ef0f3c0268d21079e29ec1e7889306da09dc10a912f254e01340e5849b027601341c5824f0ed601842d3852087170e2c131830b0ad53ede08081cb1f6d521e1d58331019e0d7aa42cd870eca08144028d510dee363c73792c906a6107c522897f205619b2786c7091e19520e2c8859d0ddd52062de8c2a9e7b183c0848f3ca8ff17248b9518f867e0dac8c780f105c201baa3ecbff010e2f62643cc0900622f8a368cc870da151ee3848fa0a34f111c0ea91a6a8f30a643e2547785ba0b8c2545475844a1d12a37c14f274d516688183f0a86319d49a193298442336a81fc7ed0fde25fa538c01d0032006c5384f538396469a23bc83f08ed32be2308d5c8d831c2481f45478d821744453860b09fa17443609459114e3cf42a38f5328dd151e3608caf0a8d3cf600c9430995f229c2e894590d8232bc79e88a708ea4ca400e940ea74b24fc9d2547383e6096aa38c23b04e5) (ReplayFast.packedGroup 6 0x7c99587630e890f46419883500310f2627c8c5a836725642678c8c82331fe43fe8fdb0ff61f9440d88350f9620cc417885110a6215c42a87c9106200640d981ad19fe119408c8c55187e311c1e48be517f2311c61f81ad0376111c22f84ad263a0e642c58bcf0c5e0f44628462f888e30fc6238bf917ca0e642c58bcf079e2edc3178d2d01f61e8c53a8d2b1216122497447a38ef62d845cc816d240642ac2668c1b0b922d7a317cc47187e1dec4fe8a011b0e324c9019453099a13bc28c458b8656394c6ed8c9e87931bd45fc8c5507a6302c6e58bcf0efa3afc64984ad0792280452c8c5087a70cfc2064119906220bc3fd87f90f9220d441980190ffa33fc23281ad0376215442b885310361f942238119188231245fd86f5095a0e641e98c0d0666162c6e58bd10efa3d522c5cc0d17f63124620844717ce1e8c5e883d10b161224968458b9e0e528c04343d3906a20cc9b44119906220bc3fd8fdb0ffe1fe43e48835106600643fe8cff08ca1f0c46481ad037606cc42b885310361f94223845f095a0e642c582b702320f4c5658ac513ea3acc6958a0b121e33446ef86f513ce16ec3268b5307a22f8c3178c2696a72d4c64f8bbb178618be3178dc89bbf0e645f88c3d193e0f445e343d391921f941e98bdd082e021c476892b0c9e430c61643d38732232442a881b0fca377c1e983d117c6105c04388ed25ba193c8d843d390361f94791877d07a53c8e46487e51776105c04388ed1256193c8618bc487a71bd41e993c7082e2b0a1e9ca83151236347a68c9f16a504661cc8c0317d22f546ef8c0907a20f4c7b98bbf174e1df4729823b0231377e494877b1e45162e42b8853035a12b41cc845f119206ec42a881b0fca111c6e583c90b16377c49492dd179a2fdc8d8823b23c24d0c60c8c27187a39042de8c091d8f0ccc85a90088b1706b40dd81b30c9e06542c590c301e234823e1c1ad0376215c429881b088e30e422f84ad180a0e6476387c31b960f245e48c450f0224a4791cf2319a11f0e60288c90fca2f7c3e1808711da24ac32790c3185d3b1e1cc8acb158a27d46958cd1188a0f241e88bdf167e2f2267fc1ad0376214c428881b0fca017c2c590c308ca3b1c8ec8411088e4b449209223294623a462a8c2918a230d461f8c4717f22f9434f839f19fd528e5658ac512d234ac485921118a631243bd935e99ff1dec5424843908633fa2eac5d50ba6022aa50c3bb1add0d9644a918d06ca52422a6c46d0a9931b66368faea93f24ac34f8ee8a93b10249f1818700dd039e073808aa81b488c20451898656503216ac7091c3a1d142b7918883af0b540eb4d398bae34e2432c2b110c9526e414844f1215442e32a910b1f0546c64a991b0a1031bfc840549988d611a400c54978b9e17340458895292b13a491a544d89b61462a24c7130a0e4e3435a943fa58a503c9c65397817a0e542e480bca4d7478493551f781e21a142fd40bd8a0202f42ea85d30116225445593970f1208748fb8fc30e8a013c42a8520a72f17542e9808b112a22ac3c790a39d121dcc125804e817b22ac2808611271a06e405e92670f1e4a3213fd0a3272d02f628088ab271a18440dc8021017a50d43c79153251a3a24349804f04fe09ec91054358e121e24946542d85c208a2946d43528593bce94685090032109422f815d1de550ce4738c54a857224c1b453a188be101a9b4c45f00313ede5dc83a517f517662ec85d701150d0e1a185650ade15c49b483c51f6e34a612582150f2234a29b4c0e90b9e17fa9b1c8ad250a49d27dbc08b068615942b785710b9a17da2b2c3c51ff249047db4343912e224c1a083430f2250cc26d879111260d0c1a08897286622642b28d5b0f220c9c44983430682225ca198899078a490427d944d0eda50ac42984ad035a518a2b2c56528994abe41787110ffa21e42af87d8a42f20bc8d4c71121cd45ee455876ea2d7488c22f84a89a3f22b412887911a3d454e41d9152a1f743ec30a5153907200628a7cbd317764034816c23b1d2d402e4a58d33094d347e3888d1e9f1f31447768c529de30edc0ba4e8b81e201ba6f3c83721cd36fe49e86b7124523ce6958c7b11e62dca6abc335066e2574296900e91e723cc5a1428b809a0a2a658c1eb04b52d5e2de8fa696973ab46588a58806b0814005803506b605e48164913879601343cf82232892462c9b98e1d11260d0c26e94328e3717241ca4349915645ec1a482510e36244c0db83930a0e2d2a554c10915a52a9e36586c900312a9601d803d1df62cf2400c90905f2243223cc3cf1aad0f9e0a593a68083082c34180410bee033426683e6811f1c2c40088f50e8615b46f1408d88f20062045c08f011a022c00c4a818f024ffa538c7ef083a3eca0cec35f06b605e4166819c94b710ac24f4a59874608ec4204a4b9b86209c2c1875c920f222c443877f1d7e241c9bc48f191ae2aa2403c8010e16201a450c20520562912306c6370aa6239a1fdc92f229d0a2e2dc91a885130c9c3d28f8680c31a6c5b9401b88ce0e3200cc02519d2007400c801b004a22847c785d126d224e436640478b663b7a020c6830bf500969b18a4b0036007400c804700823bc414488f1004a185c706860d16ae4da43c787990f4a42fc811869b255e0fec276895519be2a04469806b0ade01847c793a10516)) (q (ReplayFast.packedGroup 6 0xea40198fac87f32f3c1dc83f91fe60e8c6ec8fac87f30ee41cc833d1bb23eb41fc895302d6120c877933687f30ee41fc8de0a97f118c2328018a7e70cf49f94de1915e4a140b543f99bc20ee46ec8fad22fa1f94a5f8de9079a496496882310d361674a5a83f8a97f042c1dc4de195460ee26ecc94f1bc10ee6a5f8ff3077252f466583ad1bb23eb2a00d40117b90ee6a5f8ff3179e2edc1d383ad17ca3eb44a783b8a97f52fc5e783a1176d52fe66583a1297b2ecc3f38baea977254c92084a7094a074ca5cc32500dd52de2638922a96b1e3c2d78874995f24fc6574911914a20dc3c290b7127e24446348cb0836352d40d89488a96b030c0d881669d5f073c75754b3a236370e90c84c6897b370c41384bca9633a041c754af8f162c62a56c2050e6552ae1cf94a9865637e2980c1d512a611e2681c1cf1a051c966d99301181117be39285eea94f51b496d918b294b1c3404553738f3e4dca441c205110640ca99cc1d5077a12aa747d3391d1d49c660585e30a8e2d3a6d3c327127e119c6d394a31b9e06ac93854a388ce0eec252549f864e16e43d2828910fe1fec40588131b5238aca4ed1b103a61674a4dcb8309520c3400c548f8d720424a47408d915202326c1cdeb12e2323a27bc78b09ee360a99cc5472671435619880d306bd220e441888711163b020d9d0d50e621cbc10281b2a8931c4c38a9390a5bf06840d392dea213021c884923ca32f0ccc4ae895913164acc8cb541ba4d6086c0714d57997e044236dc68123c21b6c36e941a990722146ab47698056320a001c0030ed129ce2a38a72a0eb151c83a49198ec22462718c8d11c6143ee2ea90faa87b22c406840679d92019a053c373014d4d5e46a949a96971dfc5a54f998dfa4d5a6f6c5d31f310d1e1a38deca67b0574a1e51c78d66471a82ac5d520a94ad61a0933ca513174ca244ef18b924a222e7c547256915361a2854c82d70cf477840f78b9a0b1a074c5cd01ed022e074808a82af055c045415d82ba022a088c1110115037e06f808a81c7038c04540e181c2022a0b1c163011503de2e7808a817f02fc04540ab8156022a010c02101ed059e0108166803f007c0b55489803e059a08ac01f022952065d48bab14922edaa25c2170f3e0a1a2d6c5ad09fa1462a1fd49712f14fde076868509d2016a9eecdf10af5062ea4b91728303062c0c08864a7930abc18753c7954e4db69ee8018a6ab044c72c533d843a07f2995cb4f11cd2d6e5ad8f0501154c76a448c36804f22bc013415982b2022a072d18b01ca0daa2f1d3c91e0e302a16ec8871106239c2f1872e831b15c425384a5031a0b7403741f7911e225c1c981f723254ba6077936ca55b1954a4f528f8efa08ec4e989fd15062b5c1368df9277a292c89652678292323a641c6330c6205bc2598c82a1b301f403f882a9e9f0cac10590d8820b04149334db19b620d6a5b1c64f16c529966178a65186d3a4644b8f4f1d2149268a98692a46f16bc29047938f26366a915c4ad094a06b489e4e918e261c5404545078a0e3a4290fcbe111a22f9a8c0cf7f230231328bcc40d04c20ad240bd21f1ed6205c8bc4f138d6e3c4a8f7c44d114508be11793f723dd4876364883d1e25460646b8c28a2df1a7c65050f782a63b4c20481b70c2543ae1258d00a16b14ac90e50ab8d0e34ca84ac019020e119472c500b837249227d7c23521293c2e5e185bd17811a4603680690d223c2a0dac1b518393df624b81cb07a24cf27b9d2d51d1e2912661c0930122213a046ccc3196e11dc0464cc5977e0cb45dd40cb8196022a65bccb7098e33127aad0eb17b93c8e349876d03ee096a757c46b09510436606832d17cd010e08680429d1f48dc60388db18493a0ea408c1c9c6311349aa4c6986160bf443b47938f261404634859d287d28e62bf829913ca28e404186a904f9377e0ea895309590966455833d079a042c74182589bb71e647be4cff8ae20b847ed8dbd10311aee19e846711520e3c35d84c7124649ec41e8e5104ba073c0f584ab25fe031c43086810dd91aee35b9262870b11dc35d42db863e11a4255401b87322eec80683ab17420b6c5e28385125e24b408588af179e2f4400d8d11245622f21c2c2db17760eac5d0839f201a33fc5df8009127e119c23b80a7070933fe5dd83ab174240341cc8b1099972f2c3f38bc6994f15c402f949c85b72eec1d5900d073222dc4a98ba103aa47c416d8b53994e3da216dcba103aa28f45a980190b6247c43278bbb179e0b6c253844708ce116c5e88bbf263a3bac5628d2b121a1a6c88d42db979e2e840ea8a3d16a600642d891f10c9e104402f82db088e119c23f8bd12626206c8d942db83262e840ea82db09552d4e5d091f103aa11945a984a70956064c16dc2db088a0d140ba4ca7887a43da5a9c1d508ca402c3438cca947b0c7c95646bb9152382c8b786ba942307544a483c70876372c2568e7d064a36a47b48866926b1a0c9ae48f98e22329a1a6c3f1069a18da433c43b26b90c8647c832111ed1aee35d801890a33abc75f4807a30218ca0c4c43b1b52204c43381891c611f2e32786328f873da449a40e581ca022a263c6bb098d1e8e669856d100d131e35e8018869b28f450841f9898e09840fc834d01151d8e12887911d1e3ebc9478e808c5f21d443b85b12296512c3ef458b8046) (q (ReplayFast.packedGroup 6 0xee436a8b2f0d6a00627f2cf1b1fe535ae7f282251ad617f41b584e322c93f961b68fe506e1429e06e800b27313fce44a855c9fcb225c98f91648d1b3dac220868c9e371c3ca52468d8d1a3dac40a82251e360dbc44b91651e7b138c3a44f1b9ed6089434688150bea1d2497694a49dfb19549434edf91562dec08494352719095612a92829d5708c44214e6d898e4db231ec5010c791d1e3a3874b0e1e1c346de880f0852055c8bc40f3a36a03cc82a4e338cc225fa2b3c06f23c21b9c2b385f69bcb20fc2634dc38c9e37ca1ffc30d07fd34ee35b891c9a2f073c00c4ccb8e260442555c92b15962b647e5897c9553429c2fe4939a7f2213a490c5c9127a229c35b8d3f1e36182a304c8a7154e3bc479e45a1a5d636021fcc4f928990ee645786b91c650dde2cd884e85ef1d6c17b8756851b2374a71813787722aa469d83770ef64c3490783270ef24b4c46e8f75026e0fe449c89211fe635d42d080451cf6004c02683cf0c2e02540488aab285e0a34a6080a31ca2182411891ff1d721134a6d840b1982030c071813a998313e426d8d1694c30eec457804d068e502c75585d503962c747ff8018924334ec1bb877b1552483c3bc813707f222c430b8d752982013436a940b1d563ffc0d7802486ef23741dc8f75026e0fe41bb8ceb0c2e00cc30e94c10f4a52f4721804d28020e7c7f986d51d56502c7ff81af00310dde1dc92d311ba3dd409b83f9127234ec55492d51bca536455a8abb156635446498d2b20da02244908c3b17121fbc6508e751d422e3c35282f51fca25945608a33143a50241bb8a44924304dc1fc88dd07723dd449c8d3b25a602246a88aa91bca187430b94bd2982390ca008fd329863f247e594db153e3fca2d0cd7500264e2a1dcc93f077216464538cc1114e24fca4c8920877304dc1fc88dd0a8e44d432a9181127e24e455487e50d360ee42d0858f29322a9c18f883f10ee1de43d28033299622ec2088abd1dfa12a21dcc7e524322a9a09bc7e5026e16e46e187e51552254c2dc9167127223743ac803311762acc6958591009e04dc34d88b11eea4b4c484881b262621d447d831f163244d487294c123c21bc49a381d3003201bc2cc8ede826f23741dc854723021644a5e895312722aa43f285b922ce1d6401988bb156a354409b832529d504de931895327b200640e781371d5d1d664a983271cd90ee64a988b1127234ec55492d50fca23747ba92d31236332c019920f11762ad455d8ab31aa2324c695906d097a16e4a76832511f621fc40d8b19150a242c3ac8ebf226a53a411c83b900a219845308a1ca9db1644a5e895329d75334a7554e991621f940d386a9121644d440d8b1910e9539e3f78ca11d423f945c743b995524b5469d906d1bca53641dc94c323c630eaa66d1e11be539b62dc8e6c923716e448d4fd18cc23f4269dcaa92999246e19389530fca39b22c8c95327361f942c894e7098d16463f28aa912a607542c8869b1236530449c88dd1eea4b4c69d8033150a206c2dc86f1298f23ec8f04d3ba5a623747ba87e51552254c0ea85910d3624e419384790c86128422394bf037624347f9801915b248bc4b485b719d649041cf9400923707544a98aa90fca349c69d85918ef2483c8b3847923321644186891b109d34ee693869b03aa254c49c87e511ba1ab48c091350b7252cc7ba90e5158a2acc5248ceb08220e6469d8032a1cb16f432d893929b223746958a23121224344008ab90c62206c0cf858105120ee401990e49273237449c8fad12523dd4a6394e9063e131c19289270b724e6ca5e86e723c253ae30d94c0a9d3237449c8fad298e1f944948f7529ce4f6400c846b1d99539e2dc9218a9cb00649ecc5b127b133a62308ecc927333a449c49038efa0cac105835b13ee27c46498c7b1d7e240c64f493987f2237449589389acf0cac6b380a49553237455494e39b663eb2a70c93d29bf3d44263891ca4271ad479950a3a426439a554d4df21460fe430e8617297a2aa4a6050a38f1e428aa1dc1cf12a621842db916a8d7b1af4a1d54dfa2a61f943c78b2907f2187430b94bd122e5302a6ec5af0031439602886611aaa05c431a8633097616043d6853116b24392a6dcc070fce300aa6cc7f10fda30eaa6bc5990b261912a6ac6b529a71ae400c53d9927e4f62a68c6c30d7e0062a67c87718be213aa66cc390fce310aa65c8dd0066531c9078d54a2cf1de48b3920e927324e47ba54c5864a4782594c95322a62ca4a6250a38a02428aa1dc46b24f5428e3f294c90c2622aca658895151e1754a1d85d30b92042485154cb8fca4e34a64c9530d6a1ae4a62d15300320c7c43b4603866a180a940c8ab18ba1842082c8ab18ba4b143058109020a4a3262ec8ab112a31742ea4dd9a2a621e21fcd4c518590ee61dc8c3b0fe62c6a1dcc7ef0fce5042019c3b907f2332c6ec80331f5a0e8c7f9928102d54f46920847f27a14a061fc83b91bb2332c0198fad07463fcca6483cd02164a0412b85d5258953266ec83f9199600cc7d683a31fe60cf41dc83990fca05ac1e68b0903d653242418368a9930f340b58b0903d63784085833d299211fc1b454c98c864962a63d45d125e53163f38c30a9871f9c3f98b911b06310a019c033077137661fc83b919963764a0054c1982e1f9c60943f987722f3c1fc8be51bb3) (ReplayFast.packedGroup 6 0x2a5a595cdb3114236346199227178a249c38e87e5051a20c4575c7a523312abe81783ee9143151c38e8db303be36346a888cf082e0cb41ec808711d640ec691828d0ab6400c3308b0f1062489c4bf8bc5127e2c3c5a687e51b1a0bcc8cc8bef0ef20e7c7b6915d11412a5e4628a4492a30b2c93e912492770a440f98f2d07d122de1ce937f16e5227603e814e8e47198c4958eea89ef452c2fb42c78e2244d20efc1df172a36344a782c719da335c5b6820b20c22e22163c2c7173a13dc5c2892b19ae012a27bc94f12a22dd4867839d16d10b1e44e893b1b322da41d38b6c83bf363420b832d058e03341ae81df124e24a44978b9d116e2e120efcd8d082e0cb416380cd06ba0eac5b4839f16ea0154028807300ea014c03881df28220d8410281ff0732489c5b688b109ee2df45958aeb141a3544467808711d639bc3f2828d0e46193c5228327152e2e04315902b13c24e9a54bc3fd29ea038c1248286858f13dc5be8d51119e105c16387e5220a23b2163c3d9082e35441638b8107ce2e146c6805500a201cc03a805300e2077ca0892270eb22db24f1c79123310b1e27b8b7d1aa2233c20b86230b964a9c494907f11d5077e45884f716fa36346a888cf082e0cb41ec81df17024a9c2e58929010e23ac3f2864f058e012ca5785fb019a0d840ff810f0e961c2c95842c79aa2233c20b81df254e24a4475864f010e1f9427b8b7d1702172c45889e307520eac5b68b69295e0b1c820941b21f9278e27b8b7d03be2e046a888cf082e4a9c49488eb0c9e172c3facd8d1aed077e6a8841707b20f9c0ef8b8487cf24bc69141df83be13dc5be85bb1b1a105c19690a50b760d7455783a9073e2da45b68ff316e9077e27b8b7d1b1a35444678417065a077c04388ed124e24a4497864f173a2e1445b8ed883bf1f940ef864f0caa2e141f383a9073e0eac5b68b7516d21e6c19389532672317ca5f43e789ee2df46c6903083bf1f94467832d148a1c74595807500e601c402a8aeb00a2014c5068d8d1aa2105c7758927125224bc5ce8b85116e33b40ff81df216e333c84088f10fea2a5c4ee83e712ad22de1d4839f07562db45ba8b69064e119c99c44f79aa2233c20b832d09ee23b47758db3172a24a495385bd148a22dc5c489e30f322e2245bcd8d116e45724f1cdb3172a233c1968d5109ee3bac49492a70b7a2914379841711da1f946c6874503fe22dc71044f789ee36cc5ca44f78cb62e043318b851b1a105c196861b16d213dc2f2912689ef278c19684170cb6186c5b48b810cc62e143278d8d09ee034c893c35d073e449c5ba44f7919e0cb45228d51254e24a40438b8100e601c40288a0d09ee26ac4f0814f03ce3d8227bc8cf065a29145b687e516562bac0298d8d082e271c8928e21073e2dd4a81895d0e0a1c048198b91171a2e241fe876109ed540e25786f90dfe1d845c484f717194496391912493c7354432d92a71252021c458807300e201445068d8d119e105c19683a901a20d7491e8dc901a617940a78a45135a278c0f3550189d217f402d88950c9e50043a445578ab2155c47654ff852e263aa7ec6611aa953de18f895303aa377c255805f245d50c62ea90ca9f7313747dc534b867a0f3458481749e4f3c9c4735329873212b23d0c4db236a17f233cc22115c9086e0b1840c80c7151c03187a1043619e462a421b9b66151c10d870f0e1a22544478c53265230dc30b861d183a2ee427494d6a653151c3378c1d0c362ee48598d8a8437151c6d98c5304362f9c9f594fc8437151c6d98c5311ba086c49392d128624d0a10dc3510a8e53fc9a58c1d2652086c9ba534b8a8e53fc95b406380c636cc2a38c53269630dc384878527d64804727534b8e124d0c33a822529ed018e3c294ff0a8e36cc62980631772423c3c28709240219ec66d82212695018e0318db329b64d2ca7fd34312a650c6192880f1f514d2e2a38e1b1b66536c6298709186e4b449ba8e4f0437480433d934b101e109c66d84e304360b4c0b18df10819018e384878b00c64ca6900867b2651018e03185470f161c246298c1d28624ada031c78b00c553f69a1920125c553ee6d98bd10752314aa7ccdb318a553de6de810e9ad717d46b546798a8e19e460e8673213b30dc6d9909c9d9f39947674c9d82c23272a7ac791163153ce4578cfca9e310549d354ef8a36148c2808b18a9db3ccc56981b9022953ae19e92fc8ad303a48648ce70bfa2d7c027808b00de13e42b454e9a4be42ca954c45d255214ec64454e79da606f2a6dc7891631536637d833986722702678c96312fe26b44ae84b319e14f0645693b727820e42a6bc0e30bf9532e011871926d9530e3f694e6a98322bc1dd8b2f07225344a5f94d70c2952f641a87db05464af2943c7f1250e134a3c9c7930a023a142ea4ddd9bba46eaa52c5b309ce148a866c33d219a45922b4c5690a3551a65399389240151360778d6aa8031f9447653f981c617ea9ccc1cf22d50d9619f871906ca022c1b7536d8fb61f842cb8544a63f520c42752ed81160daa3b6c8970e2a1c4c045946884ab22542ea876d04aa1dba975c7130e2a022a943cc6314f14a0e076805aa2f3105c0525167a9a2057c00c5135905e1f6a82cc77b242e3122659ccb304c2191c3258595003132ce0b08cb2a09f10748279058a1cb22642fb4ff38216))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x77c50685e50162079c1608db907de067c315814f1356266c06e83ab137a309a0f3c0b10bca16ec0bd864f0ab603340158963133a03741d585fb183104966c6832d082e0d846a888cf11d605ec0158e2103ce17940588707024a037244ec963135a306432781410c56053c613819707fa445c2fc801902222cba383cd51119e105c47580870ab60bcc0ef8a0d065a265c4ce89a712c640ec1608db918820fbc228862b029d079e6c6832d082e0d846a888cf11d605ec043855b005638846d981df148a079c1d580cf16ba30f4462870683cf233c1968a451aa2021c14687a91b1a105c1b088eb02f6156c0158e2105e636cc0ef8a0d06a2227461e8b511882457c1d4938b058236e400d8d1f07de30e405787010dfe257c4b089ad133a27940f38d999492037244ecd51119e105c475817b010e156c01581df141a0cb481d903312c6260c4d6899d13ca429c9d3865b113924ee44a8891113203a410b893b259935ee367866c99771c2c087489d9aa2233c765841711d6021c506832d0bca034c522814f033e22720f3c44f08a2079ca35489da47a372444e81e691433544467841711d61984043855b03be283419688a1197535de894923c997725445224aaf83be35444678417010e23ac3308aaf207d319e6bd8a448feb354420b88cf11d6193c3fa4aaf8ab6077c50688cf082e0cb445a88a1148922d646787050fde2aba3ddc4a52576518a304d263107a345c86142f38c1220f441f801908d63b3417947b596ba2c7c633473f8eaa28344678b5d163e309c5fb8c45172e05240a5902f232e1fb47cc460985e624f478944f789161bba179c5471b6628346c688cf082e0cb417984f7124e1cfc6198c2d1b321eec3048c310e1620c445a87db05220fa42238d77274918263dd8d8d082e0cb46d9873f186632ec5e283a906ba33b41008fe709ee0bcc6168d99161e2d342a38b2b03be28fc5068d51119e2e5c70688ed0fda2abc8178a451ec216ec2de85c50f6a3044032863501aa1a6c5d692630c1138365878b4d03be2834196865f0cc225fc85b88a115ce30ba3ddc73f19762f146c68db318660ea467682011fce0bcc6168b0f169a151c27b8b2b11ba077c51f8a0d1aa2233c20b832d0fca1fe46de88ed1ef205b432f8b9712fe40bc45083eb1ec22b9c522844725f21eec93d869b0c7132ee6d9873f18660bcc6168b0f169a151c27b8b2b11ba249c0ef8a0d1b1a35444678417065a1e6c1938cbb088e11ac2338469247a37249828e0d0292052c1cf857518be33b43f287f903ba23b47bc8b97232d32ee46e8db309ee0bcc39f8c2d1b1a30cc6cc8547124e35444678417065a0d4476c835d019a32ec3f288ed0c9e348427494970bfd32ee193879b2332317c645883f1c1a30447a98cba9db30c9c3cd892707320e7c1d5828f09564c145d6813103a21cec66d4d99924e105c46e835107b207fc71083a9073e0eac00d9305175a0c9c11084672946518423c473f9b66151c27b8b2b124e0bcc6a888cf082e0d444978655187a23b43f2873f1b32312c38588310fb62ba43cd91989b33354420b88cf1b66151c27b8b2b0caa23b449789270fda1fbc6cc8db30a8e13dc59589270aea20f454b84471db12a5e6d98b1f16ba077c506923d1b920a540a392668e7f354420b88cf1b66151c27b8b2b0caa23b44978b1f16ba249c0ef8a0d152e312c3f68d990aea3b6c223923d1b920a540a381490e7d3b6e41e8ed98d92248a6ccd2f523f6456441f91f8952f354420b88cf1b66151c27b8b2b0caa23b43f282f3125e30f4493870b152e20c49d287d91aef16548a5874899171e6c5724b6795ce3112595cc27125e307a27bc2f30a8e36cc6c68d51119e105c46e832d010e23ac3f2864f1a422d9c801893f1656322c6bb8ced06ba07fc85b8c2315ce033427b4d778a8e0d441d4839f0756006c5f68bab0f360c9c233919918be3d4c41f90229917354446785471656307c7e98db3082e23ac80182f316ce23746908c251b3235dc3858b0b1aa2233c20b88eb010e156c3f281df141a36341968ced06ba322c16580b109d6138c4bd936d134e4eaa6ccc2f30a8e3544467841711d62cac60f8fd3161636cc80180870ab6077c6c6832d148a35dc827915e9aef0e7c95f4b2b8a8e36cc6a888cf082e23ac80182f316ce2374690864f07b2348c5958399073e0eac5f78bad08ce2e7a595c41707b235446918b0f169a233c4758661010e156c0ef8a0d1b1a0cb467682cb12fe228452286f309d2322a557ca0d172e1ecc55748a18c5640ac0ee8f6089ef16ec2fd42f3927e151c38e8d511b660bcc6138c1f125e021c1468831119e105c4758f930c9e1f94506832d116a2284223923d05221f6c44a884709ed22862a3891f124622442ca84f685e71c746a888cf082e228449382f3125e1954476828d1062456454bcdb3243a4bd245ac7df0fb20a444478edb07d10bce46e8db31142249c2a38d8d1aa2361c467841718662cac47682f3041a38841cf88b5260a201467184671ef2434497c42f39aa2105c4678b2b11da197c3308b0f169a151c0ef8755065a25fc1798f790dee2914314902b052e1f12179cb0f1aa2105c4678b2b11da197c33081df12fe266c4c189e512f6196c6d98c33169a23744508a0d1b1a0cb43d4883105e64c141cf8ced06ba0814853902b1b6e) (ReplayFast.packedGroup 6 0x24a447585570f76397c39f47bb92a60d441cc92a51a3e006a39fc8cf065a077c021802d1aa2105c47580870ab6254452285bb05961b3c6c6835d0bca19b42d387f51689155e0218d511252021c16588cf082e23ac2ad802d03be28346c6832d244e50f41d48dc906ba397c8af89610bca366203dc6cf008600b40ef8d8d1aa2233c20b832d0ef2155c494808711d6156c165807b244e50f41d48e5f19d6457c4b4911080f724a46d9807b16622e842d394f51755169e0218d51010e0b2c467841711d6156c01681df114238ca03dc0431aa224a404382cb119e105c475855b005a077c6c6832d0756186c7e287bb0cda25fc03d88a08aaf36cc46c8db30086082c3cc8c3c83cf1b3c0218db31aa2233c20b857503ce1cfc2ab88ed0b4e309c460d4db29ea460c61e45a79b662d74021802d03be28344678417065a198432f85a707d63d8415e90368b4f197c3308db316ba010c0ef88cf065a18ac0a585a7179a1e6c3c88c3d188a083446045a796ba00b41058065187a1e148408c448aaf254c2d881e70d9e1cfc5468db3176a2d742ba80931b1a105c19687e511be155c61385a7028e26ac3f687f1189630f41e8879b11f62f341d38a0506ba306406691e11e55169e021802d03be28fc50688cf082e0cb41f58f61120a114422781dd0b4e18ca4d5c04305961f946d98b5d005a077c4d54a8d9b662d742ba8093008600b40ef8d51119e105c04388eb0fca156c1658557184e19844d5d037152e312c8af83d1041621ec1938bcc8e7f1de42ba8043005a36cc0ef8d51119e105c494808711d6156c16585570e7e176c3dd8b3117562abc330915f12fe082c45047bb8086354449480870596233c20b88eb0ab61de40168db303be363419683ab1f8a33ac3368abb1c06324c22880d1206e113c4a8906d166a1e44667473f8086354449480870596233c20b88eb0ab600b40ef8d8d11ba0cb4a4083ab0c363f146758b45181e40dc70145578fca536c58c8ac70519079e2d889531aa2233c20b81e71252021c47587e50c9e21d42ce86e68713030c30a41e78b62254c02181ff1b66363420b88dd065a0d441ec8bb503ce306406b8a0522f20d745e68bf707320c9c143887f0f760e1c53d41e79b662ed42d8809312a6010c0ff81df141a36346a888cf082e0cb41ec81e717ee2dbc226839d028248f40ee82bd0d6a0e2461e8b3f179a0c9c546887f10fa1f94419915311da312c32786490e7d079e0ff835103ce2f341058c3d0d6a0e262d889531c1a317c3a5832509d647848d8806e83cf16c44a988dd064e0eec43f82870f760e248c8404385e636cc6c6841711ba0cb41a883d91c420d841cc80cd0086249c96881e70aae26ac5da839d01ae0e9c5fb8c19179a0c9c3cd8d1f18be32542d88e0d901e36f48f091b093570bcc6d9832d082e36347108361019a010c0f388dd25a226ac5e6839b221a2fda633c5b1273627e42ce864f280221d24d5c8dd05e636cc02192d103aa155c19688cf082e36347108361019a079c5ae89270732077c5068d51064e1e6c23c8125088e48f46e4816f015e26ac00c80a3061a4f148bf828710ee312c10b87e505260a5c4768b67183203a49304b67805619a42f28c6712fd26ae0ea8b6708f1155e1798db3065a105c6c68e2106c2033402181e711ba4b44493839907b2155c5fb839b073a2f345da832703aa12ac9b089ab16cf06dc92949ab976a075419384ab014639a45da4557865a36cc17984171b1a38841b080cd0086079c61e88dd25a2155c5e683a7221a2ed2092c1d5024a377a2abc2f31b660cb446784171b1a38841b080cd0086079c46e92d10d9e249c015839903be28346a88d8706a20f6419389ab176a035c06a8c1916ce347c2d88c5f10fa1f943dd88331c8223b439a8447189629142ab923d1b920a4c6ccc62b0cd9347e19394bf0f761d625b3cd870ef21e4462286f5148a1ccc2dd8e92935736cc1798043064e105c6c68e2111ba4b44493839912bf24ec0ea8ddf297e1e9409241e791ba4b441a883ab12524d348868bb8824b16c462f887d192a017c86140439b1a0cb420b8361005638840ef8a0d1aa2233c04388eb0ab605ec092871d03ce010c4b1915f135a26744af83ab148a1ecc1f483ef033e02bc6cc814e92bf077c6a888cf082e23ac043855b1b1a0cb41b0802b024a1c740bd804322be079c1798db3141a314c4d58bf7148a11344af49ab865a36cc0f381df1aa2233c20b88eb010e156c6c683610056049438e817b0086457c5b387e513562ed406b903d183126ae08b837305e636cc6298d51119e105c47580870ab636341968361005605ec0ef8043191a281c092871d22be079c71083af12c335440438db3141a233c1968a4501a2257e3d9923c80873634196841706c2354446788eb0bd6010a383c3510752006c1cf895e80873634196841706c2233c5068d51010e0b041f780af028236e40cf84470fde079c09288eb02f61f940668e21073223741a883d90e0e0ea41cf83ab148a006c06e86f3132e269c0a786231a46010c4afcbef26024a92021c0431752348449dc3270c5f254c99c40438f360f6449d87450e86085c27187610196040c0218bad17660f444a9862e8e0f36cc60c8d51010e1f940928db30fde413462541e79b1a0cb420b83611aa2233c475817b0c9e021c0668e211b66)) (q (ReplayFast.packedGroup 6 0x23747e08b6503be3544467809711da000c032d0fd1839000e0168983153225ec10090a101a629140018064812f010c0168d8d05e636cc03d8c53000e2f4483281df12c626b44c189e512f6489c6208c2b29b60d4446e8fc10d9e105c19694fb06ba08045b28a0d119e19b485080d3148a01945b386ff189e4e9c62487f9029e065c594400783ce05cc13282f31b6601ec6298043005a077c5068d51119e105c46e832d07b230dc96883e7010e23ac165855b12c625444d68a45012e001c00581dd2751079e179807b064e36cc629835112a6079c1cc83ab269a257c5dc41e785e601ec6d98c53008607fc6c68d511b0e233c20b832d06ba033419387590f4a0a243f28e7b11da2ee432780d7183a5404620805b268e13348a99203189105ce179807b1b6628346c688cf082e23741968173124e4b4419381e706ba29040b78bb9234e0faa0f3c2f300f636cc0b9832711ba4b444938c53141a0d441cc83ab269a2ee449d8447297e3724092814729ea30aa0b9c2f300f636cc6298a0d1b1a35444678417065a0d444758ac102e6397c61b83eb07564d34223893b1771025e6a888cf082e23ac0218a0d247a37240ee862b000d01ee02181ff05e636cc46e807b000a01f449392d103ce2f341938097187a1e6c73d4097941a36cc0ea8bcd08f2111c6e48141079e0c9c6ef804303fe3544467841711ba0d441ec871d0502025c0b68173028e11144768c2705c63eb44608125050e21dca5f80a307fe20bc92981bb266234dc79a4281941a111c91e82911b9236cc02181ff064e233c19680b90296291461386f30dee390437a88c1189650943ed8c45050e028c171824b0bb2471a04bc043141a36cc0ea8bcd08f2111c91e82bd03ba37241798b5d03be35444678417065a0f641f78281032e06ec1c3809711d90e1e3f887f4850307545e6847906120f3c19380a308f604941c3828102790fbe6d98bcd02030f3c08041e7882e35446d9804300f6001403e892711ba0bcc968820b187a075446785b927361e6463391630c9e23b43f2887f063e534a03ecdb3000a2d7403d8043005a077c5068d51119e105c04388eb0596156c03e81e7247a07741f782650416457c3d98043005a354404388cf082e23ac2ad82cb03be25ec1798db311ba0cb41a88aaf148a3f048508d7a87df354404388cf082e23ac2ad8043059600b40ef897f1b662d7419689511142001c52241e7808600b46a88087119e105c475855b0596077c03d800500fa258c504899d1b66045c6c6832d089a03444a883af06ba29142f2850c80fb36cc5068d8d119e105c46e832d06a20f640b6866702e6397c61983eb0732254c0ea844724a9001603d8a0d1b1a35444678417065a0d4449488eb0c9e00143338ecb02e6397c2ab83eb0732006c22383270e0e18bc5cf8c10800b35444948087119e105c475855b00860b2c01681df141a0cb44b1897f130626b44e389e503ce012c1328951148a00142d38007001607741f483ef08a2053a003c0431aa2021c16588cf082e23ac2ad81df005a260c4f2897f138e258c4d68a0d065a084473793a70172053c03e819f1aed001646783d9000a01dc0038b4d04220f9c737946e83cf010c0168d511252021c467841711d6156c16581df12c626b44bd807b141a0cb41a886cf12a607542ab89510e7e291400d8479088e48f46e481dd017218ac336814f00ee428203dcdb31aa2105c46e83d900f64b740f3804b04ca16243dd8d23169a169a3ddcbab0e47187460f458980f636cc46e92dd03ce012c6a888cf082e23ac04387e5008607fc31187230f76322c6d988dd25ba1622391c62303ce354446784171b66237403d92dd11d61c8c2c487bb8cc6186c5d645898b122ea2391cd511b66237403d92dd010e0a343d4862303ce233c20b88eb0ab6010c165802d03be28346c6832d0bb61c8c952835d1cbe258c4c1899d13ca162485347238b9635446d988dd00f64b7404387e5119e105c475864f051a0ff402594f5064e010c0ff83bb0ec20a1c1248111298116266a88087119e105c475855b00860b2c01681df1b1a0cb41d58fc50c3a19b20f3cd511b66237403d92dd010e233c20b88eb0ab6193c02182cb0fca00b40ff82f303be28341968bb5200630cc31188c10e463f4c60c898313ca079c5e68951064e29142c48bf707760a1c1248ae5187a3eb41028e6f07fa4e9c055889c8b13010c0168d51010e233c20b88eb0ab60b2c0ef8963135a36cc506835107b22dbc05c814f22064b7c45b41e786a209947e0407b9b6601ec3dd8bb50b12079a46cc7f9197516266d98417119e354402181ff041630f46c6832d140a0e9c1ae80cd1b6e3f140ef8589120a309c32f88ed0fca1fb446c4905983219bc4de45899832082c61e8b5d005a07fc032858921fa309a2c4d081172e311485d8c4a83cf36cc3dd8bb503ce23741a883d9179a24145fb839d0b1124164a983bb1a3d16263dd8db3176a363420b832d06ba035c6db8fc516ba1b3c021802d03be28346a888cf17ee2dbc226923d03ba0af448288ed0b1225fc33689c712ba18ac10886f9148916266a88417119e0cb46d987bb1b1a2ed41ae80d718322414476864f019a197c2c48c26920b246c5e648d9a1be312a3fac02d12c625fc4a889ad12ba29142e1814e8f77079c3678d8d1aa2233c20b88dd07b2) (ReplayFast.packedGroup 6 0x23a4a1b8b88858f2e14159c6170c3a2df47218b688233046445d41e5875224a44a641558ff20b1a08ccd1d2111043e388882f0ff61f6443a855f1a66127a073c3cd16d1034e26d85fc808731549a29452800f36cc62980d3000e0ff4021888f112a1c640738bb9021e187461b85fb2722362a087c0e7177236cc629861b1839039e6d98c5300861c6444a811901a6001c1fe93f9183a42cc7c692b680870464069800707fa010c6068db318a605545f38003156a039c0878c4120b222ec9af839907561d845dc81e50b962c84151d4bf02e907966d98c530b9e43b2087c217021d039e0218c0d02aa2f9c0018ab501a636cc62980e703ca2ee41d588bb1976416462041e5800e034c2ec8b21008630340aa8be700062ad408c83fd1b66314c0f28c4120b24d7c3b094bf23f907960698cbb01cf034c02193410a76001c2ec8b21181a05545f38003156a04641fe8db318a60c9c073806904420b7ca5e8c41003241646388eb107ee22ea073c5d901a6001c1fe806f01ce17ec0af40e79b66314c07380df27ad055608c80d3000e0ff40218db318a60a8c2ec8155043e4d0429d83c300de05642e7864682ab001c06982a30bb22c8408c83c507fa36cca7a8327242e0a1c0f28437275e50ac172815504c5079606981190546001c1fe804303ca4752151c119078a034c00383fd1b660854a7a8327050e07cc3f081e58a760f0c0af4155a2ca0ecc9428d4306e20e3c0f9939082332f440698043181a36cc62981190e2220bc3ed815517ce2ba41f787790e8a3fb20aac1190e22034c41787db158e001c0aa90a9054617648b3415582321c444178007257a328c0af411997a2001c0698043181a36cc6298c4916321dfc1f78be70232057c2e581550a7621c40f2415587fa01bc92091a101e249440aa85f909d208a20f2c3fd22ca07942fc83d123aa1f7c38582b305f634945998877092a49420aac06f248205540e48194823336cc6298043181a2f44624877f07de2f9c0698007064a04640af43f58e1651d21f7c00307522c9208cc5cb00da0ff49208daf00c7022c2fd400781a6010c606800711ba36cc629864f00c6310482c815f0cde480433b82bb242e312458c83f507de17d45e88fc1023249045fd83ff867a466a1fac15f24020aec33b866f00c631046d98c53000e416432780d30086303446e8c4916320fbc5e88fc102322fec19e83b325fe26a410c86d1011504666d98c53164e2d945ce8333074608ec9bc81191aaa4ae474b844908961fc420d8585191d0fbe1928db318a641641f79241078a087ca7584f1275e511a1f7c0071b66314c5f384171aaa4d341d58a6117710f0e8b28564857b407411a8da10b0a13ca140c1cf0dca0f449894201878e377a0afcc1d1b66314c2e79038821b349c5dc40d381a636cc6298fdb0cea19ec97140d38ff231043f28043181a001c6d98c531fb641640698be7021a000c0438ab515962b1445d8401242e0eac6248bb90dea480c4e084cd0bbe4a0c60e40d38ba23f6c3fc8c411b66314c82c87e5008630343d4862301a608043e4854105024a2c2e7815e8503307421c8db318a60c7c1408617117630dc1cc89531be90a0618f82e7183a10e40b6800711ba2c9c5ce8ab51566361c6a88a0d18f60b7447388e929b219a498e84191306258c4a981d313ca26b473984a926520a6c5fd8447066651641bd420181a636cc62985cf0c89034e59b8fda8087001c6d98c5300861f943fc8c4101a622641a2833f1be24d342a181190c9e32e208ccdb318a6416479340d38086034c44a87170e321f343e78163282e192a069c0d3055e117441a8f7a81a7010c06987fd1911034e06985d91b66314c22f928b0a82046457887e307ea100c659864d03cf48042e741198232010a069c0430562034c66c83d108be058420740d38f9215049b488488087010c1a58719086a2d1c954845f0a824a2a021c0d3183a36cc6298043256d053e2a0814f22760062021c2bd0bb20a049a18df102c6010c1e18cb2800f237478392d323b2079c00383ef050237c41008b4700860af49a143ef91ba3c1c96981e7000e3f6a1c3c2a90819001e8ec867502b610a443291db000d0af6213907485031c5c2a183fd27124d0a0f3c1e7213a3072100c53b029e488c03792a9193a37fc83a41e791ba47649698f070b96034c7ed867b02b610a40034173878a3562069c0d30e2e1c640b1814f00864774900922320e9053e38b871902c6225c3eb853b24461032069c0d32552053c29d85412446327400c414f968e51a2069cdf10696150ca344097912235fa032c06f23c235f2021cb4714e5001e3258cb30a8637c2001c8cf082e0cb46a88d8d1b660bcc02181ff00f6314c0038bd129f6489c1ae8c41019a000c80f95011839000e6c68417065a0bcc03d800729f60d740668db318a62f449138c4100860804832835111ba3f045b2802d03fe077c51f8d51119e000c032897f2056291404b88ed0c9e196c7958c1c812f22d48af40658c46254ca7d835d019a0d4432f88ed0aa6540460e8e8326ee18c434d939a8007363420b832d05e601ec00394fb06ba03346d98c5317a2489c620835111ba3f0402181ff1aa2233c6158003012e23b43348064812f1fb446c8c4e80070bcc03d8d8d1b66314c0038bd11856105c19694fb06ba0334021906506a2))) (q (q (ReplayFast.packedGroup 6 0x35a4139823b16ea08c44948265115e04641d98b7121e20fbc3fc870b16f20d1422d88491ef61f6494c839702220abc29f801882330ab45b4807100e6014c03a805100aa039c667809f013636cc5ca877f045e08ac5cc8ceb157635a4139823b16ea08c455e89a5125204640ff809d092a2de41f78b71067a0e3c1c980f90252033423e4495868a486a156c07100e6014c03a805100aa039c667809f013636cc5ca877f045e08ac5cc8ceb157635a4139823b16ea08c449483bd079a2c445b883ef16f107f6117807100e6014c03a805100aa039c6678db3172a1dfc1158b9919d62acc6958cd1088e027c04d8abb1ad209cc11d8b75046207f45be92a30c362da20fec5c900e201cc029807500a201540738ccf013e026c6d98b950efe08bc1158b9919d62aec6b4827304762dd445788c912522a1434d8231192604640ff860b0c1e13bc27c84fd02261d5c5c78761022200943798b91055a07f2115c22b16e21254117807100e6014c03a805100aa039c6678db3172a1dfc49689d704562dc421d807100e6014c03a805100aa039c667809f013636cc5ca877f04e608ec5ba833d211207fc1b483b7230d110e19e843b25f908ae038807300a601d4028805501ce333c6d98b950efe09941a88443157635a484490f1045607fc5ba8949045e36cc5ca826509e22e148ce8b79102e4e1a278cdb3172a13c45b4822f1202039c085880b0b721e6453d906b27664cfa278c61b1dfe2df2221cdb3172a0d44117807100e6014c03a805100aa039c667877f04ca22ec4968b851c363dbc8bb8b8116362de41968b4b16ea110c4da90f0888708bc038807300a601d4028805501ce333c6d98b950efe026c04e89d313a227644788ce5134a16ec2de8b8f16fa13bc45790bd18b618440668b6901f204a2117c22f1732356c5be8443170a36cc6894443845e2e645ce8d5b16fa24cc038807300a601d4028805501ce333c6d98b950efe099404d8cc9011a26d45b88b75201a5044878823b0656082c4e984431b2108be5ce8db3172a08bc4978b850aae2da46d98b950b4e2dc4117892f170a2e74038807300a601d4028805501ce333c3bf84f1077a2dd411589d305e633a45bc45a79b662e54117892f170a2e742ab8b69078e13c22abcb950c362df42dc8d3f0d6e3bc467b926303560092278cdb3172a2e741178927125e2e140ea82d585b6131c9cd42b387661aec16a8e0a845f36cc5ca8b9d00e201cc029807500a201540738ccf0efe08bc45d839907520e8c1d68b7116ea2da449f82b31c162e1416ac4c703aa28f2117cb9d1b662e541178b7105aa0e8c1d68b7515462da216ac22f16e22aec6b48b9d00e201cc029807500a201540738ccf1b662e543bf809f013609cc118823b16ea22a419e88ee845f2aec6b48b9d00e201cc029807500a201540738ccf1b662e543bf809f01360ea41f7822b04e62de45ba823108e20d144548397127e402ca0a422b80e201cc029807500a201540738ccf013e026c1cd947083df07ac1e640e7845e2dc4073805300ea0154039805100e2485c58d826514062e5416a94110bca2e6427881ef04550b561178b7114062e540738893112e09943c282d503de41bc113874109ba0b646f8876116f2244436f8b9d0a16155c025895310fd0b561178b7109e238745cc84e90b4d09be41b8d3a845f039c132878f2199039e0738b9900a60154038807300ea01442e7941114062e543c082d503fe09941378b7107520464493822e886b187430d8b850d062df2137c0e71732014c02a807100e601d402885cf2822280c5ca8781242e2c6c37b82d503fe09bc493843b086a42244e98d870e621f9415988ff170a284434180bc886b386c21d892707320eb47028b6901de03ac508832084df014c02a807100e601d402894110f0210d408c40e780a60154038807300ea01442e7941114062e543c082d503fe485c58d809f013617943b28b7114fe276c844826f07460eb411880e716e918ae493892d12522e145cc868310164a4a2e7c8ab04ca485c16a85010b9e1e24384805300ea0154039805100e22c6c7cb87731036454c41b883b03d62e7465888d1172a027405081131a7a175487d94f30c1e2e045c28b7d0d3619444968d968b9f1e24384889f0f0e1dcc04887931961155e49389291d0e2e6216ac05300ea0154039805100e2485c58d82d516e2280c5ca8557173217942e78b888b4f2df4029807500aa01cc0288071242e2c6c2f285a7171117961d4820b0f022a046ce90888b9f280c5ca87851c3a13a45be85a78c2e2e1430d8b690b13523c1fb455785aa2dc45018b9509e30ea4029807500aa01cc0288071242e2c6c74f941104161e0437b81192112249c4e989d11b0e1cc43f28fbd00a601d402a807300a201c458d86f71b0e1ccc2668d8d16f23a3c19684731d820d7c2dd8f0916f90b5616a878d17290b5616a843587460eb45ba8b6908070acc6f48b8487ef454c7e142d587ee140413282b3170a0b5402780bd1e662b4c02386b925fe3f7216ac3c703aa03bc3c785b922c64a2416a8cdf13110fde1fb8435080512566648b84886b24bc5c2836d06de4c8c1e38437092638648f080bc87ef0fdc3bc878117124e5c1e382d487ef485c1fb8403a2922e621fbc05300ea0154039805100e22c6c46588bb156a35441b784111cde) (ReplayFast.packedGroup 6 0x32bc2308ccf2572206c317891e8307014c02a807100e601d4028809d28222c6c37b8d51006208c40028b75004a2de4747833310820df45228b9d254e03e42de8b7d1a7e356c5c283fb1731053e012805300aa01c4039807500a20274a0888bb156631ec0188231000a2dd40ef8ccf2572206c0a78b79108240245ce8447127e45620a7c05300aa01c4039807500a20274a088025006208c40ef8ccf2572206c002906711762acc63d8b7501362db40a7844726620de47e7832b08522dc41e981832555053e029805500e201cc03a8051013a504401280310462077c66792b9103600144248263283e3d745ce8a5b17322324029805500e201cc03a8051013a504401280310462077c66792b91036001442482630122025483388bb156a354410b8411244610a464c8d550ffa225432787df029e452c5c085f714922df210bc05300aa01c4039807500a20274a088025006208c40ef8ccf2572206c00286f520ce22ec55a8d511b0e102c2038dc5112e22641948df10fca1ff47ed87ff0fc62914260877122a20b742ff8b7c83bf009445d8ab318f622ac0188231000a2dd401281df16f221048048b9d088e24fc6ae41df81362db43c88327255e25ac41787110062092c1278ea7244601bc28392731be2055c22f81c92136539a050c5d50a023b7a04ec09b16da02744a980a1013a085c5be809b16da1e6c4a983271b560d245cc862b1192077c3b34793956a2acc6a88d2b1f66395c668478d90aa1bc23b3c95301362db41938031046200145ba80252332317c43f881b1ca250ec5bc8333089a3ae21a4c80b1a6624d210bc09d01362db43cd8031000a186c5b488c70a020c9c144830b008902862ab8b9c813b2e141a4809b16da1e6c03a807300e2015404e80510142014c10b893f12922e745cc88c90c2e2df42e4947f09d2472c8f9839512f217f458d870f0e1a333c3279391103a35146cb421781362db45c282171b7a185c5be83ef89d2525c5af4217970a026c5b683270f1a2e641a4879b0062001462f919918d239441f787bb0f26223c3b38745042e098a3ddc8950baa07ac3a243ef917a53445c18b9d170210441f747939d3a461a3c6c09b16da1e6c40591691e4234cc47b434981362db43cd8927125a24bc5ce8b9906920c9c40593331a66326a3c3c5b1192a1b9a3a9c92f1ab62e6235dc5b100310f263408e188063026c5b68031171a340480d88950e2a1c4c8a9909b16f500c601883c9170a1b7c5ce892701362db42abc7a50b723d1426382890eb20c9c41e8019039e3abc02f86ec8793026c5b6892f1732356c08083c8882733048e584e90e1e535a08dc93d29c23d4441e8e6c806300c45bc809b16da04045b4811b173210ac4a48d5b293e423a08dc09b16da04045b48025023622ec35d861b0ef62e145be8b89058f1d640efc5c9101e47844bc411b81362db40808b6911622ad45598d511a561aec5c2895305121d642dc855710361f945ce88c914f2104c484403181362db43a98b990f4a00c455a87870006254c1638b708063026c5b6875317320c9c3d2800516ea009445888bb0d761dec5c28b8905121d6469791c30fca2dc45b4803103be155c08d89fd16862e723c3c09b16da0c9c0028b7500ea01cc038805500a2014c55a8ab31b0e000c6958b71078a34bc143941103fe1dec67187e5026e466440d883109ea2e723a9c9490ea634cc21f809b16da1e941938da927e11d4e04d8b6d1292527c35d8b848e7f1e7c1118369112e1c1e6fb91648dcb18bc36fc92701362db44968929170a2e64368c759293e204469946bb81362db430e810116d118be4538b9c886b1e7c8f9440382ae01ba1e4c75316d10d26497892d17322e744058c96800b00145c283c90c5d0016038807300a601d40288055086a026c5b683bb0692333c3688b99000a0f2435d4005886a100c5b8809b16da111c22d8467297e2de45ce800512522b5c750879b064e254c62f87f917211b464da8435886a0f263b0889908060f245b4861b16fa136c5af87a0886b18bc5c284350da11aee04d86bb16d91b4604d8b6d07761aee49d8b690c362df43d285b9115e0fe46ab8390886b014c02a807100e601d402894110c5e2e142018b71004a116c23394bf16f22e7435d8ccf0ef616c43688ab519d610d2368c5b1000610d65cc86b512a6446c373843516d11aee04d8b6d07761d8a317c09b16da185c5be91870bcb042c8fe94f30daa173e2cc94be8b4f32a430582150ba911f61da847c8807026c5b6840316d2187430d8b8516fa13c62e483b9115e464400c94bf24d911f63cd94a6804b00945b883ab16d20e7c5ba809b16da1e9404d8a6116d90fbe464809d01421a7c32a8ee111d5009601282c6855b24fc21d8c79238108be41c9362845723244a98327156a2acc6a88d2b1216111c6e794bb094a073c20883d11f660a34094c79b1b55009604d8b6d004a2dd41cf83a516e2004c5b4402581362db4012812916d207f6026909e8253026c5b683ab0c362dc45be83c3023317246bf4025915e22c404d8b6d0ba613e41dc8c5b0c162da435a83ab004a52fc9368b7081cf1d8426d90e4813f2d4c8b1409b9b662e5404d83ad16d20e8c5ba83a908062dc204dc22f00e201cc029807500a201540738ccf03fa20745c8881b013e026c6d98b950efe08ac5cc8ceb1576)) (q (ReplayFast.packedGroup 6 0x45c1d283ab075a2cf459c8b35070a369a0b2cb2f154d053e4239499123d023e4538425067e50548a38aa68083010459e816516620e940a78b4d05462d440e68b350efe1e6404741cd874a0a8c5a8803d007600fc0e68b591b022a247a6908d1df62d047128b38839b1e6ca3f861b1689023e1518b5100fa00f401d803f039a36043ad8b591112023c1be8b611e9a2afc67542a3807a00fc3bd8da1039b2a246498f4d15760a8a0b2c041167a05945a6814f073e0e8c59c80131669053e496803d007e3a5c5a881cd166a1dfc45d861715762d1464985c90f3245cc0a741cd807e00f44968e9716a2010459e803b0f36073477d82cd1671073601f803d125a3a5c5a88a01192636045ac86170ff21c2c6d68b4482cb010459e807d0e9a00f401d803f0b7207343bc877f0ef62cd45a8804d05fa0d1c1bf8a011d66324c56c8d8116b21fe4047887502ca2d821a3c44726010bf659e8399073e4dcc59c41cd80fa00f401d81cd14022aec8468b4105460e641cf83a316722cd42128dfc854700ec01e8ceb1df62d846648b38839b01f401e8039007e35a46498d811b421d745ac8b5110361fe443d887506221e6c59a83a304e5015e45783c1068d010602088af00ae07345a68617168a172476b84e909f25104a6b41cd8082042c03e8a7b054600640e682c78d723502151c041021629ec03e82c680af2d44020805707320bf45a68617168a3b5c27c84fd0ec20a8a17ec399021601f453d82fd039a1ae409e86ef0a1e184a17ec07d00320b1ea5f92a305fa4ce202bc03f007a1dec6d08c931576010403e8e9719d624b45b08b4d0b7207541de8b5313f10106457803d007e2cc41638b350efe0eb40208b390c3a186c5a68b450b92015c5a88e9712522d84341948b10cd015e8fb80571dfe13a44bc926b23ae2d842fe864f044a24a478d8f951e4d010659883ad0efe187430d8b4d168a17241a4892916c23bfc8bb8b5116820cb402043499662186c5a285c90c3a2d341a8803d007e3a5c45d8b51156a2aec26184e912f235446498b610bfa2d7c3278eeb20da03cc8da8b410de64212163cb31007a00fc1a48b390756104c74b8b510c3a186c5a682c71689104e03e8929125a2d843688b4c86930d24457861d0c362d345a2919125090d261da833d115e0e449368cbf022600642ea81110a06187430586b5169901f603e8b39129e2d744a98b4d0c2e18745a28e4316610b361e2873f0f36088c920880d1fc10ab63868ee28497185c5a2407d80fa24fc5b2407d929e2d7401e803f00fa0e641d5839f07522cc459e8b35162222bc1a38b410baa25245b08003150636045ac8953169a092c3bc8a608497253c5ae803d007e185c6d08b4516a21e7c8b942179dae179427c876080fb253c5ae8927007a00fc74b8b5112a625245a68b611192092c55a8abb156601f46498d2b18f62d046c08aa5068a2d6445782170af5092e01f803d129e2d744938e9716a2187445d861716621de43bf8b45166a172420942178baa17449e7869f169107ee5528b3883bf2b941108f6a83070014466892b0caa3e0c47586310c660b342a9817122bd053e6c08b58821f1c3c38694d6813b0cd49fa409b88d2224449f935880eb0cf41289275076a4814740944906d501ce5fe8c0b14922ffa038cb4f11b630a2029c2b1055205740a9853900dd01463fd8ec9129201545f188f71a6625243fd8ec90b6a014c61e8051179a1e948b440538e163a1a028cec91a6616d4029805118a5014e21e8d33085625243fd88312432334c92740518416014c7648949204a306470d80510b7a10ac604832d082223544e089f106b6259c69985b51d9210ac604832d082225248128c190ff628141b08bb5019a3df47174055887623da029c9491d921bd437b8c4518961e3c08740519d92309a018ceeb082e2b2c4fa9412800b026c5b6800519ae2e52002c05300aa01c4039807500a20274a0880050ef62e340188b850a021de404d8b6d020a461a018c05300aa01c4039807500a20274a0880050ef62e3404d8b6d004b16e44a982891a06454a002c005013a00c404d8b6d064e00945ce8547029e2e14497875317322df434882ad0c361e945b48fef1cf5053e0128b9d000a249c018814f061211ac2638019107a1b9448e414f800a249c0128fd51739009636f80058062026c5b68231004a014c02a807100e601d402888bb1576324c0a78b1b03be39d45c6824b049e234455a8ab318f6060c695800516ea07ec223837906fe243419580f90d362dc42ea88ab1de618520fdc03104620094029805500e201cc03a805111762aec649814f1636077c73a8b8d1156026c5b680251176053c1938ab5156631ec0c181fb173225242158c79095107ee018809b16da08c4012805300aa01c4039807500a20274a0888bb1576324c0a78b1b03be39d45c6824b049e234455a8ab318f6060c69587551aa2363c10b881b1072454c4848ccd267a1a6c292862503f62e0210bc05300aa01c4039807500a20274a088d8f0c9e39bc208809b16da1e44018824b049e0c9c10b8b8106922e1430b8b7d0a0e53440b18e448693254c254887d039e1aea10bc05300aa01c4039807500a20274a08809b16da0fec1448b8483bf009445d8ab5156631ec0a78183173a014c02a807100e601d4028809d282200c41188025127e) (ReplayFast.packedGroup 6 0x161c00589a086433014601902d177d0aae0028025141a0ccc27a8b73089a2d0c89f8df90b0e268404180b5016627945228b6f07e20afc87c403984de22c42a392d1007e011c00983c703a2072ca2b82ab064213bc28084f909fa459400c831f06da04cc070918b241e22ec55d8ab3192634ac77b83950b6a53bc2b785f910f200e48ca4395a48201bc10c836886db13e48b283c71f22072c27e8019063e13e48b285011162515c15581d10ba2390c0238013078e16d41b683950d36183c09894ef0ac215b49a443958a8e178c1b58547093621fc2b58dbd1036483c542815e86db13f400c831f09f245942e8888f225e18146ed8b3309363b4499986468643515c15581cb0ba20f1c190831f06da16d42908519026204cc2b7861110fe126c897436d83a2174472183c724821a64037836d06e244bc10c861102623ca48598ff50a3d0db62e881330256147c308888f27d6255443843498426184c095836a8557072c2e8834705560c86a6880190b5e0c82155c33f084a0f1c22e82611f4a0a8415782ab1c920dac0b185b502663a6494f4347867e109427c84fd003211741308fa50556058a190c5d1271a184c58c81310a4109be70d843b1c86004c13742fb83e20384386822885ab03841b542c3969e23aa159cbcf125e2f12137c949130a39f4190425995b22b5c4b48d5111764f0c8be41fb87d20fc40b8910282cb11747d282fb094500fe069803e825f027c963403f807e2fe45f7812f0c9e195468291a50b962fb2097cbef007e2fe412c8047078e04bc0fd8d550822059404f8ad484b3232495041fb80262ef43bc877f0f0207ea0b2d2c704a104be5fc8165260900fe21d812f258e2fac30b803f17dd04be04f8beb199204ba09bc21901c1011e7218047074604da128cad517dd07ee5f8807917e505960ea892712520b545fd413797d6034c097c61717dd034e1e3804183aa01048b1409fa2ca226407780d2808f004c7218bc10c2e2f140ea91630026390c5e08617178a0f1c020c5b9223653dca6a403f83aa0f1c4a5809e807b1c5445585011bde1dca01dc70d1bb500e640d84f4804b009401d804116ba00e45a683471672390c59883ad074a2cd40978b3c807300ec2e4802500822d7401f8b550c3a2cc4721825121964032012c04116ba09645b0803b007e2d540b28ab51566354463d8025169a24bc01c8f83169218745988e431b2a07ea01cc2c304b22d840208b5d007e2d5490b8136804b0b0c0128b3502ca2aec6b4803b00822d7401e803916a20acc3c08b3904e209cc0ff831106920e54137804711322cc407783c706d90e5612c8b6100822d7401f8b551252389c5b2434984b22d840208b5d007e2d5409b878f105e3e1a137c165157635a40128b3505662ce455a8d5104b22d8401d8047166246949a993e50c9e4caa023c025166a2d440b28abb1ad200e401e804116ba1e0413881ff00760acc59c803f16aa045c027850115a63ccc02386b924824bfc7ee80c506dd05961378b3502ca2d34012c03f004a2d520b2c26f166a01040b28b5c84df09bc0208b5d0f020b0c5a8426f80822d7412c8b61007e2d5467588bb16ca2294137434780822d741d48b35007617240208b5d073e0eac59e8ff3166109be12c8b6100822d7401f8b55124e24a44978b6504de2d3217ed263003103968b280e4858700ec2e4803f072a2d520b2c25102c90ace5a8804116ba1e046b042599ab600ea128c03f00ee2d520b2c61d166104be01f8b550f2a094401d8ad30a020594680403b80822d745a2803b025d092e28087950776382463681659d0a332a01dc03f16aa00ec03b8b3480772d140208b5d007e2d5401d878116a2059430b8589169905960208b5d168a04be30d8b308237162c3b94105a2a604ba03cc709219a376c9f5929c807701045ae803f16aa00ec1d183ad07522cf45988b39079a095ca18403b807e2d544558b4500822d7401d88bb0c36185c49385010f1e2cc45a681d50b7226249cd948f2512458ca1a8cde80772d1401e8039156a2aec6b4827103fe00ec59e8079167235840828b31007e2d544558b151682000c74f8b60820b010430d8b5c80f300ec59e8039007a2aec6b4827103fe2ad46a8803f16aa0ecc2218b6100f22d2412c80bc80f301e45b2804116ba24a419e8b45149210441b4403b807200f455d8d6904e60c445598c7b00f22d945a2804116ba00fc5aa803b211a3bec1bf8b411672111c2128617017a2d341e38afc80f300fc5aa8079169a023e35b8f4a80fb14043ca8c5d1e6101e6020824b16b901de3ca85010209010601f8a0316a900fe6d98b5d00fa00f401f804116ca046c598814f16b21bf40b282a3167a01dc59a83cf064e01e45008c930ebe1d6c40d87790ef6466443e856b16a2202c2d7949928c501e659e807d007a00ec552837d16720ccc0478b4080ef01e401e803900ee00ec3bf906d1512276c7a6827304e20b0c18a89e914320dfc1be833308b10a8e70581cd88ee2a9a0b2c165166a0e8c1d48b3d15462ce20b2c07d02ca2cf41cf80131671059608581651c15046e5ae807d00822d940e682a302364874a4c411b914e046c5a086b724c601f40a78b590dfa00f401d803f1db636fc65b801910362d840e7875f15062a240018f4d1672373c15989ff16790a8e30e8b4c829f229c418814e839b)))) (q (q (q (ReplayFast.packedGroup 6 0x306a01dd2fb0666249c45892d125f2053c159823b114e483c2da811701f204241be89fd14023dcc649815f09de182c18d8aa700764864098856f0a3500f62de88db202500ee4588019013200f430592d104bd007e1e3803b003e13e4095409980321b3401ec93f05b5007e1e3803b28560dc400f80990c2204b401e812ba2ca0da201ec4d90a36157c13b8368807702640368013078e00f4114803b22ca0b5201ec1ff003e0264721826f007200fc0238013078e045c1a0821d03da07ac0f8813302563e8401e84ef09fa059445892d106423d6c366403da41e1a6c69088b102ca4b448ec88bb156634ac09b8195007a16d4a2841958b6a146209bc8bb156a361c266856f0ac21f8496a932d0e664c34542412b86820264035803904de390c01f804700260f1c08b912f026e04ac0b2d107154d057e4438e6b1e1504de0e58109027104ce1a083c706d607c40f6821d003e057c13788b125a20d040ec8023003e026403580391c8600fc0238013078e045c7238137115652242068165064213bc1a4401f813201ac01c826f1c8600fc0238013078e045c4588895112222642ea85d306d20dac10e81ed0266007c0e58349291213bc280840d03624b44190401f83da01ac0ca81b108d604249d0801f037906c649f921d05f906560f581ed03b201ac45892d1026e522420681650a024a6a0b2c8b125a2045c24d832109de184c0968e891e7e1ff49674137822e04249d0861309de140419041338baa07ac0f681d91132224444a8117026e04cc09581bb2742129c251886b10be439c3ed849a82570764a44840d025504de2ea81d91132224444a811703965224206812b0267026c553412b8d9a16542ce93cb0fc6126a04cc3c7013222642ea836904324a7204cc039078e02640b2812b026e06540e586cd1ffe04c4099912f0c21065609b812b007205941e38195027218440758893285601bc16c82d30432128c1e081bb02ce06c43664195826e04ac01c809902ca09bc721868f00260f1c08486cd1ffe163c2ce812d0a320dc418b806f061e06548c584dd01850c5e1e3837105b2495a0d8c40d26c104de095826f116200e404c816525a2390c690804700260f1c1098349271a184c084836b06d24a74075812d03fe0b4c170822505b206c428f920f094610342668955117611ec9b28ab525aa4cb46c38733264104ae01c809902ca09bc01f804700260f1c277850109f213f418b834703a201bc095860f225e04dca15412b825642cc10c8370868f22c496883c7022e0f048c58321068e042400c845d063e128a1a3c1390c1e03ac984942a862f0f1c3668607039606ec09c84a301d652e20b2c3c702be2a9c234834703a201bc18b8164868f2a9c23483c724ed0c3e8db822882bf229c78f8e9d068d026604c81d1039601bc0af830f1e3e0d1e27e82fc861f074403783c7154e0c5c2348165927e12920afc26f11624b440e58039007e011c00983c7022e1e3c3cc832502be12940b286cd00320d2422e825f89de0c820b2c4fd06920594170864282bf0c943cc878f008e390c3bc826f11624b4445d8ab31a562aec6498ab5007247640e5803f00260f1c08b8863091e21640af83490d361b342ca816505a61f7c96a825f1f4a465212fc33316e63a0c522416586e250ac095861082bf21643cc878f09de13f419080191f6a0a8412f830e81330f1c04c84f909fa14441e0813d027e0424075801900de0c5c10c84a3095a218c9c2409984de0f1c4588099124e4b4478f82db154d02663bc803904de390c01f804700260f1c45d8abb1566324c6958c7b0132084c78f938d0c26182c07c836b06d24a7444780eb05a60b8416c81b1094612b4206844710b20dec3ed8333232902661e3869b007a2a9c2348f3e807b476479f8447121a4b8a01cc8b128ae09bc458854725a200e41b69241068e130c2e88e43007e011c1e3803d0782104c00c81650bc6026419488930426184434d80f9063e128c223837b1d662b64486815e81330f1c01c836d248209bc458854725a20d1c261803d0782104c00c81650ba2390c023801309821a6c1ca831f0946111c1868099248e01ba04cc5470bc622c496880691cca101404c864b150e132492d920f11762ad45598d511a56243423b44c1898649042e883c706d64a7498892c28827390c35f82131d9e4a7201ec26f1162151c968803906da49041a384c31c8600fc0238013078e045c01181d90682462c01e84ed0a32104c24d85af0981130e08486c30c25130600c85f9063e21a4256449b8bc622c4968920f11762acc63d8d2b1576324c55a8d51232a0aac23bcf75263a50ca209cc9d02ca53721a3c547007e011c00983c7022e22c4277850109f22c648b283c123160c8464e83468643178c190436d807209bc458854725a20db21e0c0e1216604e21b6c06d0ba20f1c45894570b6a0db4212833f193a05941a394d10a3215b49e9436d802617444589457072a151c2f1836c872b44c42808ab1258a1c54859436d8b6a22c4a2b8547007e011c00983c7022e0db409c83950a3213bc27c94e906410e560358f290ba215842b6864a86db16d445894570ba2151c08b836d064213bc28c85610ada21c21b6c06d00d636f46ed84e705f61d2a190c005004a483c45d8ab515762acc6498d2b18f63bdc190833309ea2dcc22682ab1bf2) (ReplayFast.packedGroup 6 0x51b44894b1999d230aa58acde9003d062e3cf818a927b24f45a74b118ef6308257ed48f22a52bc66d98c270c36007c5d54ad59842151c620484ba2a6212a383c3c50e0d2b1e387949480c703a40314abf864e20bc9578565113a0f0a0d6c327094a372c8cc81ad22a52ac68b28b5a85ef1bd46d082f712a9183632f860c955f42944e748f9867a23e2555c71125c12a96453921d1ea24f1a306c8cd14ba2b2c306495999ea10e249ec8dd23b23dfc49e883112b1184645785010f1e3a1494485d502221842551cbab17fe0e94226833319de00da383c2230e0e422a54cc8a924412a5e49e831f10ae52da546c8931a752a2e192916a91b70cac6e642278b72486426394cd0dde0c940e794e484371c3c44b8ae9044e086c46d42218f3213a42dc8a870a4608840274a878f3213a42dc91e1287e49fa32cc5290cb218c2539c3cf1abd298e1d985b70b6252fca5d4a558b72458c520d32f1ed1128619384a094732acc63d8d2b156a210411982aa90d7128c43584a69457254c3cd83272846466250ecbc919422f2a50cc1910de1008601090b294231a7c6958a23121a20040448633033e19b2504c3130dad25166958a2312890cee46a833b07c60b4c48786a904dd281615989e09407057420447f584921fd2189c579062527fe261873293b316641c981bb0145275e2e484e913a3043c8e549c79b7a262a4ded2db23250c0e1819472936f07ac12e4341868235324d5c9df04dd0fd63ff83f49353140c7c4413b81c642cc09d49a59e6622ac28086c325192686444832f06621ccc0089404931713a478e8895021d261e1d4820b14aa25324c1c8950bf526063d285b50a4525fe40d8da292fb098c83388350fb513fe27f923692f713940374967a146308a4acd1d912b2537a4b2d3130b6216dc9cc801892c701b419282a929964bca495c92b15151a3e3be8ec10d1d25868ef890a91df1c3c38488ee92bf2ba47fe495d8b92472a4acc8dd114e47624abc33f2285255612f89cb048125461d08c9e929f34cc9ae493ba1ce3ccc569878f1072503a49ac29505261a4248fca2b165924762cc91e4922306ec80249058ec204448c94815946a04ca0efc79f1a360fbc40a81de91df1c3408181f68627096418948db80da485246cc3410e2a226a467c21526a1231e077944d24be03a2462cda911fe3dac192922a914b13ac452476f915a1dba460cee525fd22f60788f1b25ca01ba45bc895245a03a245ac79915c922c60dc80c48fc31c643f048a98e1a1c3c07048a5901a1d2a103c207083a3db2450c21502e5227e0be82fc913b224c44b84fb1f2d21c66258be1073e2fd2434d20f1e4d217e14688e690b3314c62092b91891211e6288e6f1879205e1ea93dd2679086e386870f04351fd61588a628f9f17640b1864a8f9b011c4e047c98fde1fb409947bb97361a4232bc6390c6a10e432b814e8f6b40345e692f717ed1dc610e8f9e8ed34e0409947679f3630522e9ca5d15962b64319863116e6174a3aec27702651d4e12c8132813b434c8d74025804a0272002c0050f691cfe002915e8dcb001480a46df804a001467846ab800a530a01bc025000a00da34cc025000a2aaa348c005004a42d20d9c005004a06ca347c025251d19b60128005143918be00280251b0518ae01280050ed118160128005147117e60028025190500d600280348bcb009400291228ba70014828458b800a0094a42419d800a06722c4c005207d161e002909887bf00941ef456b800a009462b455f800a45522a9c0051f7d1526012912c8a3f001401286aa8a2300140128e4c8a1f001401292b289930094002902e8987009446240ad804a001405642c5800a009416244c1800a483224dc0052415123e01280051fd111de0128005201d10e6012902a882700940028e00878300940028c8086db00145bf4349804a43821a3c02521410c8601280051a150c6e01280051b250c5e0028025206d0bf6002866c85b700944db42d5804a00144d04011804a0042169c02512b10b0e012800520bd0ace012895c84ef00944ab426f804a0014632425f804a00144c54259800a00944c341f1804a00144b241b1804a00144c04083804a00140414165800a258a0afc00513050176002805c829f00144bf4137800a3232099c00512f504c60028d84825b0014012897c825700940028e4a813700146484099884a4e82039d1e11d1617ea023d39f181100fe81a8c48807b1e9428c403b98a630246228c3d17ee1bd480b40398e261c5484d401f878e0104721803f008e004c1e388b104de00e4347801f0822490421284390076139c0388073007a249c968814f114e16d43cc8dbd1bb614642b98f811c5901ce00f9241078e004c023803f1c8609bc01c8425087200ec273868f0ef216d46de85a31bb614642b9870d09fa1522038c07124e100f66908d55266d00ee2088d21116216d401d85010f1e485c1ca8519230222542668de721ce4b4412c881b22a60424309869b12123fb4996403b9a42483c01d88bb156a354416180731852306c6238c3f066600f201dc8b1124e4b4415992f928ba4bec453823b029e3bd48c0803b0b76026c7638aa720d100ee49388b125a24be40a7918125f60ccca2e8ef5056608ec453920f0b6a348401d86110c1e13bc5538da124322a0c3f28d871aa23dcc476872f0bbe)) (q (ReplayFast.packedGroup 6 0x3be0a88c29006e02ec5ec8db3184e0794077437f9b66309c3c0837e85ff07bc6d98c2719d603ba115c5b90822254c17f87e500be08ac6108f631b7908ae115837f85122f0a115c151185224f40f780371b66309c05d8bd90f02082c8398acb045623a217fc41102a230a449e81ef12a600dc6d98c2710ea21ec3bc8497063e52dc61589291aaa08be32786f082a300dc0a8895305fe0dfc11786e110da12a21bfc2ff12a629047c588fe85ff254c69986870b6e20444ad887a82a3254c0a88d330d0e16dc40886ed092e21ea0a8c95302a208bc6d4886d13f508be2db8953218e253c439930e82a3254c52088ff236236a2029c2af0552014c00c85352392100a02bc7bf0f821c0c2a8857f102a14ba01bc0bb00ae111c05d8bd90d9e36cc613822f18560bfc61491d9125205442d894bf05e62fb45ff8f2f000627f456b94ab227e00da0a8c9531b66309c1178c2b05fe30a449491d902a2111c05d8bd90d9e4c4c43e87e50ef233ac55a8ab31aa234ac63d947d19a2116c5f6832b1bf23f3401b42ff82a2252c2dc931314823e2a179c45d26d108be0a8844708ce11842358469098e2ffc00c822f128216c49ec887d14820fb47bb422f97da25046d98c2701762f6461482f313fa34b407c85b127b21bbc37381d30ae234fc34b41518b72054417f94d482a3122c24686ee8177254c6d98c27090202ec4948c2b02a220fc41e84c70032073c37785b710c24904757415192a636cc6138481017624a4615822f08d611a40a884c709ee36cc6138481017624a46158469098e11ac0a88953151a0e1446e931315e21b9c2448c0f0d0a017c67f8368845f36cc6138481017608ae49480ef9b7e30aa05dc95303de36cc61380bb18560e145f680ef178608ac611877f047622ec55d8ab3192631ec11786b712464e9440d9303184908be223846120122ffa115c953017630ac41b86bd02a208ac18f84c709ee52da115c0bb18561af40a8883712a61e3c43e415192a616c42db80192482498c234831f276103be4a980bb0aae30aa05dc953090224f40f78db3184e02ec5f68a63045633ac55a8ab31aa234ac077832702a24c4c43e8aa30f2206942898c23088e074c7508fdb184903be05d80ef17d908ae53183b312a636cc613877904562f0c3bf87811846308438488ad1bb6388c4258465297508ae6d98c27064e0dfc1178c23059a2c4205dc48103de36cc613837301762b644b48ceb15e2303c08c8bc30b9247dc3ac8dbd0686055e610877b184504666d98c270efe1e04611871b184102ee1b98953090224f46d98c270176206c484890b09ea1a6c2238bff084a06945e181190efe055c61188571e4a454a0d2c327078a12920abc779084a0cfc4a9848111ba36cc6138bc30efe1e046118c21003e16e48a987091b5a013c0e78ddb0e8a08b43768697043a055c2044119817636cc613848103de33ac0a88119178505461e2822a823336cc613848103de33ac55d8c93127a02ec40d89090d36254c2dc922907a2454c0a840bb834a167c2dc8db3184e12040f7872319d62acc49e86cf156a3544551820102320cfc1ec8bab1576324c4a9887d26261f947938fb30176308471287850ff22f0c0a8cc231d5a309205dc17d1b0e0d445858b3303fe0b242af84212592285444388890df61be44d3827702a203ec8e980ba9667338c3c78c229547104492088e90b6e1f9498949678fe204da2cfc32717860c7c1928db3184e12040f7872319d62aec64989530b72535485186ef1846074c0e78ead00de0064612853509fa167a391c3731b66309c1bf832717861dfc3c08c231842007c9cb41a5890224f46d98c2708aa3344486881b0d3606941bf832717861dfc4b3437f8ef23e1a0d2cdb3184e120449e8455121a0694668881b032e07bc6758ab318f62d0c1bf8bff04622a8c391801908ba0abc9ed4aa39b66309c49e890d0d36334440d8c251d42259a391cdb3184e120449e8455121a1a6c2d8911b175602540d281ef16862ffc212837f19a2206c4a98723184608ec5e183270a262594463c1d31fb51c8e38880fd06fe22ac755464381ea4a52240ccc9185104665ff8c7b1a5636cc6138aa3066644fa077c0ef181e36cc61386171666307a077c3b302322eac46380ee871b307c6d9861d184d04666d98c2702321c8a13cc3b3067a52fc25181d7035602449f9838d115a26da08cc3b3067a3fe424090ef07fe0da4027811926162304037808b285a0b6426d8a63262642fc13c94ba890310dc92091e10aed07be02b81ef166a303c1cc8db3184e04bc5d583a5075a2fb45e1833d0aca1a0453189531c321b9c32184810bf622bc65f45fb81d2358c0314367842a0d9c07485fa8c870cf42b28327094a0da4a5f82150c8603a491d412f83aa0f24920812e966b07bc02b8b339b66309c30d8b15175508ae40d822a83df015c6d98c27183e2ccc5e183ad07462fb459a909701df2eac07792e903de4d9a59acdb3184e2ccc5e183ad1756307c02b83990c2e231c6074b3380ae36cc60f8c2700262cc630e8baa964b2adc7b84b218dea12f431740579b66309c5ec83a9073e0eac5e18bab00ae085c5f643598e620d6447440579b66309c1d58bab073e2fb41d48bc3181e015c08585d5165e2c84a6a8b1c964336cc58dcc270c2e307a54cc3271bbd244e3cf82231532) (ReplayFast.packedGroup 6 0x308c25f85571b66309c1c68bd9006e2f0c0048d0717fe1f947de457f821e485c6114557926e2a9a25fc10f1846100e01b8c1f1b66309c30b8f33181d05767d88df10812101c0ae82af20450dfe01b8c1f1b66309c496849f1855043e6d98c27006e307c84b8403071a2f6401b8c1f1b66309c46e81ef1656043c5ff8071065a000c20b8617156a303c240837f0ef6193c2e48aaf1841043e6d9803716562374613838d17b2307c5858557181e127c61591d9021e0dfc55a8abb156635446498d2b1fa6022425f8c21207618bc7e5857e8b230bd433644bf8aae303c0878d1a86ff36cc01b8b2b184e12043bd8d1b1841043e24f8c2b0aae303c6d980371656307c613864f021e1a6c2e485910c3a12041bf8bab0ef6223c30784bf1841164624f8c2b006e307c327810f0d461a9446e91d90aae303c6d98b2b184e0e345ec8b0b156a2aec5598d51192634ac7e988e711d61f9420e862f184216445f6855104b21f248268c248b23155c6078db3184e00dc60f849f1856193c08786a5165623748ec838d17b22ad46a88fd31576324c3518b0b156634ac475841d0c5e308420885c90d360f6422d83450daa22bc2bd8c2506222f0c7b894a1035644f2087c49f0aae303c1c68bd9021e15fe5f68037183e36cc613861d153e2eaa087c8dd23b230ac6d98037165607bc60f8c27065617242bf84551f96054456c877b1d6625a46108cef06fe13a40878baa8aff36cc01b8b2b183e309c30e8bab0afe12041bf877b184213a4087457f9b6600dc5958c27183e2c2c55a8abb156635446498d2b1fa6239c47580890fca10744c5862f1841155e6d98037163515462298c5889ef109419f836f06d60f1411443898e321c5c3eb85950b260e241e944c7815a13d224fc8a7127e127c553883f22d9127e49f8590871b0e341b98037183e36cc613801f166112066d98c2703de22ea1c6cbed090200dc60f8db3184e185c1c68c0f17561b542cc8de083af0cf41d988af02d6350c251811303ad12065f68481006e307c6d98c271dae425a246c43b093d120601b8c1f1b662cc4613438d806e0e32235c3b3067a0e3a234caed1e06119e1578aa68843309401b8c1f1b66309c7fd80ad125a24221bfc1ef1b66309c67587790ef60dfa201cd5b18510dfe8e58c2085ff44fc288425d81e63caa117c79f0cf1018e0748f4300c5055e6d98c270f021dec5e1901b184505466d98c271852475c6b88cea81770ef41a293c0806f00dc4a980bb10aa08ac61481570c9e1b9c01b869b02a237946154151806e02ec1158c2902ae193c49e81ef12a6206c6d98c2712521e340a88a848457215442b8953102236a469986892939089e18681bb0b3a00620abc0370176215c4a98db3184e055c4948c2b107e20f426380190c12017c7574157927a07bc01b80bb10aa215c3f289531b66309c79381510de2520c377805f2935054605d80371b66309c0e981cf1b7a454c0ab40bb92a600dc6d98c270eb22f0c05d877f1846454c0e78d411b66309c3ac8bc301761dfc6118779299102ee117864f02a230a43ac85b912a636cc61380bb17b2097455a8d5100062ffc17f822b044e47846158325084e24a453c887f0f32258c14642ff82a230a449e8db3184e02ec5ec875917860ea42dc80371036349ca59869b185624a4542425d82a230a46d98c2701762f643ac8bc3075216e44a98ceb1856089ca598c0f0c362eaa117c151185236cc61380bb17b21d645e183a90b72254c4fc8bab045e09746758c2b0c36089c607425d82a230a405d8bd9156a000c12e8bfe845708ac5d5425d845e0544614893d1b66309c05d8bd90eb22f0c1d485b912a600dc40d8b1927061b9a115cdb30456309a117c5b912a627e45d58759178636cc6138119045505466d98c270b72254c0a889f91756356c115c61b181d05466d98c2712a600dc3418f69181e10f4192861b175607546938151095104a6193812882a30c34a6a409b968633bc07d809a81df0cac89f403781762f646d98c27006e0544614822b01de28ac5e1822f184a1fe4385825d18461dfc17f8ab500062ffc7d88dc50fb22ba402984091be231843a4422f806e08ac0778a2b178605446148db3184e08bc12e8c230efe0dfc17f43ed8b721e6443a437f845e09746118037045603bc5158bc302a230a449e895301762f646d98c27156a2aec5598003192634ac5ff83111856248ca5b92190dc2455a188c77f23c61bf449484bd1d5a3a8465081a70cd9097607789530f0a16e443a422f806e08ac0778a2b178636cc613822f0efe3f0c611405792160bc402b422f9b66309c0a88c29006e254c11580ef1b7a074c2548a97185624a443687e5127a07bc1178f2681df30841bf822b02a230a449e81ef12a600dc6d98c2701762f643678b0b0b720a245e1820b01de2ad455d8ab31b0e35446c680031ad234ac63d93ff17fe30947d88385185624a4175860120760fb412e84a9062209b420187e519f21cc485688e7111217bc44f440384623ec443a8dc50f1e308c11d8bed068a4a5402987d9111e1c5c061839684bb36cc6138151185224a414485b9127a07bc4a9803701762f6458581d503a6073c5d58fdb00323fc443d88fb296a15d409b849d00de0974137853529563eec5f6888f112e0e3a1f6c953063e455c4639312870b254c4919121296d))) (q (q (ReplayFast.packedGroup 6 0xda3f0c98b17ad1d8e3c88d9f112e1d8a3ebc98b09d2525c92e47d58e1a1c3c08847cf91aa24321c7c38f07660eec004407b96e601ec56b47cd9b6643723e0cdb310e11ed66d987b48f1b36cc42c475d9b66211a3a2cdb30f99011e6d98046800b36cc002403b9b6600ea39ecdb320ed1ce66d98f8e8e4736cc64347039b664bd2364cdb325a11ade6d98fc08c7f36cc9bd46379b664b72068cdb301a1178e6d989b08baf36cc5e645b39b6630ca2cfcdb3163d164e6d98c4a87af36cc1eb45479b662fda23acdb318a111c66d98c1888d336cc5f144679b662ed2230cdb31889103e6d98c3c880b133490143fd965e118c6a18008816f18c431b81a1016d0efe5f2865517b50e8e11e8fab1d2e161441643858baa46aa076c0ed19e50e0e45d82f98ef6398a13fcdb304fd05360a68634844f1df47a741f98f321d120f3d2d528b62ad43aa87bf179630ec6838be0803b16cc28e4007800e46042a392f0800f001c8ec8831003902fe26691b880e337c4501401d800e476403881f903ce007438b84670fb5007600e81f9000e01c48ec8df107062a9a00ecdb303f2001c01b88cd03ce0074628807123b2014c44a8717017e1b2455386b7055e1f7c2cf933680a71f6c02987d883f3001c8ec807103f2223c230892483f3001c8ec8f01000e079c3ec80710fb60abc8ec84750032164c00e85d51e3d079e3fc800700e247640f389271549079e3fe8007006e23343f2807123b222040f38373068a11c478181f908da387a0fccdb318a2479c8c6846883cf46a46d98007006e23345fc8c3f18a2475c3d48885188e07e40f38265074608eca2d8e9725722acc2c282f9105a31ec550837d0346020a0f3c007006e23347ed807103ce47620fccdb3000e00dc4668c51188e2fe47ed807123b222149bc81e7979e24fc2308429064e0e149d18ca4803b001c03891d908c22122003c5470bc6001c00e8df102c60ac438c81e70fc63dec2a082f283cf151c2f18703000d00762a385e3000e058400e83d1080900762eb85430e2e151c2f1800702c2056c037801d0c8a0f44655401d8a8e178c003815b0c7e3f6c1fe40078a8e178c00385430bae34e439c864b119253e40f38d390a860072003c5470bc637c400381f90812103443282a90bb232cc1138d650031089e2ec81bb036e19341df80ca800f089c2a385e3081e23246d985472446001c29d92d119b219c43e7440f844e151c2f18427244614ec66c87230f9d089e2a385e31be2089c2a087d505e6103a113c5470bc6089c32686490bb20ac43f0805f10c9089e2a385e31be2089c20782af29a11ce62a385e30a86175c69c864b0e46007600e84048e4736cc628934324024cda00ec59d0e2e0aa49c482e308163d6c186801c8e0705841e8446d855e11b48c246f98a8e00da32bd165042613e44588cfc8ca7195c32986348dc31efc49a87bc83db07b4a3346cb93560a6235ec5c92722157234ccee727fe100434c46798606400420546098ae248ea2f7c5710ac61f7a2cfc5452296158c2ff457fa31a463a2abcfd900dd037606e8360897f36cc60444818a5a14a43ae432386460b92210c33d072646f48c94403826e3c621c6c7190e710b5612081e1001e3982155cd7906660aac00582d486ff3c6c39e907885371c3c384888f1152040c1db89bc83f70a6c0fd41ef802226e20dcc70d1e79043e19882b2806f043c6118037080505760ab86a304dd054635290d91211046610582ea806f12fc01b86cb185500de01b837f23ae054425f81b9032e1a6c6d98c291656043c611838d17b2307c6138b0b0f0a15fc61281570902185c3048c0f02322f0a0abcab515663544695812d1211054625f81bb032e024c34d8db3006e0dfc6148b2b03de043c611838d17b2307c6138b0b1842155c2408ab515762acc6c38d51000635a46958bff08424ffc1058c250e22055c61591d912560544175903b1fa62424455815f103627bc50f831508ae09b47b6823108224a5c0ae4421871a2f641bf8c291b6600dc595855709022ad40018bff021e308c5e18421195e30aa210c38d17b20dfc6148db3006e2cac2ab8481156a000c5ff8ab31a56354461084bf0376065c049869b021e308c60f8b0b23ae24ac81d8fd3121204cc455881b08420c9c3c892af0a0e488c0ae4557984212fc0498db3006e043c6118c1f184e1de43c08bc3026a2cc225fc69b1b6600dc1bf810f1846307c61384bf1856476436685750aae30842cf8781178601dc598459f821e308c6d9803706fe30a459581ef184e0e345ec8c1f161612040a88a85156a2acc17c8d871aa2000c695903b12563f4c5ff815f026e2a841378fcb17da1f745e193ff1055155e01b84bf0d9a16740878c230a1222ac36044bf821e308c553884d1f86055e0878c23154e21346d9803706fe30a4595838d17b2309c61084bf0006105c55a896f09022f0c1278156897f043c6118caf17fd0dfe1bf810f184612fc2cf85ef0372155c3c586098a024a022abc4bf0b3e17bc0878c230aae0e3401b800917fe10ac7ad8ae91d3d17be0878c23097e155c45580370d9a14242ce86c08b3f043c61184bf0aae36cc613838d17b200dc61089490afe309437b859f0d9a454c2f78bc31a0e1f94a5a45ef864e1e4464a459f929212fc6d98c27006e307c0dd81af0b3e11e4598459f821e) (ReplayFast.packedGroup 6 0x3a440348b78fca019c20785f3008e151c195846904fe22143468a6106524dbc0dc86230fca019c20785f30a8e0cac234827f110a15b445b915b011617f2403c141100d298633b867b00de089431d82a5172606e4045488580ce22142074a158ef21e1450a4807865216cc24f947b29f21b243e6867c868339541a045f380ce103c3f28807110a09fc23ec3b308fa17cc45b8a2ba2b60ab673b88af055a24124fdc3b31ff249a446048859a3609fa403c067081e09fc234832d097e116c19487e51e3a22d438787d50e76257a33ec88b110a1a7c403890880cf1f9438e94e300ce27ec25f42d188b6101c24a9147094a3e7416843d38cfa01ba0f6c3d304c207b250acead08c127ee4a48fbc93c716cc34f85bd1b12249c7de49c78ba224ce2ed827f013b1e3c1ca40678e3a127ca7187e500ce16cca7c869f0c05019e3f285930e3a538c24f8933138e027403346c38d861afc00c409d813a16cc3b4c14313f1180e4a4839b91ee23d433e8d3282871e3c301409d8e9a53e446887eb0fd21bdc2cf87e50a8e113404e84690ed2278c14a87af2022243c2e08349068e2b6456b899f139204cc4fa8eb3141a105480f8b6f014a0e6c0a1824301fe0e024f1c76908d2151c22688d10dee167c4fd890f1036208c41289e30bae1ed41058a15082a34648314a15826e04cc137834713ce22345078f4d218a0fc24fdcad915ae42bc5068aef04ee0fa420a81328ed311a42a3844d11a21bdc2cf800b052e08144fd85bd0ed228544f1c94913c528562a385d70f6a08cc71490088ed3206c8a9890f032e2b6456b89f5141a418c3b483f093f7113444690172022264c493881b0466278c2eb409d8fca0152033c7e50b261c74a71849f1266271ca7c84610f9a019c02a809c875f0a5c1d7409d8a8e234437b8e3115b227d4226901115be1fac3f4859f08d20c142eb89fb068e04cc20a9063014a1ca4233809d046204024fdc6f7052e08141d7c23d1325019e38e94e30b3e164c2d986f70fd6127ca7c89330fca271c3e687bb08c2234402a8469075e223423989bf202234d453a8c93088e27ec03385d70efa082c88091af20c608c42f292a321aa280e1d38466875f0dcc2cf85b30dee1fac3dd88d10fd21f944fd8349068e281c0998a030bae019c4878ad913ea407c30c83ae9407082c83189f7195a177c88049fb8dee0a5c10289fb0bae1df411a901d13262a224fdc29712922344033890f15ae28344fd40679292019c33e88f493f741f41f449f98c32119a3ddc8d10b7a19444f3901114ba113c22887bb0c61271e196846900ab252402a49338e3a24cca7149bd808e41124dcc439029d26c6975893a9267356c238480f8a0a1b02301c5011d0a50c20e6c933039a344215cc3070571088611093f7138d08861108a87101e22d219bca3f11ae180c4788337090202da3f0cbdb08d2211c30b87e0935744dc98087b493530d441d5884b00062eda4d2c3cf095a063c09c4963865a4e52481c78f0baa0e520cac4d903292336456871504ae52c2465c24f2491169ea6a801909fa169a184c3cd061205aa2fcc3330bf10af63be82bc914f0e6c4814001865e000205bc88b016d06b63c881ac86cb1c5c1b246b18d921ac21cad0cb072901e63c48078818301a40604053871a014a32cc8d70cb10a6e386829a908722ac45348039156210a34ac0691005188e31186948d9b188c36646978c461a5a325c6232911059e31181668a8b188c2a241698c4605a201bc64b006d191632280368c8f191c01b416382c600da0acc159006d14f629e80368cef19dc01b467b8cf600da33fc67f006d1906320803682b7056c01b416182c200da29bc537006d19f633e80368d871b0c01b46b38d6600da357c6af006d1ab635680368ceb19d401b46738ce600da338c671006d19be33780368a83150401b46bf8d7e00da299c533006d150e2a180368a7714ec01b45d98bb200da2e8c5d1006d172e2e5803690c723740038fd28f27237400388ea8dbf00ac36f45f9911617e22c5c8cb0b151b8646b86e0857b003c15e403592521e4a000c001006906264318188816f221405b40ef873e03ba0d6c3c503591d1e2d1874683671cdc0d94657919a442a2b5c92b0ad5027e04f86568f431e9455f43cb934a41c2018c32d00610e5603b8394824b254c0924079879601e22e6c5cd0f41120e24193d092b7233477e494f877a42524a0d14f08d1030617180c0927b479c23a49378d924dd249ac8151ded24963cd94648cb316f432c4905915e2412082c8ad0209248e1db934a92271e9453048fb92962d4a09ac7950269179601785e491ab01b4a2148c9a66e11d2463d4d523d91fd623190568537459414d434b86961fd205dd4bf017522c638b89a889ff1e3c27f48a78e264a5a2f9c5f31ad50a8e49f82a281330cfc04c489187664fca12ac89104a91db6384876c831b017c0c646d192961b42054c8390151210e38888429103235c7cc487d8f3e492a1c5c3c5071508b63c4822c90e71e94a0548718e1e48d2422c71110890c66308831890c3416c23a43cb8796244a42cc70f2569215638a90ea8a0f22ac283408d92660232426cda919fd212e84184be908f3e8c234483fa7da11c241bd34d29f120c68be8474902b3fb4a7c48119aea103a00dc01b0bad1d8e8a987628c93192401b464d8c9a)) (q (ReplayFast.packedGroup 6 0x1134338867500de249419285d705be327c4a883991bbe119a16fc9fd1402000c6498469142a4faa0c9c6ad0b76064c32686470ce20b3c30541938d5a16ec4a98f3b03a619d437541858d5a16ec25f844d1d1e164c20881930282061479483eb141e3aa4307888f1bb601bc49282df06fd064e35684bf08ea164c32686470ce2064c92082cf088a11a416f80031506182c447892506ff336c1b0ca150bad0d361ce8466859f1314167426b8016254c02384bf1d1e0a6c23885470b261f941b0840f0e7a0e6c3f2834d0b7a09aa1a6c44d29f2326c21e87c284d7279c56c888d14261fac3f488dd0d9e167c3f2826b07e20fa40b88149082204cc09b8ae31262326c26394f884d72374367826b0f5e279c8088ad90d521a9c1a64361936a002a1a6c7af052a13d412c8ae112610c762de90af13ce1c143d987b109920d320a3ca0f15b20fac1f48149028e1ebc14a8133121e1a9c12c431b8f360dfa160c447095212940ea83d6855b074c34284a90dd6111c72d429b80161f9414d8b0d29c50a6e110800b801609ae24f94f881cb09fc033c3b72316248a005c067081e03943f2800b04d3046c13f424f91a234ac4e087ab121107763c587091076093c18e869310f2142c3a141958f3621fca678877061a0c1c205840702b6225c71e892481cb1f9414d800b04d6164c2308471055a1f94033840f0536002c07281950b2611c4230890104d217441358e2508d209943e685b308ea07742a3834508b60eec45783911d3632fc3ea811302221b0c9ef80190a7a056c28186451d46132a0eec6fd11a2167c1608ad71d4202247e5845303e209641378a3b0f923b2c20f80d915962b344fa90af13ce14541b0834903ba3982160c7ed0fde23442cf8d5115ce3b2c3e48589026e0d1c52382c11d4202247e5845304dd0b0656c8ea90f063eaa135c4bf0fca019c207829b001603940ca859308c21bf43e6890108e223442d98269058211d433182cd08d218fc88f8417159a17042df8eed2366145435286a3089e09aa160c7e50c0509ae0f8800514764dc2134c92707361b220cac59308c21bf43e6890108e223442d985bd0d3e362480889270d920c9c3cd89e3299e12fc30c844d08ce21cc2a340e581ca12fc2c984611202002c238829b0fca065449386c913c60e6a0cac0e5097e002c0ca8a9f04fd0656033840f01ca12fc23085d704d2151c14d80e108a6115411d800b08e2164c46885b30b3e1f940ca8469055a11d4331861904d6036420f89ce84d71fb43f788d10f9216240af825912ee27bc351808900520c546c48ad90636275413542ad93c6180a0cac00b08e216cc0ca83c713f1065625f833f084a002c2388067081e16cc1b589f9032a4fa2134c5470bae0e641d087b508ce109419f93e906d606564548dda81c3175c230854704761f342c988d11d423ae456c839907421ed47548467084a0cfc7568d810ee24fa41b5877909de065407040e58bae164c23086fd0f9a002c23888d1053616cc2cf87e5058203942a3844d0476180c23a86370cc64dac8d984f5277e3ae420d8adf04d21f241d7834681cb164c2d9829b001611c423087cd0bae0b04033840f0fca0394480839b124e00241d982ac85831bf4468859f0b7a1a7c32889e7111a40443dd8a5d08a2113c16582c1157218c40a5852d0a5604c44c98004855b118419e86fd11a216cc23e8ad922de22bc2e882ac88fb0cf44f388af0b760ab666382ac81cb2404033840f0fca1adc1d980e5112a1c3c15640e587661e643a184e709ba490407288c080170a6c033840f0b261f946ad800b097e1c6c3e68f1d08c218dc23a847d059a11a40018ad71d4213d422385470faa1cea23ec63711a224042eb86b708fa151c226823b1d720e8433f447d912e225423e89fa83b311347ac400b80ce103c38d8d5b0c6e019c207829b0b66164c3e681d908ea1f94005898b09d21e6478e88b521fe013c2c688970e1e3c6c26bc2f312bd002e23086fd07b2176c468859f0fca0b343cd846909c637c400582f10156058c2d08ad915ae135c4f345a18b9623444848ea10d36111c32384090cee488a26bc6fd0fda1fbc4688d510eaa218c3e4816513ba171c25d84b90b410bc63878f56801711a43f687ef0bb6167c3f28a831aa22b9c43182f10f92002c00789ba85e323446498adb12121a940448ea115061d5437e83d905e2086c25d87c685e3172c37e83d911a2167c5418c931aa21d5456d89091d42022434d86a504361f1c73085251476191402e8a6110c611a210dc2f10d950766230863708ea234420785b30fca19548b78ad71aa2135c5739081082216ec2e281d909d23c7445a85f3043617da0ecc46122de2b5c6a88ad91d521bf4207859f0fca0b343cd846910c61f242c48277148e076427186bd04ca103c3c184351a1d138e38684e30e851a3622d8f708cff262c233437f844637441bf874a87a719fc1e945f38b9213a4673915b16be1a342b4806d0c450bee34d869f0ba2182a08dc7090f1222ac0508fc30a02046a14dc067081e1f942f982fb097e011c19684690536374403cc3bd02d60f343cc807923162c2217dc8070a8e0cac2348067081e17cc7cf8225078e1094194836b1c4a0bec6ed93e8900f2a7c2f9c32900ce103c3f285f30a8e011c1958469084a09fc442864f0d1a298445b821d03da) (q (ReplayFast.packedGroup 6 0xc9c04a836107d644dc1ef804487d71b3c31b839908d211d41ce846703a20fac1f886bf07be11843e68ea10dfa506456b93ef0c9e000c292864902b612fa1f8c447089a128c91184be87d74ab41ef87cc87d324fc70743df8e122a3a1ebc06f02b6191a1dbc22d0bb215043578644875f14ec32243a9864e446c45585b70c1e1bac4d28d331c750e46a6a86ea85b7066c16d40219e6a00821b0c7b50a8e44dc1cc83610f4a04040268327051e07ac1c8430b82021e94193830b008a20e409a439197de01342a3861717d6330409d437f8f4a0c9c04a85af1bb201121b0c547067344dc3da89ab1a4e0a2c4888100866f056c01b430186a20ea400d42df85e6102214fc08b23ee216414f926a859f0e9c4338468858322bc9db93fd07210a6e3ea889a83c3058c32341d9a2ee12fa0cac33907bd041603680690d2d007638487850209002e005801d032a4b0200ec1d90016078400e895318f1007600581e11ed20c9400e81d9032a254c2549429297d0786005801d0c220782116c6710cea01ba0f0d4e3032a002c00e87e50f32254c2dc887f063e1d64693804f07da005449c41d9832a002c4a987e503b242aca7185b90f3221fc24b86ee83b30074005861103c2002c4a9801d0fca0054116875903b108b6231847f299d07660f0801d115e002c4a987e503b221d443b85b1063e12449aa801883b31f94005801d002a07844a98cc303b20654005822d003107863cc81e0845b254c6a741e1832a002c4a994e314a234ca0cac00b003a1f940ca94e312a65354231831f03c2443c47f41e192a634cc34388f4832b1e643f2800b12a6065435c801903b30c7c7d441958b62167443a412992a604a20a3c31f061621ea056d223092a124c70c40a5863e0c1c43d401d80161f940a3801d03b202942128799015a03e63388675297203e2056c79912a609ac2dc83ed10fe0c0400c86af03ba165c24e864523161762052c00b028e00740ec89b508ea254c37c94f9015a151c2c987e508d20cac19b80a50ce219d4911806f064a03e43bc87850f3611842eb823b058232d207cc95318be21fc179930e814b151c234801d0df253e4005814703b226d423a80ad0b261fbc46883d9053611c42cf87e501f2111c0ca822d08ce02944fb8c930a2a09ac1678b2908c21bf46b385bb0d5a191c0f0879d29263602167c79b06c109ae4a986b3210d08b64a981d503ba08b400c86b303b61bb42db9222845b07544a9831f1c323b520eec5b10d5e1bb20cac01d0df253e42a380f908aa114c22384690016051c0ec89b508ea254c2c9859f0fca104420f87c904b215d40ca81d522ae00640edc1610d66102444c8646832b254c0ca801904d6073c1eb84a6832b1be418f84a507ae07740ca40f98fca002c0a381d9003a26d423a83370a8e11a419586f929f202b42c987ef11a20a6c238859f059e0b7c20888e1083e3d1c75c87c915b23acc75490af06f603e41168467231203ec0ed8276845b254c37c94f90a8e164c0ea84a10bae038450a8b2902c21acc116433788d2254c2a387b5073a1e6c193846718be0bcc98042df8656254c4da84750fde1f9416780a508ce075435686ea859f1be4a7c88d107b2167c4fb89f10a2a34ac63d890f06f20dec34d80f903c2270437e84610f0a2ca40b081cf045b117c0de41e18b76221c2e085bf0c8a14943e382ef03c228120ecc01d028e002c3f294e30ce63a920c2c2e7053100760a3801d08ea45dc0054153a2ae006200ec29b08e216f40a383d90a8e002c2c9859f0fca0a343f7865b030a53e40ec85d712a600743e489a705be054c0e981cf1652118411d83371506360427785b910fe146419291c482a7002c2c985470536051c1ec84710b7a0a343f7865b030a53e40ec85d7003a167c3e489a705be1f941bf8b2902a6523c233415392a616e443f83251652045c027822d1be20b3c22f922300de054c204437f8b26151c1ec85bd0cb653e42eb82df12a60ebc9119157263e0fb216fc59f0f0a28542308337150500760c2800b03b20a343f2816d05be0dfc037801d0f320ebe2db895310fe21d418f8cc3003216742cd948d0a3100762db8953039e0754027879909ce0fb443f801d063e166c00c437f92a60c9418ec5b91e210b7e0b6800b12a60a340a387e50f0a2ca40e782df151601ba16fc00b051a1f94167c7851652073c4a98f0d29925232056c00b12a60a342c9859f0fca206c3e68785165221dc43a8197064a16dc056806f02da1f22135c79b12a60c9c0e78dab22d5076648d800a830b051c674800a828f002c3f2826b29c6051c4a985b907da486441e8019039e33da0a3c59304d611d43f687ef008e12fc747829b08e2151c2cf94f9089a061432d831d15b2051c470841b09ea2dcc6bc87c9104a1aa412c418584d6538c00587e5030a1e1459486b30ba23cc20c2c185097e151ca7c844d0b2609ac23a80471d1e002c36787e508c21f3437e936b15ce404444688e11506284c5b783e903420a5428f85830ebe08ec3ac85d6832749042db911a830b002c14d84710d5a221c2dd84bf0a8e53e4226826b08ea538c0238e8f0b26167c3f281850326223c45584610f9a0b7c32286470a4a05040ec82cf02da1f241a3829707e22a543e342cf9e520b3a0ecc5b70ac2446c3a184670ef21e6c2eb83a103b10b3e167861285bf) (ReplayFast.packedGroup 6 0x1dae9f3801a8ebf2334a164749a892260a387d1cd0f7d1c164cf826f01fe236a381c09d112a379a35ec23d053a26ba218c76719c22ff20f6c79d2722235452f41879b7610c419f86bd1b524dbc0c381ec8b4b31d42d246cb8ba22c72349cc1117824c1c60a877f094508263c785010d2500be37b87eb04121cc2016c27f0a0238d4a18402b805e00ac01691a315f51af621888f683fb07f45d846878d5a37ca341d1ad17b919fe60b86f7182519ce0b086b30c8d197660a86418c362ec2301c8d30d4e15f43184591834e16422f9c5d10d5a182a0f1c1e30481173e10590c08b2f153400c458d8d6600620acc1590c8d162615880708b07174432241e18bb20782087c32f021d1326196843909922784a78814e8ac313bc4bf400d801a12dc23b4545810640a2297c7170a721f62295c53b006e0a3e147816107a1142e45588d885f3224c04f416985f22042065c43904bd01ae2e4806b067a233c2ff84df0222009c06592ef02d1131e29b808a898b17ec03744ad83aa0f22251c8d30d3e2a12141c08d189d077e049891c831717244bc84e921fe1e7c0ef818b086a0fbc438864f0016257423a8dbd0e1a2b94117939100de183c2da89810d360a0c9998879124e206c48a8ee929f10cee3d4800b000a04c414b833b150504c62cf825f026228c4279875e87cb222c1f2863288ff11c42de88d70f52002c2cf89bf13ce404428a8a5d08a21efc370865d025511062a389bd097d10ce28088ab10761e3c2dc8507288a2ddc12a8521280e013a19dc755284d0b3e19d82cf0c22118219dc2cf08c23da44098687128e0cec38487851bc50cee21982cf08c219cc3418f691026251c468833b08e216f402387a90e7a27044f889e71522103c2a384bf0016167c1a884410172407c23f881b22a6065c370447f9026431a219cf691026251c21944418ef21e447a785d6859f1d34167433b88d2110447b42cf88c211fc23387a900160cec1678da90456074c52a42cf8da2175c4a3886711fe3a944da82cf08d2104425f9053081d0cee230847f0da2013c2eb85b9128e234440e89010f52002c37e859f0ce61a0c7b490ab14821a2423883251026330c2de887f136a1de420784a3109e0b9c186830705ca07fc6718a751a56339463b89c1171e40743de942711020ca425b833b229a12fa251c40f08e216f4468881d0f52002c37e859f0aea166c28d84cd19be3d7c82184af02ce29d46958ce518ee4ef4756901d284e151c19d8aad097d11fe4a388d1103a1bf423f8d330942175c8f885b91ed2128c19288131cb9128e6ad847103aa19cc47d85bd077a0f1c2a38ebb08d111fe0ea86871c3111f636a8b9f0b9e3b5a23cc5410c8906062d880231be23f3c66c82b1030210a42ca90b10dd9113e0118fcf19b201ac2a2443f80de28641b5443d83a6122c9e643f18ce208b492083250ffe0a0425643eb8f8a1efc411852e87d31e9414343dfa2ca48c404543a9912e1c6438b92ec873f0da444b916509ba1d221bfc65b16ad0d860298c6e851f056c0e88fcf02c507462a187170fb104fe2298829047e2582084c7151e7102e63da8327051e11a405c813f06c20e6402081350f4a0c2c0808aeb021216cc0228e7b10f2419c1239331124e24fc4a4837f0b6a20dc23a802123fe018400587cd255a072c25f840b080e058c4498cc11bda20fc34d89428397000c84840618baa1f7c6e284bf23de150c00187db21662b5c44780610c1d00863d2887d0fae01bc0e880208213072c0844285a0ce0a121cec2a927120bcc320851686b310e488a82b2869b150434a8b47076d0ce68718711071a1f642a085430a760bcc00c922300e10b8e6f8940c826b04d4049837e852b1f64753853b00dd0a3e14787b5064e04fc3d2810101c7330473d81eb2166038c803429386162baa147c83f06c20e7c19c90e8817304fc3da839901720c9c0d041b7864e36a44a483de834301343d2901905c20a3a09fc361226e0d342344125840a181206ecd871aa20d6205cc7f901ba1ed41b080b9073e127c5f39137024a04d48a240dd817244dc3da80dd0fae20fa06ec7f906c202e41cf87b5093e44dc1cc921f01ba02e41b0839f093e2f9c1cc9137088e11345ea8dbd03a210a44354021809a3e14084813f003200840c7876a81bb127c5f387e5064e202c5f2892919a2506456b86631aa22f6c47484111bbd02e6092871d06c21ed41cc846906560e7423383e9106e0c9c4058dbd101a1fe4003847503a20fc43e080b9124e18dc250805f01ba202c23a83e9106e0e643da871d024a11a41b0832b073a36f440687f9000e0c9c23381d107e21f0405c8637124e11e417984bf00062b5c3cd890f10361f34384917b094211e405181b703760ea206ec69b237d02e60b684670b3e1f9413282e305e612fc0018417010e49e48848ad728422b2c0d08293052e0a547a38d7913ea096413787b9132e270c4f38211069202e406e42e383a20c9c3f284a30956104421488531f66508425f8ac50d36442469582e305223d1c00c91410f9904260848f8487d3202c09287030f6a0e64193880d127e518a171c1cb1d62042417192cb03790f7e21f8a72824b1f941b087b507320c9c3cd880b1b7a20343fc83e907be0fac23485b3073a049423343eb8f6a0c9c1b08399226e0e7c0928bda87bf20dc3e087b50f36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16e494489890a4213b4027856f0eb1052e00a93b8825710a43d9408f92a60c9c1dd84ab0ec501460b0826b212608b2003c007002b00544da8050802b01446648014811b02f47f5808d0c362ee45d28b4b1761023660e8beb1696305200acd5b002a3dbc0284015802a103c39e82930b26002c2388469036e175c02885bd11ae0234a7c82cf02960e9c095408d836e175c028808d011e151c11384608297164c2de81b70bae014416781d904160cb423989f11d8604ae8f88466802b0a4c0db812b0296005424f8bd0829704ac24f8c40802b04ac0a580150312127c6274189865606dc18088d70312061e24f8c1c802b06dc0a5830100a200540c3828317e9005660e801517d5061e46b80510c36061c8bb81e8830f2e940468bb88297127c5f3412b80a2252c0db890102562f042dc861b174207548f8820921561a247b48a411b520c94a41884f245e12a2095c12b00a2052c61d8c13030e45dc601422b85e600640e784a6830f01445a58c3904120f720a5c05122ee0144095814b03aa0dcc46982b7030e305c60385bd089a349c52a82090d36206c96a9010830f0dcc15b8051029602e446981b7030e06245fe8b4b182a08260ea894b23e216e43c78a551ed208ac87941878dee0dcc05c88d312022f5c5ea82c50b7a1134763823115fa08220a5c0511fd645dc1b982b7036e013c05c88d300a2052c0c48bfd169618f460a414ba1ae2f5a095c051036e04ac0ea818702962ef20c3c051025607540c3814b17e1061e028917700a204ac0ea818702962fd20c3c0510256234c0db81e90602061a0f4c05103aa252c0c381e917d60ef451e88fb072107a60c482b7039b0ef4020418783aa2f4c0a5c3bd11f647c2095c1b7025605265e0861b174104ae7f5805122ee06dc3b588d302562ea45d18baf174e0cb40c4412b80a245dc09581b70ed6013c02887810c360c645838bd717fa47ac60a832d029217142e1814b14ea29fca7f89db1a6a2564832835f13da048c174414b865a1bdc3998731099a1fa485f84d509de28945c7827715120a5c11a899282932ff41968c150dee234c21889c1150629d45c7873309de133485f412b8c36304a07ec77d12761182028cd5b00a1032e2e185c5066604ac1bc837b046e08cc07e80ca8257112c224850f0a921b141694055840609b2028c051130a0732028c33b00a2127c19d873d0b26103ca7c88d1067611c42d981b70bae01542a3859f039a0a4c0c386510b7a1a7c02384bf0882279c4df88251046297432c8b9b025618c4319852d029605240028413046607a219dc1cd00aa0c1600f827e830f12344a48186839b356c24f81cd00a20734a7c8305039a11a402a8547065616cc405839b052609a425f869f08550c1624f81cd00a20734a7c840f0b6611c413f8469036e175c02a85470b261cf4468830508c224cc455878f0a0222542dd833b1b360bec40d8440885711fc2c9439b92922a4a19dc949036e027445589030a02225444c8e391e463ef45478857073507366ad81cc858b2f9c5f08bd317762f545a58bde839b25240e6880b1f7a10ac02a81b704fe09443f086d90e4a127c08d92e306762f145a58c2e839b356c0e68292849f24b435188231509073602a80b9036e127c0e682c525c609fc30b8251125a1a7c90b809d17ae304c5e08c170cfe25342dd832b1a0e093c55942c5839a127c02a80b9036e2374907843b0f524b8c30b8251125a2c1c5eb8c1317821d9c60a832b0012516c68391eb04760b144c38abb1eda15646b4808502f2161a21dc1b71c9e24b430b8692839b127c4a48055017206dc6168bc517de1b1c5ed8c110656062461887fb1f7a1b420c4c5bd04161e0437b8eb480ab073419e83b30312261402a4189887625249638ff9118901560e687690766110c19e81b700aa06243af4769839a06dc2218639861209fa23fc4610f9a1bf423f442b929206dc68490270f4634ca19dc42b25c507360e68d5b129206dc13f83bd11de3a1a0e6c1cd153e356c13f41cd839a0cec0db8769039a0cec31c8c370c2e356c60e4639867606dc18082930f6a3a3c0e683730c7230b45e28c31180237ec3c0820b0dee356c60891331d8216f43f58a8304fe11cc0a18a7513e229946178733203e435480e85e48c7306dc1808e8f11ba24b48ce869f18062c0c5df8c07269e1e044a686f7150a2ad45598d07104a208c3d68d8d147e34ac3f48d47033a19b4445819f0c711ed652d8d5b039a0cec0db82930da21da65f38bdb17aa24b400446d1a5c60c04469842b185a2f146fd8c11041616f490b8c2f0dea270453a89f107e64402215d19d0e490f4e457827f163a316c08583bd13b21b4a19dc05108d2103c39e833b039a53e219dc5b305260cec25f8a9f1ab60f4a19dc69f00a2002c0db85d70676356c3b4847086770cb42c988d108c21f347298a751a56339463b89c1121e4ef444085c50b86114419d439b88561ed41798fdf00310a4e4a4839a836f356c4a486d1036e244c14946d18da209fa255c1cf08ca12aa1e9c9f908e10e6e1cd88131b520f4c70b47b588561ece17984a88d2b52fc160439d8e160e742a086948f63097c21c851e8f5f07fc6e04309861226dc1e6479f97520eac5eb478b915e0bea23cc5d10d8611e23c4c5bd0ca2251223cc4790c8e058400c47838c362e923b8c2f90ac9) (ReplayFast.packedGroup 6 0x17445e08251182e0bec32a87810d31045e0249325009243a408b8617185e127c00a80070dea1dec30b8b0f186a09fc36492e31176076455a8abb15662f146a88c931a5631ec489903b1d9612f412894a90c5d045e00a804921d209fc30b870300ee30d45878c3703b22f1206ec82f0671012602480dd08d2058408b85d682c3254c02480b907321e943ac8289064e049c25588af283a0b841e88cbf1c561e1ca5f411787320e9c08ac04108cd012624f804881930cb419584bf153e151a024c16101ba103c23086f508e211a402481170efa175c3ac80c90fca177c39581e48193005406e816108c2103c3be85d70b721bd4238846908ea254c3ac832702821f9423380d7035607fc093854703d216f42ee86ad0dce1bbc2b8805f045a19d40e782d7044e105c25f80c509120bcc22e83e914f6045413140c5880e145c44980c50191089e003835d1b4a23b20f4c015000e11c423480d70efa175c37a847513820b146b38a4d11c617c2093c3270512254c1dd84ab024e0fa20d5c35f1a621cd2093c8af049a092472894d50709045e00380490b7203740b0840f08c21bd42388469022e13342ef85ed148a270454189f106be082c2eb82890ac200f208bc04902c20374207846108e211a408b81270bae05060d08758824f001c37a820b220222fc53a85e11381045e02480dd02c2103c230847108d2119c06b88bf0bae001c2dc86f512a61d6414487e51036410c6eb85bd09de1ab401e86130be61b9c3778cdf035622bc98d404981ba0584230840f00921df42eb877908d20cac2a3832d097e0ca445780d992a6116c3ac8289064e0eec71b818d09561e1c728404988d20cc419784710b3e1b3c06c84d104ee295c02481170c41012600a846129f2012423885ed08ea119c0938331065e338c53f8d3506c63fc420e85e4824f0cac2a388af099a0cc4194820b0782175c0b687a50eb20a243fa85ad1fb6213a024c015065e0cc42cf847109a209dc4b9810f13da17a42f684cd0656151c19684bf065216e423a87e500161fcc39685e5083e0d8c4fb89f51ad2324c3ac85d7277a0ba418a8049005209b428d81270462263494c84fd0282165a06cc01508d2222c23086f508e211d406c81e90e5e29f44b682270be107a6234847108c21bd406c80150656151c445847108ea089c2f88a53195a07a439940d9800e0054195854708ea167c06680d901ae17ac1ab835508ce1ccc8ba8a7f1596276c47687e50fe61fc409b87591a2a27ac2eb804905d107a600587e503fe082c0f485d6859f116c25f41a1864e0f3c0d042c5802a11c423a8293800e254c3ac87e506fe3e9c3568dc2851f19a49434283800e107c33580d9139d095620e820d2489089e327865b046d06de00388291485037606e8c1302c230543b38bd7044e061c00a80070b721dec60d8b070d9e24a46758ab515762acc6a880030b16324c6958c7b20762ff460b84bd036e16ec445817b0c5e065ca558beb068a22bc3d391190e2e04444a9820908b629ec1cb8ca7028e00620dbc015000e1dec60d8ceb156634ac4948abb192612f43678b07156a162c60b800317fa29141958beb115e06dc00a8007183624a43678b070ef6162c60b8d51207628fc7e8862f0d52095448641b78ba217cc0db911927f509564a98209033e1f2a113cbd7044e1e7a0bdc007083e35540bd8cbc81bb127c06e41c982b63f6c14740dd81ba31040b081c90b720a0c3bc920f0c3609545d74283802a30fc494861b175e089c6758ab51aa2000c60189531a4e075435694d5149210448ab42378d5a4b0206ec16101ba08dc3bd8781050508de00381610392037411b85b90526312437a8d270082073435694d5079e2fec2de831f17a20cac7a78d490fca206c9894293800e089c0b0892919d62ad455d8ab31b0e35444418c931a5631ec6ea903b1d96076414186f51bd625c425e815f026618bc4e68347295609045228e9709de0a2c6628a9f17790a0e2dc8bc90f4a0956026828b0a4613e466f91f0846f005400385b918aa311c3bd86f5046e249c6938041039a1ab4a6a83cf17f216f418f8bcf06563d3c77c8d48846f005400386f50ef62c8c113811711762ad455d8ab31106324c6958c7b097a08dc52285bd0b820d2435686cb17f252ac3824237802a0cb41958c0b153e2fe2113c30103fb349c145810112224c0206ec1c902c2037405c81fd02964f540038227125233ac55a8abb1566361c6a88c931a5631ec6ea903b1d9652ac30d8b21176103769ea814b01ba07f63bd864081bb001c49483730b72089c1cc876b0756254c3ac8327051207f43f2881b0dea037456b8cd11212111c34d84a5031a1ba2113c007125233ac55a8abb1566361c6a88883192634ac6ea903b1d96076430d8bb117421bd46f5897122c227341208e71051108262dc8df30de21b8ca6a41e992a60c9c1dd84ab07d20f4412686bb2625072600a8be702c21a0c5f2892903d202e45e98ceb12d2435c0e4865b0b7a00540038afb17ca384c2e941c98d5a349a01ac9530eb20c9c14487e51fb6206c1e881c9006907a60e690d683cb001c4e08a7513e20fcc39a41d9800e24a43c0820b03ca2ad46c38d511b1a220c81d8ecb0c02435409985e513fd046600380ef02322ef20dbc6ad0ba2183a0b0c1610313523c3c7809d22a609520b0c78f0a02)) (q (ReplayFast.packedGroup 6 0x394c88091cf1c420d7c25a87e9082a02c40a78faf0565055e00a802b188e1bd45e78be5241e0124a2d893d156a2aec5598d871b1a324c6958251002a2f945e78c4726fa44042ac87a902ae302c26687e5164606741958bf90b922a7c1dc83d1071a231c554854c82af0054591815720ca161a128c015000e311c37a8c55097a06dc9a28a8512163afc0d3943d0cd900ae24f802a849f2484024421b8232076a015c21b002a00ac12286c88437005401586c9124e079602481db8f1e076a000c4390c3a0002015c49f0055055e20a896e826b535478a402f88722912015c02f005600e4024412da3fe098201cc79112763ccc2808ad30072232c36140dd840a086a017c0490056172c0178135013a204202bc015000e30fc45d8ab51aa223a420e8ab31a561d5479386670cca2c4c1278157025a015ca08402f83ca012401585cb005e03743c08bc5013a28da06ec251117500be00a86b7009200ac2e5802f10622f3c9be8c0b11762ad46c38285127a42b4444944f099a261c06e80cd1fb619ec2ff4285802a22ec55a8d8d18162c8c3f280dd189a1fa40ce832b044f089c5fc41e5809200ac09ac66f03c900ae09a88bb0ef200ac0248245064e096e00a85c9242e0f2c7998ad3007251244c185fd22a61b342b685af0c46436c43c4251956a35440f4424582320122084c791251222ac417896b108a042493994d52136183a09ac135156a354402481e9800e485c49d8ad310be5124882417d80e2006209ac01500561e440248119026a218208cc79102f902be49d874915a500ae024802b188202bc08c41358b920e5208cc015187e04643bc81e9185a4ab440d89171021046600a8007187e3c9c327865503ca30b2057c015026a30fa015c02f0056205400a8c5517a2253455a8d8727fe485c627402b805e01240158119015e1de43c081e9178a4ab440d861d122e2e820f4c95303b707940ed91e100be0c947c391531c222b4a057c0070e9a176c793864f0caa02bc0f28bc4837b254c89094d4815f001c793866111762ad46c387370cbe354481d814f1452057c4f789cd026604dc5598c7b1a562aec6b48a3f1b1a082c683800f05d6221c26194ab1b8209bc05786a71e922a1208cc015005624f490b944e8057001c3f2802f0e9a01242ed82511176091455a8abb15662af46c38d511b1a35a46958c7b14da00ac0f4828d0fce1fcc3f880031fa204643888137050a2ef45df882f2956438c1c680530a2209bc12d84470aea15e43538019037a2f1432a86d70c3a1b920dec84329aa073c84d81bc850b001c3f988bb156a35447e887f102be27bc18a814f1452273409b87e7156631ec6958abb1ad2361c105800f04da3db4a55823311ca09bc21c86a7091d07a6003801511762ad46c38d8d00562acc63d8d2b0e9a4df45fc832b295607a435b8c35033a1a7c3f485590ab6123c443873284a3005409a8830848b001c1b987e5005e1d3402485db11762ad455d8ab31b0e35446c68d691a5600ac1288fd1051a1f9c3f987f10006057c0a789cd13de287c5508a29001e0a145e2869f1a8e05446b9400f84160bac18a826d048a003c37d84d50e650a164a9882f0e222efc1a2845b00a6438c3ec9295262e259429a84910581094600a81e90d6e302c113ca9f10c107a63f281db92a61e3c0f285b921e647820d5c00709ea1efc15f855e826b485c146402f805e1e440248135108e05f6144885525122b4c84d91528257074c095402f802a001c02481ab0b962f745dd894d156634ac55d8d69156a35446c38781044e2f4c5f38afb17ca1d341288f2711d2193c208817d03b61adc5ed8bd50cca3f2c2af82c9005e0bac5f08511105e111c19c8fdb02b60cdc3e8840a83b700540038be517ba253455a8d5111d210443c08f270c9e2acc63d8d2b1b0e2bec3a680490bb61b3c4a981e90de622247aa86f71bf244fc4178511088e11345ea83391d4e3ec40ed8fdb076e00640e9915684a300540038c7b1a562f4c5ee8be50e9a1f9414687e7105e0ce45ea82b7089a37e417f41ab800e00545ee8bbb0f022f940d582511e4d06ae00a800717ba2eec4a68abd14da2acc6958781044e2f4c5f38afb17ca0a343f882851aaa06ac35b8bdb09821a7c7e58177100228220d5c82f0fca254c0d54285802a094632781e5077d089e3088bdb0c3a050c5d141e982fa1cc496482c905f907963c791f1268e013c8a984ff1f0e076618f8018835716e43c7887480ef1074106907280c3001c590404980c202e4151801500ee012436494f900c202e40ec846883432a7c2334061893e0054003807708d20124238827f019211d42d98663081e53e436481ab08c21bd40ec854703d2175c3d28327061606840268101079e011473d8285048e4cc40ff91ff00c2002c42f81e5159617844fa835e83d3001c37a837504161a3a0ecc27f022e2a7c02584be8357005400386c908ea16cc3318933242e16ec005873d1f4d061e5929294826b092c0d0813482c32eb454f8c0080ef012403b80b9030e05845eb4187809201dc05c90e902c30c0408bc91304fd01de024811717ae304c0c38015000e09fc60d8c11125e2c1c03b8c150ef622ec55a8abb156635440018c931a5631ec81d88630e4a022431794ab153e2faa03bc015000e09fc60d8c11125e2c1c3c7839500ee050c90b85011156) (ReplayFast.packedGroup 6 0x1c62384bd04be272c0f88a3b189a4d148b782d51ce909d60038015188e1dec45d8ab51b0e1bd48108a4518160cac5fc83bb08b622bc0138e9b092a35bc11881132572006440d934504db22c42668d6d18c10676003801518aa00ac623877b005e1b2445d8abb19262acc69581b70dea12f455a8a3f1b1a361c61a8be5164601242ed8bcf26fa24f435b86b128aa1f942ac819d06562fe42e4827504da072498b86770a5509b600a8007164615640ce833111161a7c6a3847709662682017c24f005d079e00387f311d20b243984123800e1dec6758ab31a562aec6498ab51252016c20d94fc80b7001c6a8892910b61dec37a84bd1bd618bc18b9048805f00bc02d810d009100be4a98049034e0124015802f03ce24a4624877b189e2f9c14692d500b609b454180150092313c5f38b27051a0a243ac814104a2206c5dc84cd09ca1d5c7b3881914ea29fc15d82e118ee34d40938881199a2fec0918529065628bc7e2813684db1dec5938d870eaa000c6718805181a07fc102823517720a24093881b17f63334195852904d908d64a9823484db36345738fc5137104d645783450fea04d2128c5b905123a3401e4235894212b491141e7800e00bc14680490b92079c3bd8f271176193c55a8d8719f6480a0f3c9530092069c003802b188631245ef8b170092016c1938953005e176c0f389fd156a2b5c45d87791f0e1d640a0881b17622424485869b0d52111c6f994cd0c9e063415d8d8f07762b2c5668bf313ea1454195913f199a3f1434841e7800e4b544a986cf1aa21d542c5885f0ef2193c7c387871036213c66682e70c52001c1468d510eaa000c8198a452076217c7e883310cbe0942017c05b009204340174157802a001c6c68d870dea1dec59181f104be2a6c0878a45240e10e41028db519c500be00a802f124e00ac623805b0092079c5418c931b0e2b6c0d3815705ce0a241bb826c82af1d546c385db002a001c6268c55268a311c37a82890eb209b4661859b1ca21f940ab920311021ef40f8891e83cf0054626802b18aa4d140178927188e1dec02d8049008613bc0d3823503ce2b64200826d8b721d6401e87e5080908d600a82e7275a53543508bf883cf1dec8d7823102ae13bc0f385b90eb200f43f284cd24063d0444041e78ef61bd40f88a330247001c3ac812309e61f9453a852d0d15069e337868682af001c00a86a9121e111c228845518162fe41a288af1c6d048e3ac8dc71d8900be00a802b17ca016c02480150d9e311c3bd86f511762acc6958c551576324c0db802f021b254c10492330eb100be00a8007188e315445d8ab31a562aec64984bd156a2c8c9a28043150a242c277869b034e097c28f8f15115e2fe41958fab005d016e0158049241e055c02d81e7024624a46248bd10dea043454185c9010a206c1e88ebf07722fea086c00712522f441058c491b0e363451f80031ca62e1c8808c0d11be23843f8823506b63a54445832f06621b7c3158ff10d360432091c1e700b6055c01580490246516c55a800304723032091c15703ce016c0158049000e516c55a920f1b0e37545598d2b1576324c4a9826d0dea12f409180071aa240ec0cb81cf0d7218bc3758fd10cdd07664a983d110ea21dc2d881d884db254ca2d8ab500060ab460241e780b6079c5ea80490473254c156423592a6172c33786731be6458c35786e30031079e0ab8be70056483c5ef8ceb15662eec63d805b14b22f4c02485c903470ee4091c3d1010b254c160405b82ae00ac90786cf0092176c96a828d03ce08e44938929189e2f4454085c9041629d453f8ce518f6276c69a922700b631248958bfb1dde0cac11d8c9f1d7e068c1ad826d010a207c2a4405b800e30346248ce5225631dc59381cd17723fc4a43805b06b60d7c4e0812304e208d412e841d05d210e44f6425d8cde08da02dc3b9115e464400c831f068a116c197805b0a96488c76a81d31cfe01ba02dc05b0cde478415d825080b737cc8b186ad03a6094415d841d06c603344bd805a84a3001c099848113ba51e211cc28d25aa483ca2d8d07156a2bdc2c58bca83cf001c146802b241e2f9c5ef8be1177645144948ceb25722a140f38ab5156608e411a8d871aa21d54695920315923ecc6668f4707b618120abc015005601245f28c4726fa31540ab892704a2097460582ad8412478434087ff064a0ab4140916b07a10b161e882ac84bb00543d48bcf04ba27f452c8bf90b920ee41e882c1841248cc156c5b9298e082212ec0151646361c6c68e53220241947108559082a161a128c015000e31540ab892726fa00ac6238be5241e01249a2825118160b045418ad700864d6c8d784ef115e2a7c1188f1529aa1b6c18f80ad055a0972160c015000e09442e48c0b189a31549a28bcf188e2c8c90785db1b0e36343aa8e532202473c3f287e9099a0674194832b065e2fe422d88af153e0ee402789a10b72464485f84af0966006440482e7028e029414c839713ca181c088815f1be653340b6866f084e192c2054275802a31346238e530fd244045918c93008612c44d04251802a313462a9345188e1bd45e78b23241e0cb45a58bf9115e09444e98a832256010c80e84ef1dae17cc0278bb7217e1334a2a88bf14ea29fc09184731a6a09d421c9065050b27b418a4251865a1bd46c38d8d2042))) (q (q (ReplayFast.packedGroup 6 0x2d44168fc7056507ee3bd81fb08b20de4696823d016a10e415981c9033a12bc17141fb8f5228c437a807f105a500c3ab415188b622bca50811307a205420f1c32b17f6187454f8bb882bb001c3f886651e4d038e003877b11762ad400186f51b0e35440f3802b1baa2acc6958abb192628fc6c6802f0092176c6f584bd12e2038c4318061029e057c02e816502661a947e5899b139628c44f28a3b121a328414e819f02ba04ec0cb90f50482500c74b4197800e170c32a85310c6904ee4458987027614320aec007009200bc3bd88bb00562ad46c38dd50dea35440f380031bd62acc6958abb192612f44b880e310c601843528fcb121a1724223814f1462272c5228329021e12bc0bd815d04ca078c74b84ef1b8e480c14681fb12320ada0aec007065201242e4890d088e05740cb81fb839250340cec6770ffa14aa0cbc28d1a0e28720bdc0070caa28420aec329056e1b4c85c40e3800e1dec45d8abb19262acc6958971156a37ac00186f51b0e35440f38c7b1b1a176c2c58c0118621724071817b148a01840af8133032e52ac4f283d117de0a740b0845b02762f140a8c3bb08da009c13680188277082c4c79101290e12d413b40e3800e1dec45d8ab50006300437a8d871aa2079c5598d2b1576324c6b4832b17de038c20f8fd11aaa0724327854d08f1038e1958bef115e000c600845b065225c46f5877b00c2053c0af8197021e27bc1e884af062a212408894a1072e173c5e2400f802a001c02180010ef61bd401786c911762ad46c38d5103ce00ac6ea8abd14da2acc63d8d2b1576324c51f80490bb62f9c5ed8deb097a25c4071888b001e2b043338bd51b1e217c475841102e205dc09681c9252a2f4c6fc826f036204ec4e28a2721ea09941078f0e829b150c34d864c82772f4c4458bbb128208ec1be84b9016a171a096c0070cce1a7c2e186350dae169429840e3802a001c0178bdb17ce00043bd802b0d9222ec55a8d871baa2acc6a886f50086012452283290b92003c560866717aa217c4758411128a01660e4840904c20bcc36180458a821932007c015000e2f6c5f3877b0dea1b2445d8ab51b0e35440f38ab31a562aec64980610d4a3f245428bd52632001c00a8deb17b61dec030855f1f9635545e9864f077e11e40e4854c80030054021802f0d9200ac0248c4900022ad41c18ceb28b60f3c3bc832701c639a2000c007001e01242ed802b005e2f7c58b8c2f1aa2363449588632076053c4cd80590ef2483c193800115b225a41c1861d122639ec28687af17e5000600380490bb600ac0178bdf185e003c02c920f064e1de40018c0511160004173880101de2fcc022913f18fa0e0a077c3bb08b61e2c27c80268003001c02485db005600bc5ef8d5120762c5c617892b10c605940078d8d029e01643bc920f064e000487a8003180a1e040998a3513ba04dc54e8a1b13921d5412182990276310c0a881c90a2203bc2238457070627cc1b98cc11cf601146f8812c8277001c44387e70f8a12ec1f540ef800e2acc63d8b17026e053202cc007000630146758ab31a5631ec02c80ef17e62a7c4374059800e354481d8b171256218c09b8a9d19d62acc6958d87110e01640a887e71716154c3b24059800e354481d8b171256218c0b28a3f000604dc54e8133134e04ec87a89c9029e266c02c824319d62acc63d8d2b029b286c4cf888b02ba144422b837d016a187407f413b800e33ac5598d2b0d3e128c1fd85c50caa2004415858121b2053202cc88b0592261a007c0490bb600ac0178bdf0b9230bc0078779241e0c9c02c8ab5070602c648983cf020233040268045048e04ea02cc0070bb61724007920f162e35446c680031256218c81d8c05029e02c4522871f0e42239c5b1835e801f001c58b8ceb156a2acc6a880031a5631ec49588632076301409b8133029e2a740078bc900b202c452286f325aa1bdc26181c902a2055c34d86a30c9a333c29d80ef262e2fca0abc007150a4f3c40d80ab0a861f8c32682af0d8502c658b832b021e2fcc25783bb08b6009a02cc0071a561a7c1fd865502a2123a007c00719d62ad46a8892b2076218c0a78a29026e27ac4e4897502662acc6958abb1ad236346c3820b001e0ba46e0832b148a130c067802880870054003802f0d9200ac02485db17ca311c61a8c550ef61bd445d8ab515762acc6c38d8d0eaa324c6958c7b097a06dc0ce85c904ea222c90381fb07b2055c1138bf91bf206c40f8808321ea28ec4f2829900861ea40e48059240612d42e380b1016a32f46968411088e219420580ab055e150c361864c80b3001c3bd88bb156634ac37a8abb192612f40db8c7b111637e40f88a9b0362285c4ce8ab51b0e363490387f700b2108c1ae82c98c3a1432021c015000e31546269345008612e473042278776116c4578e9b1ade32fc361811323d9055e00380150ef622ec55a8abb19262acc69581b70dea12f461a916f02ae3f2c11341fb802a001c623877b11762ad46c38d8d0b9209d444592071576324c5598d2b036e1bd425e8c7b141a30d46058fc90362020c4d689e505922fe49c7884116863a846a3823d03f50b2600a8007188e1dec45d8ab31a561bd455d8c93097a06dc61a8fc903622ad42e4827504ca1d542ed837305821ea40ab90f505ee13bc76b886082af170c0ab42c1802a) (ReplayFast.packedGroup 6 0x103c022921708c1071e511848f033e071a038c71111564a5433c87771006210c93982f300e1001e003870e827f001c09f43e5800e0f921bfc00706fd0036003800c883f001c2644195800e06521acc007088104160038358802b00540824415802a188a209c0150d2d101600a89a887e7005443042ab800e0aaa189c00706250fae0038a3887b7001c6a44311800e0c421e0c0070ba50efe00a875c876f001c434439b800e1d121cbc00710bd0e560038f268723001c89f4385800e52aa019c01500650e0e00384bc8113001c044437b800e36c21bac00721010d8e0038ec686bf005439c435d800e292a1abc0071aa90d56003880086a70054a314347802a515219dc007139d0ce60039426866f001c75c4329800e4f3a18cc0150d610c5600a93448617005446442ff802a1b2217ec01526b50bee00a86b685eb005449b42eb802a4e3a174c007274d0b9e00a92ba85c7005431b42db802a20c216ac0071f4d0b2e0038aee8593001c6fc419b800e066a154c00720750a660038ab884eb005486d426d800e35e2123c0071c29090e00389e68483001c4e0423f800e2912113c0071f95084600a8b2283f7001c48441e3800e242a0e3c0070c65070600a8c4c8367001c48741a1800e24320cec01517f1066600a8474832f00545f2417f802a2eda0bdc015183505be00a8c4682cb005461a4157802a31520a8c0150889053600a8818828b005461f413b800e239a092c0070f7d035600387bc816f001c47440b1800e23b2041c015179d01de00a8c0a808b005400385c90d9253e42d9846908ea167c3a686f5008a002c2c987cd15ea01dc0418acb159a2b142008ea90a2a34ac5c58731199a509c0db81251211020e9568af50dea24ac6c788630c9e057c09b89e501061a6c35186a50c8a09bc29293ef199a0bd482e8a908107001c65092d715ae0bbc89c4077800e1bd41968003082e072c5618a8315ae491425e8e75036e3f241028954808b001c00a94f90dea1b242d9846908ea176c3d4808307b200dc34f804524ca3e0c9568a6915ae2b2c5628ad1104e20a4486840100ee1cc4397820501aa02c405b40d5802a001c23a8f83158a288c2cf854f099e195c32985c5033e001205bc015000e11d42cf814f026e10e41378fcb02f5011600380150b6653e41ec87a90dea1b2423a859f0fe201145658ac5159e2b447548d2b14da12f40db80ab016302c412c8a57002a001c34f84750caa0c4c36b81c50c3d02c600a800708ea107c32a81c1028a3f2c0bf854701aa0682055c0070d3e34ac4868a230fe21fcc32a805d005e28ec1378fcb033e065c5084045800e005423a87f10fe616cc32a83d929f21b242cf886311d600bc0038165135a053c34f86f5008a29a45418ad7097a06dc4868403033209ba022c00714521bd46c380452102291426a94ad0871011651f8d8d1b0e02dc1aa8353165a468a01bc5c9006e072417986bf0089020e00a80070dea11a423a859f097e0cb4001841715062b5c25e81b71f92097c041826f1336279405580b111d21c8c9228acb158a44a44f38a0b1ec205bc28640b1800e105c19687f3005e218c3338ac5139e36c4505816f18fd02ae00a800708ea11a425f84170b3e00ac01788e90e46491456580cf041a10040d9402f8fe6259a015c007082e0cb433380d5139d000624f8015015600bc4a98001187e3104494802b18722f74589804901624c3496a8c3b051a038c3bc920f05121d640a085b91986436c1fc810f15ae3a8465084470d361dd46f994cd24221a0402f82d70189043e003828d1aa21d547e8885f14e21ef432f814f0a5a18a40878a4481c7001c4948ceb150a3c9c55a862527c102c6017802b009202c4086920e816300540178953000230fc6208bdd009233ac55a8003055a300a055c02f00af09740244037833a0724911851708120aa46f8806f0a8619ec01b402f800230b40158049005e1de4907881100870c9c058402f802a001c0008c3f188224a40158c3917ba2c4c6758ab515662af46a88d2b14da218c044802f09461a7c32a8f8312b645bc414873f0aaa1b5c30e82da805f00540038001188230fc494802b187233ac5598d2b01122f7455a8003180631ec02485c91626015c0ce81c90086488c4328bf1285e00bc2a88df90de61bfc380826f05a602ac0a6815680af00540038c3f188224a49868c3b051a2a143528056808706740e49316805f00540008c3f19d62ad46a88929005630e45ee80490bb62fc4a17802f083a3ecc1658f6c805f001c00a8c3f19d62ad45228929156634ac044855118f637e40d890f504b226cc13789c5133235444318abd14da2aec6498d691b1a50442a4866503ea1554017821105923702017c907047609cc36b837d023e071a007c32b0dea053c0af843913ca081435e4001893e005401786c9005601240218001001e038c61b877b11762ad40018c0d1b0e37545598c7b1576324c6b485c903c604ec0fd8bd1041e2fec22d88af068a054471b8c4f0462208495c420f9f9a08fc3c641fb8dea082c895413b800e1bd43bd88bb156a29146c38d5103ce218c0ae815f1542287c4f2814f145204cc00185db0276399c7b3413b800e1bd43bd88bb156a29142e4899b181a2acc63d8abb192636346c385db0f520a7409d8bd102a22fec0fd844705e60de46968575047a)) (q (ReplayFast.packedGroup 6 0xa2440d81990006105c2268ad703661a6c6f9825d021a193c31685928057003c3ac87e50512206c1938001081e1bd4234819900920eec04384ab097e0f441968003082e164c56b802b0c9e19bc0c6862d088e06ca015c001033211a4024800f010e12fc0018ad705120eec19384ab07a200ac2c940578002066423494f9000e118403d8547023a12fc0078049081e1df42eb86f50b3e254c14487590282206c086859300ae330c13a810f15ae07ec750869b088e0424a668681018901ee00780490002001c20784610efa175c3bc94f908d201ec25f8087868a254c3ac83270776116c06c809706a501ee2dc819900062b5c4a982890eb20eec40d81fb03c61a6c223818d0dcd01c67538556800f001c493807b009201c4007407b800253e40078469081e06640248461010e002c2c987cd00f6175c10593ff14ea29fc6728c771a6a39d45c78ead067233b411884ef0a8e0a4425f845b0b92316c4578f1529aa1b6c05680dc80f70004a7c80870f9a164c0058461000e01ec493800f08d2012406884bf046a04142a3832b014a47843408685064e16e414487590f4a330c42680c5088e0bcc65a86b50462122414340c585ae109ca3b86dd018902960078d0d05e6003c0248235000211a40828547065617241938593081e066408494d50d72046437880a503a603bc09a923b029904d616b93e3026a102a077c0ef009104662db9438814b08d4082810929aa1bc405281470232037209ac1671be10466193841109260fa40ff8ebd0ec9042668686eb0dce074c0e785b70032488c03782a10189041609a845b0336140c3ba40fd846a172419382890eb21e946f9878729aa0bcc18380dd01df182491140dd8a4e102a068c049001e000420786f508d20664001841715062b5c128802b099a193c7af8c63016100ae6f985b905121e9434d94d507f238c4186802a810f0004a7c8007001e11a40248087124e034415684be81a317242eb840f08c21bd40cc8417114e068c2a340c3812a20cc4b2408780920434007407b80ae003a029c45b1db9001e00094f900a601240008469001e103c0cc800b04aa1cf44a9800700e3076c0248119001d001e2ed84690b3e1b3c0cc85930b162b5c541800b08c209743e68ea11cea0e0c5c781b7194213bc34d86a906da3c5412f89df115e151c195844d1f560bbc21c800680a70004a7c80530092003c000846904ba103c06e87a90b9206642cf841700e24914230820b0212175a038c6f5065a000c20b808715062b5c9228acb158a0e0c0db820d040a10041218a0b00f64b2407740538092003c2e4800108d2103c0cc859f0fca254c12e80c324260424388882f0bae034425f90e3089e014c75394d512ca01c48f084970dd503461058003149e03444e98ad70cc21f3c0f1826d005e1aa4176826e8187012400780010332103c12e87f10fe61ea423484610dea030c11c84690332167c25f863f065a293c5658ac5040a090c50580ef8b86107a061c40f08c206643f887f30b3e198401780c301bb08e425f40c38dea000c5418ad7070606dc18b826f01571aa43e7407b865a0b5421c82c313c20ba2007c49f001d0176154892b10c604da022c2ff29f211a40cc807b05f6092c2a3400f85fe0004a7c85b308d2103c0cc8049008a1de4007846100ba02ac25f80dd0bae082c07e87150e264a445698501015e151c84d80c32492193c195867908220dea06ec0010092103c022800f08c21de4193803984b600e2055c00108d2103c0cc8049010e2b2c4fa8b3f0bae092c2a391ef0071017690b800a801f1de417f94f90b6611a40cc85db0e9a1bd43be85d70086003c00585930f9a02ac95683d900ba2b2c5668ac5080214546958339199a02246508ea119ba1a9439a820d01b901761ec81990b3e0aa4495886302be017409b89e5146603bc56c8ad71d521d5419c8ccd05de36042be84b709e503be0448ca11d421a94077826f08a6151a007c4670efa175c37a877908d206642cf87a9001e02ac1ec80370d3e3e0c95692651596209c414875113fa2b5c4fa81a1088e033c2a3832b05920df412f826f01f604144ef8205132a0d6c15f829c819f066c3ba85af07f102ae233877d0bae0c9c37a84690332167c25f8723065a000c04380cf15ae2b2c0448fc913ea090c67681ff040a04742a383bb07d20934055869f0b860d5400240ab8bb607bc36184af0155047600189fd03961d4442040ab915e1dd48b894be810306640018ad70f9e01ec223802b8eea151a007c7a90efa175c0cc859f0e5200ac25f8037001e2b2c56289f51a563fc4055400f8d3e066432a859f005612fc3f887f30dea218c3c9802f0822108c75980ab15ae2b74536811d0aea02040cd85470656003c121419b868a22bca5087f527f904762cf81990caa1a7c03f840304de1b5c0df811d11b61a342a3407f80fe070c20186d6815700bc34f86550fe21fcc0448355080602ac1378a670335108e5358ad901120d54201826f0337066c36b402b8fe21fcc001802b15ae00bc0448fc9062e09bc41481e2808b0bfc00094f90b66103c024804508c2108c00585930e7a0004234840f033201242188acb158a10047598d2b27fe1d947af85d7040a092c2a3832b0592090425a80390d3e4ab42e2835510460012218c001081e06640248d8f0c9e02ba211c0010092) (ReplayFast.packedGroup 6 0x37c09c40018002000c3c2800501b21ae40c4807c802f11bc00b407d8b72140403e926e81b30fdc00040d79bba07ea064c7e50729021e35c81cf12a60f2437594c522d5000e00280010006021c02fc0210f32254c059805f0192013c02080ad2446124499940c9816608843cc85b912a61484a5284fd0826006418f812a815b254c69381d522ae535202fc0b30442254c09483270512104c0e994830255000e00180050043073c4a982c68007000c25f8001000a021c2348199082e0cb423094f90f320884238865b0012164c00587cd08561bf43164003800a000411080c90c9e021c0018c4917ce303460e85bd02ae105c1108c1d0f32254c0048c4f0dfa258c23980d7158a2ee40588d270fca02b4a6a4003800a00040438003032e01dc110817b0b7a0cb40b7879900120c540e088f115062ad456b8021116607040b7861b171e05fc27781cd05160bf2010c8bb0c3613d43bf80d902fd000e00280c90c9e021c0018bdf000208845eb85bd17aa2bec49487990c9e254c0048be10dfa00843bf8bbb02520c9c3ac82930826017c15b81d31e6d00864948ceb072a0d5c55d8ab30836324c69593570d55000e4948021082e293c1ab81ff00062b5c49480010442037432e8d27039a1a6c81a40dd92521dfc08e80d901ba049c0a440dd8f062faa06cc1cd00820f3c5de4021800208845fe8c050f3200240108ceb0c361dfc5d381fd177d00864948ab50042354464287588193001400080b38b72254c8b186e703a653546de80ad863e0c72050c9530cea10a40ee8152812f05ec5e08c170efe025c675409d8e161fe40e4834d05e603644f983d10bb219cc338839d045902564a987990b721fe4004831d039e1acc192822d0dd9021e002800f0001008655a8abb1566000c6498d2b180a2efc1888c06801f254c3568df3001e19d46de400f92a61ab46f9831d064a08b2004c7f903b1001604e8009004211c42de85b329f21a7c0cc865508d2003c17f8001010e02542c9800b014247a495692650cae0cbc1988ac51046209456b852d000a288c0d0819f0531021e004802108e202742d994f908d2000400782ff010e1f742a3832b01421fe413440a18b7a1a7c0cc859300164ab41bf87b70cad021e2de94f90d3e066432a84690e9a12fc31f84171146447c562835f038e1eac1938469033200043c284bf0e46293c06b81ff1cf6119a014c81b2559002600782ff0002021c014800918020084384827f1f8614046ed91310236454c911889921ee36f2014c001015a00a2043c0a10042021a056c71b00010286007800100420274971827f1f86046c40d87e525590276007802104fe174404e409582aa2ba485d402984fe2154050402180021c6c007c2ff0002003c010800901ba11a4a7c84bf08e216cc2cf81990c3209fc0648a9f0f3200a456b8d51015a002c8f440298a8e1e640cc86630bae11842cf8089044e00a42c9800b0f9a038437e91e908a60b5456585bf0b823aa40984029844e022411d82830cc602b44e989fd193e3bec2298259036225cc4f489a3005203fc59d90470b8202cc19d8411083a0254099869f0c1a07ec3a78242815b1ea4331871d1aa228fc3c98411012a16f434f8182812b174404a80ad063e1b0a06ec00f25c60bfc0108009001e03bc07e8c2f17b62f143bf88bb15762acc6b48c931a5631ec6178bc50efe059430d816117de47d42a88385040e0d7406e40fd85fe003c01080090c2e03ba079c311174103be5eb8c1517fa2f043bf88bb15762acc6b48d2b18f630440448bc10efe05ec13f861d153e2fac96c8551070a081c06ec2590a922daa010c00f0042000204ac7f90e16174404a841124460dec29581ff0ada1d2a04ac5d1039202b443286bf0d8625f4179883527910086193879b04fe0f3c0808e7b009a045c0f58263012a0084273898081b307244f987db0fb20a540e882af0a8210a40be40d18ba222bca50819b019a1dd43ea92230a7a140c27084ca819b116c54f8186815b072432685430a8237c416f40a5862e3a82043c61702f5003e00782ff0002062c00480a5097d00ae2e4879b0e161fe42d182f109c613ac04089250d361a7c33d8158801f003c000808700560bd2043c2ff001e0024000808700560c62052c02b0001021e000802b010d025e55d8ab3192634ac188402b8b9213a43cc90ff005625748f98b5f07aa03cc44b84fd09ae1d1a043cc05177e1dfc45d8abb1566324c695831120f6301a007c00f00021f5c4234057915e1724274821707de43fc02b80f309fa52fa007c00f00021e6c0b284e9005601ee30e817e805717244e8400f8002003c0158ac7292e1f5c3cd895d1a360fbc87f84350e1a36f43139055045e183c0ef806f05e619dc40b86cc80573cbca4b87d705fe00ac20b88fc801f0004013800e80af1e6c2fe8b5f1b7a189c39d8742804f0d1422d83bb0f3622bc2e48a9f004e3a6c65f857b09c63f5c6de84291ee22adc205400f85fe003c19684170b9200ae2ae943f019a193c19d400f9802085c85c40079d4232842c88e7480030004127800e800300040078049048a254c0ed4001800e1de400094f9001e103c02484610dea1df42eb85b900ae249c1448759028200ac2a3807b097e0434661827501fa478416b805f0d020fe40628df105e629ec3ce840c80f711a419587590fca)))) (q (q (q (ReplayFast.packedGroup 6 0x191a01ec04b05fe00f402d804328b6483c55a8abb15662af44b48d871aa228fc6498d2b14da37540488057180a2fa46068bbf1802300c2f38deb1d5a2e1c11383e70caa1a7c317817702e201ea048d20f05fe516c55a8d871baa2acc63d8abb1926354404880a518922fec61b8ad517a224d437a833302ba2b045c38ebf193e04dc2c2850e814b483c17f945b156a361c6ea8ab318f634ac55d8c93014a30e45e38a5917e102966a882ff10b602946178bf3007e05745608fc906660e443518752814b354442d8061178a29645f740918002483c17f945b156a361c6ea8ab31a562aec6498c0517d230345df8c011806465411d8b87044e022495c862f103605b43338fdb06ae07442089165258e42e202dc2ff02de01dc0ab814502ca0674175877b11762ad45598d2b18f6078c7e4861d0555010e01e85c900b6024402b8779008605a202bc2ff11762acc6958057188230b45f8844d1a8d015e17f88bb156a361c6ea8ab318f634ac55d8c931aa2015c20c841b014a31245fd8c370dea0ccc0ae83fb041e08fc0a7815f08722a841d140a585fe048c617869f007d0246000803d0ee2023e33b857680b7012c17f8c0516062fa46068c0118061bd43bd88bb02ba2ad455d8ab3157a25a46c38d51147e324c6958a6d03ce0e0c113862f02da199c1ab83971b1e10440bb81711fb6016c34f807b825a0f0202dc001078a0ea402d88932856159429d934080b700041e283a9064e226c78b916512fa150c9a083e8807b0bfc01e816f02ae05140b286f50ef622ec55d8ab3192634ac0db805b00ba01ea040c00105fe1dec45d8ab31a560cf495c81e30462111c1c7405b82ae01dc45d8ab31a563f2455d8c93156a1d541b98265058200041da88bb156634ac0ab88af067a15947fc87f500b6128c6a3881b088e3f6c297877480b719dc3618002807b00f417f945b156a2acc6958abb192622bc2e4805b01010176000830925d1016e000920f1b0e37546a8833d05fe0ecc02e828d25aa0e5c02d80b7187231046168c3b083610641c1866501490176000833d00b90206000833d180a30345df8311180e017688e8f0501164d9a02dc0011aa2361c17f919f1886313c61881e700c1015e17f88bb06ae2ad455d8ab30caa19846498d2b185e2c3c61b805b185900f600088af067a159407e804d09ca53cc78a81130d9a163c01e404d800222bc19e87f501fa1b0c78a404b86a20002024c2a5081501162e886ad045a000c1eb403188a202aa015cf830276196c6084027915e03f42f9401b8ba21ab458e40038ba20eba000c02b004e000405c808f0036000c9f38a0308d1000e00080b9004e00ac047895300060792015c0010172009c053802b0002009c05c824b003611a41d38467115a0e640188785008a12fc1a280bb249a233441c880f020501160158001004e02e4125846929f20bfc02540318056000401380b90496006c23483a708ce0dcc02485e3008a2a7c25f402b893e000401380b904960c043b582fb1601009e0138001054602e2013c027009a11a400080b90732010423383a70bae00ac2348001073202e40208467074e00c42eb404d804e000405c839900821dac0158001073202e4020876b006301242dc810d0eb203f4093803d0ade0b840a6402b8b721d6407e81270e8200f2013c00101720e6402b8469009a020423383a70bae0c9c02e85d500560d1401383d28057015ca7c85b305fe013404080310d3e066432a84690002119c1d385d71096105c1af87cd0c3200ac238403180020e6405c846908ce0e9c2eb832700ba17542d98199115e0344425818b08e2198c01881ff07d2093436180fd0c2a29bc0898111003214f4002408180ae11a400080b929f20bfc54f84bf1226012a026c0570b6653e423482ff000202e4024804d08ce0e9c2eb80910d3e020445787a501fa0fe4a798f150b5e033a040c77501020b3a048c4690002119c1d385d7017222bc07e8f150d861fd43b080e70cf61732026c8af0732042c36a8ed70b3203b43668091035e06ec09e804d1cb103b636a86c302160bfc4578a9f07fa12fa02ec2492895015e02e80ed00ae09fa068c45b01a103f627c84fd297e1dd202bc0010ed6015c05c40ed81da03f46e98bda81fb000405c89130601017602480ed108e0174000804901da1dac17f80b9115e0e641d58baf17722eb45d8869f0ef603f41a2801708b6066c24a877504624b5c5d9871707a214fc7dd8429019903f61d5817f175a2ee43b585c905fe02e4457884b080a228c56b844722de1dd45d984f909b622c4a79860b019f044c366405d809203b402e8fa280c335445608fc900c1017602480ed00020bfc1d58baf17722eb45d880010ed6176c05c87a500ba116c067405d8ef61bd41d58af302fe4f9c05c8373109610141968a8315ae25c40448fc904be09bc0d88a3100ba2b2c12190f528060bda076c001017222bc1cc810b0daa2a7c23e8ed70b3252fc0ba876101da03f4361894f0032105419382e71d6103f617f80b9165e0ff41808bd481df195460840e1809e1e6487f84e91a36064429185b50829037e3cc89d681bb05ec06cc61702c9001627c8fe28003127c000400392a607541de8a3d0006024c23281070956129c09c8325031e02ec0a84003915a1e14384915300321dbc36085b104ae141443a81031b7a) (ReplayFast.packedGroup 6 0xecc00d8a630842031c3cb8905044a08b48d888c11e5214dc32440b58a864752055c001248201bc112839f00010216000805b060a019e00085d1067a0f4a002c001076622bc16685d10f32019c8c5804f018e108448287d509ba13e40028ddb0e86147429e924110da09e202dc00300b6021404dc0010b9247dc935806d118210dc11289531b7a0c940dc82e522ca419c991829f1e3622f4a6a8cdb0bea343468b9224810b000400180df059a0382039c001059a172419e83b31ff223046de84eb1455016e494805b000501ae000833d07663fe48c588c1120a19dc07b40639ff2230433b89fa80c34cec000405b800213a468d90ff011e22f432780c880ab0004600861d1c862e9a01ac0630001001e335841b0f25000e0018007006a05ec000861b003e05fa01ec001078a1ab400f8df30eb203041164035806a001c0018929183a000430d801f177100d601a8007000605bc03b8157028a016c0bd819d0dea1dec367833311762ad4559823f0b7a00f201ac007000600d460980010c36007c5d7403d889a0ccc6958c7b007a2dca01ac0610d9e001c0018035189230745938c0d17f61bd43bd8055066622ec55a823f0b7a01ca01ac007000600d40008c150c36007c5d8403d872209b401e403580c201ac367877b19d62ad46c38dd51bd6048c039803480d7001c001806a81030004356895303aa0f1c1f886ea80e70004356828d12a616e401082090dde009c24e83f080d700045fe861b003e2e9a030c001000e000c182403d8592147a003c007000605ec01e8001076601040a54007807a000c0038c1300020ecc02083dc800f000c01e806b0002000c01e83b3000e24a4030406b982a00041d980410c81001e00083b3007a000c0038061983a01049ea40558dea1dec45d8ab51b0e134c1ca865b0069009e3f2828d07a221ea003c77b11762ad46c38dd5007a1b3c0018deb000e009c09180550069015e00085d1115e0ee412985f280ab000414683b312a60fc4104402780020ecc4578bbf00821084063804f022607fc88084cd04a642fa003c77b11762ad46c38dd5007a001c0918026806b1dec45d8ab51b0e1bd46a881e715660e5405b92030836227c268813305ba0652003cab31a561bd455d8c930ef60e0c1b98007006a301a01ec00301ba000c993800325c600f490782ff28b62ad46c38dd515662aec64980030e4a4ed417f8d5110b634ac6c388af1bd61bd404080610246206c5328c1100aa1f947ed920305ba05b426881950265015600083b305fe22bc19e81d1120a1c643ec87db0a8207cca5f838e807b045c001c03d00d6483c001816f00ee055c0a280830dea00fc0ce8a59169628040e08c931d7e010e40d8084807f254c01f4003800201ac907803d0b9247dc0018927125201ec0978c49164e30346208bd117721bd401f8bfb066608ec03282bb00aa24d475f80430b0a29d453f8c7b0482276c1be811f0195015611d86f515062a2411f89db1e9a0df408f827304e2080c21c8c9f15f20a12021c00117f6312462086f5025e013c5e889351d7e13bc40d90bf010a13347b3403f800217248fb83b9007e52fc23186b51a1a47b42b3868104324bfa01fc00114c60ecc45785c923ee11aca5d806d0c12159c0a394d4800701ac90788bb156a2aec5598d871ad2324c63d8dd50086000c6248bfb181a31045e8893506661bd411d8b87193e083c1be8ebf047e112c2c284b9016a152412f80550565000e021806b241e22ec55a8d871baa2acc63d8d2b007a000c055803101362f245f9803f07d60ccc27a884116861a9c1c88545046603ec1378b9705a5000e0008ab31a562ad46c3920f0b9219bc3568f2b0bee133405580570006191c039806304264c4410c82a70e32444a055c0210171010e035920f11762ad401e8043000231042e483b9067a47dc1d98953233e02ac6274043800200f402185c907720cf4035920f11762ad48fb83b3017202ec61c919f12a602ac62140bb8002483c45d8ab31a562ad46c38dd50b9247dc091895314c602ec22394bf19a21ad440d92e7087a1bba05dc001076652ec0368064817300045598d2b1576324c2e491f7180a2efc4a98311180e02ae7ed82c48087172433780431e5501ae000803d0b9247dc053806b02de055c05c8927078a0c9c05284f1015502e60a286f50ef601dc10886cf11762ad455d8ab3192634ac63d9357070602440ce833316e62104164823f047a1ec2048c4f1000101ae000803d0b9247dc053806b0122249c1e28327014a02ae9b083e90042028a053c001043e08548f084c4814b000419383c50b922c140d28dcf0b6e1a043048367039e34349898e5107d1024600085c9007a47dc048877900ca16e403683f9078502462e4803d0122312462080a50001024645d8ab51b0e37545598c7b1a5601ac2e4803d014e0244055809b8062048c2f38bf124220ccc226884105560dd404d40ab800234ac2e491f717e600fc1e2895311e61a6c2b38893086e1a72035c03d012200041da85c9077222bc19e87f50aca535400c868100d63c542d485030dd20f7a053c001180a303460189290ef6029645d8327156a354405285f70c9e47841ca8397086e1f941408512814b1dec45d8ab51b0e133448d92028123097401e407b924e069a02bc28d25aa4e4c39792e709e9010e35683b92622)) (q (ReplayFast.packedGroup 6 0x10bc00041119ff20002087ce25000104364c880008213372c000410787660002078c0f1000103ae075800082070cf4000410186d2000207fc04b076103f61b7800081ef0dac00040ed867e0002074c42d0001034e212800081a3088c0004093878a0002048c3c7000101e666a800080c71ab42c14059800208541a5401f8002000c54f801e807300042e88425067e0162001c49f000500b65e083ad1751007600087950a02317401983cb25d652442b24013800200b419380d30f220d0c3d0828d002649042b283c31d2206b444984fb113a136c42e87730a3a0ae413d83231d160dc2009c00101d216d4272887910364ab433b80788007000400e800300c6004c03e8038808320e42d588788073000400e801301a60c9c3c88039060900b66948000803b004c0018399005a000419e8041007e092c04880931072142435a801d1c6a17547b280d0805b004c0018399012a024441c802c8123000419e86948063020c1d6817e802700c4001801302fe0eb404183a5033a03b404880ef8c3605ea076c03107e6004e0188001162a0c2c000801300ba007a073c00114c6254c0ea8a3d01ca1bb4338822d24820c9410040e58d5e163206ecbb1074a2fca01ec00124822c142899361061a345a018c001000600f4031803d0062000c1cc803f00ae02e406bc001039a013c01f802104a642fc06b80150ada4904209830f04cd035e000802104a6073402790bf115e254c6f98d0d29aa52fc1a794bb09b22412051cbd1075a2ee201ec0010062000c1cc82cd01ba00f40728fb71252008c05180a58cb60c9c4a985b9051200843ac80271036035ca0c869b088e06346f940a397d60e945d4402380020c9c4a985c923ee029c05283e926c24cc40518023039e0f241e140e5800207549808a9901ca06ec23d92410b6e53dc70c403d81ba00c412e89530079039600081931531037600083270062254c0018399067a00fc06cc1cd115e12ac3fa80550002169c53d40af94420fa2042c001253a01a4055405b97de0e945d64055800222bc9fe88908063000402a80030062016c031c01f1fed016e00083050006000419385c905fe0e6400f87a51f6e00cc2b2808f0b6a139430483f910f2339c2fe881b0c9e0f7c2088e3f00b63bb2019c2f9000100c602a80af00621e6403180848063000400180dd0732036419e88b905fe00cc408827f1ff22ec45dc8af3175a2e8437a86550d3e00c453a8ac5170e0e5c56083e7125604cc09b814f082228b421194eb1d5207fc69282bd0e6610e4266824319ce0f8433e8415103617ba018c69f0caa1bd46958ce5144625c42f380311a8e07c412f83e51466090415e843881bb0eb430e8bc48067000419e82ff00060e6402e83cd02d6042c6f0830924b24b8c1e984470b2a16741b4869b24721044019942081b30004457833d0ba20f4c721808f1ff2490497f806f05b209e4058c6bf22e102be000833d0f4a03f408b85650b6a139428c405580aa1c9203ec18900f9000e00080af01ba05ec00180d90162007c03e40dd80060374070c9530435037600080af0006025400f83f281a700043c287090e0d01de330807681a300041d9833d11560e4c6a1861508ca412a067c001115a3b8a065c65b01dd032673e8000818f00042e888ab105e1c440638f171562210c28385430f220c0c63540c791f20002059c341000102be00080af0006254c10d80b3003e02f203ec78f004201f421994d4816702bc3088002815f127c0008003015e0c14058c001028602f2057c2ff000602a604a809f8002007c38d88ab1276485c2e489b1015e07a404f86f3051a17f42b68acb099a4c8c20081ff0e6a204203ac00102861e3c19e83b3119a22b438d80751d2253ac054822905b209e204ad291127502360098000810b01ac13f40638002018c00f4077883602c2001c49f0005006e00087f90e1607448b2889b0bb208740fc40058ef201aa001c001000a055c03b816f00060b34041801b01ba02140ce8b4b00120702042c0050006006c05c80dc8037000c04d8001000a000c16680830036055c03b816f05fe059434f8085033a296475b8b72810b01cc001401b800200140ab807702de000c1668083010a0c2c00d819d169602540e0401b8006001403b808500360c2a030c5d10e160182042c00102de0b340418157005606745a5907b038100160008005181a000c166808501664b8c5e88001162a002404640b3800a021400180b925c50216002800301be026c9ce40798ae6131c2ff406380f20002015c00107660cf42e58062800b0004002802b0ef2000c166806b010a007c02780c7016616e400494a50a46032420984dd0e8206448b29322818f0c140004085800200ac3bc8003059a01ac05c80e4800b000401587790006003c002830500d700047f2895c800b000400782cd00d6001202dc69f17dd00ae000808500b633ac5598c7b156a35444948003059a00ac05c80bb009e031c8dd80090fca03264a987990b720c741f68521063e0dda063cc15036a490a004c7990042002205dc0d3000102e600082cd067a22bc1d980410f2e10842ea829a8057000455a8d51060a00041668929067a0ecc01586931492104431c836880570004494802b0fca0b3413f800107660cf40b58de1061220cc2418368810b021400780028037000416686ad115e) (ReplayFast.packedGroup 6 0x172c0e683d50e1a0782018c0d10f36071c4528dbd01e204c2016c8bb001a000c087802d0062186c02240498006034c00f8643032500c6018800c805b0034001810f006200b43cc806a808b2acc6958abb1926007c00183d917722ec40798bb28063007c001907b04fe017c04e4017808a03a407681c9070e0112006c017003e05fc077800d01c200c2013c20308720902006c49f0006034c013801702de00340a2801f01da055c0188083009e00fc17e8a831b0e17240b0806500920c9426684db068e480c0ff87e501fa0b94152808a8107000c03dc0ed014d00c600b8070804f005c37c8157004e01ec1714027802e003437c8157062a000c0b78145003e009c041803100a64ae411d819c804f000c069800d01da024c0cf80f70272022a006c00301da009c0064071803e0fca006c017093e055c001800d04720b8a006c01701b6020c0b7800300a6067411d801f006201c424f8157028a08441ec894d156a2aec559813f147e324c6958e9706ba06ec12f8a310472059434f8d47057a13cc21c800c80e300dc001401780e2005c657800280e3005c00f8071124e0bfc10d80bc80a3117c02840a99d4e018c0d780f11fb5028e076826101ca191a04bc0ed033e05cc0ac4071802e007c05e807101c2005a038c0a9002d010600180d3003e03b43c88159064e057c02081ad05e6254c0ea840880c73a9c0e1838d05e606bc0788070804f1c4445585c9032e06e200bc49f0146025c013828d002e007c13f80dd125200b40318d532375028e04b802725aa007c00b804f000603b406980a3124e24a417f8bd1189217240b0803f0b7201945fd806d064a01242668f6714ea339475f881b10f60b5c0a682e101fa17d498a819480930584032808701a642fc2fe84f909fa022c179864b0091028e01392d5051a005c00f85c90196310405180be8197172404b802725aa0a3400b801f019600fc7fb80bf18764b9c07140cb804e4b541468017003e000c06580531fed025e013828d002e0334082402d803e000c1ec802d183a025c60a4105803e09fc11b864f01ba24a41db80571fed037600f93d6819b172c001802725aa0a3400b801f00a63fdc12e80cb803e0bfc05f8810818700bc13740a5803e197202cc01f1c0d009e02c801f004e24a49eb4027800600e402c80170132009c031c01f28b60e6406b8ff6804f000c069801700b202640de895300c6059c00f80ed156a354409d80210b720f4400c80270dde060453d849d02a1026600f827e80c7000c01c864f0196254c10440598006016411c82fe80b7034c04c845f0b1101660018039002e007c0298ff728b62ad46c38dd507b2016432783b706ae1f9411c881100b61fc40b6811a80b7000c20a806d0ac615b45a3819080a7034c0298d25031501660018f2b01e200d47e782b101320f4200bc105002e000c00f80ed01a6024c0b580f501ed005e00181050932007c00b892927a9005e00181050932024c00f801704fe186c0528bb8802f000c0828499002e030c00192d5051a041400f805923a2037402d813b15961004754872f099a094413f405b8ba2000c24c809301a6007c076864f0cc6016c4a9813d0d5a018c135914703a6191c00c80f50a66054a061d2d5051a000c1ec88bb072a2ad433586691b0e35443aa8dd5016e05240f382bf1872310461d92e70671016604980d3115e116c02980cd1d3632fc0a182b4802f024c00180d302ce005c49382ff02120c9c11581d31fb6030a00bc003002e041424c809301a6007c076814100b2196c2de813b072a2b147db8945014a016a0b3c45d055e06520a0c105003e1f943ac827e80b300e400140178126034c0768059115e005c0a0819b08b6044c3ba92950baa3a6c45881670ada11e20b9c6770361041624f800301da041417f80a7812605cc08880a6817f0e5445d864f156a02fc2fb410583a2007c00180ed064e067c0ac817303fe036c96a8105034e47443988cad03622b34327813a834f0e5432781b08273000c0aa80ed02b2067c06985c9003e097433b853702722adc322810d0d7e0bca082c0d308b604140d341d5956e04320e8c0db051906ee35484550341036e2e4800301b603b40698093033e05640d781c10376137c29c93ba839b03b42e5889a80030c2400041ab83da0002025c04b0355072e21f8000838f0c6c00041c386c200020e0c3a9000106fe285800083770f7c00041b996b600020dbcaab000106d61c48000836317ec00041a5834a00020d7c4f7000106b60d68000834f075c00041a384f20002097c12f0001067e4508000832f2364000419592ae00020c9c3ff000106462b48000831f0b34000418d924600020b9c1730001062ea75800081330264000418998de00020c3c3f50001060e78d800082fb0d94000417b9bc200020bac76d000105ae6a580008117022c0004169a2ca00020b0d1f7000102f605e800082bf0d0c000415da72e00020acc56500010556461800082a70e2c00041519eca0002060c0c1000105362bf80008297390c00041498096157a0a3d12f0001050e57f800081b7036c0004141a412000209ec513000104e652f8000826f4d4c0004135a34a0002098cb93000104b692f800082574bfc0004129a4820002093d0c90001048e9638000823f4a74000411d879a000208dc04b0981046665480008227))) (q (q (ReplayFast.packedGroup 6 0x2b5c6a88755016e049415f8148802f03b465085a10d36056c0228dbd111e3c7200ac0030002063c2eb85470742118411d94f9097e011c008c44d066e41ec3e64001800600440138001002e007ca7c8003000a003423885bd08c2103c2eb877d01a60f6437a85b9004202b402780150b26002c3e680230a8e3ab41ed8a83066a361c3aa8b871716049426684d10a36009427e89e1030a006200ac0210b72034c4a98167037a082400c86ef002a13f40e9806f0ada42fa013c0030002005c00f94f9000600140978461081e175c3be80d301da254c37a8239007e021c2e4859300161f342a381611d5a2a0c6c38755266a2e2c09281ff099a0a4408085f723c21a0431d80c505e6121c53b401f81a603b44a9813d094206940e982f300f61ad404989530eb229ec6f9884d0231005e001801f0bae004400b84710b7a12fc0008461081e1bd4a7c80230a8e113411d804d06c5008e08380d6803f000c008801700021184001847112a653e400f80230d360a243ac8df30ae200f2011c0030b7a103c37a835910360a2200fc3270126254c08180d8802f000c000812f08ce12fc230840f0dea53e401f8547008e113400b85d70efa25445008c931d5a3afc0218592802f00fc04980228003001400680030022103ca7c84610b660bfc32a869f003e00041ec80ed01a6005c23885bd0f1229345628a6723d224ac52487f3029205dc0bc817104fe1b5c2f88299153e1c9c51f8547027e2b5c1138312802f000c2d9869f081e1bd40168547002e175c3be8033103600bc013403390a207ea017c0050d3e1f947ed87ff24ca03c456b8329035d009e2e4801701a6059c031888f0e2e07040be805b1a4a00640da87de802f034c049819f038202a41e8845f031206a408640018006001420782ff002216cc32a94f90d3e007c00b84710b7a00ec08b827f020e040c08e810b02f600040c681f7106604040f980c91931005e00184bf29f200442d982ff08c2005c2eb80270a8e011c0198467024e01e4064856d0829009e00185d729f216cc17f8461004e0174233402780060014006840f0efa12fc34f86550dea009c95681fb1dda1fcc3f88ad915ae106c7548a3f029e4ef480e87570872180c01740278006001425f869f0caa209c414802f000600140068829104e103c3be869f0caa1bd47c1926515962b1456b840114463f240d08ce307ca009c12f402f80060014006840f0fe61fc40178ad715ba35445368ac100fe030a017c005001a1fc43f98fc903420c4c2b58317159e07146394017800a003400184bf081e0bfc00885b30caa53e434f801f08c2099400b8547008e00ec2268b730b8a170c56c8ad71d663544932892b1582216c0178133140e09dc11e90090702048407f401f80060014a7c85930f9a3b9a00bc10302b21ff40368093064e22bc3fa8055106614d43ef87d3015d00460018005001a118420786f529f2007c01b84710082005c2c9800b0f9a01242a3804b0bae1df47568a831926361c3aa82cb15b64cd45c580d5024a080c26882910022065451d844704fa06ca025c0d301da254c04984a1228e039404989530eb237cc060822c8093005c06980ed12a6041c94a80e705a203d40a340418006007ca7c84bf0082151c02380490bae000c230823b081e1df4226804b0b261f3465a804d87320e8408a404b8006103c3be844d0dea020423389511402324c75f881b12a616e4104923f04590126020801f0d5a254c1448df30ce200f2020c057003d00de12e801f80060014a7c85b305fe007c01b84710cc6010456b8d5100720e5a020c0d30072000c00280ed08c2164c00587cd072e3a8456684470a2a101c1488338806f000c00f82ff0b66103ca7c8461005a151c02085d70efa00dc2c98ead1d522b64001800d000a103c565892b1522118437a859300161f341cb83bf0cce012a020c097003d00b609b80d308b64a540ea8052803f000c17f85b308c2103c37a94f9097e007c2a38047005a11c402685d70efa08ec0248ad915ae3aa41218d511d7e1d6c2df8041104e517a026c08d04fd01060018005081e24ac0204049800a000c006840f0dea0a3c09f844d1f9202243e7825903e228cc0208acb1d52090c24d94091b4101060018005001a103c003885b026500b6001801f008e151c25f82ff0b6653e4230802d0bae00cc0a584668067000c002800d081e1df409f823b089a0e844a8833713fa3acc4138d871aa22b645c3892b15823f243a9402d803e00cc0478158803f019c0268103003e041c088808f115e04a4095806f064a02c40d1401f8b96048c09a867702510036001859e800b0664001c005003e05740028003001a007c01682da8007007c002815d000a000c6578005003e02f4020800d102a24a4002800301a6038403a809e8083001400f802d817a0104002c005005a000c024805f0006034c0068779003e03b402880591b7a02cc01880f90bb2058c051405983a60282024c005013100c63868fb8800b00b4002800c805b00b400680590ef60292016c00d241e1de400180ed02aa067c0ac81af0b6a0fe4045400d893e007c016817f01de00341108071005b0034016892905fe088406e402d806200b4006801f0006043c0248ff6806300b41cc800d003e000c07680311fee044c0698dbd01ee060c78e402d803e00340ae802c808b) (ReplayFast.packedGroup 4 0x70c4b282f3091612142d885350395003e0028003000253e4003801100161f3495682210b6500260018005001a001c00784710b7a12fc00094f908c200242c9800b0f9a1bf495685b30172011c1cd835904862b143548a9100ee1b82004c001001e002400ac7f90e161e646ed8031030e05a408f827e802341ec000400f800612fc00080730136037c2a3804705fe0044233400780060004a7c8007001e0b8a003c003002a0004a7c8461000e034c01c859300161f3437e801b0006001407684710cc647a4a0c8acd088e145400c8406800f000c00a800129f2118425f80070b26002c3e680170037003c2d940178006003400286fd08e2198c8f49419159a2b1428a8d2b024a022414b83e306420d2416a40078006001400684bf002a11c4000818f0bae1c74a7c84610f521c2c3fc80610a8e011c11d844d003613d419b8ad707320e846a88a0d08ce001c6dc80810b6647a439f854b0156005c03480eb02d204b405a401b80021fe438580151036006c3ec88930a76002413f80178122021200ac0030002097406f85b305fe00542334011800600040c785d70742118411d801129f100560018005000200aca7c8461002a00e42c9800b0f9a1bf400b941903ea111c56681950a2a00661488124802f001400686fd07b2193c3338665002e)) (q (ReplayFast.packedGroup 3 0x6dc0e681bf15a61c4c0d5400f812a0002004c0e10001001e003807d0001001e00180070bae0bfc2d984bf29f2052c233840f0012151c023800f000a00341d0844d0d3e2dcc56c8ad71d6635441bc8e791256216c560823301f604cc0a784390986405a007c0030296119c2eb8547074212fc22680470002031c00180050b9222ac2a394ed006a091c3278d51072d00260038001020e05d42e480ce800f000c00280010b6653e404980128003127c001800529f2001c007800b0f9a4ab42d9800100be0022007c00901a6003c0768001002a254c00883d1039e50ec76986ee8023254c0b387f90e16034c07687d91d4e) (q (ReplayFast.packedGroup 2 0x2f405d8003000e11c44e38000800f000438d849f001200340028003000e034c007854705fe16cca7c814b081e000445585c9036e164c005873d00221a7c7c192ad24ca2b2c5628ad11046209456b8a23044e068412f84470bf2090c21c80130bae080c119899305220652009c001001e0072008c8ab0b92) (ReplayFast.packedGroup 1 0x2c000807d00060014004800708e200042d98933112a379c873802929f1002e001800b242e0002004c0070002))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2456732 : (runProg 6 (evenMask 217) (s2456732,get4 s2456732 0) p2456732).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h59 h96 h100 h107 h120 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2456732 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2784,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z847,Z3577,Z847,Z847⟩,⟨Z1466,Z4082,Z1466,Z1466⟩,(R (R Z2169 u108 108) u122 122)⟩,⟨⟨(R u7 Z297 7),(R u57 Z2923 57),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z987,Z3784,Z987,Z987⟩,(R u96 Z1616 96),Z2366⟩,⟨⟨Z501,Z3211,Z501,Z501⟩,⟨(R u71 Z1146 71),Z3910,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u107 (R u100 Z1780 100) 107),(R u57 Z2503 57)⟩,⟨⟨(R u70 Z661 70),Z3376,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1348 u59 59),Z3997,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1974 7),Z2662⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2819,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z3613,Z884,Z884⟩,⟨(R Z1502 u32 32),Z4133,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R u44 (R (R Z2248 u36 36) u43 43) 44)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 (R u107 Z3028 107) 121),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1032,Z3824,Z1032,Z1032⟩,(R u96 Z1633 96),Z2386⟩,⟨⟨(R u44 Z537 44),(R Z3260 u125 125),(R u44 Z537 44),(R u44 Z537 44)⟩,⟨(R u96 Z1200 96),Z3934,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R (R u100 Z1850 100) u108 108),Z2545⟩,⟨⟨(R u7 Z701 7),Z3425,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1383,Z4015,Z1383,Z1383⟩,Z2011,(R u120 (R u100 Z2690 100) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2843,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z919,Z3689,Z919,Z919⟩,⟨Z1525,Z4152,Z1525,Z1525⟩,Z2311⟩,⟨⟨(R u65 Z402 65),(R Z3100 u122 122),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1067 6),Z3866,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1673 65),(R u107 Z2420 107)⟩,⟨⟨Z580,(R u96 Z3300 96),Z580,Z580⟩,⟨(R u121 Z1251 121),Z3951,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1892,Z2586⟩,⟨⟨Z743,Z3486,Z743,Z743⟩,⟨Z1409,Z4037,Z1409,Z1409⟩,(R u57 Z2074 57),Z2723⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 Z2895 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z949,Z3746,Z949,Z949⟩,(R u96 Z1564 96),Z2339⟩,⟨⟨Z450,Z3173,Z450,Z450⟩,⟨(R u70 Z1102 70),Z3887,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1725,Z2470⟩,⟨⟨Z622,Z3325,Z622,Z622⟩,⟨(R Z1294 u58 58),Z3975,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1938 70),Z2623⟩,⟨⟨(R u1 Z804 1),Z3521,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1434,Z4058,Z1434,Z1434⟩,(R u44 Z2121 44),(R Z2751 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2788,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z858,Z3585,Z858,Z858⟩,⟨(R Z1477 u125 125),Z4087,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u107 Z2215 107)⟩,⟨⟨(R u71 Z303 71),(R u57 Z2927 57),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1000,Z3792,Z1000,Z1000⟩,(R u96 Z1620 96),Z2371⟩,⟨⟨(R u107 Z507 107),(R Z3232 u59 59),(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u71 Z1153 71),Z3918,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u107 Z1789 107),(R u121 Z2516 121)⟩,⟨⟨(R u70 Z670 70),Z3384,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1366,Z4001,Z1366,Z1366⟩,Z1979,(R u100 Z2676 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2824,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z894,Z3635,Z894,Z894⟩,⟨(R u96 Z1510 96),Z4138,(R u96 Z1510 96),(R u96 Z1510 96)⟩,Z2281⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u121 Z3038 121),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1039,Z3835,Z1039,Z1039⟩,(R u96 Z1637 96),Z2398⟩,⟨⟨Z548,Z3265,Z548,Z548⟩,⟨Z1216,Z3938,Z1216,Z1216⟩,Z1860,Z2554⟩,⟨⟨(R u71 Z714 71),Z3443,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1390,Z4021,Z1390,Z1390⟩,Z2039,Z2700⟩⟩,⟨⟨⟨Z141,Z2847,Z141,Z141⟩,⟨Z926,Z3703,Z926,Z926⟩,⟨Z1545,Z4157,Z1545,Z1545⟩,(R Z2326 u125 125)⟩,⟨⟨(R u65 Z412 65),(R u57 Z3106 57),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1074 6),Z3875,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1685 65),(R u107 Z2425 107)⟩,⟨⟨Z596,(R u120 (R u96 Z3305 96) 120),Z596,Z596⟩,⟨(R u121 Z1258 121),Z3961,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1904 u69 69),(R Z2592 u122 122)⟩,⟨⟨(R u96 Z768 96),Z3500,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨(R u96 Z1414 96),Z4042,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R u121 (R u107 Z2093 107) 121),Z2729⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z2899 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z966,Z3759,Z966,Z966⟩,(R u96 Z1569 96),Z2346⟩,⟨⟨Z457,(R Z3180 u58 58),Z457,Z457⟩,⟨(R u7 Z1116 7),Z3898,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1733 100),(R Z2483 u108 108)⟩,⟨⟨(R Z630 u69 69),Z3333,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1317 u122 122),Z3979,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1946 70),Z2639⟩,⟨⟨Z814,Z3545,Z814,Z814⟩,⟨Z1450,Z4063,Z1450,Z1450⟩,(R u44 Z2128 44),Z2759⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2793 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,Z3595,Z868,Z868⟩,⟨Z1481,Z4115,Z1481,Z1481⟩,(R (R u107 Z2220 107) u108 108)⟩,⟨⟨(R u71 Z311 71),(R u121 Z2937 121),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z3805,Z1004,Z1004⟩,(R u96 Z1624 96),Z2377⟩,⟨⟨(R u107 Z516 107),Z3242,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨Z1163,Z3924,Z1163,Z1163⟩,(R u100 Z1835 100),(R u121 Z2525 121)⟩,⟨⟨(R u70 Z677 70),Z3390,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1371,Z4005,Z1371,Z1371⟩,(R u71 Z1994 71),(R u120 Z2680 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z2834 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,Z3645,Z898,Z898⟩,⟨Z1514,Z4142,Z1514,Z1514⟩,Z2297⟩,⟨⟨(R u1 Z377 1),Z3052,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1048,Z3854,Z1048,Z1048⟩,(R u1 Z1644 1),Z2411⟩,⟨⟨Z558,(R (R Z3290 u32 32) u56 56),Z558,Z558⟩,⟨(R u57 Z1226 57),Z3943,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1875 u5 5),(R Z2563 u58 58)⟩,⟨⟨(R u71 Z723 71),Z3458,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1401 u32 32),Z4026,(R Z1401 u32 32),(R Z1401 u32 32)⟩,(R u120 Z2045 120),Z2706⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u120 Z2886 120),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z933,Z3710,Z933,Z933⟩,⟨Z1550,Z4165,Z1550,Z1550⟩,Z2330⟩,⟨⟨Z427,(R u57 Z3116 57),Z427,Z427⟩,⟨(R u70 Z1086 70),Z3879,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1701,(R u44 Z2436 44)⟩,⟨⟨(R Z604 u5 5),(R u96 Z3309 96),(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1269,Z3965,Z1269,Z1269⟩,(R u6 Z1914 6),Z2601⟩,⟨⟨(R u96 Z777 96),Z3508,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨(R u96 Z1419 96),Z4047,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R u121 (R u107 Z2102 107) 121),Z2736⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u120 Z2903 120),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z975,Z3773,Z975,Z975⟩,Z1573,Z2357⟩,⟨⟨Z466,Z3198,Z466,Z466⟩,⟨(R u7 Z1124 7),Z3902,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1758,(R Z2487 u108 108)⟩,⟨⟨(R u6 Z641 6),Z3341,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1321 u122 122),Z3983,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1951 70),Z2643⟩,⟨⟨(R u65 Z828 65),Z3563,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1454,Z4070,Z1454,Z1454⟩,(R Z2142 u58 58),Z2770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2804,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,Z3606,Z876,Z876⟩,⟨Z1490,Z4120,Z1490,Z1490⟩,(R u44 Z2236 44)⟩,⟨⟨Z315,(R u121 Z2944 121),Z315,Z315⟩,⟨(R Z1025 u5 5),Z3816,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u96 Z1628 96),Z2381⟩,⟨⟨Z529,Z3247,Z529,Z529⟩,⟨(R u120 Z1193 120),Z3928,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R (R u100 Z1846 100) u108 108),(R u121 Z2532 121)⟩,⟨⟨(R u7 Z694 7),Z3413,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1375,Z4011,Z1375,Z1375⟩,(R u71 Z2002 71),(R u120 (R u100 Z2685 100) 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z2838 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z905,Z3668,Z905,Z905⟩,⟨(R u96 Z1519 96),Z4147,(R u96 Z1519 96),(R u96 Z1519 96)⟩,Z2302⟩,⟨⟨(R u1 Z386 1),(R u44 Z3072 44),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1056 u69 69),Z3861,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1655 1),(R u107 Z2415 107)⟩,⟨⟨(R Z576 u108 108),(R u120 Z3295 120),(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 Z1234 57),Z3947,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1884,Z2570⟩,⟨⟨(R u71 Z730 71),Z3477,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1405,Z4031,Z1405,Z1405⟩,(R u120 (R u100 Z2054 100) 120),Z2713⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z2890 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z942,Z3733,Z942,Z942⟩,(R Z1558 u32 32),Z2334⟩,⟨⟨Z440,(R u57 Z3123 57),Z440,Z440⟩,⟨(R u70 Z1095 70),Z3883,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1720 100),Z2463⟩,⟨⟨Z613,Z3319,Z613,Z613⟩,⟨Z1280,Z3969,Z1280,Z1280⟩,(R u6 Z1924 6),(R Z2616 u59 59)⟩,⟨⟨Z792,Z3514,Z792,Z792⟩,⟨Z1428,Z4054,Z1428,Z1428⟩,(R u121 Z2109 121),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u7 Z293 7),(R u120 Z2908 120),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z979,Z3778,Z979,Z979⟩,Z1579,Z2361⟩,⟨⟨Z474,(R (R Z3207 u122 122) u125 125),Z474,Z474⟩,⟨(R u7 Z1130 7),Z3906,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u107 (R u100 Z1774 100) 107),(R u57 Z2496 57)⟩,⟨⟨(R u6 Z650 6),Z3357,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1344 u59 59),Z3987,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1967 7),Z2647⟩,⟨⟨(R u65 Z835 65),Z3570,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1459,Z4075,Z1459,Z1459⟩,(R Z2165 u108 108),(R u120 Z2780 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2785,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z849,Z3579,Z849,Z849⟩,⟨Z1468,Z4083,Z1468,Z1468⟩,(R u107 Z2211 107)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z2924 57),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z989,Z3786,Z989,Z989⟩,(R u96 Z1617 96),Z2367⟩,⟨⟨Z503,Z3220,Z503,Z503⟩,⟨(R u71 Z1148 71),Z3911,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u107 Z1783 107),(R u57 Z2505 57)⟩,⟨⟨(R u70 Z664 70),Z3378,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1351,Z3998,Z1351,Z1351⟩,(R u7 Z1976 7),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2820,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z886,Z3620,Z886,Z886⟩,⟨(R Z1505 u32 32),Z4134,(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2276⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 Z3029 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1034,Z3825,Z1034,Z1034⟩,(R u96 Z1634 96),Z2390⟩,⟨⟨(R u44 Z542 44),(R Z3261 u125 125),(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R u120 Z1202 120),Z3935,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R (R u100 Z1851 100) u108 108),Z2548⟩,⟨⟨(R u7 Z703 7),Z3427,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1384,Z4016,Z1384,Z1384⟩,Z2013,(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2844,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z921,Z3690,Z921,Z921⟩,⟨Z1526,Z4153,Z1526,Z1526⟩,Z2317⟩,⟨⟨(R u65 Z405 65),(R (R Z3101 u108 108) u122 122),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1069 6),Z3868,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1676 65),(R u107 Z2421 107)⟩,⟨⟨Z583,(R u120 Z3301 120),Z583,Z583⟩,⟨(R u121 Z1252 121),Z3952,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1895,(R Z2588 u122 122)⟩,⟨⟨Z746,Z3488,Z746,Z746⟩,⟨Z1411,Z4039,Z1411,Z1411⟩,(R u57 Z2081 57),Z2724⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u120 Z2896 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z950,Z3756,Z950,Z950⟩,(R u96 Z1565 96),Z2341⟩,⟨⟨Z451,Z3174,Z451,Z451⟩,⟨(R u70 Z1103 70),Z3888,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1727,Z2471⟩,⟨⟨Z625,Z3327,Z625,Z625⟩,⟨(R Z1295 u58 58),Z3976,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1940 70),Z2627⟩,⟨⟨(R u1 Z806 1),Z3522,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1439,Z4060,Z1439,Z1439⟩,Z2122,(R Z2752 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2790 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z860,Z3589,Z860,Z860⟩,⟨(R Z1478 u125 125),Z4088,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R u107 Z2217 107) u108 108)⟩,⟨⟨(R u71 Z308 71),(R u57 Z2928 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1001,Z3795,Z1001,Z1001⟩,(R u96 Z1621 96),Z2372⟩,⟨⟨(R u107 Z510 107),(R Z3233 u59 59),(R u107 Z510 107),(R u107 Z510 107)⟩,⟨(R u71 Z1155 71),Z3921,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1826 100),(R u121 Z2519 121)⟩,⟨⟨(R u70 Z673 70),Z3385,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1368,Z4002,Z1368,Z1368⟩,(R u71 Z1988 71),Z2677⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2829 u56 56),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z895,Z3641,Z895,Z895⟩,⟨(R u96 Z1511 96),Z4139,(R u96 Z1511 96),(R u96 Z1511 96)⟩,Z2283⟩,⟨⟨Z368,(R u121 (R u107 Z3039 107) 121),Z368,Z368⟩,⟨Z1041,Z3837,Z1041,Z1041⟩,(R u96 Z1638 96),(R Z2404 u43 43)⟩,⟨⟨Z554,Z3267,Z554,Z554⟩,⟨(R u57 Z1220 57),Z3939,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1866,Z2557⟩,⟨⟨(R u71 Z717 71),Z3445,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1391,Z4023,Z1391,Z1391⟩,(R u120 Z2040 120),Z2701⟩⟩,⟨⟨⟨(R Z163 u36 36),Z2849,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z928,Z3706,Z928,Z928⟩,⟨Z1546,Z4159,Z1546,Z1546⟩,(R Z2327 u125 125)⟩,⟨⟨Z417,(R u57 Z3110 57),Z417,Z417⟩,⟨(R u6 Z1076 6),Z3876,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1687,(R u107 Z2427 107)⟩,⟨⟨Z599,(R u96 Z3306 96),Z599,Z599⟩,⟨(R u121 Z1260 121),Z3962,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1905,(R Z2593 u122 122)⟩,⟨⟨(R u96 Z771 96),Z3501,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨Z1415,Z4043,Z1415,Z1415⟩,(R u121 Z2096 121),Z2730⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 Z2900 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z972,Z3760,Z972,Z972⟩,(R u96 Z1570 96),Z2348⟩,⟨⟨Z459,(R Z3181 u58 58),Z459,Z459⟩,⟨(R u7 Z1118 7),Z3899,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1736,(R Z2484 u108 108)⟩,⟨⟨(R Z631 u69 69),Z3335,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1318 u122 122),Z3980,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1947 70),Z2640⟩,⟨⟨(R u65 Z821 65),Z3546,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1451,Z4066,Z1451,Z1451⟩,(R u44 Z2130 44),Z2760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2794 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z872,Z3596,Z872,Z872⟩,⟨Z1486,Z4116,Z1486,Z1486⟩,(R (R u107 Z2221 107) u108 108)⟩,⟨⟨(R u71 Z312 71),(R u121 Z2938 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1013,Z3806,Z1013,Z1013⟩,(R u96 Z1625 96),Z2378⟩,⟨⟨(R u107 Z519 107),Z3244,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨Z1164,Z3925,Z1164,Z1164⟩,(R u100 Z1837 100),(R u121 Z2528 121)⟩,⟨⟨(R u70 Z679 70),Z3403,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1372,Z4006,Z1372,Z1372⟩,(R u71 Z1997 71),(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z2835 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z900,Z3651,Z900,Z900⟩,⟨Z1516,Z4144,Z1516,Z1516⟩,Z2299⟩,⟨⟨(R u1 Z379 1),(R u44 Z3069 44),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1051 u69 69),Z3858,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1647 1),Z2412⟩,⟨⟨Z564,(R u120 Z3292 120),Z564,Z564⟩,⟨(R u57 Z1229 57),Z3944,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1880,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z726 71),Z3469,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u96 Z1402 96),Z4027,(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R u100 Z2048 100),Z2707⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u120 Z2887 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z935,Z3712,Z935,Z935⟩,⟨Z1552,Z4166,Z1552,Z1552⟩,Z2331⟩,⟨⟨Z431,(R u57 Z3117 57),Z431,Z431⟩,⟨(R u70 Z1089 70),Z3880,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1710,(R u44 Z2440 44)⟩,⟨⟨Z609,(R u120 (R u96 Z3310 96) 120),Z609,Z609⟩,⟨Z1274,Z3966,Z1274,Z1274⟩,(R u6 Z1915 6),Z2607⟩,⟨⟨(R u96 Z781 96),Z3509,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨(R u96 Z1420 96),Z4048,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R u121 (R u107 Z2104 107) 121),Z2738⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u120 Z2904 120),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z976,Z3774,Z976,Z976⟩,Z1575,Z2358⟩,⟨⟨Z468,Z3204,Z468,Z468⟩,⟨(R u7 Z1126 7),Z3903,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1768 u36 36) u43 43),Z2488⟩,⟨⟨(R u6 Z642 6),Z3351,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1322,Z3984,Z1322,Z1322⟩,Z1952,Z2644⟩,⟨⟨(R u65 Z830 65),Z3564,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1455,Z4071,Z1455,Z1455⟩,Z2148,Z2771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2806,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,Z3608,Z878,Z878⟩,⟨Z1491,Z4121,Z1491,Z1491⟩,(R u44 Z2239 44)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1027 u5 5),Z3817,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u96 Z1629 96),Z2382⟩,⟨⟨(R u44 Z531 44),Z3257,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u96 Z1194 96),Z3929,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R (R u100 Z1847 100) u108 108),Z2537⟩,⟨⟨(R u7 Z695 7),Z3415,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1377,Z4012,Z1377,Z1377⟩,(R u71 Z2003 71),(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z2839 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,Z3670,Z907,Z907⟩,⟨(R u96 Z1520 96),Z4148,(R u96 Z1520 96),(R u96 Z1520 96)⟩,Z2303⟩,⟨⟨Z391,(R (R Z3074 u58 58) u59 59),Z391,Z391⟩,⟨Z1057,Z3862,Z1057,Z1057⟩,(R u1 Z1658 1),Z2416⟩,⟨⟨(R Z577 u108 108),(R u96 Z3297 96),(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1235 57),Z3948,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1886,Z2573⟩,⟨⟨(R u71 Z732 71),Z3479,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u96 Z1406 96),Z4032,(R u96 Z1406 96),(R u96 Z1406 96)⟩,Z2064,Z2719⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u120 Z2892 120),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z945,Z3735,Z945,Z945⟩,(R u96 Z1561 96),Z2335⟩,⟨⟨Z442,(R u57 Z3124 57),Z442,Z442⟩,⟨(R u70 Z1097 70),Z3884,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1721 100),Z2464⟩,⟨⟨Z616,Z3320,Z616,Z616⟩,⟨(R Z1291 u58 58),Z3970,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1925 6),(R Z2618 u59 59)⟩,⟨⟨(R u1 Z795 1),Z3515,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1430,Z4055,Z1430,Z1430⟩,Z2117,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u120 Z2909 120),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z980,Z3780,Z980,Z980⟩,Z1586,Z2362⟩,⟨⟨Z477,(R Z3208 u125 125),Z477,Z477⟩,⟨(R u71 Z1139 71),Z3907,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1775 100),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z651 6),Z3372,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1345 u59 59),Z3988,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1968 7),Z2649⟩,⟨⟨(R u65 Z837 65),Z3572,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1460,Z4076,Z1460,Z1460⟩,(R (R Z2166 u108 108) u122 122),(R u120 Z2781 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2786,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z854,Z3581,Z854,Z854⟩,⟨Z1471,Z4084,Z1471,Z1471⟩,(R u107 Z2213 107)⟩,⟨⟨(R u71 Z301 71),(R u57 Z2925 57),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z998,Z3787,Z998,Z998⟩,(R u96 Z1618 96),Z2368⟩,⟨⟨(R u107 Z504 107),Z3221,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u71 Z1150 71),Z3912,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1784,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z667 70),Z3380,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1354,Z3999,Z1354,Z1354⟩,(R u7 Z1977 7),(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2821,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z889,Z3632,Z889,Z889⟩,⟨(R u96 Z1508 96),Z4135,(R u96 Z1508 96),(R u96 Z1508 96)⟩,Z2278⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z3036 121),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1035,Z3830,Z1035,Z1035⟩,(R u96 Z1635 96),Z2392⟩,⟨⟨(R u44 Z543 44),(R Z3263 u125 125),(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u120 (R u96 Z1204 96) 120),Z3936,(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,Z1852,Z2551⟩,⟨⟨(R u7 Z704 7),Z3437,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1385,Z4017,Z1385,Z1385⟩,(R (R Z2034 u36 36) u56 56),(R u120 (R u100 Z2692 100) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2845,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z924,Z3697,Z924,Z924⟩,⟨Z1532,Z4155,Z1532,Z1532⟩,(R Z2323 u125 125)⟩,⟨⟨(R u65 Z408 65),(R (R Z3102 u108 108) u122 122),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1071 6),Z3873,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1679 65),Z2422⟩,⟨⟨Z584,(R u96 Z3303 96),Z584,Z584⟩,⟨(R u121 Z1255 121),Z3957,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1900 u69 69),(R Z2589 u122 122)⟩,⟨⟨Z752,Z3489,Z752,Z752⟩,⟨(R u96 Z1412 96),Z4040,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R u57 Z2083 57),Z2725⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u120 Z2897 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z951,Z3757,Z951,Z951⟩,(R u96 Z1566 96),Z2343⟩,⟨⟨Z453,Z3178,Z453,Z453⟩,⟨Z1105,Z3896,Z1105,Z1105⟩,(R u100 Z1730 100),Z2476⟩,⟨⟨(R Z627 u69 69),Z3328,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1307,Z3977,Z1307,Z1307⟩,(R u70 Z1941 70),Z2632⟩,⟨⟨(R u1 Z808 1),Z3524,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1440,Z4061,Z1440,Z1440⟩,Z2124,Z2753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2791 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z863,Z3591,Z863,Z863⟩,⟨(R Z1479 u125 125),Z4089,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R (R u107 Z2218 107) u108 108)⟩,⟨⟨(R u71 Z309 71),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1002,Z3801,Z1002,Z1002⟩,(R u96 Z1622 96),Z2374⟩,⟨⟨Z512,(R Z3234 u59 59),Z512,Z512⟩,⟨(R u71 Z1156 71),Z3922,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1828 100),(R u121 Z2522 121)⟩,⟨⟨(R u70 Z674 70),Z3386,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1369,Z4003,Z1369,Z1369⟩,(R u71 Z1991 71),(R u120 Z2678 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2830 u56 56),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z896,Z3642,Z896,Z896⟩,⟨Z1512,Z4140,Z1512,Z1512⟩,Z2287⟩,⟨⟨(R u1 Z370 1),(R u121 Z3040 121),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1043,Z3839,Z1043,Z1043⟩,(R u96 Z1639 96),(R u107 Z2409 107)⟩,⟨⟨Z555,Z3270,Z555,Z555⟩,⟨(R u57 Z1223 57),Z3940,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1869,Z2560⟩,⟨⟨(R u71 Z720 71),Z3446,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1395,Z4024,Z1395,Z1395⟩,(R u100 Z2042 100),Z2703⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2850,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z929,Z3707,Z929,Z929⟩,⟨Z1547,Z4160,Z1547,Z1547⟩,(R Z2328 u125 125)⟩,⟨⟨Z421,(R u57 Z3111 57),Z421,Z421⟩,⟨(R u6 Z1077 6),Z3877,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1693,Z2432⟩,⟨⟨(R Z601 u5 5),(R u120 Z3307 120),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1261 121),Z3963,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1909 6),Z2594⟩,⟨⟨Z772,Z3505,Z772,Z772⟩,⟨Z1417,Z4045,Z1417,Z1417⟩,(R u121 Z2098 121),Z2732⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z2901 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z973,Z3762,Z973,Z973⟩,Z1571,Z2351⟩,⟨⟨Z460,(R Z3183 u58 58),Z460,Z460⟩,⟨(R u7 Z1120 7),Z3900,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1744,Z2485⟩,⟨⟨Z633,Z3337,Z633,Z633⟩,⟨(R Z1319 u122 122),Z3981,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1949 70),Z2641⟩,⟨⟨(R u65 Z824 65),Z3547,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1452,Z4068,Z1452,Z1452⟩,(R u44 Z2132 44),Z2761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2796,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z3598,Z873,Z873⟩,⟨Z1487,Z4117,Z1487,Z1487⟩,(R u107 Z2222 107)⟩,⟨⟨(R u71 Z313 71),(R u121 Z2942 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1019,Z3809,Z1019,Z1019⟩,(R u96 Z1626 96),Z2379⟩,⟨⟨Z521,Z3245,Z521,Z521⟩,⟨(R (R Z1187 u32 32) u56 56),Z3926,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R u100 Z1838 100),(R u121 Z2529 121)⟩,⟨⟨Z682,Z3410,Z682,Z682⟩,⟨Z1373,Z4009,Z1373,Z1373⟩,(R u71 Z1999 71),(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z2836 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z902,Z3661,Z902,Z902⟩,⟨Z1517,Z4145,Z1517,Z1517⟩,Z2300⟩,⟨⟨(R u1 Z383 1),Z3070,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1053 u69 69),Z3859,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1649 1),(R u107 Z2413 107)⟩,⟨⟨Z574,Z3293,Z574,Z574⟩,⟨(R u57 Z1231 57),Z3945,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1881,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z727 71),Z3470,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1403,Z4029,Z1403,Z1403⟩,(R u120 (R u100 Z2049 100) 120),Z2710⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u120 Z2888 120),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z937,Z3713,Z937,Z937⟩,⟨Z1553,Z4167,Z1553,Z1553⟩,Z2332⟩,⟨⟨Z433,(R u57 Z3118 57),Z433,Z433⟩,⟨(R u70 Z1091 70),Z3881,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1715 u36 36),(R u44 Z2446 44)⟩,⟨⟨Z610,Z3317,Z610,Z610⟩,⟨Z1275,Z3967,Z1275,Z1275⟩,(R u6 Z1921 6),Z2610⟩,⟨⟨(R u96 Z784 96),Z3510,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨Z1421,Z4049,Z1421,Z1421⟩,(R u121 (R u107 Z2106 107) 121),Z2742⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u120 Z2906 120),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z977,Z3775,Z977,Z977⟩,Z1576,Z2359⟩,⟨⟨Z469,(R (R Z3205 u122 122) u125 125),Z469,Z469⟩,⟨(R u7 Z1127 7),Z3904,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1770 u36 36) u43 43),(R u57 Z2490 57)⟩,⟨⟨(R u6 Z644 6),Z3352,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1327,Z3985,Z1327,Z1327⟩,Z1958,Z2645⟩,⟨⟨(R u65 Z832 65),Z3566,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1456,Z4072,Z1456,Z1456⟩,Z2161,(R Z2776 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2817,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z880,Z3610,Z880,Z880⟩,⟨Z1499,Z4122,Z1499,Z1499⟩,(R u44 Z2242 44)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 Z3026 121),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1028 u5 5),Z3820,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u96 Z1630 96),Z2384⟩,⟨⟨(R u44 Z534 44),(R Z3258 u125 125),(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u120 Z1196 120),Z3930,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u100 Z1848 100),Z2541⟩,⟨⟨(R u7 Z697 7),Z3417,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1378,Z4013,Z1378,Z1378⟩,(R u71 Z2004 71),(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z2840 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z913,Z3675,Z913,Z913⟩,⟨(R u96 Z1522 96),Z4150,(R u96 Z1522 96),(R u96 Z1522 96)⟩,Z2304⟩,⟨⟨(R u65 Z396 65),Z3087,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1063 6),Z3863,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1659 1),Z2418⟩,⟨⟨(R Z578 u108 108),(R u120 Z3298 120),(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u121 Z1246 121),Z3949,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1889,Z2577⟩,⟨⟨Z735,Z3481,Z735,Z735⟩,⟨(R u96 Z1407 96),Z4033,(R u96 Z1407 96),(R u96 Z1407 96)⟩,(R u57 Z2070 57),Z2721⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z2893 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z947,Z3737,Z947,Z947⟩,(R u96 Z1562 96),Z2336⟩,⟨⟨Z443,Z3158,Z443,Z443⟩,⟨(R u70 Z1099 70),Z3885,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1722 100),Z2465⟩,⟨⟨Z618,Z3321,Z618,Z618⟩,⟨(R Z1292 u58 58),Z3973,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1926,(R Z2619 u59 59)⟩,⟨⟨(R u1 Z798 1),Z3517,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1431,Z4056,Z1431,Z1431⟩,(R u44 Z2118 44),Z2749⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u120 Z2910 120),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z981,Z3782,Z981,Z981⟩,(R u96 Z1614 96),Z2363⟩,⟨⟨Z480,(R (R Z3209 u122 122) u125 125),Z480,Z480⟩,⟨(R u71 Z1142 71),Z3908,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u107 (R u100 Z1777 100) 107),(R u57 Z2499 57)⟩,⟨⟨(R u6 Z653 6),Z3373,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1346 u59 59),Z3993,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1971 7),Z2651⟩,⟨⟨Z840,Z3574,Z840,Z840⟩,⟨Z1462,Z4079,Z1462,Z1462⟩,(R (R Z2167 u108 108) u122 122),(R u120 Z2782 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2787,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z856,Z3582,Z856,Z856⟩,⟨(R Z1476 u125 125),Z4085,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u107 Z2214 107)⟩,⟨⟨(R u71 Z302 71),(R u57 Z2926 57),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z999,Z3789,Z999,Z999⟩,(R u96 Z1619 96),Z2369⟩,⟨⟨Z506,Z3231,Z506,Z506⟩,⟨(R u71 Z1152 71),Z3917,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u107 Z1786 107),Z2511⟩,⟨⟨(R u70 Z668 70),Z3382,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1365,Z4000,Z1365,Z1365⟩,(R u7 Z1978 7),Z2675⟩⟩,⟨⟨⟨Z35,Z2823,Z35,Z35⟩,⟨Z892,Z3633,Z892,Z892⟩,⟨(R u96 Z1509 96),Z4137,(R u96 Z1509 96),(R u96 Z1509 96)⟩,Z2280⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u121 (R u107 Z3037 107) 121),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1037,Z3833,Z1037,Z1037⟩,(R u96 Z1636 96),Z2396⟩,⟨⟨(R u44 Z545 44),Z3264,(R u44 Z545 44),(R u44 Z545 44)⟩,⟨(R u120 (R u96 Z1207 96) 120),Z3937,(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,Z1858,Z2553⟩,⟨⟨(R u7 Z706 7),Z3441,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1389,Z4018,Z1389,Z1389⟩,(R u100 Z2038 100),(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2846,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z925,Z3701,Z925,Z925⟩,⟨Z1534,Z4156,Z1534,Z1534⟩,(R Z2325 u125 125)⟩,⟨⟨(R u65 Z411 65),(R (R Z3104 u108 108) u122 122),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1073 6),Z3874,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1682 65),Z2424⟩,⟨⟨Z590,(R u120 Z3304 120),Z590,Z590⟩,⟨(R u121 Z1257 121),Z3958,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1901 u69 69),(R Z2591 u122 122)⟩,⟨⟨(R Z760 u32 32),Z3491,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨(R u96 Z1413 96),Z4041,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R Z2086 u43 43),Z2726⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u120 Z2898 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z953,Z3758,Z953,Z953⟩,(R u96 Z1567 96),Z2345⟩,⟨⟨Z454,(R Z3179 u58 58),Z454,Z454⟩,⟨Z1110,Z3897,Z1110,Z1110⟩,(R u100 Z1731 100),(R Z2482 u108 108)⟩,⟨⟨(R Z628 u69 69),Z3331,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1312,Z3978,Z1312,Z1312⟩,(R u70 Z1944 70),Z2638⟩,⟨⟨(R u1 Z811 1),Z3534,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1442,Z4062,Z1442,Z1442⟩,Z2126,Z2758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2792 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z866,Z3593,Z866,Z866⟩,⟨(R Z1480 u125 125),Z4114,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R (R u107 Z2219 107) u108 108)⟩,⟨⟨(R u71 Z310 71),(R u121 Z2936 121),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1003,Z3803,Z1003,Z1003⟩,(R u96 Z1623 96),Z2376⟩,⟨⟨(R u107 Z513 107),(R Z3237 u59 59),(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1158,Z3923,Z1158,Z1158⟩,(R u100 Z1832 100),(R u121 Z2523 121)⟩,⟨⟨(R u70 Z676 70),Z3388,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1370,Z4004,Z1370,Z1370⟩,(R u71 Z1993 71),(R u120 (R u100 Z2679 100) 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z2833 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z897,Z3644,Z897,Z897⟩,⟨Z1513,Z4141,Z1513,Z1513⟩,Z2289⟩,⟨⟨(R u1 Z373 1),(R u121 (R u107 Z3041 107) 121),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1045,Z3841,Z1045,Z1045⟩,Z1640,Z2410⟩,⟨⟨Z556,Z3276,Z556,Z556⟩,⟨(R u57 Z1225 57),Z3942,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1874 u5 5),(R Z2562 u58 58)⟩,⟨⟨(R u71 Z721 71),Z3454,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1400 u32 32),Z4025,(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R u120 (R u100 Z2043 100) 120),Z2704⟩⟩,⟨⟨⟨Z188,Z2858,Z188,Z188⟩,⟨Z931,Z3708,Z931,Z931⟩,⟨Z1549,Z4161,Z1549,Z1549⟩,Z2329⟩,⟨⟨Z424,(R u57 Z3112 57),Z424,Z424⟩,⟨Z1079,Z3878,Z1079,Z1079⟩,Z1699,Z2435⟩,⟨⟨(R Z602 u5 5),(R u120 (R u96 Z3308 96) 120),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1263,Z3964,Z1263,Z1263⟩,(R u6 Z1912 6),Z2595⟩,⟨⟨(R u96 Z775 96),Z3506,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨(R u96 Z1418 96),Z4046,(R u96 Z1418 96),(R u96 Z1418 96)⟩,(R u121 Z2100 121),Z2733⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u120 Z2902 120),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z974,Z3763,Z974,Z974⟩,Z1572,Z2356⟩,⟨⟨Z463,(R Z3184 u58 58),Z463,Z463⟩,⟨(R u7 Z1122 7),Z3901,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1746,(R Z2486 u108 108)⟩,⟨⟨(R u6 Z638 6),Z3339,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1320 u122 122),Z3982,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1950 70),Z2642⟩,⟨⟨(R u65 Z826 65),Z3550,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1453,Z4069,Z1453,Z1453⟩,Z2135,Z2762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2797,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z3602,Z875,Z875⟩,⟨Z1488,Z4118,Z1488,Z1488⟩,(R u44 Z2235 44)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 Z2943 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1022,Z3810,Z1022,Z1022⟩,(R u96 Z1627 96),Z2380⟩,⟨⟨Z527,Z3246,Z527,Z527⟩,⟨(R u96 Z1191 96),Z3927,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u100 Z1841 100),(R u121 Z2531 121)⟩,⟨⟨Z686,Z3412,Z686,Z686⟩,⟨Z1374,Z4010,Z1374,Z1374⟩,(R u71 Z2000 71),(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z2837 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z903,Z3663,Z903,Z903⟩,⟨(R u96 Z1518 96),Z4146,(R u96 Z1518 96),(R u96 Z1518 96)⟩,Z2301⟩,⟨⟨(R u1 Z385 1),(R u44 Z3071 44),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1055 u69 69),Z3860,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1653 1),(R u107 Z2414 107)⟩,⟨⟨(R Z575 u108 108),(R u96 Z3294 96),(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1232 57),Z3946,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1883,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z729 71),Z3472,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1404,Z4030,Z1404,Z1404⟩,(R u120 Z2051 120),Z2712⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u120 Z2889 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z939,Z3725,Z939,Z939⟩,(R Z1555 u32 32),Z2333⟩,⟨⟨Z437,(R u57 Z3122 57),Z437,Z437⟩,⟨(R u70 Z1093 70),Z3882,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1717 u36 36),Z2459⟩,⟨⟨Z612,Z3318,Z612,Z612⟩,⟨Z1277,Z3968,Z1277,Z1277⟩,(R u6 Z1923 6),(R Z2615 u59 59)⟩,⟨⟨Z787,Z3512,Z787,Z787⟩,⟨Z1425,Z4052,Z1425,Z1425⟩,(R u121 Z2107 121),Z2745⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u120 Z2907 120),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z978,Z3776,Z978,Z978⟩,Z1578,Z2360⟩,⟨⟨Z472,(R (R Z3206 u122 122) u125 125),Z472,Z472⟩,⟨(R u7 Z1129 7),Z3905,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1773 100),(R u57 Z2493 57)⟩,⟨⟨(R u6 Z647 6),Z3353,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1333,Z3986,Z1333,Z1333⟩,(R u7 Z1962 7),Z2646⟩,⟨⟨(R u65 Z834 65),Z3568,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1457,Z4074,Z1457,Z1457⟩,(R (R Z2164 u108 108) u122 122),(R Z2777 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2818,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z3611,Z882,Z882⟩,⟨Z1500,Z4132,Z1500,Z1500⟩,(R u44 (R (R Z2247 u36 36) u43 43) 44)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u121 Z3027 121),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1031,Z3823,Z1031,Z1031⟩,(R u96 Z1631 96),Z2385⟩,⟨⟨(R u44 Z536 44),(R Z3259 u125 125),(R u44 Z536 44),(R u44 Z536 44)⟩,⟨(R u120 (R u96 Z1198 96) 120),Z3933,(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,(R (R u100 Z1849 100) u108 108),Z2542⟩,⟨⟨(R u7 Z700 7),Z3424,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1379,Z4014,Z1379,Z1379⟩,Z2005,(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z2841 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z916,Z3686,Z916,Z916⟩,⟨(R u96 Z1523 96),Z4151,(R u96 Z1523 96),(R u96 Z1523 96)⟩,Z2306⟩,⟨⟨(R u65 Z399 65),(R (R Z3099 u108 108) u122 122),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1065 6),Z3864,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1670 65),(R u107 Z2419 107)⟩,⟨⟨(R Z579 u108 108),(R u120 (R u96 Z3299 96) 120),(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u121 Z1249 121),Z3950,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1890,Z2583⟩,⟨⟨Z739,Z3483,Z739,Z739⟩,⟨(R u96 Z1408 96),Z4034,(R u96 Z1408 96),(R u96 Z1408 96)⟩,(R u57 Z2072 57),Z2722⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z2894 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z948,Z3739,Z948,Z948⟩,(R u96 Z1563 96),Z2337⟩,⟨⟨Z448,Z3172,Z448,Z448⟩,⟨(R u70 Z1100 70),Z3886,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1724,Z2469⟩,⟨⟨Z619,Z3323,Z619,Z619⟩,⟨(R Z1293 u58 58),Z3974,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1935 70),(R Z2620 u59 59)⟩,⟨⟨(R u1 Z802 1),Z3519,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1433,Z4057,Z1433,Z1433⟩,(R u44 Z2119 44),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u120 Z2911 120),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z985,Z3783,Z985,Z985⟩,(R u96 Z1615 96),Z2365⟩,⟨⟨(R Z496 u43 43),(R Z3210 u122 122),(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u71 Z1144 71),Z3909,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1778 100),(R u57 Z2502 57)⟩,⟨⟨Z656,Z3375,Z656,Z656⟩,⟨(R Z1347 u59 59),Z3994,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1973 7),Z2656⟩,⟨⟨Z845,Z3575,Z845,Z845⟩,⟨Z1465,Z4081,Z1465,Z1465⟩,(R Z2168 u122 122),(R u120 Z2783 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2456732 ok2456732)
