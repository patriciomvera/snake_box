import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2431688 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 140203907735759) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 3342685) (lf 1368103) (lf 1368103)) (node (lf 68723570810925) (lf 138553766936676) (lf 68723570810925) (lf 68723570810925)) (lf 5973401685)) (node (node (lf 927837191354318982) (lf 16443547829) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 837765199746654370) (lf 12885426181) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691421873) (lf 14967070935)) (node (node (lf 48930482233353) (lf 140204310257855) (lf 48930482233353) (lf 48930482233353)) (node (lf 8855301943827497320592) (lf 12885426193) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 127008023109831) (lf 1603340847750594628)) (node (node (lf 10805829787) (lf 3309863) (lf 10805829787) (lf 10805829787)) (node (lf 9076653869361651925158) (lf 12214403126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14966972615) (lf 131407411962059))) (node (node (node (lf 172037) (lf 1657386792662171728) (lf 172037) (lf 172037)) (node (lf 8486285992611741450374) (lf 3359083) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 139100905971885) (lf 104576584825608357357961290)) (node (node (lf 12013707411) (lf 17114783927) (lf 12013707411) (lf 12013707411)) (node (lf 12684992683) (lf 16107217008) (lf 12684992683) (lf 12684992683)) (lf 7121298999747529801888) (lf 9371950412022486253726)) (node (node (lf 7969822190145161576596) (lf 17248952513) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12282388627) (lf 16912449553) (lf 12282388627) (lf 12282388627)) (lf 58829979623499) (lf 130307497435301)) (node (node (lf 10805829785) (lf 3473717) (lf 10805829785) (lf 10805829785)) (node (lf 3825639449) (lf 126456320278586) (lf 3825639449) (lf 3825639449)) (lf 5704933395) (lf 68726792478765))) (node (node (node (lf 1122313) (lf 132507057660081) (lf 1122313) (lf 1122313)) (node (lf 101716705222823) (lf 3506547) (lf 101716705222823) (lf 101716705222823)) (lf 69823216705583) (lf 51133398294557)) (node (node (lf 99516339626131) (lf 8523833403) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468971) (lf 12482723847) (lf 7449468971) (lf 7449468971)) (lf 15235375299) (lf 17248788641)) (node (node (lf 120407194820755) (lf 3383707) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916265447573) (lf 131951596797976) (lf 103916265447573) (lf 103916265447573)) (lf 1679437) (lf 131407277777095)) (node (node (lf 11476967587) (lf 3547567) (lf 11476967587) (lf 11476967587)) (node (lf 833265998702641304) (lf 14362001480) (lf 833265998702641304) (lf 833265998702641304)) (lf 12544200349672429617172) (lf 132507057823949))) (node (node (node (lf 1679533) (lf 1007667) (lf 1679533) (lf 1679533)) (node (lf 1400875) (lf 3441023) (lf 1400875) (lf 1400875)) (lf 140200551866527) (lf 16980353237)) (node (node (lf 87421443301523) (lf 1153060609204125884) (lf 87421443301523) (lf 87421443301523)) (node (lf 62126769446953) (lf 15704342535) (lf 62126769446953) (lf 62126769446953)) (lf 954875284410613892) (lf 6913024067)) (node (node (lf 12684861595) (lf 3227925) (lf 12684861595) (lf 12684861595)) (node (lf 93696104730989123407855638) (lf 139649252048936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15906611405) (lf 131957033582820)) (node (node (lf 88255274378863047984037892) (lf 3342673) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105015911211163) (lf 119861129461846) (lf 105015911211163) (lf 105015911211163)) (lf 103367511432038939215151126) (lf 69826572574799)))) (node (node (node (node (lf 1204357) (lf 131407411994799) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 3375461) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115557187741) (lf 138553901154406) (lf 106115557187741) (lf 106115557187741)) (lf 5973385289)) (node (node (lf 663569) (lf 1040503) (lf 663569) (lf 663569)) (node (lf 1053944579064422562) (lf 14227767301) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115691389089) (lf 14967038159)) (node (node (lf 119307280507029) (lf 1153061708849987774) (lf 119307280507029) (lf 119307280507029)) (node (lf 3959857203) (lf 14227767313) (lf 3959857203) (lf 3959857203)) (lf 1035945575865442438) (lf 130307766132963)) (node (node (lf 10671579287) (lf 3522857) (lf 10671579287) (lf 10671579287)) (node (lf 9076653868811560468630) (lf 125356540198966) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1712209) (lf 1071986469458690218))) (node (node (node (lf 1220741) (lf 1657386792527724592) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 3309933) (lf 1384489) (lf 1384489)) (lf 9298023808194401697948) (lf 122610379350171)) (node (node (lf 801725406134829203) (lf 1144050110474928310) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 15906250925) (lf 17046741118) (lf 15906250925) (lf 15906250925)) (lf 9445602264933327044768) (lf 14967087265)) (node (node (lf 1269787) (lf 3195139) (lf 1269787) (lf 1269787)) (node (lf 1482805) (lf 92369177608216) (lf 1482805) (lf 1482805)) (lf 120410416455883) (lf 9003056068993060733092)) (node (node (lf 12953329821) (lf 3424567) (lf 12953329821) (lf 12953329821)) (node (lf 106115288719541) (lf 139650460008506) (lf 106115288719541) (lf 106115288719541)) (lf 6107586627) (lf 68726792429613))) (node (node (node (lf 756683911430455428) (lf 9445818464107210014928) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128104447402121) (lf 3187075) (lf 128104447402121) (lf 128104447402121)) (lf 106115691405487) (lf 68725718556701)) (node (node (lf 117108525703317) (lf 2072701) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702695) (lf 589831) (lf 11879702695) (lf 11879702695)) (lf 55530236715075) (lf 1153043565163249872)) (node (node (lf 981871590655615122) (lf 3244301) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 134702859460773) (lf 100066832859176) (lf 134702859460773) (lf 134702859460773)) (lf 6241755205) (lf 135805726941351)) (node (node (lf 12013854883) (lf 3227973) (lf 12013854883) (lf 12013854883)) (node (lf 94905178124558541550665770) (lf 15704342600) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 121510330671253) (lf 139104127590605))) (node (node (node (lf 647185) (lf 13651140118577370775602) (lf 647185) (lf 647185)) (node (lf 10994520702001000833058) (lf 1089543) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9371810785588751548590) (lf 139103053717709)) (node (node (lf 118208171548823) (lf 14093884496544902529118) (lf 118208171548823) (lf 118208171548823)) (node (lf 97318524526761) (lf 16912449543) (lf 97318524526761) (lf 97318524526761)) (lf 1026937276964839556) (lf 15504023779)) (node (node (lf 14832378013) (lf 3162395) (lf 14832378013) (lf 14832378013)) (node (lf 101717107957927) (lf 12080185396) (lf 101717107957927) (lf 101717107957927)) (lf 6376005711) (lf 131957033566376)) (node (node (lf 99517413499043) (lf 3424597) (lf 99517413499043) (lf 99517413499043)) (node (lf 855787295844155546) (lf 131955757547606) (lf 855787295844155546) (lf 855787295844155546)) (lf 135804653084887) (lf 61030076833839)))) (node (node (node (node (lf 1335431) (lf 140203773452463) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 3506533) (lf 100617059377319) (lf 100617059377319)) (node (lf 139100906021045) (lf 139653681234026) (lf 139100906021045) (lf 139100906021045)) (lf 119311441764505)) (node (node (lf 1712273) (lf 8523800679) (lf 1712273) (lf 1712273)) (node (lf 7315234859) (lf 14630821978) (lf 7315234859) (lf 7315234859)) (lf 106115557171377) (lf 17114587295)) (node (node (lf 119309428007063) (lf 17249067261) (lf 119309428007063) (lf 119309428007063)) (node (lf 3959840803) (lf 14630469649) (lf 3959840803) (lf 3959840803)) (lf 48933703852101) (lf 125909316706469)) (node (node (lf 14966579351) (lf 3309867) (lf 14966579351) (lf 14966579351)) (node (lf 3825655861) (lf 138550679928886) (lf 3825655861) (lf 3825655861)) (lf 14027448525) (lf 1941613))) (node (node (node (lf 73735) (lf 132507192107185) (lf 73735) (lf 73735)) (node (lf 31338833174537) (lf 3408241) (lf 31338833174537) (lf 31338833174537)) (lf 1564735) (lf 999920078253801626)) (node (node (lf 29139004497941) (lf 7919566904) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 10200743943) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5033730115) (lf 17248805073)) (node (node (lf 10404368998033204142098) (lf 3293443) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339638464533) (lf 105563317338136) (lf 31339638464533) (lf 31339638464533)) (lf 129207314784459) (lf 13208400242012121219142)) (node (node (lf 2617548835) (lf 3391803) (lf 2617548835) (lf 2617548835)) (node (lf 106115288719513) (lf 119859653066816) (lf 106115288719513) (lf 106115288719513)) (lf 48933972369477) (lf 132507057873101))) (node (node (node (lf 9887797121271134814212) (lf 9445818464106941382832) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447385737) (lf 3416479) (lf 128104447385737) (lf 128104447385737)) (lf 106115691372703) (lf 16980353243)) (node (node (lf 7822122132367603810436) (lf 14020088513050138345532) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226795) (lf 14362001415) (lf 12819226795) (lf 12819226795)) (lf 55530505183301) (lf 1153043564894748832)) (node (node (lf 1946378261) (lf 3162383) (lf 1946378261) (lf 1946378261)) (node (lf 9002839869819446395028) (lf 116559507521576) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 13758980293) (lf 8781695141208057757862)) (node (node (lf 29139809902627) (lf 3408201) (lf 29139809902627) (lf 29139809902627)) (node (lf 105016045559987) (lf 117661971955796) (lf 105016045559987) (lf 105016045559987)) (lf 1098999269854716052) (lf 8855504637150434525356))) (node (node (node (lf 9961593105864873607174) (lf 2023651) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361732267) (lf 1187973) (lf 129204361732267) (lf 129204361732267)) (lf 9371806279240076607646) (lf 52232909938767)) (node (node (lf 118209782145171) (lf 115457101795695841518534718) (lf 118209782145171) (lf 118209782145171)) (node (lf 132503030849705) (lf 10200743953) (lf 132503030849705) (lf 132503030849705)) (lf 56630151028807) (lf 15772475619)) (node (node (lf 8117414157133615939732) (lf 3178785) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101717107859607) (lf 125356405981236) (lf 101717107859607) (lf 101717107859607)) (lf 7449862223) (lf 61030076801067)) (node (node (lf 125905692598437) (lf 3408215) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738222026805) (lf 126458467762266) (lf 35738222026805) (lf 35738222026805)) (lf 1108007568621101254) (lf 69826438291503)))) (node (node (node (node (lf 1597603) (lf 9372026984762365821102) (lf 1597603) (lf 1597603)) (node (lf 127005338427555) (lf 3424615) (lf 127005338427555) (lf 127005338427555)) (lf 106115557138589) (lf 1794139)) (node (node (lf 5570256915) (lf 7986798647) (lf 5570256915) (lf 5570256915)) (node (lf 4094009381) (lf 15436128358) (lf 4094009381) (lf 4094009381)) (lf 141300197728433) (lf 140202699612367)) (node (node (lf 119309428007061) (lf 17249067201) (lf 119309428007061) (lf 119309428007061)) (node (lf 12148170915) (lf 15436226662) (lf 12148170915) (lf 12148170915)) (lf 12101460473106039095304) (lf 134705812644037)) (node (node (lf 10625473221738958618640) (lf 3326257) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 35737953542185) (lf 116560715481146) (lf 35737953542185) (lf 35737953542185)) (lf 1080978823360118928) (lf 68726792478821))) (node (node (node (lf 1122439) (lf 132507191877809) (lf 1122439) (lf 1122439)) (node (lf 10920724719606218145800) (lf 3359091) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 69823350956063) (lf 122060489179290)) (node (node (lf 83418980732527781374738436) (lf 8389615707) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228259887) (lf 12080021511) (lf 4228259887) (lf 4228259887)) (lf 13624713411) (lf 17248788697)) (node (node (lf 102814874558611) (lf 3449251) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464594523139899412) (lf 119856968712216) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129207314768067) (lf 108203214782563297027211302)) (node (node (lf 6644097059) (lf 3350935) (lf 6644097059) (lf 6644097059)) (node (lf 101716973658265) (lf 131954281152576) (lf 101716973658265) (lf 101716973658265)) (lf 48933972254741) (lf 130307900350637))) (node (node (node (lf 1417349) (lf 974931) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034123428) (lf 3539325) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 105015911309487) (lf 121510733455517)) (node (node (lf 47832446984211) (lf 139104664527037) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040583343) (lf 15301640199) (lf 16040583343) (lf 16040583343)) (lf 117111747289283) (lf 7181475939)) (node (node (lf 6241361941) (lf 3293455) (lf 6241361941) (lf 6241361941)) (node (lf 34638441930803) (lf 126455112319016) (lf 34638441930803) (lf 34638441930803)) (lf 14832771277) (lf 132506789404901)) (node (node (lf 55528357437477) (lf 3342667) (lf 55528357437477) (lf 55528357437477)) (node (lf 103916399648923) (lf 128657088397396) (lf 103916399648923) (lf 103916399648923)) (lf 52232775721043) (lf 1957999))) (node (node (node (lf 1695879) (lf 16980549861) (lf 1695879) (lf 1695879)) (node (lf 102816082649251) (lf 12080685108) (lf 102816082649251) (lf 102816082649251)) (lf 11806208975238779568176) (lf 69825364451359)) (node (node (lf 7896026205551489900678) (lf 141304358887647) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132504104607917) (lf 12080021521) (lf 132504104607917) (lf 132504104607917)) (lf 98530627489893313900199942) (lf 15772442787)) (node (node (lf 6375612447) (lf 3178789) (lf 6375612447) (lf 6375612447)) (node (lf 105015642742935) (lf 138550545711156) (lf 105015642742935) (lf 105015642742935)) (lf 16040730831) (lf 131407546245291)) (node (node (lf 8412490009117514285188) (lf 3359067) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 68723570860085) (lf 139652607492186) (lf 68723570860085) (lf 68723570860085)) (lf 9076798002144061472918) (lf 132507192090799))))) (node (node (node (node (node (lf 286727) (lf 140203907735727) (lf 286727) (lf 286727)) (node (lf 56628540153895) (lf 3318163) (lf 56628540153895) (lf 56628540153895)) (node (lf 68723570810909) (lf 139653278580836) (lf 68723570810909) (lf 68723570810909)) (lf 48934106603545)) (node (node (lf 139273) (lf 16443416757) (lf 139273) (lf 139273)) (node (lf 1053937981860438178) (lf 12885991488) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691421857) (lf 14967070927)) (node (node (lf 88520954929301) (lf 140203773386943) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855301943827497287824) (lf 12886089792) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 963883583311200390) (lf 1603340847750594596)) (node (node (lf 10805829783) (lf 3408169) (lf 10805829783) (lf 10805829783)) (node (lf 9076653869361651925142) (lf 116560447045686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16040714439) (lf 131407411765419))) (node (node (node (lf 303109) (lf 1657386792662171696) (lf 303109) (lf 303109)) (node (lf 8486322021408760414342) (lf 3391851) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 139100905971869) (lf 104576584825608357357961242)) (node (node (lf 10403111059) (lf 16577781975) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 16912449541) (lf 15906218155) (lf 15906218155)) (lf 9445602264933595545776) (lf 14967087321)) (node (node (lf 7969822186296669536392) (lf 1157564759124345024) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12550824099) (lf 16912621692) (lf 12550824099) (lf 12550824099)) (lf 58829979607107) (lf 9003074085041039229124)) (node (node (lf 12953329823) (lf 3506485) (lf 12953329823) (lf 12953329823)) (node (lf 4362543145) (lf 128655343566906) (lf 4362543145) (lf 4362543145)) (lf 6107619411) (lf 68727060930661))) (node (node (node (lf 40134926082057) (lf 141303419314385) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824393) (lf 3539315) (lf 97318121824393) (lf 97318121824393)) (lf 69823216705567) (lf 68725718605901)) (node (node (lf 117108525670547) (lf 8255266907) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243495) (lf 12483354682) (lf 4228243495) (lf 4228243495)) (lf 1017924579749298371) (lf 17248755921)) (node (node (lf 120409073901723) (lf 3211529) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716973625493) (lf 138548666662936) (lf 101716973625493) (lf 101716973625493)) (lf 6241755211) (lf 131407277777063)) (node (node (lf 12013838499) (lf 3457347) (lf 12013838499) (lf 12013838499)) (node (lf 864792845495894168) (lf 14630469704) (lf 864792845495894168) (lf 864792845495894168)) (lf 121510599237829) (lf 132507057823917))) (node (node (node (lf 918828892453732484) (lf 811091) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831877675) (lf 3473791) (lf 58827831877675) (lf 58827831877675)) (lf 140200551833775) (lf 14832803997)) (node (node (lf 100615582834835) (lf 1153060608667254972) (lf 100615582834835) (lf 100615582834835)) (node (lf 91880723694654925561987088) (lf 15704580202) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1026932878448541828) (lf 6913024035)) (node (node (lf 14832345243) (lf 3277077) (lf 14832345243) (lf 14832345243)) (node (lf 93696104703966975552176150) (lf 100067638165556) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 8707854109071898132676) (lf 1080992019110461608)) (node (node (lf 95119098552483) (lf 3342675) (lf 95119098552483) (lf 95119098552483)) (node (lf 102816351084699) (lf 125358687682646) (lf 102816351084699) (lf 102816351084699)) (lf 103367511405016791359471638) (lf 69826572574767)))) (node (node (node (node (lf 1335429) (lf 140203773485263) (lf 1335429) (lf 1335429)) (node (lf 96218610196643) (lf 3391845) (lf 96218610196643) (lf 96218610196643)) (node (lf 139101174472891) (lf 139653412798566) (lf 139101174472891) (lf 139101174472891)) (lf 5973385241)) (node (node (lf 1187977) (lf 974951) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 14228168788) (lf 1417261) (lf 1417261)) (lf 141300197744825) (lf 17114587351)) (node (node (lf 88520954929289) (lf 1153061708313116862) (lf 88520954929289) (lf 88520954929289)) (node (lf 3557187619) (lf 14228267092) (lf 3557187619) (lf 3557187619)) (lf 44535120453701) (lf 128108474425541)) (node (node (lf 12819095707) (lf 3162411) (lf 12819095707) (lf 12819095707)) (node (lf 1515577) (lf 126456051843126) (lf 1515577) (lf 1515577)) (lf 62127843418185) (lf 1071986469458493610))) (node (node (node (lf 1351813) (lf 132507192107241) (lf 1351813) (lf 1351813)) (node (lf 26940786663461) (lf 3342701) (lf 26940786663461) (lf 26940786663461)) (lf 9298023808194401632412) (lf 121510733373595)) (node (node (lf 1220629) (lf 966744) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 139271) (lf 12684992677) (lf 12684992677)) (lf 9445602263833815416992) (lf 14967054545)) (node (node (lf 50029725442067) (lf 3219847) (lf 50029725442067) (lf 50029725442067)) (node (lf 33538661834789) (lf 98966247473176) (lf 33538661834789) (lf 33538661834789)) (lf 129206509478091) (lf 9003074083391570215076)) (node (node (lf 12953329817) (lf 3473719) (lf 12953329817) (lf 12953329817)) (node (lf 101717107974313) (lf 12885491776) (lf 101717107974313) (lf 101717107974313)) (lf 6107586579) (lf 110016382146554406048989228))) (node (node (node (lf 237585) (lf 9445818464107210014896) (lf 237585) (lf 237585)) (node (lf 97318121808009) (lf 3219847) (lf 97318121808009) (lf 97318121808009)) (lf 106115691405471) (lf 12839352759550854397980)) (node (node (lf 117110136316053) (lf 1711436586065690716) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819243183) (lf 1105992) (lf 12819243183) (lf 12819243183)) (lf 55530505150531) (lf 999920078052524192)) (node (node (lf 981886983952629915) (lf 3260685) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 6936804533563976614036) (lf 102265856147496) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 7315497029) (lf 131407143297191)) (node (node (lf 12013887651) (lf 3162439) (lf 12013887651) (lf 12013887651)) (node (lf 94905178124558541550665754) (lf 16107044936) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 134705007206549) (lf 139104127590573))) (node (node (node (lf 253959) (lf 2023669) (lf 253959) (lf 253959)) (node (lf 10994736874783114616866) (lf 1106053) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9371810785588751548574) (lf 139103053717661)) (node (node (lf 118209782161559) (lf 14093884496544902529086) (lf 118209782161559) (lf 118209782161559)) (node (lf 106114751783085) (lf 16912539772) (lf 106114751783085) (lf 106114751783085)) (lf 1630279) (lf 15772459235)) (node (node (lf 12684861589) (lf 3195163) (lf 12684861589) (lf 12684861589)) (node (lf 105015777091751) (lf 116560312827956) (lf 105015777091751) (lf 105015777091751)) (lf 7449747535) (lf 1925227)) (node (node (lf 125905692565667) (lf 3473749) (lf 125905692565667) (lf 125905692565667)) (node (lf 846779546229620890) (lf 138552827412566) (lf 846779546229620890) (lf 846779546229620890)) (lf 122610110881943) (lf 69826438324303)))) (node (node (node (node (lf 1597575) (lf 9372026984762366017742) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 3539301) (lf 127005338443943) (lf 127005338443943)) (node (lf 139100906021037) (lf 138554572243056) (lf 139100906021037) (lf 139100906021037)) (lf 14564384921)) (node (node (lf 1204243) (lf 8523800663) (lf 1204243) (lf 1204243)) (node (lf 3288703013) (lf 15301640197) (lf 3288703013) (lf 3288703013)) (lf 106115557171361) (lf 122610245099727)) (node (node (lf 88520954912905) (lf 141304359002305) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959840787) (lf 15301640209) (lf 3959840787) (lf 3959840787)) (lf 12101460473106039095364) (lf 134706081112293)) (node (node (lf 14966841503) (lf 3178801) (lf 14966841503) (lf 14966841503)) (node (lf 4362543159) (lf 139650191573046) (lf 4362543159) (lf 4362543159)) (lf 132505178595533) (lf 62129722712165))) (node (node (node (lf 188423) (lf 141303419363561) (lf 188423) (lf 188423)) (node (lf 31339370061861) (lf 3441009) (lf 31339370061861) (lf 31339370061861)) (lf 35738356244535) (lf 122060556427418)) (node (node (lf 46732801155093) (lf 720952) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 10201653272) (lf 1433647) (lf 1433647)) (lf 5033746499) (lf 14966988961)) (node (node (lf 87421711769747) (lf 3326211) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363464596172608782372) (lf 10201137176) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 120410416439491) (lf 13208400242012121219110)) (node (node (lf 2885984291) (lf 3440955) (lf 2885984291) (lf 2885984291)) (node (lf 101717107875993) (lf 125357211287616) (lf 101717107875993) (lf 101717107875993)) (lf 51132995624981) (lf 132507057873069))) (node (node (node (lf 1286289) (lf 9445818463007429755056) (lf 1286289) (lf 1286289)) (node (lf 128105521225897) (lf 3441021) (lf 128105521225897) (lf 128105521225897)) (lf 140200686117047) (lf 14832853149)) (node (node (lf 7822230218758660702340) (lf 141304224653533) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040452267) (lf 14362402902) (lf 16040452267) (lf 16040452267)) (lf 55531042054213) (lf 1153042465383121056)) (node (node (lf 6241361947) (lf 3211535) (lf 6241361947) (lf 6241361947)) (node (lf 9002857884217955877012) (lf 117659019165736) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14832738507) (lf 9076843046387410583718)) (node (node (lf 55528088969251) (lf 3457353) (lf 55528088969251) (lf 55528088969251)) (node (lf 105016045559979) (lf 119860995244116) (lf 105016045559979) (lf 105016045559979)) (lf 1098997070629994644) (lf 9298240007368015970476))) (node (node (node (lf 1302673) (lf 2023603) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 10201636888) (lf 102815948431523) (lf 102815948431523)) (lf 1581121) (lf 69825364451415)) (node (node (lf 118209782210711) (lf 141304358953199) (lf 118209782210711) (lf 118209782210711)) (node (lf 132504104607919) (lf 10201735192) (lf 132504104607919) (lf 132504104607919)) (lf 56630687899719) (lf 15504007363)) (node (node (lf 1302559) (lf 3211553) (lf 1302559) (lf 1302559)) (node (lf 135802102669479) (lf 126455917625396) (lf 135802102669479) (lf 135802102669479)) (lf 14027448523) (lf 109412288176133265261609034)) (node (node (lf 125906229469349) (lf 3424599) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723839311931) (lf 128657491050586) (lf 68723839311931) (lf 68723839311931)) (lf 999917878962077846) (lf 132507192090855)))) (node (node (node (node (lf 873787397950718084) (lf 9372026984762097385646) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875298467) (lf 3457383) (lf 127005875298467) (lf 127005875298467)) (lf 139101174472885) (lf 52233044189259)) (node (node (lf 82814444134824463330082835) (lf 7986667575) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315234853) (lf 15704342533) (lf 7315234853) (lf 7315234853)) (lf 141300197728417) (lf 140202699612319)) (node (node (lf 119309428072601) (lf 17249050865) (lf 119309428072601) (lf 119309428072601)) (node (lf 12148170899) (lf 15704342545) (lf 12148170899) (lf 12148170899)) (lf 12101460473106039078920) (lf 134705812644005)) (node (node (lf 106113677910173) (lf 3375413) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362543157) (lf 117660227125306) (lf 4362543157) (lf 4362543157)) (lf 5839167571) (lf 59930565189709))) (node (node (node (lf 1237127) (lf 141303419347177) (lf 1237127) (lf 1237127)) (node (lf 97318121824421) (lf 3391859) (lf 97318121824421) (lf 97318121824421)) (lf 34638576148527) (lf 1810525)) (node (node (lf 86321931657363) (lf 8389615675) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449485359) (lf 12080701492) (lf 7449485359) (lf 7449485359)) (lf 15235326147) (lf 14832836769)) (node (node (lf 120407060603027) (lf 3482023) (lf 120407060603027) (lf 120407060603027)) (node (lf 103915996995733) (lf 125354526933016) (lf 103915996995733) (lf 103915996995733)) (lf 981897982156300482) (lf 131407277777123)) (node (node (lf 6644129827) (lf 3408193) (lf 6644129827) (lf 6644129827)) (node (lf 106115288604825) (lf 138551351017536) (lf 106115288604825) (lf 106115288604825)) (lf 12544200349672429731908) (lf 139104127639757))) (node (node (node (lf 1679493) (lf 974899) (lf 1679493) (lf 1679493)) (node (lf 8560118005452542083208) (lf 3359103) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 105015911309471) (lf 139103053766861)) (node (node (lf 47832447049751) (lf 139104664395965) (lf 47832447049751) (lf 47832447049751)) (node (lf 8781505959783715651750) (lf 15301927012) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 125907840311491) (lf 6778806339)) (node (node (lf 6241624093) (lf 3326223) (lf 6241624093) (lf 6241624093)) (node (lf 34638441930791) (lf 128654135607336) (lf 34638441930791) (lf 34638441930791)) (lf 15906513101) (lf 128108608659625)) (node (node (lf 55528894308389) (lf 3178833) (lf 55528894308389) (lf 55528894308389)) (node (lf 103916399583387) (lf 131955623329876) (lf 103916399583387) (lf 103916399583387)) (lf 52232775721031) (lf 62129856929895))) (node (node (node (lf 1433759) (lf 16980549845) (lf 1433759) (lf 1433759)) (node (lf 129204361715875) (lf 12214255621) (lf 129204361715875) (lf 129204361715875)) (lf 11806208975238779568160) (lf 69825364418639)) (node (node (lf 7896026205551422750854) (lf 141304358887615) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132504104607913) (lf 12080783412) (lf 132504104607913) (lf 132504104607913)) (lf 118211393151171) (lf 8634112179769926238370)) (node (node (lf 4228112411) (lf 3227941) (lf 4228112411) (lf 4228112411)) (node (lf 135802505322663) (lf 139650057355316) (lf 135802505322663) (lf 135802505322663)) (lf 13893198023) (lf 130307900334283)) (node (node (lf 8412526037914533249156) (lf 3391835) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 68723570860077) (lf 126459138850916) (lf 68723570860077) (lf 68723570860077)) (lf 1108007568553853078) (lf 140203907735783))))) (node (node (node (node (node (lf 286739) (lf 140203773485287) (lf 286739) (lf 286739)) (node (lf 56628540137507) (lf 3342687) (lf 56628540137507) (lf 56628540137507)) (node (lf 106115557187765) (lf 128658296356966) (lf 106115557187765) (lf 106115557187765)) (lf 5973401673)) (node (node (lf 270353) (lf 1135041811574325428) (lf 270353) (lf 270353)) (node (lf 1053944579064430763) (lf 589829) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 141300197744829) (lf 17114587355)) (node (node (lf 84122774184073) (lf 1153061708850118878) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466419) (lf 589841) (lf 1466419) (lf 1466419)) (lf 1035941177349128326) (lf 1603336999258325028)) (node (node (lf 12819112095) (lf 3424553) (lf 12819112095) (lf 12819112095)) (node (lf 9076626847213796245654) (lf 117659958689846) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16040845519) (lf 129207851638955))) (node (node (node (lf 565253) (lf 13577312605488510795824) (lf 565253) (lf 565253)) (node (lf 8486322024707362447494) (lf 3441003) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 7084401006900703232156) (lf 104576584825607806998102042)) (node (node (lf 12013723795) (lf 16577781943) (lf 12013723795) (lf 12013723795)) (node (lf 11879686309) (lf 16912523388) (lf 11879686309) (lf 11879686309)) (lf 9445602264933595545760) (lf 14967087313)) (node (node (lf 7969822190145161576584) (lf 3162371) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12550824083) (lf 17046683665) (lf 12550824083) (lf 12550824083)) (lf 12175256455500821782594) (lf 9003074085041039229092)) (node (node (lf 106113677893785) (lf 3522869) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362543129) (lf 131953878499386) (lf 4362543129) (lf 4362543129)) (lf 5839151171) (lf 68727060930605))) (node (node (node (lf 79790579942186610048679940) (lf 141303419314353) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289447) (lf 3252619) (lf 128104984289447) (lf 128104984289447)) (lf 96114251527134608856825886) (lf 68725718605853)) (node (node (lf 117110136283283) (lf 8255266875) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 12885426183) (lf 7449468967) (lf 7449468967)) (lf 1613893) (lf 17248755873)) (node (node (lf 120409073868947) (lf 3178765) (lf 120409073868947) (lf 120409073868947)) (node (lf 134702591025317) (lf 139648178307096) (lf 134702591025317) (lf 134702591025317)) (lf 5436448837) (lf 135805324288167)) (node (node (lf 15235063971) (lf 3490115) (lf 15235063971) (lf 15235063971)) (node (lf 864792845361676440) (lf 15301640264) (lf 864792845361676440) (lf 864792845361676440)) (lf 121510599237781) (lf 139104396091597))) (node (node (node (lf 253969) (lf 811059) (lf 253969) (lf 253969)) (node (lf 58827831894059) (lf 3539327) (lf 58827831894059) (lf 58827831894059)) (lf 140200551833759) (lf 16980353229)) (node (node (lf 118207768879251) (lf 1139544861982818492) (lf 118207768879251) (lf 118207768879251)) (node (lf 91882494649641645491191824) (lf 16107044871) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1026937276495052932) (lf 7181459523)) (node (node (lf 10805813397) (lf 3227927) (lf 10805813397) (lf 10805813397)) (node (lf 93696104730989123407757334) (lf 102266661453876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1695823) (lf 128108541542568)) (node (node (lf 99517145063587) (lf 3375445) (lf 99517145063587) (lf 99517145063587)) (node (lf 855787295844221098) (lf 126458199326806) (lf 855787295844221098) (lf 855787295844221098)) (lf 103367511432038389123694614) (lf 69826438324327)))) (node (node (node (node (lf 1597573) (lf 140203773485231) (lf 1597573) (lf 1597573)) (node (lf 100616656707747) (lf 3424613) (lf 100616656707747) (lf 100616656707747)) (node (lf 103916399665325) (lf 131957099724906) (lf 103916399665325) (lf 103916399665325)) (lf 5973286937)) (node (node (lf 1319057) (lf 974935) (lf 1319057) (lf 1319057)) (node (lf 3020251173) (lf 14362001413) (lf 3020251173) (lf 3020251173)) (lf 106115691323553) (lf 14967038111)) (node (node (lf 119307817394327) (lf 1148553160883421374) (lf 119307817394327) (lf 119307817394327)) (node (lf 3557187603) (lf 14362001425) (lf 3557187603) (lf 3557187603)) (lf 48933166964805) (lf 128108474425509)) (node (node (lf 14966579355) (lf 3195179) (lf 14966579355) (lf 14966579355)) (node (lf 35737953558581) (lf 128655075131446) (lf 35737953558581) (lf 35737953558581)) (lf 12396576851988690042896) (lf 1062978719843958954))) (node (node (node (lf 1613957) (lf 141303419363565) (lf 1613957) (lf 1613957)) (node (lf 31338833174565) (lf 3285391) (lf 31338833174565) (lf 31338833174565)) (lf 9298010295745849426076) (lf 122610245001371)) (node (node (lf 29139004465171) (lf 966712) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906218149) (lf 1105937) (lf 15906218149) (lf 15906218149)) (lf 1597507) (lf 17248805081)) (node (node (lf 50031738724379) (lf 3227907) (lf 50031738724379) (lf 50031738724379)) (node (lf 29140480991253) (lf 100065759117336) (lf 29140480991253) (lf 29140480991253)) (lf 120410282221763) (lf 9003074085041038983332)) (node (node (lf 7084274890716363292816) (lf 3522871) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 101717107974297) (lf 116561118134336) (lf 101717107974297) (lf 101717107974297)) (lf 102157552558725185994768402) (lf 132507057873125))) (node (node (node (lf 368657) (lf 8892402629997261095088) (lf 368657) (lf 368657)) (node (lf 128104984289445) (lf 3375485) (lf 128104984289445) (lf 128104984289445)) (lf 140200686117051) (lf 14832853205)) (node (node (lf 117110136348821) (lf 1711436586065690684) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040468655) (lf 14227767303) (lf 16040468655) (lf 16040468655)) (lf 55531042021443) (lf 1153043565163249824)) (node (node (lf 981886983952621714) (lf 3293453) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9002857885867424759972) (lf 105564391079976) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 7315628109) (lf 9076870068535266394310)) (node (node (lf 8338730055520019054755) (lf 3211591) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 94905178115550791936065562) (lf 16912449608) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1098999269854716100) (lf 9298240007368016167116))) (node (node (node (lf 385031) (lf 2007267) (lf 385031) (lf 385031)) (node (lf 96218878664867) (lf 139269) (lf 96218878664867) (lf 96218878664867)) (lf 9371810785588751483038) (lf 9298154428528259072156)) (node (node (lf 100615985488019) (lf 14093884496544902398014) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030849709) (lf 17046683655) (lf 132503030849709) (lf 132503030849709)) (lf 47833655337027) (lf 15369789635)) (node (node (lf 14832345237) (lf 3244315) (lf 14832345237) (lf 14832345237)) (node (lf 105015777091735) (lf 117659824472116) (lf 105015777091735) (lf 105015777091735)) (lf 5302214727) (lf 61030211084363)) (node (node (lf 125906229436579) (lf 3490133) (lf 125906229436579) (lf 125906229436579)) (node (lf 855786745484361882) (lf 139652339056726) (lf 855786745484361882) (lf 855786745484361882)) (lf 119311441649815) (lf 69826438324271)))) (node (node (node (node (lf 1335443) (lf 9372026984762366017710) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 3359079) (lf 127005875314855) (lf 127005875314855)) (node (lf 139100906021021) (lf 139654083887216) (lf 139100906021021) (lf 139100906021021)) (lf 14564368537)) (node (node (lf 1812111379) (lf 8523800631) (lf 1812111379) (lf 1812111379)) (node (lf 4094042157) (lf 15301910628) (lf 4094042157) (lf 4094042157)) (lf 141300197728441) (lf 140202699612375)) (node (node (lf 101715631349909) (lf 17249067249) (lf 101715631349909) (lf 101715631349909)) (node (lf 12282405043) (lf 15302008932) (lf 12282405043) (lf 12282405043)) (lf 12101424440460528091144) (lf 130307766132933)) (node (node (lf 8191210140627843104918) (lf 3211569) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 3825655849) (lf 105565599039546) (lf 3825655849) (lf 3825655849)) (lf 16174948559) (lf 68727060930667))) (node (node (node (lf 319495) (lf 132507192074449) (lf 319495) (lf 319495)) (node (lf 31338833158153) (lf 3457393) (lf 31338833158153) (lf 31338833158153)) (lf 69823350956091) (lf 999920078253801626)) (node (node (lf 46732801187861) (lf 8523849851) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719403) (lf 11274616839) (lf 3288719403) (lf 3288719403)) (lf 97322144410151951708749891) (lf 17248805025)) (node (node (lf 102815008792731) (lf 3350935) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608782356) (lf 116558433779736) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129206509461699) (lf 13208400238163494748198)) (node (node (lf 6644080675) (lf 3522875) (lf 6644080675) (lf 6644080675)) (node (lf 106115288703145) (lf 126456722931776) (lf 106115288703145) (lf 106115288703145)) (lf 51133264076869) (lf 139104127639781))) (node (node (node (lf 1679505) (lf 1007735) (lf 1679505) (lf 1679505)) (node (lf 128104984289417) (lf 3473789) (lf 128104984289417) (lf 128104984289417)) (lf 140200686117039) (lf 121510733455565)) (node (node (lf 7822230220957683957892) (lf 141304224653501) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226791) (lf 14630469639) (lf 12819226791) (lf 12819226791)) (lf 55531042086981) (lf 1859683)) (node (node (lf 2214830101) (lf 3244303) (lf 2214830101) (lf 2214830101)) (node (lf 9002857885867424645268) (lf 119858042454056) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 15906480331) (lf 9076870068535266164902)) (node (node (lf 55528894275619) (lf 3490121) (lf 55528894275619) (lf 55528894275619)) (node (lf 105016045559963) (lf 125358553464916) (lf 105016045559963) (lf 105016045559963)) (lf 1098999269653250196) (lf 9298226494919463764140))) (node (node (node (lf 1302663) (lf 1859763) (lf 1302663) (lf 1302663)) (node (lf 129204227498147) (lf 11275378728) (lf 129204227498147) (lf 129204227498147)) (lf 35738356260913) (lf 52232909938719)) (node (node (lf 6715326495144419672198) (lf 141304358953183) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106114751766697) (lf 11274616849) (lf 106114751766697) (lf 106114751766697)) (lf 56630687883331) (lf 15504007331)) (node (node (lf 2214846491) (lf 3277089) (lf 2214846491) (lf 2214846491)) (node (lf 105015642841255) (lf 128654940913716) (lf 105015642841255) (lf 105015642841255)) (lf 14027448519) (lf 109412288176133265261609002)) (node (node (lf 125906229502117) (lf 3473751) (lf 125906229502117) (lf 125906229502117)) (node (lf 33539064504365) (lf 131956025983066) (lf 33539064504365) (lf 33539064504365)) (lf 1108007568621101206) (lf 140203907735787)))) (node (node (node (node (lf 1089541) (lf 9372022478413690945710) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 3506535) (lf 127005875364007) (lf 127005875364007)) (lf 139101174472877) (lf 51133398278171)) (node (node (lf 10134659219) (lf 17114783975) (lf 10134659219) (lf 10134659219)) (node (lf 11879686315) (lf 15704563818) (lf 11879686315) (lf 11879686315)) (lf 141300197695649) (lf 140202699579599)) (node (node (lf 6789122479188201341064) (lf 141304224686273) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550856883) (lf 15704662122) (lf 12550856883) (lf 12550856883)) (lf 1663051) (lf 128108474179749)) (node (node (lf 10805829789) (lf 3391797) (lf 10805829789) (lf 10805829789)) (node (lf 31339638497305) (lf 119859250413626) (lf 31339638497305) (lf 31339638497305)) (lf 6107603027) (lf 59930565189677))) (node (node (node (lf 1368199) (lf 132507057856721) (lf 1368199) (lf 1368199)) (node (lf 92919941079177) (lf 3424627) (lf 92919941079177) (lf 92919941079177)) (lf 34638576148511) (lf 51133398294605)) (node (node (lf 99516071190675) (lf 8523833451) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 12214255623) (lf 3154468903) (lf 3154468903)) (lf 13624729795) (lf 17248788689)) (node (node (lf 120409073885339) (lf 3514795) (lf 120409073885339) (lf 120409073885339)) (node (lf 99517816152213) (lf 126454038577176) (lf 99517816152213) (lf 99517816152213)) (lf 1053955576194228418) (lf 128108608643271)) (node (node (lf 87650737709102135901454371) (lf 3440961) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 864792845495992488) (lf 139650862661696) (lf 864792845495992488) (lf 864792845495992488)) (lf 12544200349672429731860) (lf 139104127639725))) (node (node (node (lf 1417373) (lf 1007715) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123400) (lf 3383707) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551866551) (lf 139103053766813)) (node (node (lf 84022336846697872777953286) (lf 1153060609204256988) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1450033) (lf 15435874311) (lf 1450033) (lf 1450033)) (lf 125908377182403) (lf 6778806307)) (node (node (lf 10805813403) (lf 3490067) (lf 10805813403) (lf 10805813403)) (node (lf 31339772698647) (lf 131952670539816) (lf 31339772698647) (lf 31339772698647)) (lf 14832738501) (lf 132506789404841)) (node (node (lf 55528894341157) (lf 3211601) (lf 55528894341157) (lf 55528894341157)) (node (lf 105015911276715) (lf 138552693194836) (lf 105015911276715) (lf 105015911276715)) (lf 48934106488855) (lf 69826572574827))) (node (node (node (lf 1695903) (lf 16980549813) (lf 1695903) (lf 1695903)) (node (lf 129205167055019) (lf 12214902838) (lf 129205167055019) (lf 129205167055019)) (lf 11806208974138999439392) (lf 69825364418591)) (node (node (lf 1253401) (lf 141304358756543) (lf 1253401) (lf 1253401)) (node (lf 7084346957107568115856) (lf 12214255633) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 127007486173379) (lf 1876069)) (node (node (lf 6375596059) (lf 3309861) (lf 6375596059) (lf 6375596059)) (node (lf 135802505322647) (lf 102266795671606) (lf 135802505322647) (lf 135802505322647)) (lf 14966972619) (lf 130307900334251)) (node (node (lf 8412526040113556504708) (lf 3178845) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 68723570860061) (lf 128658162139236) (lf 68723570860061) (lf 68723570860061)) (lf 1777753) (lf 132507192058063))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131407411994831) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88858040197222780681601030) (lf 3514795) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115557187757) (lf 131956831289446) (lf 106115557187757) (lf 106115557187757)) (lf 5973401625)) (node (node (lf 401425) (lf 2023543) (lf 401425) (lf 401425)) (node (lf 1053944578930204834) (lf 1089608) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 106115691389105) (lf 14967070879)) (node (node (lf 101715094462613) (lf 1153061708850118846) (lf 101715094462613) (lf 101715094462613)) (node (lf 3691421747) (lf 1187912) (lf 3691421747) (lf 3691421747)) (lf 1035945575395639430) (lf 1603340847750348836)) (node (node (lf 14966595743) (lf 3457321) (lf 14966595743) (lf 14966595743)) (node (lf 9076653869361651826838) (lf 119858981978166) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8781650092566125297862) (lf 1071986469458690250))) (node (node (node (lf 1122437) (lf 1657386792661942320) (lf 1122437) (lf 1122437)) (node (lf 8486322024707295297670) (lf 3457387) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9298023808194401697964) (lf 122610379350219)) (node (node (lf 12013756563) (lf 16577650871) (lf 12013756563) (lf 12013756563)) (node (lf 12685025453) (lf 17046683653) (lf 12685025453) (lf 12685025453)) (lf 9445602264933595480224) (lf 17248805085)) (node (node (lf 7969822190145161560200) (lf 3187075) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 6863008549520194945170) (lf 17046839422) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 113813212455107) (lf 8707908163813707907236)) (node (node (lf 10805813401) (lf 3408183) (lf 10805813401) (lf 10805813401)) (node (lf 3825541145) (lf 138550948364346) (lf 3825541145) (lf 3825541145)) (lf 5839151123) (lf 68726792429645))) (node (node (node (lf 684626317392527492) (lf 132506789224625) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 128105521160359) (lf 3449251) (lf 128105521160359) (lf 128105521160359)) (lf 106115691405495) (lf 68725718556749)) (node (node (lf 99516339658901) (lf 8255135803) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702699) (lf 12886007872) (lf 11879702699) (lf 11879702699)) (lf 46734143692867) (lf 17248690337)) (node (node (lf 837756402579759250) (lf 3195149) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103915996881045) (lf 98967321215016) (lf 103915996881045) (lf 103915996881045)) (lf 6241787981) (lf 128108608413863)) (node (node (lf 11476983971) (lf 3195205) (lf 11476983971) (lf 11476983971)) (node (lf 1531963) (lf 15435874376) (lf 1531963) (lf 1531963)) (lf 119311307415701) (lf 139104396091565))) (node (node (node (lf 385041) (lf 679987) (lf 385041) (lf 385041)) (node (lf 58827831861283) (lf 1105925) (lf 58827831861283) (lf 58827831861283)) (lf 7084410014100092207262) (lf 16980353181)) (node (node (lf 100615985504407) (lf 2089087) (lf 100615985504407) (lf 100615985504407)) (node (lf 91882494649641645356941328) (lf 16107233392) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 8412670172895966150788) (lf 7181459491)) (node (node (lf 12684894365) (lf 3277079) (lf 12684894365) (lf 12684894365)) (node (lf 93696104730988573316399126) (lf 105565196386356) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 5436465223) (lf 131957033582760)) (node (node (lf 125905424130211) (lf 3391829) (lf 125905424130211) (lf 125905424130211)) (node (lf 855787295844221082) (lf 128657222615126) (lf 855787295844221082) (lf 855787295844221082)) (lf 122610110881991) (lf 61030076833871)))) (node (node (node (node (lf 1204359) (lf 140203773452495) (lf 1204359) (lf 1204359)) (node (lf 127004935774371) (lf 3457381) (lf 127004935774371) (lf 127004935774371)) (node (lf 103916399665309) (lf 138554169589866) (lf 103916399665309) (lf 103916399665309)) (lf 14564384981)) (node (node (lf 1450129) (lf 974903) (lf 1450129) (lf 1450129)) (node (lf 4094009387) (lf 14362386518) (lf 4094009387) (lf 4094009387)) (lf 141300197744801) (lf 17114587343)) (node (node (lf 119307280507017) (lf 141304359002353) (lf 119307280507017) (lf 119307280507017)) (node (lf 3959873587) (lf 14362484822) (lf 3959873587) (lf 3959873587)) (lf 48933703852103) (lf 130307497681093)) (node (node (lf 12819095703) (lf 3244331) (lf 12819095703) (lf 12819095703)) (node (lf 31339772813353) (lf 131953610063926) (lf 31339772813353) (lf 31339772813353)) (lf 12396716465226540220432) (lf 1071985919098699946))) (node (node (node (lf 1105927) (lf 132507192107217) (lf 1105927) (lf 1105927)) (node (lf 31339370061863) (lf 3375473) (lf 31339370061863) (lf 31339370061863)) (lf 9298023808193998979228) (lf 122060556427466)) (node (node (lf 46732801122323) (lf 7919566904) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 1187975) (lf 15906349229) (lf 15906349229)) (lf 4765294659) (lf 14967054497)) (node (node (lf 50031738707987) (lf 3260675) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538930286629) (lf 102264782405656) (lf 33538930286629) (lf 33538930286629)) (lf 129206375243971) (lf 1892455)) (node (node (lf 1335331) (lf 3359035) (lf 1335331) (lf 1335331)) (node (lf 106115288719529) (lf 117660629778496) (lf 106115288719529) (lf 106115288719529)) (lf 1744981) (lf 139104396091627))) (node (node (node (lf 630801) (lf 9445818464107209818288) (lf 630801) (lf 630801)) (node (lf 128105521160357) (lf 3391869) (lf 128105521160357) (lf 128105521160357)) (lf 106115691372719) (lf 14832853197)) (node (node (lf 6641530511650192507012) (lf 1711436586065559612) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11745452199) (lf 14228185172) (lf 11745452199) (lf 11745452199)) (lf 46734412161093) (lf 1153043565163184288)) (node (node (lf 1286173) (lf 3326221) (lf 1286173) (lf 1286173)) (node (lf 9002857885867424759956) (lf 11274879016) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14027432139) (lf 9076870068535266394278)) (node (node (lf 1351717) (lf 3375433) (lf 1351717) (lf 1351717)) (node (lf 94905178124557991190806554) (lf 17046683720) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 990910679573102740) (lf 9298240007368016167084))) (node (node (node (lf 385055) (lf 2007219) (lf 385055) (lf 385055)) (node (lf 102816082665643) (lf 1089553) (lf 102816082665643) (lf 102816082665643)) (lf 9371810785588483047582) (lf 1826911)) (node (node (lf 118208171532435) (lf 14093884494345342271550) (lf 118208171532435) (lf 118208171532435)) (node (lf 106114751783081) (lf 17046757502) (lf 106114751783081) (lf 106114751783081)) (lf 56629748359235) (lf 15369789603)) (node (node (lf 14832607389) (lf 3277083) (lf 14832607389) (lf 14832607389)) (node (lf 135802505339063) (lf 119858847760436) (lf 135802505339063) (lf 135802505339063)) (lf 6375989319) (lf 59930565173291)) (node (node (lf 99517413531813) (lf 3359063) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548349) (lf 125358956118106) (lf 1548349) (lf 1548349)) (lf 122609976533143) (lf 69826438291535)))) (node (node (node (node (lf 1597587) (lf 8855513644349823500462) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 3408231) (lf 100617059360931) (lf 100617059360931)) (node (lf 106115557138605) (lf 139654889193596) (lf 106115557138605) (lf 106115557138605)) (lf 119311374647448)) (node (node (lf 5570207763) (lf 7986798679) (lf 5570207763) (lf 5570207763)) (node (lf 7315267629) (lf 15435874309) (lf 7315267629) (lf 7315267629)) (lf 106115557105825) (lf 122610245099679)) (node (node (lf 119307817394325) (lf 141304358904001) (lf 119307817394325) (lf 119307817394325)) (node (lf 12550840499) (lf 15435874321) (lf 12550840499) (lf 12550840499)) (lf 12101460469257547055112) (lf 130307766132901)) (node (node (lf 1318945) (lf 3309873) (lf 1318945) (lf 1318945)) (node (lf 3825655833) (lf 12482838586) (lf 3825655833) (lf 3825655833)) (lf 16174948557) (lf 62129722712141))) (node (node (node (lf 581639) (lf 132507192074417) (lf 581639) (lf 581639)) (node (lf 10920724715757726105608) (lf 3482023) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 69823350956087) (lf 120960977551514)) (node (node (lf 83417800140907063963435012) (lf 8389615723) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719399) (lf 11275395112) (lf 3288719399) (lf 3288719399)) (lf 13356277955) (lf 14832836817)) (node (node (lf 120407194837147) (lf 3416479) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363446580124630417428) (lf 117657945423896) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129207314800843) (lf 13208400242012120989734)) (node (node (lf 2886000675) (lf 3162431) (lf 2886000675) (lf 2886000675)) (node (lf 106115288703129) (lf 128655746220096) (lf 106115288703129) (lf 106115288703129)) (lf 51133264076821) (lf 130307900350669))) (node (node (node (lf 1286277) (lf 974947) (lf 1286277) (lf 1286277)) (node (lf 6789194545579406164104) (lf 3506557) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200686117023) (lf 139103053766869)) (node (node (lf 1237015) (lf 139104664527069) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 14630838362) (lf 16040452263) (lf 16040452263)) (lf 97926090784102505085681668) (lf 6913040483)) (node (node (lf 6241394717) (lf 3260687) (lf 6241394717) (lf 6241394717)) (node (lf 1499191) (lf 125355600674856) (lf 1499191) (lf 1499191)) (lf 14027432133) (lf 9076870067985174806694)) (node (node (lf 29140078370853) (lf 3162443) (lf 29140078370853) (lf 29140078370853)) (node (lf 103916399648939) (lf 126458065109076) (lf 103916399648939) (lf 103916399648939)) (lf 9003002018649834291348) (lf 9298240007367613317292))) (node (node (node (lf 1433735) (lf 135256306630834) (lf 1433735) (lf 1433735)) (node (lf 129205167038635) (lf 12080021509) (lf 129205167038635) (lf 129205167038635)) (lf 35738222010417) (lf 69825364451407)) (node (node (lf 7895918115861830975622) (lf 141304358953151) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030833321) (lf 11275477032) (lf 132503030833321) (lf 132503030833321)) (lf 56630687948871) (lf 15772442819)) (node (node (lf 4228128799) (lf 3522851) (lf 4228128799) (lf 4228128799)) (node (lf 105015642841239) (lf 131953475846196) (lf 105015642841239) (lf 105015642841239)) (lf 14966989007) (lf 131407546245323)) (node (node (lf 6641602578041397330052) (lf 3490135) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 33539064504349) (lf 138553095848026) (lf 33539064504349) (lf 33539064504349)) (lf 1108004270018969750) (lf 132507192090831)))) (node (node (node (node (lf 73733) (lf 1974385) (lf 73733) (lf 73733)) (node (lf 6715398561535624495238) (lf 3539303) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 139101174472861) (lf 52232909905947)) (node (node (lf 10403094675) (lf 17114783959) (lf 10403094675) (lf 10403094675)) (node (lf 11611234469) (lf 16107044869) (lf 11611234469) (lf 11611234469)) (lf 141300197630113) (lf 140202699579551)) (node (node (lf 7969714099905612644488) (lf 17249050817) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12282388643) (lf 16107044881) (lf 12282388643) (lf 12282388643)) (lf 50033081294923) (lf 134706081079461)) (node (node (lf 106113677910169) (lf 3424565) (lf 106113677910169) (lf 106113677910169)) (node (lf 3825639465) (lf 125356808634426) (lf 3825639465) (lf 3825639465)) (lf 5704933443) (lf 68726792478797))) (node (node (node (lf 1630343) (lf 132507057856689) (lf 1630343) (lf 1630343)) (node (lf 128104447402149) (lf 3473779) (lf 128104447402149) (lf 128104447402149)) (lf 69823216705591) (lf 68725718605909)) (node (node (lf 117108257235091) (lf 8523833435) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 12214919222) (lf 4228243499) (lf 4228243499)) (lf 15235342531) (lf 14832771233)) (node (node (lf 102815008776339) (lf 3547567) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916265447589) (lf 128653061865496) (lf 103916265447589) (lf 103916265447589)) (lf 1053962173398221003) (lf 135805726957799)) (node (node (lf 11208532131) (lf 3522881) (lf 11208532131) (lf 11208532131)) (node (lf 864792845495992472) (lf 14227767368) (lf 864792845495992472) (lf 864792845495992472)) (lf 12544182333624451366932) (lf 139104396091621))) (node (node (node (lf 1679517) (lf 1007699) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034107016) (lf 3408255) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551866543) (lf 14832804045)) (node (node (lf 84023517546408279848181766) (lf 1153060609204256956) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 62126769446959) (lf 15436144742) (lf 62126769446959) (lf 62126769446959)) (lf 125908377247941) (lf 7181492323)) (node (node (lf 10537361557) (lf 3178773) (lf 10537361557) (lf 10537361557)) (node (lf 93696104730989123407855654) (lf 138549740404776) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15906480325) (lf 132506789388457)) (node (node (lf 88253503491431971867082756) (lf 3244369) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015911276699) (lf 139652204838996) (lf 105015911276699) (lf 105015911276699)) (lf 103367511432038939215151174) (lf 69826572574823))) (node (node (node (lf 1695919) (lf 16443547861) (lf 1695919) (lf 1695919)) (node (lf 129205167022243) (lf 12483338298) (lf 129205167022243) (lf 129205167022243)) (lf 106115691421881) (lf 12913148743045081579550)) (node (node (lf 48930482233365) (lf 140204310388927) (lf 48930482233365) (lf 48930482233365)) (node (lf 8855234388183685070992) (lf 12215001142) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 127008023044291) (lf 59930162520101)) (node (node (lf 6375858207) (lf 3227943) (lf 6375858207) (lf 6375858207)) (node (lf 7010591510958326464662) (lf 105565330604086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16040714443) (lf 130307900137643)) (node (node (lf 8412526040113757855876) (lf 3277149) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 68723839311925) (lf 131956697071716) (lf 68723839311925) (lf 68723839311925)) (lf 48934106603593) (lf 132507192058031))))))
set_option maxRecDepth 524288 in
private def p2431688 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe2c1d2812515e537de5858b0f1beb18046914073811a022c0398aaf01ee03ec1d681269be722346f8c601116137be2cd85ba9bdb1f643984deb8fba23a26f4c5bf10b222aa6f3c3971995379610d87569bc7086c3a94de18a7a18e2660c89f198126fe48788dc927f24fc4df4ddf8fca1cc261bcc3714193776047808b042a095a6edc7e50e65376626887009baf132427685169bab16944934dd388660d826e8c8b70f3223326e7c39519a9373636c879b09aa1c026e5c3a71165372636c87930e0124a6525892892a7254c0384dc7871622ca4e7c9cf0a25371645e87e5086e326a6e1c0b1066937062fe8d609b7f0e2c6654dbd87360c241f883329b770e6c4594945928a01426dcc4d30e0136de1d088b29b6b0e944574db3998e1c02630c38b115d249e4938c609b63350c5934daf8bfa348a6d6c4f30bbd36ae22984a89b530ffc4674da781660cd26d2c8b70db21e6426989398e02283449c8a531195368e458838b095536862698701141e16ea4ebca4913ad10a625c855109cd109e214805d084d338643d891d1b3e33343e28ce09b3f21ec47088df0cd6347a6cec8b5119e29344a08a5b188d34862cb8d20814b029407a4d9b842a0972666c41f199936663ff82190e9d365e1d783809b27364c6cac6650f9223726c9cce91b23237446f86671999363e482890908ae32526afc5011abd36362b080630cce1f526c5c55d09c136162ae84e69b0336043e487cb1b09362637487289b0f36043e387c51b0b31cc0318d83883e23826c0c8dd11be1074639c65d18e535fe27d84c29afb114c4844d7b877606ac0924d7988360d3a6bbc66f11d935d61cf88b29ae70e8c4594d718c2217da6b7c6890d9135b61d188ac99a706ac6694d6b8c0a348a6b4c605197534060b485611a01359e17d84a29acb0bd412f4d63841a0e126b0c88b1155274e51b89d29abf1ff43a64d5d84360e126adc2ab00c535662fe88ae9aaf232c6aaccc51499354e44a843711d932e665c85de93e7291c4f949ef94ba27ba6a8ccaf1411353e54b8d251525353644686df1a9713cc3984d498dd61e226a3c6eb10ed35161d088ae9a8722244554d078ad2341a6a0c3b519ed34fe1da8cd29a7b0bbc2504d3b862e10141a64d39876a0bec2504a05872e33524adca05126b01c449a895a9a6f0fe41e549cf942a29744e74d35828a18e2699c4b70a091fbe44887ef11d134c63e080629a5f106c4704989927e2622696c8891159261652389849a5733145044d29998e32b2693c41b0699349601280231979348e44688aa9a431f044294d1f8f8a340268ec8a108a6336a68dcc37133d346661b89e89a2f1f7c36b87309a2b13cc689c6d70e6933ce2238cf29a2308543a74d0f8d3a343640789049a170b540404d09933a26ea683c56b11d12676528899c9a0b1a042fa4d0393a2282e5288a0a9a031f1c0314cff8fca1ce24b4ca4912d133f6476857111d533ee18b83e692d7292c4b54cf988360ea42524cf785f612a267ac41107cd33ce18e838299e320042ca884e99df137c031498787e6233a49dc93b130d33b634985370c7133ae26c85cc99d31f2c0314cd9913e3362673c66f11d133963fd890699c713fc2fd4ce18cd2237266fca51149d33762268c4a926f24dc50b4cdb862a0ea41c14cd98c1e1a2c2fa4cd78d2e17ea66ac88f115d334e17d84aa99a314e431c4ccf8c9a18ca4d2c93f1349333620e80629997222c4584cc9862a0eac1c249ed8b7e24f649e89ec998f16fc507ca0f146e27aa4d1c9ed140e268a4f3ca5113cd331652e8a5a99871e8c5494cc18d2a17ea65fc4f10e6132f636b870492ff29144bf49af928226ba65dc88d1161275649e89d4997327cc5238a60996f0ea465ac41b095532ce43e89130836237a658c30907f20cca657ca5d142932b6269870499571b5c3814ca9882e018a653c8c30b3a21a2647c553191d329639487250abe1f0c0314ca38e521c942af84e0992b160c64a4ca19022160c0404c9f84fe1e3a64ec6d90f261dd264dc88911d5326636c87990ee5325e5268a2194ba288264ac2d90101324e2aa8636992315fc3174c8f8aaa2372646c3d90c65322e400890f120932264d58a1b946e286a643c1cf0e55321644f84610d3e2432641c0ab066d32061f381930c6531fe0a2863298fb112c1f34c7b9276283a63cc5610f0d31de1c98c2e98eb21ac4824c738cb6018a638c41518a531be1918325003531b63c4878f055e15540314c6b872222b2634c2d50399319e0e781cc92a7254c4a3c051125724ac4a34c658fb61cca631c39b11593186492800698bf1bdc29c878c98bb001c02889251492251262dc00713b629244924c598c0222aa62bc5cd18ab17f44554c538f7a1eec0314c518a6e313e34c862e989b21ec4724c4b862e10141f34c4990ea21cc6144c47912a10fc4754c458f46310e1ff88cc98830f843194c3f800e01c44948a4b12a530f64a98070987304a461c4c3b872622b261cc0ab015130de49c8a52986b12ec25c87869867223c4554c3181d617da617c88b115930b644788ac985717f44594c29842a1d4a613c88d1159307e60f8c1c98470e6c5bf4c1f983e308c0f98c2596fe0e8c5a44c23983e0e541c981f3169930865c086051709307e1c5834d183b306c5bf839b16c5306e1c8839316cd30660a3800900c5) (q (ReplayFast.packedGroup 6 0x3b860e481c707c93b7e43a86eb0dde0a0c1f24edd9c52208a76dc29f07c93b6635a84a08e5b226410286e30e651c9e393886d0e593b5e3f288e89d9b3adc5c188991d993b5613f83e49da73b3c7644ed19d9e38e45b54ecf83e6220469d40558306126c02a4ecd966a0e5c4564ecb8d2a2432764cc6b16d53b1e1c88b6a9d831f7c36b8a6114c6291c51b8a0d143228d43808d171042151425784d69d6f3adc4538bd1110e38c45df4e258f46233250ace2514293ade1d7831d070208341088cf31d6e3b04762cbd11d8718145df4ec18bfa2b3c5858a8b01e603c4040801b09f63afe34485f09d7b13ec2f84ebb8a6a130a75cc5a317a53ade1d7831d0702085475acd6117ad3ace4118eb1919a337c5184eaf87da0f940b08c6c9a630e2c1c88b6b080a12823e7c7c31a611f363e680610f9d3ab61cd8391175a111c5c14eab916e32724e5ca4913953aa636b88910fbe1cca753c21507013a96187843f07953a8e62388eb1d4310d45bf489b9d42225444d8bec9d432e144498b929d3f22344478b849d3b302c4498be49d37086c1c4446b80be01743e844698c5e0abc0b08c8f00c50e1e235807b08d10dfe1c3887306fd34464528d109c5738ac6234de38dea22946f14e998a0615d42c1884c9d2f0b4c1414e958cd619a40314e938cca199c0314e9180be01842124e8f832611b2746c351069a05ac0684e8b88a2039c1c14e8997460fcc5db4ca3994600b43944da18dae368251dca3b10d13a1e0f387249d0b340c28b4d0b807a342a741c80308be241a740c029005a174a73fc465121139f6184830716f9329e2698ca70e0231ec51f4e7b831e17ea73cc6d70db230124a8ca4912a137ee25c853c9aa31cc46a8870092cf00a40b58d1e8bbf21a46fd85de81bb01c406e8957145a259a73bc3090665283e2dd8a0f0e0939d622e83889cd7225c7354e73916e1e644654e71916a232a737c2e1105139b63d184d3119634642dd49e9948e27a272bc805120938b618e88769c0b291c5064da59b4a298a6eec8b50f46345c71688ca80a7014c5874dc1818a0d3a4d6c9c11359369650d87309647005c0518de095ef2bcc0758afe80a7014c3268af6963b22f44754b1983e6095a58ac0a7028d2bde029865116162bdc2fe86a30c762c8c35c8613160e2bcc6e08b191c0a228c6db8afb1c1e2c546d28b1d1bba36c2707c6e9196d38166198afe9bff228c00b84ff01ea17ea6eec8051ca137066e08af6996f0c54440887695ef1a8c65b88a70bea03ac5798af71632222c6ee8b0b0c1622aa6eec64d00a52bde65b86a3114e17d40758af301e217c45388aaf09fe2c1c00d860d11660e2c70283a715f62bdc0f28ddc996f32dc57f4db58776128265bc88f115622b47108e071615015607a80a501460f9a029c6a301220234045805300aa32dc7078b0b0cda1b4472b891f164e2c0c4448c59161e36d44568af307160e4c6fc81271bfe2bfa735c5df0e6239a650d89f49cc30c9c43b4e13996a23a2707c6a3012232dc04686d11cc238bc5878e131c422c0c57f89191c1e2c9c579888911561834583407392422c0c1cd8e1300e539867308c27161d399e107874e9cc31a8c65b88ad110e223c73085f49ccb18344554e6388620e02730caff01d62bcc5838e5f8c1a22ca72ec70d10ed396e51b8a349cb31824455407380e62bea72bc9110da136be44f85f0996f014c02a8daf161e183c33686b90bfa184c5798cb71165395637481f30eb61ca2729c43511d5394644f89049c9f38543954e4d8f26392e36c870292ab25540384e4989e6178a723c7590e4532de1d2839707422c0c57f8cb715f539163ec884e9c87244c6be4e41911e30ea71fc8b70f2a232a71ec017028a378264bcc970ee938ee4478c6a9c730e446174e37839e1c0a71ac3ef119d38ce45d83f9119d01ce1c983a51bf22bfc57980e3019601ca66ac39319a9261e45d89868d471a8c7178b0e9c6318144554e2f911a22ac3028b069977181c65d4e2d995e2932715c8211c53296c712ca5d145d3886046808b07160e441cb8afb15e6184470fc0cb024d1a8e3458b271c3e2c8c71086a30cde18ec712838b1c262c0c35388b5011e023425484ab08620fbc4768e279aaa233a712ce211159388e6aa88e89c431a2c4448b269c3f19843514e1d8fb61b7c3984e1b863a0f9270cc431120d37b62758dec9bef02ac6fb4e17818a0d4a70ac1f30ecd384e046808b07160e4c1d28aff15e603ac30881249c2303ac6b84e0b871622b21dec3bd01960f0a6fbc4c50ba51a8e6fb868b0d4537ae45e8dea845708ac4114e038f221c0249bc20310d21ccc49b8a3a9c030d7c53089a9948e26a265aca611283291c50c46a396162c9c6fb8cb515f61a8c7018b031c022bfc1c88e0a8b7321a451c89411336282419b85b90e0938064448e051c02383e046808b1c1303ac1d881249c0b0234045838b07423812701c88916160e6c7044dfd8de21e1a65acdf716161a9c3518dfd164e380c65a8afe9c1b182c4584cb5996a382e4448e08996b023c046838b072632d45814e09915e381e3048b069c072224046808b196e2c0c7018db51c0b2bcc07581249b6b182c6da4e0387160eb4700c8af0c162bca6ffc05314e203ac07880d0996f023c0468cb69bfb37dc02a80530d0219b26fdc9f114a228ea6fcc08d0116) (ReplayFast.packedGroup 6 0x33d618b8cf4994322947074c478dea3662173c03f19410b9604382e48333021c1734085810a066205cc021017116364608c4685c7021c17141df8046077a0f0c02303c1037e01980de841300d41044207806a081a27cc03709f1135e01284d6808b02242c6401f803e01122c7c0890b1d02de01080b69d9f22d46214ead916a326a64cc8b71931283614f8ee2811f023c5064e55876a3b3a721c8811ca934ce01f8d329b1700b46c54dfb9142390a6c2c02d1b09029601d80a48a0700fc2814507807e141a284c03f0a11141601f850489cb00b42724049807201222ccc0910b31033e01480ce81a700a406940d18052034206ac02901a90bfe04782fe85fb023c17e4303811e0c0a0d6c08d0359011e01c8046992b00fc64a40f5807603d207bc03b01ed03e601d80f8844b00f4112421f807a087a07dc03b01f5138601684e08603023c18041ff805607fa111c03d0445089e01e8226844300f411044e7805a139a271c02d09c513a601684e883fb00ac0fe41f9805607e20fdc02b03f507de01581f6946b15446fd4429805a10a24bcc88f1e1d249636b86e10dc6001c0f08925149225e2506c29d0601277e18e8ea680ab0154756892100ab277c02a838b07762cd478489c9985e2f5a02ac9df00aa111c5c1844d17be225451a8a0d13be01542238b83089a2f7c44a89c9146b228c76288aa943314dc31749c9923e2f745ed8bd7146a2f544e487a314313c5629b878c9df314043ab49df93be01542268bdf088e2e0c44a8acf1616112422580811df22efa68bc6cf0d9206ac30b49df9a2e277c756cead00aa111c5c1844d149e2f7a756c055088e2e0c756839716d62cd420281ab1a7d3c4e0d484aa9e0b14dc3c34efb834a12aa775c5850aee214271bc84b0af2214a68bcbd713be283452dc38b185d28365eb8055089a2f7c5ed87df088e2e0c44a8acf1616112422580810862296c5ee8a3517aa1b5c68b8a61148e28346178ead16d621f47758e371a75345e64d88ef163a22fc3378bd917a614dc328862e94b701542268bdf0fbe111c5c188b514b630bc75683971df62dac59a8bd5080a06ac3d184ab05ba208a51ac055089a2f7c2238b831df6293a50cc6d700aa11345ef87df088e2e0c44a8431116a23ac5308a63148e28dc5068a19146a1c0468b850b8a1620824efc055088e2e0c5678b0b0892112c040844d17be277c5df88951df32b3c58588ad11560e5c2fe8605166a2f443448f049d8314dc37888070f0d277e02a8447170611345ef889513be2f5477d88ac949f225445649df92422f5c36b80550916111c5c1844d17be22542188bdb0fbe2efc48f8bdd116a1e8c64d8a5b14c23be441049c980aa11345ef8bdb0fbe1b5c2458447170622545678b0b0892112c040856508622c2454488b50f46326c52d88211d82298452f89c9148e29445228a0d149e277c38088cb0a921632513ca37144d3c462c285830bf5357e4518d5e9e1f181c4574f0d8efe18da77dc38b07223bea4cfca47133d3c264518f08944729445114f0b82ba1292784ccbb17a13c1e13782da9e0706341f34ed38b462f42768c5970d9d340646f8d0111c13b363d887b300c53b2613b83e49d6f21f446f495192a201c2698c2a30505015675b8b83111e2efc6988eb71706223c02a8ec89af71574395449f913e1a2c484405580aa3adc5c1888f177e101424f84a480ab01544908bda80ab3adc5c1888f177e0154698c3bb076a2cd45b58c6f8c1a3512058c0b108060cd202aceb71706223c5df805518dd16460ac833480ab35ec48c8bdf00aa3adc5c188b51e0616444518bd71a620b7452d88230f463b445ea4a5b911e28cc5178a4714ba286452d88ad19360e441ad8b6b1d523b3c5ea4d319d6e2e0c4478d310b22228c5eb84a103563b322c8ceb71706223c2c887a31da62f522c8c05512322f7c78188b51d6e2e0c4478bbf159e2c2c2c882dd05de208c5198a2f148e297450c8a5b115a22ac64d88e907220e5c1ad85fd0cde2dac59a8ecf17aa3aa45eb8f058be217d428080e901013c0e5678b0b15161f643ef87dd17ae2f6445186f10e9a1d3c28084ff0426083c040801b0d1a068c09f80ef0329015602a8d7b923e2f7202aceb71706223c5df8c6f00aa207c75b8b83111e228c781494d80a2280c4a640559d6e2e0c4478bbf00aa31be7188bd08b232e0c4478d311706223c250849f8356399459a405592322f7c4648c6f116a3adc5c1888f159e2c2c545805505ba0bbc17a849f04aa3c143ad8bd50f46208c5188a2f14a229745278a5b115a22ac46588e907220e5c2fe863b0cde2dac59a8d7b024e1b2c06380e900c616440404f05903e3adc5c1888f1e073b4c3b040559d6e2e0c4478acf00aa34c624d8d31115931be75b8acf16162a2c3ec87df0fba2f5c5ec86f10eb63c0c02a82ef048a1d5c28084ff010231bc75783e704fe04fc00d4f0396162a2c2028409110a31b41eb887680ab128435a86c5035601542fa4f01916e3bfe3ca88cc9dfb212c2ad88509df73b3c5b54ef9948e283450c87010a16345a758ceb110413bde0d484a69deb22d44664ef38dae2f52778c8791b013bbe34085f0925324a4003492b85c6014449589949ddb09f41f24d9390f2364a4e3ca4b138d3bae3c887a317ba3ba620588de9dcf0e444584ee5872e22c2771c1c103f9))) (q (ReplayFast.packedGroup 6 0xfde1fb85909fcb15344a34dc386120fdc6e14fe384c21e227f0c3fb119a0a441e44fdf8886110461e4fdd889e2bee57d800f0026004451c4fdb99be38ca7ecc0eb114e0e0a7ebc7df17b53f56325893313fd3f4e009800f1fa300445034fcd8c223f327e7cc3711993f3645380eb070635c41bf886f063e0c842e684b700793f2e3b7826a9f0b229c7c24fc981d6048a7e3c1d118b93f1626e85cc9f870e7c6964fc19436255a65cc67b19721fba7c7c87b0cae23744708f8f08d13efe5bb87df16e53ef65ba87dd16ed3eee47088df0f9631ca7dcc6dd0db624a27dbc6eb0e493ed62cd8bec9f672ef42198b929f63256450487029f5f0c7c1908a3e9f5b0cc46564fab914e3ea410d85fb0d263e6a7d4c21b0a023e6a7d3c1290c653e0e4538f829f4b1f7c5da4fa38df209d43c44fa18b3617827cfc30907ee02d419a4f9d830e129a7cdc013001e00f27ccc6eb0f721caa7cbc6e90eb21c927c7c41f199a323c2af86371f1e17527cac99f066a22bc05585fd0ba111a647088dd08d218ca7c9cc5311bd3e462be8a349f1f027c78e4f8d8fe61d327c5c7dd0b19168626285be87eb0e7c18483f48b3f167c2d089269f1303ac09045ab8b5624b26c8c87b1b213e1e7aa88ac9863229c6184df7962e2b744a94337941626743828df7066d3e163088f8381d617d27c0c6e51eff16a44f14f699ed22dea7bec6110b993dee0e78dbc9ef30b8423c4f7781d60e0a1fac3f503ae0cca7bac2031bb53dce0ba8c3e93af275c4a24f718042008c19b4f6f89e639aa7b6c2e1073211e27b5c5830a053da67b28b609ecf3d5c4564f65873e22b27b1c12f18b93d865548b2718222ef46c8cf5f0cd619a46298d909ebf2374470841f18a53d7618f82209eb7323c261855f0aba23727accbe7100a2f927abcf5707460e6c5a34f57969a0e7c5b34f559eaa0e541cf8b629eab2d1c1c88b489e2f230445f8b9c86bf0c3c1af4ea19d423c5a7a9c2710f153d4634e869f00253d3e79784bf0bed3d3613f8eae9e97220c0668419069d3d267a48b49074e2cb27a4c397072a2ca27a3cb8d0f322e227a2c8ab1112223c5c94f438f9e018c26f872a9e830b4c16b81cc9e7f08643ab4f3d84fe3b343c44f3b9d9a1e1a79cc07f0afa3cde3c78a6905013cd645d88b717453cce74f88aa9e6316042be84c29e5f00fc01d85f69e5b064407c4f2b965e3c245964f29917222dc5f94ddb8dbe22446ed4f27886a10fc5bf4ea191da3c247504f1b9e363c96608879918053c8e7848b8f1bd62e32790cc11182a302c78fc7db0ee53c760c681469e3730447878c029e3339e43cc87009e2f2e546a98b7c9e1f1b643804ae795ce30343cc8bfe9e13225421f88ec9dc700ac01483509d4f1be474dc31910ed3a2e419883b0f0d364e45d88b5175133fe37b887695df1bcc3a64aeb869e0d5418c81f88093022c0244ae78f2a1e8c5fe4ae38012002c1934adf8ba605b42e64adb863621da56bc0f107052b4e45c88bb17392b3e25c84d915652b2e45d8e3311961e8c5b84ac7805200b42e74ac387f222ec3d18aad1a36233255fc327007600f41bf4abb80be051a55bc03f007a1d5a559c78714d21f5a557c72b14cf07045334aad83b632c2552c351069e0aac0fc4a918732076c1994a6f97020c7c1908a3a94d714e42614a698f0e0a8c3c74a67853e07da52ec88b1c61294648f8d929497224467f401b9542006a524ca8f1495291e5458a48948b2a0c5234a4394fa2912520caa5148528fe5548a40947b2a7451f4a3b950e28f251cca79147528de5398a38945b2a6451b4a0d952a28b2503ca75140d280e53f8a0293f72a444fd49f9914a3a2a040ca71010127de53889f8937329bc4fb4039804e00e2017ca69005d007600e89b8811f00ac5064083858e023a024c0270091011e0138046803f020c018801e810329ac040401380260202008c0110101003e007808080372b9c00d4a4b95a6006a524cacf0035291e563801a948b2afc00d4a4395d6006a520caef003528fe571801a947b2b2c00d4a3b9576006a51ccab3003528de56f801a945b2b6c00d4a07956e006a501cac3003527ee56b801a93f32abc00d49f7955a006a03bc077003501d603a801a807f00fc00d403d807a006a01cc039003500be017801a9373299c00d407980f2006a01dc03b003501464dc8050800f26e4003499993722662038ca0300e124c65018930929728b44a54933945a24ca497ca2d125d24b6522892c92f729144bd4965948a25924b0ca4512c12636525898c936f29244db498b9492262a4aeca4712b9278e5288a3a938b29444fd49b194a226c24acca5d12b1270652e89f8837b27040de49b5938226d24a7ca07129d026e503809a9387281c4fb44b5946e12d2434ca4310d125de520886892bb28f44344959947221a24abca3f10d116b64f185ac896b270c25a494f938a12d20dec9770379026e4ae809a80e32564038494b92ae01c2028c94f00a125264a480509267252c02840079266001a498c931000d24be4978006925b24b40034c9f8df2327a4bcc39712f1329e36c8ca69aa31b5c6a84d01811a340274cc03f1d3138361d08e0c9bff004c6ff4d8f807e363a6c3c91d1b0d249601189249a9b1f6c6a64cff8dbe33fa697c87d1a5d3a2e18f8e9a93bf22944ef4e0f914a3a9a6ccc3b11d15) (q (ReplayFast.packedGroup 6 0x29c460c90b514fa00340058009121221ac85990af116e23145208ee9140542ce571800d0016002485950b58fb22b8c006800b0012244c52088b7215e42ce1878307140629e4858c40507c9306648c8ae300ae003400580091212227c54785a313f618e40a388ad07ca0e442028a7894e30204405880100b60164407800d00162a5454e8227001228b400d857f0b0616143ec8a7d14e2015c22688fb11fe29fc60c830f118a42bc836ca71001a002c004863913f6168c2ce8a49148e41b42fd861101e942be3c988990dbe009c015895d215e28cc53a8823185e0b741c58256a15f1f6c36f8936a15b0b3417f4d8f9226363a855c911120942a6439909ea147084c84cc2ef05b54206439844d12321a144844ae3801a002c0048ae31166426469685fd2146223c4468aa914e6290c524868b1f052b8e005800d00124204522838b0052009c8558a43062a2b8c51c88ab074242a2855c00b001a00248408a45071600a4013888f072e22ac854ca730bfa4172853c8110101429648f88e0a1470034005800910de00b401485fd0c164272571c00b0012003418a8a39073e29d41d08a73210229141c58889111622345548a9914922b8c10a80eb06fd4286108844f06fd427e30985f4a1030034005800907360e4c840509d8ba6291a84dc27d0f11426684c88ae9ca72304729509990de00b401485fd0ba642345455097916a36a2571c44d08a62b8a84ac1ab0951424e0c9818d07d142463478c8aa11f063c08e508d801a002c004908b8c1228ea844c5050bf5421e36d86dd124d4216439868b20d9420e01480271f914206521831514f1133626a84cd18b941fe4ac8a4ca0fb0624319507b900e3cda83cc57d0c6d36b644b8daca0ef183c2e84e4b83ba392a83ac7b90f6e018a839c05f00ba1f52734ce690e6913d627a84f7187d409e210842300c5356e46f88dd0e4a05bc6ad4f8d8826105474a80630abe23726eec13d0c6d34c61f382a107d90af62e98bde84d30af40db82689a4b33ec1f582d11a6128be44081f30e492856702899f0e0627364328332830f061c0d649c788ba0f924abc4d30b3a255c380454583e61ee43db834d06a205ac031450b8c6618e40b7855300c5135e1008e62895f1bc47c6447588021ea446642338dba0c2c4f1422b916a1e8c36b88910fbe08ac4758a15095e1cc46a88ddd142e250401285491416337c5198cab119a409c411815b0532253423a899705c608cc61744af8fbe224445a822b11d21b5c3d1850b0ade15145198a311c0a337c38088cb095e135c4e684f90bb622aa26bc549138e135c2da88aa8a8b22d43ef8891045623a42b7850b006e23ac50a817f0dae1e8c813882112a2276c2a2870118f6295446589958a8e01122a2c56f0a8a0112115c7df0dae22d43d18a6114be298c702894119be396c65587011a4a3aa411588cb119a409c41182990362152415b815b128e25344ca897d05c63b3c0ef450b8fbe224436b88b50f4628bc4748a6114c6381472d850b0e0128be3ef88910dae1e8c517902714663814380850d115528be3ef88910f4628bc838c82120df143c4554a2f806e1f7c44886d7116a1e8c5198a31145e381466f8cc519561c0469288cb119a23ac14c84d102b628544a39062942b1f7c3d182c305723aa450a8822a0db363c2f849a387f218fc19a89a30b7941ae1db8d3aa0d3227c34e880f1219419e48c849ea0cb062407a50638ade05fc61e4cef8ba2174c0b78cee99533d2c6544c658dbe3192830c7170e3a158a79bc8751e6d417e0088013007541760d581268fdf19dc3f7505b8fe61d3a6b7c5951add41664528876a0af1604699505589be391a829c5970da541460d583b1024d413e17c84a68c471674311504d813a033a825c2f9109d41260d584a4a08f19443d788e2a08b06cc146826aa08706d40f05041854e0bfa81fc7a3104140f643f895a9f1306ac7c449b5936a296281dc12f025a02e27c4c3b11f1140e649e8976a06f06ac3665035896e138a4adc64d0ba119fe4ad867ea067199c47050318d9a1b4c2bb85989c9b076c726501b9ece3d945a780491f0e406c5a98e091cca2ca280dce31169d3d7e7af8667203540be34686891f3540b66e48d2b1bd540ae05585be92af31ec4ab5029806200d456c81db046d409e0448087104d4096046809100a61b3a811c8c1088240863f188ea99d31f24674501989a63722351c6a32031175e014802d151619842eb46a3811a024435186d2a03f21ec33085d0a03b137c2cc4e098356184c704501b9ebe3e4c20e8e92a033023404886d0a02f21ac2f850158cc22382809c6df13c518f63128621025e04b431e8c5ca023068c253500f8c7a16ea806c3f11ef1402e16e84a09fd30c7c7f4500987f61e963d288cc84573aa43d1822b1955401e14d88cc9fbb11447ee50058b9a400e25c90018aa2138a7ffcfe70ba935ee3758d7b0dd61cac3928833186a13827e5c6e51259369e43d86570ba125d64ba8084837706ec7e54d1b9a3638ca1cec39d1b4d3ff668d83349ff70c8418f8a449edb0fc47b64ff9886a23b27fbc57b0a793fb67f6862e9feb1eb43914ff3864221da708c8a71c211e5e2c5879710413fc618f8fef8df221da7f6c18d0c6d25d64a589749fd708743ab4fe9842e0e027f3c15f013e033a1fbc30907ed164643c87b511c9) (ReplayFast.packedGroup 6 0x114c013c3af06fd003607983828017114c833400980ae0034005800900b217f40168a79004e0eb451b860b148e220c7404027805a29e402c85fd00ae00a4013800d001600240158a8b0c1618045398fc9149100b602c802d071617f402b8029004e0034005800907360e7c1d08a4514ea29cc7e485f8805b0164006800b0012422c0164101820211f2016c0090016003402c8a47154229042fe8ac70c9a27ec45c863b005a2a541c788cb14a638145438a7f14e92a1e0ed870310ae22b253fc057001a002c0048a7e871f0164004800d0016291c0168a9500ae0e3c0ed8a7514ff2a1c302860d149229cc1d99082871f0024006800b148e01642fe8ac7220228f45508a4114fe0e3a550c5fd21fd29fe31d802d152a1e8c550910714fe346e68d8cb0a20f1fd402b910591421174881c915120d44062fe802d152a003400580090f32290487fc87b1d0143f63788809213543ee4028906a1f3243c48350f7831203da87ac6731bd543ce41786cea1e31d7468850ef90f621da02cc059116543b60798388a1d7068c2545083a106015a86cc5a321b1420e3089082a1d3132436d8704a1b319cc2f04ae38b2a2122554c45d120d2a6645f867311d92a3e487890880572b8c014802b11060d4202cc38b00ae0164013802b1ac22a6486c8a8f14ea085412b825b05961d741808aa911552a3e86c8057001a002c00483a3115629144448a8ea1b3015c6b08a99114a0e2c571800d001600247078383140e0e9c4558a73111a03ac5244aa980ae2b8c445888915322aa4846c4531c1d020610a8e0f21b2095a016c05715c600340058009005a21ac4408a39211a0204874838b07360e7c1d08383148a29d453980eb0bf222aa874c00d00160024016887f1516422c04088aea1cf1b84371892ca1cb18bc871c5850f0d429e4058699121905e60bb817911d90206846800d00160024016886b10da015c571888b111a222454c8a49155202041c480f3214e43863ab85ef12190206004800d001600b44468a4911162a648468889155241a44358057043a020434f80f3121a437e3a585faa11b00340058009005a21ac4368057211a222c446888915322924554846308ca020485385010d3a43763ab90db86f217ea86cc2cb06014236016887f1516423445550d7921a20cc48450d58762434e0758cf2a19b03ac3098d049b130b54110458f85c20ffc759405b99be26ea016d0cd153200ac0168d89150e003400580090eb21ba43958057114a163c5038ae300b6351c51e50d18762175e0d584a0871f34b4554405b871e016402d876b0fa6175c45950cd801a002c004858f140e0e3c6174a7191762332527c91721990e3e571838b073e0e3a2c7c00d001600242c78a2d1116293c5228a711155433e0d186caa19b114c4834a8f88a62aa2538c057075e003400580090bfa17e48418e8114e117e62fe8a8f0c0e17e45394a4f801600240068a4f1472163c5168a7d873630ba527c05715c600a401583ab06a1163e016802b149d159e2b3858e80af29f44478056a19710441a94a83916e404a02bc8ad00ae2a0c1c98a7ca19318fc45c88cea18f167431f85bca18b117c1f250c390d617d2860c75d0e9d42fe13e83eca17b25ec0f0438d871a30b2853c80f214d42ee16c846ea17309f422f83eca16f0ffc23c4fc785060faa0ebc1d71f8d42d63ee8b1ca16723b467e867ea15f065c366509d8af617ea7fecffd119941761c58d2c9acf15ec3ab4c8987ca0b3c14147a588021e922fcc3bb0bf12a7648e8d66949f1d6c6c4405794fa015c5548a4f07160e5c53985f90bfa184c7994a7194e22a2a2fcc029004e417202bca9d1912015a23fc35108fe0d4a02bc0570bf221ac836c919120d12c625885248bf317e453e4c8988aa115c3478080953b015c54e8a7c934716744d145f9911e17e254ec00b0012003454e8e3b14712a76571802900562a74435890d120a1214245834a953b2b8c014802b06a20d4c836847f1215015e53e800d0016002402b84571232127c3488a8f121221ac44e8c89153a332c516506d95c600a40158351092a0d4a60cc69b0c5d2a760168029001a002c00485fd0c0242724d1c0b3134517e664488ac80af015c40882cd05ae17e453e4a718c1628da2fcc00d001600245168899004e00ac1b08a750bbb382c12b436191320d7e1ca88ac80af29f402c800b010220042c285830afe203c4058227050629c402b800d0016002400d8a2d153a1f64571805900b6246460c835f0fa621e48368a7f118a0034004800b145a226436f801b06c2242444f8a8f150e278c50b8d4c86c322643ec800d0016002421888ff191221a44f189ad142e0d8439888b101ae17742fe85f9149141b62268ee388160f922ebc5fd0c12175a644cae307160e441c7cee314f10d7e44c86df005a009c006800b001200ac8368a4110f21cac46f88710816106c4848a7f147210c4240847f04ae281c101838f0e6632241af506d8dbe1e5445b8899150e25744f18a33142e3ba641088ab0a1e1cc260cc00d0016002418790b3089a280a02bc91915c6016402b802d00b600240158c19028e113448483e510e221ac20587d30e553066006800b001241b431c889f13f6168c5474a718102202c54e800d00160024400801b152a203c516805b00b21f4453e88990506089c2bf85850fb2)))) (q (q (ReplayFast.packedGroup 6 0x9fc3c44e27841a0e02710c9131a5d36c61838362964f0e9472f41b18dba06c43814b0f88a6365a585c8890fe23ab41618afe960f005c0674b039c4e23aa57fc6d70e652bde3cc86d91ba21c0c1f781cf06991a8e0df81f8811b12f4282408b8f5e2372029c053160d01ce30a8e1e80a7022c351808d1616014c57b83a5229a01ca57bc0530d4624546968b2695e7229c7164053811611cc5798b271ad602345858b0f0c1e014a579c6a315ee239c491408b8d460234585808b160624645938db10c1a18145798b0f1c122bfc7108d2c9b631a8c58189191b612b3e26e8ace9ebb206c3c44e07802a051a046ce070119192632488ce811b02346d844cf8c8e133c2dd460387260d92048c3831eba0dfa046c603011a2c3c3098052811b348c2fe860100a702440468b0f00a645be34586caa2db1c8c395824f0ecd35f64508d7ca2d70ebc707502583da0d4a301d025111a2bcc30188aaa04b2bcc3059169074a2c0c6d88919204945a630588b2a2cf22ec1f988cc8ae303441a945698ad215c441051658fba394a57bc6a312222bda6fcc5390c5d1a8e35185fd1bf236c2614c75b185137e6812888d1bf138be43c88dc9bf331543514af7964e222462a891f160638bc5878d2d072637e41d28af6a2c70d4404e8e8ca2c312fc282515f922223828aec389048e0e0a8adc14507d545663cc8702a05b222481649398f4624e28abc6051edd45560a28636a2a727bc6d651518976138a8a7c4bb1529453630a8af2a04b2c3c3459024a297049c092809d01f51d564388754a293220c06585d0a28f1edc26d87870b06130a8a2c447228a057c625514587520d3c440805d088e0ea41a7834b10d60e041f283e7038e05740fc823b0941450e17d884a86ab1d6c1aa5141883e314a87dc89d21f5400661a90009eeb2df45d48f75174544fe1c28d89070544f64488b1ca27705b46c59139802e034289bc27f0f1937a64f48de8a25f0d441a6816b225d44d618b834d226710342078062a263220418c86ef06a20d34392872902d6157c897c2af00c531a637c8777055a31a4757512d86460c94521512b88be09f4406890d204321c43c442b985724082894c87307ce0fb40b782a100c5449e377872aa24b20244068b8b04562e4a2d5c56102de018a2d4c5a90b55448e18b9100a24344743338e931a3e447e20988dea23b238446e84151a3d446e629842311c144662ea872106a5445e3ae911584261d3a6ecc7a71bb1444e4898d0f221e442c34f911188ae2422887c9131022443622a8906a2172bfc008800f0026290a884c91d05f6214a15dc64d20ed05e64758cfd02f20aec61e510786361bc44398319156e0c5418b8f370aaa12e425e874d0eae087c72183558eba1f5a1a5c35510de0d2a880c0cb11060d3a87fc02500461c1a845c05114561eaa841c6ff139941e683c8632a0eb2bcc0088013001e28da7c6c8c713c500260048f8c99530024654450b8012142a813c009204d40be004902ea0bf002482f4ce9801233a27e6c00920e93e4e0048f929b2300246c84545801215126adc0091ab533be0048cee88d300242344fbb80123eea7e4c0091f993ea60048fa89f3700247cd4fab80123eaa7c7c0091f1d3d0e0048f429e7b002479e4f4d80123d3203bc00900ed3cee0048f3a80eb002403a403b801200ea55fc009157d01e60048078807b002401e4f2f80123cba01fc009007d2ade0048ab69e9f00247a74d018012340274ac0091d291f3e00487ce9d2700247494eaf80123aba778c0091de13b360048ecc9d1b00247464d9f8012367a6c6c0091b19347e0048d1e99c300246704d8180123602528c00914a133360048ccc9b0f00246c34c73801231ca652c0091949018e004806298db00246364c538012314a638c00918e130b60b7816307d127de7e489f70cc230b443785cd152b157c27149f7952a3f240048079185a1ed43e4853d13ee33a4330887310de01d479785d102be05ac31b88e112221a8254ac00910e600ec01f85fb149228ec3028a949d0322fc33988e8985b198443788e511ba30b45228e811f9317f454a4f5f8aa214ea180c2a706013a06004887310de3cbc2e88a49067622346318a38985b002420d8485092a102c55f4b1982c2051a550c5fd1b752a56459838b115600244398875007a00ec01f888f1112222c4468a43147e28b4524837f0eae2a2e48185fa93f7247c4fd4a79853e0a024fdc00914f221f420d8077151627ec1da82ff0552237a4fdc009151629e443e841b00ee27dc69788df13f60aa42b082ff00c61f440b681f306a92a2e43e841b11c2002420d8a95095621f44fb8a8b1f2629e446f8ce90ac21f44156835503562a82563c395115d2a8633080d0952b0e2c1d48c2d14852a2e00489f700ba3a4c6974a8790fa106c0b488e094f321f420d891d14f21f1c46f4a79923a21f420d8a7911c129fe0b284a694f300244fb8e9294e70ed458c49fb94fe002453989f718a6108c43e803d007e27ec5228a79115a30bc4438a2d0de220143ab4a7f801221f44fb8c53084629cc4fd8a4514f234b451f4a7987160e941a780c7146d29d6378889d0ead29ce18a8a43111e27ec61d8a4493f727dc43e80568bf3228c3ab40578012015a1c7c91111b9016637887f30ea1015e48f8f5e805b07640e98c5c80570ebc22389de8053) (q (ReplayFast.packedGroup 6 0x18ca823c19323b140ae490914295ff2bfc347902a9b47368c5b1502b9bce2d8c44788d711b5379e232846315f52bfe6f3846508a6118c57d9047101e2bfc5b388ab205622b286ec60516d9411e6f3845316ce2dcc4458c2f115640ae1d285fd16563e0c7d0cb6d0c0a2da26f3cb631bce223c46d886b123224126f3c2d911f6368c22b8afb0af2203c5b9888f185e22ac1cb85fd165636fe0d586d09b47223c46d4aff90d621b4447888b111a2d8c5b98b6d0a02437246dcc1b11592366400890491af115c22a8afa8bd7014c46c88db10f22dc42f58b731112235c3378da311c61e443d78d1f16ea06a43f284ab094a0bec4208431168e1b4c47885fd14c238144a08cab15fe08b44584da380a63a4c3548d0385f212aa46dc8bd117e2dd48238b6e91af236446d80531a3e235c0d486cf108212aa46dc05311b221e45b885eb16e61b5c43d8b6b10d6238c3288e9316de0be42ce84ab1b46128c35d86bf23ee1f6464a85f116da19cc8ab8b6891b3014c43c8b710bd62dcc36b887b16d6222457c8a77157221bc435840b11b623646668b650a82165c4608d030356068c241849709262cac427860b0fb236fc6f38b63070208048d58aff0afe285c2b1862f1416279c2628b6f0e021c14272859d053612b44f185bb0b7e0c44189815918b9379e43d8b6b0c16379a6dfc86f10d616148d583811bce2d8a681c053199a165c46c88db0bd62dcc36786d30bfa340c42785851b7e12a46d182d915f5340e0298ccd0b2e236c36985fd0d9e236443c8b7305e60bec2488d0323d62bec2c2876523f1340e7aa8cca8bd7014c44485eb0ffe1ff457d81a31a060be417d883110723a4c47186cf0da612448f585fd1eaa22c2681c5eb0ffe1ff457d8da31a062da26d1c053034612ac25488db199a064c7684d0390f62dac304888918c117ae029887b16d622246818b690c1217ac46c8d1f107e06a46d145eb80a6222443d8b6b1a062da4304887916e2134c8ed91f70eba012442788e305e6102c2408ccd092e12445b285410d9e1b4c46091fb127a270c2f58fa116da185c2cd902b02393e86344868d15f517ae33780d70bd63e845b651fb8cde2d942698609168e2be455c886f10d621b450888b11eaa0e9c8f583830702086c5958afb01ae17ac0718f3916da01e45ba859b0bc212b436c89f112ee32b44f38313005a37bc0ac85bea3ef014c46b904b1d25476e029883d0b2e211c66688e30d7e368a681c05310f22dc443d8b6b10d621b43a684eb23f21e4446c8d1f11ae06a48fb87af16da2dd430086d923b616245b484d31a0636e28edc6cf23b6318425251f780a647e468f81a911ae23643c8886b10da1d34275887916e221ec5b58d5f09fe2da430484d323ee2dd436c87011422275428988b10b120e2c36791db094947e6029884b10920be42cb8e93199a238a8fbc05310da1ebc3c388490a9e14ec666865111c547d60778074a3e7063c05451f18b1221228f7c43f061e0d9a8f6c22b16ed47ae437886b0322064c1c151e980a61acc0d48ecd109d479e1088d96a3cb09843ba4d039a06144a8f1ce531aaa459a8f0c21d0e9d477e4f18a5f11e1477645b8e231ce5476e0c9886b10da1d3c3a685811a15354627987e51aa131a602985390a6204f40a2806318d201da8ecc68315f5475e6aa8ff8a3ab08640e651d389a613cc6a851d196ca0c3c5b151cf8aa614f283fd07f1195473631c862f02c6051a8e5c0a3028d47260298909235a24128e3c053001e417a8e2c4e50ac5470e07485f4a38308441c051bf80a621bc436827d1d5d46f613b816b085d46ee23191b4a3731a748dbc80b120946d64068906a3670b6440b51b180a60044009800f148146be3c8878715cd46b60c78c94a3570b5c7cd51a981e617d27cdc0531f35451e029869f1ea20044007910b007a00ec1c4463d918e18f282ac6f7228d3c663b58f189e9f21fc82a4e4b8f3a392a6efc8911bbd2b5e4388f4e902b0c8456b475580a6057c03147518eaa1d42409c81300fe205231ec59d0c7900b6011802c89eb00dc27a501b8652406a7f0c8bb1fc135ee3d68d7a9e47230479149cf8c0a273a8a3c527228d268e18489a2959f12ec5674df7952e37da751c8c11d45469e1d288b2a34b22244744ff991823fe282ac7c120a9402645d90089f03230c7c04f398b0a3ce26efc6df1bbd3d8643d8f60a30322ec8c04d0f913e343a89ec7e52279445e3ff91169533224c54c50d9912643623f7c8bf0fdd418e01b90629e7f1bd479f4f0991823c2256dc88315b52b5e4538ad69d4b230475251378df244da53ac80514e9433645390cca1430ebc85051a38c1e407a4e3c31d138d06ee14881ba811b15ec046514f8e1e453a53cc1c114f141960519064a343014c008800f002628b28cfc0530022003c0098a44a1ef028c87b519d80a6003c0098011156d466e1d9888d16a5342e0298d0a9f3700447cd5199881623828cbc45311420e028cac881002a07b474651938ebe28ba8c8c32310ed273e6a684f3139d463e53383e4a31b228418e845d0701462e18a88a701d60eb41c25189802a033a8c3c89f10ed4616065918387720d428c0c3f9119945fe0f983b5069945f644e8876a2f70c746a35179911e0d7a8bbc1c9043d45d60e081f8882321f420888e4a2e703ac68e51718b824536055834a9c5b) (ReplayFast.packedGroup 6 0xe0c7bb80e717ca08747cd880f0d1e4a92954c38b17da2d847bb83a3088e2ef2953c60f1d3d4a9622e890ca42f1a1c90b52a3877606ac09052a186360c6451f529f85920bfa94ec3b119e5455e3f286df22ad4a6e063834ea53308544528384a16f211441d82b09fcb106420b80629a1318cc317813d0a62018a0bcc3ff116a26f45298a61216e11ec7678da9052e05e40ab8fe4866711e468483329d93104c764515f8cc221ec8af52979222127a94ac88b111e2e2a949c3ab062a44ba948d29116620e4c5965291874a0e5c5bf528f967e0e945db41878da6061c3645239918a230c5ce408387164a34450928f070a471c3ab84fd149203dc2ba838108a646344828baf07162454488839b07462db45a981e5039a020c12b810f02160414365834b054248e2947c87506420c7c8ce875709fa2922946c8a508c6482a945c1a108ca039c0ca52899a5e0ab42b087d0a50f1f947098ddaa50b07941a6528391c223743e29026a50330bc5f2527f9c822e1293ec27b002149ee330838ea4f309840e65277911235b293ac1cf03ca36f45b652738a061d5a938c811120d49be10d820d0ecd49b642186cca4d710242038062a4d31054933c41300c5499647088dd082a33a2931c4131d290ef61a683bd06a5448648d9120992f1b646e88799192d3dae3a78f6b0ea549862238380a4bf2d4c1d18baea4bb0f8490f525b87160d447aa52598fee1fe40075141a2821bdc37c8a06a2831e1c3c682d30fee3f42029c053228116ae02985aaa253014c894512f80a644ba89ac053226944860299120a23b014c88e513180a644c26c7c0531b1d015e02980568013014c0044ca980a632a2285c0530a15409e0299026a05f014c817505f80a6417a674c05319d13f360298fcc9f27014c7c94d9180a63642842c0532109151602985449ab7014c6ad4cef80a633ba234c05308d13eee0298fba9f53014c7d44fab80a63eaa7c7c0531f1d3d0e0298f429e7b014c79e4f4d80a63d3279dc0531e7500460298010801f014c007401380a6004a7a8c0531ea13a560298e948f9f014c3e74e9380a63a4a757c0531d5d3bc60298ef09d9b014c766496780a6259a6cfc0531b3d36360298d8c9a3f014c68f4ce180a633826c0c0531b0129460298a50999b014c6664d8780a6361a639c05318e50b9e02982e6994b014c652404780a6011a64ac0531929018e029806298db014c6364c5380a6314a638c05318e1495e3048bc0a4ab014c43783e507ce09dc09e8062904b014c7cd800f0026004401f875085bf1b5c38042c185be0b04412525380a6196432a80629c93181472451598db24562928c2ab03f9493e04e80f7007617c426185c709d2017c068524d80a6011c12b4a9190b62a42925c3b31eed492648a849ea48f241c922d1ab0711490e2af85610ba9490602981f3110228bc394855f225d48fe60a8437177148f636686d10ab21662899c053226548ee155923982de10aa8d6c2af055a0d2a575c0c7076e2baa7e9c053120e2414687819308c63f4a879c05318a61e22416c82d21e53f4602980131fa1469e02988a5070a1d4c8d6874e9a4717f46b091a71a462f928d3c5fd1ac22ed42fe8613234d48de6b08bb5234f469c59e52358afe48ce31c8cc10c5e058c8e55231813a03d2917c45f07ca0b4c4864f0383263c0a916c4e30ba948ae029865f0cc6018a914c6550c6d489e9138c1711722fe2913c8b5117e2fda912cc13116a3052911c78d0f0e0b4c140521d80a6004400780131405446e029911b243a108474952218f0e1e2c37c921f85a20a0290ec0532236199c7c9511b80a6446c46e521b8af612f429d5219803214d4141521780a614c40318653026e18ca90ac0f10711484e0f38f40a4230c941918a38a41f140c906c01701ed482e408890ca1c3172c437886b10da223c446888916c62db45bd8215071241a40798afb10224382904c5990d9d472e0c491caa40f05940d652058f2a2dd2901c63f1ce11fb636c8dd10f3239cc3f687031bb2056c14c8933128e27fc61e86790c95480609e83eaa3f709dc3c451f79fba2caa2e5caff16f622248fb85cb11594376165884c8b972bfc2e5807d00fe3f7459591fb21ba11ba8ffd02d16e947ee2e58aff16f63e845b4886b1fba2cac2fe860916d606ac344887f10f617c45b88b790a0215d45b986d1045624845bb50dd96d218243028b6b16da1a247c24fdd8c1a2da22e5cfdd0bfa21ac2e58193031e17d47d045cb871621bc4358afb1a16172c1c280eb1f41172e02982cb05a20b641c585fd15fe2dec444843110d621b45b18f55183611245b288c10b96445c5b98b690c122dac49081ab19c221fc2558b7916e20fbc86e91fb04b247fc36686d30cde20f4476878914be2dd466f8dd0a3ff014c1f7886d0c76198c6ce8c6d23fb1f945ba51fb80a60944155914303fa16ac216801901922a542e750dd84ae049c15580c90859172e5bb91fb16d243740298b771182306c1c585fd10de21ac4368b690c122dac0d5887f10f62dc43b08b790f461d5c27f91fd1e5e07340f18251024a049c2f780c90b96018c365854f0b12156c3c38e2b0fba2dd28fec0bf01ca04828fdc86b10da1d3c5b98b690c122dac43f887b16e208ac5bc51f795fe350c5bd4fdd96560e941cb8b671fba2d8a8f5c39716c5476e0c991d98316))) (q (q (ReplayFast.packedGroup 6 0x1bd410d8265111a2fb40418b45062a221c5b08bcf0c1a010c6f184eb0a02179c2f78389070a064c00882d1039a073c0f683450686300c97a8a1113aa145c26284d305794bd642b8705195a131415e4de38dea086c18a8de30eae161492789f90322471c7598f4103da1da2927c58503260b6400842659112020c0808b45110e4bd44468bed1116302c132850125fe493a980cc2b0be14bee61585f284cb22240808083168a0994927cbbd074a4b4a132c8890202020c5a292dd04c9327607885fa84cb04044448887062a22345f6888b18164bd41d4845125f630542238ba925fe113c218808316c2085497180f12582469c3ab875b0fb2437c2bf8c1104ca01e40f2924d039a1e5e17a828484cb22246018793179e11cc5928aa710b6221c42a80190986493c2628d791b92305c5048c7b141628844d78a55146232747f088cd0f2e208c13283fd12554bfe2288d0b062a0ea422791c707094bf600892eea5f74bdc2fd52f9843628fa97bc0f106f23acc9608756a5e7020c9798b44a5eb22240418101168a222c60592f39ae64bc65b092dd874e4b4e72f8bcea1bf202440391c69d671ff43ff91c682030c54443810108ca3acc079838307160e2434f80831116243486f8cd925a62cf28f2c97b1291437e34f80f321bd3ace0808465111a221c7598beb0d2224444844eb382021194446888b17ca35cc0418315110e3acc5d78cdb0752064407681830702479420b92dd25d71fec48b890aa5bb4a7c48c84a8a3cb12942508917253e0174152834b069a220c0684eb3911a0404232888b17ca35cc5a983151d661a4496e4eb3911a222c5f2885710aa1f643fd8f5917d21e541708eb310460fbc1f98a311736288c8f283e4a5bb040423292dc9ae70c541d58e0e8203020c4468d731a3a040459b8baf074a4aa2080c10108c635cc68e8083110e1a2c97592ed0bf64bbe27f8501001e00fa976c21b0dea00444078ef8a5d733644458b3d176a2f5c974c3a522d14b9e0b381aca5cb004c007801114914b8e18a83ab25312096412919d0e7a17ea080c315110e35cc1c183ab07160e241008d1d01062234971821d1f36203c34792a512164b5496f8b9b122224545f38b37175e2d4c5f58be90f2a0fcc170916714a629644c2893f0472040445952e391162cf444592e19cbe2f1a96fc21d1f5217ea96ec88712194b6e29385870aae130a96cc98707963e9e31d8fa69eef481c36886cf0c1e3af60b680d08acf200c400905e8a37145c2b3851a9ae7222c7bb8d7301063af496c90671a454b6696d8bc6a5a745a45eb4ebd91163ddc0418b3d1ae6221c5e3860d25a6222c34580f1062a221c96e92d916b20eac1c0820d1d7a00ea96ec88b01064b6e59e8453164e2ed296cc08311162cf496bc60d1b954b56405890ca5a7471c231928d1b962d62946c315075647027bbcd7301e2221c9618f7725821d5c28085ef251a471a968c06309be1732967c5990d954b365e28bcd1ba22f22960c6f50de600ea7bbcd7301e20de410e906920bd3a3674680d100ba07e26b9cd731eee118c9604f778106223459b92cd175e0e946b980f7013a222c5f292c310ae221c42a92cf17d64b444838ca10d5a24543538be317d224e426285cf1eed4b463428be10c7618fc5e888830ba21ab448352cf9222241a966cd73111a222c5f28315110e0ea496292c18d1e471a958c2a505fd35ce446888b17ca4b0c6b98baf08a6246448552a99cbe2f026b9c88d1ae62f027bbd16917a135ce4468083164e2cda363c5750a05020e18a888d110e0eb495892a91eee1b1c07380eb25864b1482f92c100f2086c37a87570b022f0404192b71ae62f42965c615259348ac2e852c7910207b41a852c18d8e039c9548887062a0eb49588f77258a417c27e92c0a58b08742318380a5833ddc95886c701ce4b04961c80f1022471a960cf770de61b1c95888870eae0de448692b11eee1b1c07388870de61d5c10e92a90d1e417a6bcc87d1af14af644692b3a56e2f02363cf7725620eb418a8887070a0e0c94c84651a16203c363868f256535ce44188768d8f221c95883ad062a0e141c184651a161a3c446888725623ddc1d68315070a0874954821b007a0e0c2328d0b09fa4aec68e8baf25321b1c2fe888d1ae62d4a363d2b11eee0c541d69299110e0e141c184652552086c01e8d0b09fa032c02480c70de6203c3a68125257a161c3638904a57b15cc29984b90a4e018c95e8769257f22040fa912f0e554af664589150cda1b2295dcf510bf54ae65e392b78c1222ca7bbc88b111a2f9495883ad062a221c7bb846508c6468434e8453176a03ac8c592a91f0617ec2fe84fb007a08346b98b58a5534ac41d683151116223444380e3070a0e0c2328d0b25522f9434e92b58c263e0a954d2b12552221c1d6831501c60e141c184651a16085405e801501524ad423286991942052c02e816103f20d2a95ac0bd01c60c5444383ad070a0e0c2328d0b101e0854959c049024604743628904a5634aa41d6831511162224446888717da302c7bb918b01d6087410a821b255600f405e80a90092062c08e8fab08da4abe0d2814aa55722244458c0b111a2fb4075888709fe184c2fb52a9875a0c544458889111a221c9558bed18163ddc8c580eb043a085422d8fa925524ab661585f6a5570eb418a845d231a) (ReplayFast.packedGroup 6 0x1c0445981d507920f2c23d851109920b047b9436d911a221c069897102ea0854114836d070a0e2c4d0d19b25522cda1b6c88701a600a44b88175111a2f4437a90ef17d608548368be910b621544d0843108ba114c1b68b9b175e469c1f8875b17c631145298a4d133e26bc93a92790791268644380d3005225c40ba888d17a21bd48778beb042a41b45f4885522d6383c5d7838b1516040453a875717c62f9c3ec89a09517005444380d312e205d41148e0f233603dc03e80190a0526863c983ff188a325c529826118ce28520bac215134205d454586f525da118c40889f90eae17bc9054a8b842a26840ba899b08c6114c9778c3915161d5c37992c10bee2a845224a8b88c64bbc6b88a8a93430c8418f8faf10ea08544d04971842a034c021888d110e2db44b8887506420c7c51c84ff0eae20446b892ba92e3010c44380d3111a2db48708215230e05d437a86f3133628e423192ef21d900a644380d3111a010c0148b6d11162dcc4b88c2907164adc5b44c29842a05d494c8e0f258a35c461492ed25de1d5a4b8c0430052034c4468b6d11162dcc190831f147213fc7bd402981a6010c446897107160e6c1d092ab042a3fec5d78b3708a600a486f92c3198d3fee10a8887255a2cc407583851ef613fc7fd52ad910e08548c684531b2e205418f8f7b09fe2afa955c9710736034c445888d17ca4a760058bb4a2d30bbc12b50ed993a1a7c61c4971911625c495c50e9802613ec95d4c2988ca118c97692ef187221d4614497192e24af286fc4652183039c1bf506d8ff64302663c88720d925c64b880d3198e0c847bd8faf89fe00fa7bdc875042a221c4d0c757134235c607992c2998f0854069888702ea266c23192ef187230a43ab92c312064bea61ccc9d0d3a003a614c21502ea266c23192ef2582268634585fa933705d41c4921525864b04978803a92e308540698887063e05d49768463249622cc1a2c60b0c122cca0bac46521d9034e4448bcf01a622244468bed01d62d1430688890689034e614804311122dec0698bbd07362bb44458c0b154e22345f6885b110e21542fb85f50a0213fc7d78bcf1ae20e141c4843103260d0c61c89a11336267463d89af137622cc72f8609168a2f7c1d990cd16c22fe466380bf147e06bc37a80110e9e11641688ba9039a0fc480681cf079611ec60a812d02ea04bc3ac8085180625c48748926998f437c8d18197182e0ffc23d4c39910e22344448bed185217d44458c0b0bee13fc7d78d710712064c2188385179e14040218b7b01a62ef41cd885b1ef64bbc51f845918722ea44d883f113760cd423d80ab032e331c86fc3b30092047a7bdc6f5002211641688ba91ef6073261cc43110b62154007845917520fc419a8c39079535c6444888b181622345f68c29110e17d410e821b205d0d0e9278342985322242fe834580862dec0698dbb177904063748c2881a722244458c0b068a08545b080d3020222345f68887179e35c42fe860d0bee03ac5a24d71808622246ba8b7a868b034c080804311122dec4458c0b111a2fb4443834510ea0c7c3a987570eba1ff43ff8b61057a0e7c07992ac868b221c444888b181622345f692ab07620d145a241019112010c5bd888b181622345f6888709fe3ebc5e78d5d22d62d841cf810125560ec46634d5d8a02114422792fc820322244458c0b111a2fb45e7804316f60e7c27f8faf110e08746b88fa881a7010c4448b7b1116302c4468bed110e034c080801501e20c8498192f5179e2d841cf8d5d25de35c66cc8cc69abb010c4448b7b16c20e7c4468bed01e22f3c4438d71198f397c5a24101808622245bd8887111a2fb44458c0b01a60404132c265168904060758d7107623572069c889182a010c5bd888b181622345f6888717be034c66381011f5e13fc8b48b4501d617dc2fd85fd21bd45a64448bdf00864c145bd426587424b4a080c04311122dec4458c0b111a2fb4443810101d603cc9608b450c1645a45b08215075e45ac22791a7179e417c3ad8501180609943ab41019112222c605888725ea2d848b48b45076204041c25169808622245bd839f22d1331e444804316f6222c605888d17da221c078832125ea2d841cf8cc722d22d12663c0f106424bd498180a9002e00541d8929d1b320124663811d1f564aba6aec4ff1f5e357451f50dfa1be35d45b050df876203ac10a9299004e437c18f8faf06864bc627f875681a722244458c0b111a2fb4021888725e2034c07586131c1217d42fb80490d121a3485092fca5e32f7c5bd92f1168a4c161d09168a6070c8410e844f24294be636992f78d12166297ac3af25314bce22383e6a5e30c8407883b11c124a6402452ab870a0e04079844f25ee14048e34cc79f5e331a86fc8750dea1bcc663c38501e228fa132c4d310b203ac07990df168a30440598cc72031040695592f881070b2c427404391162224446808302022d145f68c0b04ca010c2f792e325e1010e08088891116302c02192f29bc74b5c5a24043820209940c980431a162224446868917d9010e444810104ca010c1a1888b181622345f68083168a0c5444387570de628fc0788385068b0e2c96943438326161416c82bd801e004c51f404384ca22244458101181622345f6888704361bd402192e31ae617bc92787568087222444581011816)) (q (ReplayFast.packedGroup 6 0x1d6c10f9177258e2a5e7aa88b295233a7c44385fa93773a7c548861313752a4674f88870be129660148e9f1112223c5c9868b110e4a9c2f849bb965a4a4472f8b8093371ba43ad81e71945261694888b291fb18448a4488d83de0d2a2b5cdaf0bea140407491c680b7223c014805b11122e4c94a88111d3e221c268c68b1219016e444888f00522e4c94a881108f2221c21882d508aa117c1688b7f16fa15ac47e84d11692016c3748985111e00a423c8b8f10aa0fcc47c89bb19be459c77f888c80b72d245c78b890ed21d3c3788b8d12222e441f98dd100b623e2268c029111e221c4448b93252a20442b588fd08620b5422a845f16fa25d45c484d1130b42ac5c844d1911e00a423c8b8f16fe216c42b885507e61e8c8b38a53149a381438089af17020f2426883ca92eb1ba43ad874e89a3223c0148479171e04a455e8afd14f6215c3d184d309a213248b38b8314a63814381828d036625cc6678b8692e704b47b148f987463de2446cb8d0f221e22445cb830b1f032c30888830ba515ae447802911122e4c94a88111d3e159e3458e50829705840a5447d9106461a069c69f01a511e601492951d3e221c444888f17261fec34580fe82eb1bd43798a4281a71a747cd408597024adc5c14041985617d2014c88d010a221c069802900821fec0ba910308c6119434792e482ef245c4834175910e0104069802902ab1fec07fc9151209010e190831f13ed00a60ba888d005202145a98be9110e034c020804316da0e7c5688b0d10b621541f885670d1e4b94159821d08c6241c488891917d62ebc1ff82e11116310c2c78ffd14aa296472d893f116639bc23c847d0ad6055407f817712e9222e3c8879517ce1bc453a8787097a140a2b3c85b110e2154482890d254a42ac48c843117362fac5d78f6d15860fe44dd8be319be26c43748c431dfe0f243c88fe317cd0fc62328691121905d64468029010a2d4c5f4804316da0104069888b110e21543ec880f10223d64972846502ea2424488891917d62ebc3ca858e82eb034c446808500822044407869125c90216020802901a6010c4478887010a1a7c34e817511fa23e40cb914710ea46720cbc69f0d3a065c10e83f110ea0c7c7d7875687e308741c4899b0bde3cfa0cbc321001e087490a4175810a1a7434f817501e20c840078463248d05d6042869d0d3e05d44838fd308c6379c1cf92ed20be46746158ad682eb021434e869f10223d449768afb1fa20e7c6158f2e810b065c0ba8084832f005464e819708c611949774197993a0c84486874b242905d60ba890d1ae227e47d785fa82eb118c23288fb25da4bbc0ba80790de643a41bc875682eb417c41240859afa24247288f5708ca35c464a92fa8083222c0428c07111a2f94069924902ea010431d888b01a622345f281971812021460383f117e2010c5b988870c5e00a45ac839f08c611948d0857b26010fc631f8bd7122a492466c8e5108ca03c42b3439d87f246040abc9b507950216445888d17ca034c042929c81230c7c03a40859116034c0218b7300522d641cf819718120e740208175162e2a5c4468be5110e215423983ff05c20fc44de8a5308f211f477f8c430f4a05dc0ab8c050a9a4b544a3890d12e620348d080f3010a024407e83c487e3010c4458b73032e30241ff802916b2010431d839f111a2f9442d899f066a2a4445980ab17f616dc5eb887f20ed0e7642d885508621174231845308ca2e845da91a107f23db456189bb17f6337c4d88eff18860f24602879104c2202c6a44197808205d4021888b16e600a45ac839f111a2f94069885b110e37ec5da8197180e0e74218845d17420fc47b689bd133e0cd445980ab0b6e468c5eb439d9116034c446929717c9065e5478463156d0106445817500862dcc0148b59073e22345f280d310b6221c0208c09252e24446fd90ab08621174231846518522ed464a8ba1156e468459e8c3907e2301c2bc900d1eee26f48d1839c8083222c0ba804316e600a45ac839f111a2f94069885b110e21546338c07116617f464b8b3d01d630a48548919176a0ffc6d482e114a629644c2899f127e0cd423c847d015610c40cb8389023e08040208238992f2dcc5ac839f25c1319e0ba804311162dcc0148b59073e22345f280d3122a30a49708b3c985303ac30985f3093e39442328c94873b267c1ce8bd6956f2a3c645846523412a8607583b106fd25c640190f882eb22344458be50d16034a014c0d3111622340ba8be50d1605d4445888d17ca00a45eb8f85167a2f1c30680431b6e2dca160c21106fd05d601480d3111a221c4b8817517a20b044378321063e292455b84fd096e2a8497282e708c6482c483836d8d5a0db2550c88701a625c40ba888d042a2a845e04ab7910e034c4b88175111a0854160887517821d5c407881125ca2a8650a8b3715170e8472f4a158766437a1b6c6a70b990b06446888701a625c40ba821506da2c3c5d7839b05821bcc5248bc11166183459b83b301c64a624d0c68f21550b0644380d3005225c40ba888d17a243bc5f5836d04520e6c16089a11c1d0b064b883ff0736221c0698175111a08548368be915a22c34546885b10ae2154218845d08c611945cd92e50aca203c3ab874f09fa1d6c55b8bc117c6024c3d18c4514a629545268a591c0a285472d89af127e) (ReplayFast.packedGroup 6 0x4ce60148bcf1c622fb2994cae72652300299bcc01181e40b4609533595ce1c1c4668b9f07f22dc2999cb931c762dea900d20126631be498b520180f6006400a888f028e017c27150f9850a006490090f90dde1c7499780110286064c31a8a350a621382997c32305aa4cb613c81cca657117c2308010a653303c3c98c12a64f4a44456532590da23941ea8636a64700a45de8c3b17254c86456838b06994c7e4768a611c0a31646e4531d982e300c5ef8f251b654c4e7f19312a6372d4c6b68baea633364c4608ba6a62f0b641688788a62b30bc6055313a55e305a988c891112a2e2a987c921109d4c366b88bdea6172d846b68bbca4030064270805f0aa2480493cc193031618d2900c015028e18da74fc31f25c203340f4806291ef057c0a342859d3e23dc90087190e3a1a0c50c807d00fe11c43779303063e005483c8877028e229c02e828524f11e5e18f876724de1e5c1d78385008e041408785d08f2f0c7c3b3926f075e07343cb8256a60f41b42e85303863e4162900c07d1d3e006400a84e300be051c83c48f7a4023a7c03f807d002a1a64628862f20f214a42bd857f028e01740af816102ba0a1447b5187861234da47bc01909c61bbc38c871d0ba217f48c39303260e1d9c47b831f1e654c265b98b6d16ea35345b448f790ee073445088f7048e09142558466a60f22743ab81c910ed4c0e377875f0eb24b14439831f120a245c23352c590ee07344508224a30f33048c38611063e0292900c01924024b12980c6c9091e1b2a97ec8a70be14bee5ed859b17d14bb666688e4a5c33f94963c3a906994aee18f801909c249bc96346318032005495d8630a58f07340308284a58b01f474f8019002a138402f81470d0618d295ecc17181e4a1c60452bb828e017c2704fd38d3218d274fc07f06463a7c83c83e11fa61bbc38c871d0ebe1d640e6887706f6089293acbfd17c62fec5e284f31bbd3a7693a8e9d17d94abe45a88bd181d4ab6441834ca5570edc88052a99e9222ca953c4471f0d4a765fe87e517f54a6e48a86c8a52b3d5c459527990ee07341bd88a8a44b01fc03e834d06a6034483583ad08dd3a764488e9c9cf339e45fe86df17f53f8e45a88b718213a7e7f1832300fa3f4c37787190e3a489483c84df07c20f5409e8877039a018c3a2926f1d3e0ac4924c2f50ecd48967e9871d0e321bbc7f18323244a1a4c2be927910ee492431b52798dde0c8c43b86370e8a0f840e65275912e3a72924c8a907c20dec0e65225803218bc900c52909c13f4e00c8fd3222547be5bc8b5f233700a47b251138d0618ba881cc15181a2ffc9128be911261b64695c8ed1a561c0287cc01909c943864548876a1bf0d341a983b901a1432e6098c17181e40b460050a997aa2f7c5ec902d17b537265f18be91b922f9a7f1c3231fc61bbc38c871d215241e426f83e107aa04f48be8767039a018c12282b0a1531a6400c84e10aa218ba836c5fd156d414e5b9903396da403652e8b689ffb23dc43b4ffb80523d9a686c89d1a193f8e34c862f00323f4e29484e29ef70e2c1c8838522153de601f803b1ee629243028d429ee7228c2fb4295852a3f527b6c13d02d60faa7b1c0630a623cea7acd13324013d460c7818907d93a7e16a846e9cdf062405180fa9cdb22548f74e5f981218fc5f8451389e6166c28989d512ed379e02f8061085936a64908dbe9ae318043408bec9ab30e2c6a4c029115910ee21d843d1879331e0f983b50695294648f903314a1325e37485f70bea16048b04c67924206ac30983b718ce12ac69f82f305f2325c36686d10b2e0124031816d024d325e34686890579319e1db8613035624847f284170b2e30e436885ab0d1a1a2415e82f309520d0c42742bd80220af261cc92120a52b5e2ab855d0da52ade01488aa95230bbc52cc44f095127a617d875d04b926ee21087c71d6d266e43e83172195223e83c8a350c6d2226950835290b300a46ac85cc80b741e431b8a350ba900a6014888f00b517b63fb87f9238d15ae4278849058e0a743af82fc88f3018c7f2929a82eb2cb43038b8482130c4c4ac405b80b63a7c4448b9302ea04245c184790bda01f494a8b81110e15aa42ac805121915ae9538cd90ad6060c596923d0c1a24644c245ed9d3e22245c9929500b605d40848b832216140452c41758d3a1a7c885410980b63a7c94a81090a02442c4448b9310aa115c0ba85ec90af184c4c248559d3e22245c9906702ea3a7c2f6c887213e2e04304898482eb016c74f92950212140488588891726063c0ba9297172105d602d8e9f252a0424280910b01d22cb4077817509fe17b44438f2f0312063c5c0860908f22e3c4448b9310b2215c42a8a911cda2e244cd8dcb0b7a2d244f289e9041e28845298ab712e9266e59685af015602cc5b18881063207b44cd8ca3258e0d4c3a083c3092a242a084ce9f110e17c474f88870c2617ec74f8479171e221c4448b93252a26ec8898b9102122e242fe885910aa41945488e6d17012b0e436887506a12a4631d863f0c662e1a084c9bb02122a4255bc7d9100a2e343ca8e3f0ee618ec31f851d0c622e1a084c88700b64a544448b931d3e042455b845720cd04463748110956f1ba407a92c3002a04463a687570eb6087a084d2950dd217f44448b931d3e016c443811101d20424961874d0eae))))) (q (q (q (ReplayFast.packedGroup 6 0xa1481c53a78e161c6481c8901274718bc9b4c5510972138299acfe506a540e634288da9bdf40e46f74c23a4f2226c38e870b0e32308c1c3846d00fe28d49b493351c5e239431b816126a2051c00b832110ee0dbc35693891b4e3a442705335a4f2308c236807f146a0a1416582d1070e226c38e870b0e324cd426e84df00ee4e947f9836f0c6e4e2409d93a2a74b031406193a3884e4e361588062a66b49e4611846d00fe28d41c3889b0e3a1c649c68887114a229c1b7863726a24e2499a905327334e6445553a19b662eb29cfd01b16d94e765e785ff17d94e5e6088bcf182a2fb460584f30b361b7c3ed8e6aa71b49e4611846d05aa0b6403f889b0e164e349cb936500521d5c9cdc8ab115a414c9cccdb307362eb29cbc68126d14e568368120a7272e549c8c39b1a914e36611936924f211b416582d5070e226c38e8719062a1a04014938d075a4e241c2810504ae4e3e4558db3175a35b45a8538da4f211b416a83870e3a1c646ac831522c60e129b4d27918464da4236538b996a377a9c0cba30f2a2e929bfcc110f2a3052611c68518454cf61e58e8907e64cee5d78bab176a35345dc527980fa28d493c53359d3a22b2891cbb7227a2ed2706cbdf16f638345a24c23984618cc317818b146a34ae03f84669847226c3858719050a228446dc8770c6618bc053910291370a1421884c511b6476c611888f028a0f5462691030c5e448c2248447089a34ac44d93130cde131434182bd00264dfc8d84d2ba62619bc34982bd002646c48858a3d141a2254695512391b6308c142888f028a440c31783d5189a04f41f091db0862131489191ff08de42ec165807709b2018c15886811136073c337933b266a1da40f78da2a66b4db43ae9334a6774c4c99d5335a67a07ea8ffc6850c5d448e3378431098a116422e93130d061a0415e801323624b9451e8a0d112634aa881ca35097201e2611c8db23b6308c43d888f11ba4d446d390030d5a18ba611c8db23b60a14218931f22464e04611847105aa0b2c9b48681098a19bc994910311361da4705938b23fe4d7c9c651ffa69e432c4768a5f19be298470288ad266a4d2c19791ff16e14e3644191490ba2011c06280cd04ae01dc0f784d900c54e2e5f68bcf0c0a3cca611d1db098a113c6b8866f0d06308a9c4c31506a14c063178a350ae64c029c3c60f26e547f68fe8b72a703476c98f938108e20b649b482cb0d02448c490884f0d664e1a6a8c7991aa14e1e165889b115a0e2c25593371e8a30841c88fa0a70b2e4c1c88b7aa707382c2555381a2464c7c9a791db050a10c4262844f1ae219bc34182bd0026003c8d8802926ff283451e8d2b8db21e646954d37861226bc69b537d87522a929bdc5d126f34d444475377805222ba9bac693114e004c0078f2ea6e7229c2fa85f1238e4dbe07884fb007d448e98f91db050a10c4236838705b20b549b4866f26de1a0403f9365269e131401490cb0ec2131445287570daa1bcc891888f00ee028c9718768a6df236c8ed931f08da0b641659369070e01fc9b6868105aa223c9a8936f26e6256a9b6c6ab26d94dce01488ad1106172c1cd8baf17564dc652e8bb4a6df22949b2875710da45442e8855726db1ab4427536b98aa17429b4c07f26cf28d43175365896e140a9b1c0a301ed4d866ac8384a6bf17f47a2531f8d0a35c26d1cda3183622b2737c3b9069d35c6801862e95772fb46058a5d179d236e46d842924f22aea611c2bd0026003c51e8a0d205a006a55dd35f085218ba46dcabb085249e446d828508620b6416a844908be0b2c22c86370c5e05141ea8077097635c420888e510d6172c3ab8c1b21f222b260dcc1b184535c69a284c50cde35c4340889b26264c7a6b8c84f0d021ab435a889b1cde22b41c593610eba39e48d78121015635c46f4cbad07262e0a6b8d3130cde35c44768a611bd236ce62c92569ae3300c60b8bed1e4a35c42cd8db2a6c30e2c024914b235d4c7e98f90a8a6bb0c546bc4abba6ba062c55d535da6ba10a431a819326bf1a0c00984e4a6bb10a403d935b957618da9acc91d109d4c7e98f935798b22fb29aac16123954d4e9a988c1117a2e8a9a9cba9118a30429a8c09f11ed4d3e79a8ba7118a303a9a6c0a301ee23dc093534b95ce23329a4cbdd18b22faa9a3cbc90c122f6278dcf1b182d2aee27284e9002e2aea9a2c55709d14cde16582d91fca1214998c557109d480602f80610855236e25b84e4850b0a148ed801124024cdc99888daa66f1bbc38e932ea2472b9c62288ed14c2297c7028cdf0e0223345d983ff16e131166018b7b182a2ef478d8c37188943e69888b931132302a767c1e90561236e90090f9111e0f541428a350c5e476c008845908923b3c8d788db22460ee43b248db80521a0479988db184146be01493269d9f480414290f923b6004437a932f08be223c1ea8c4d146a18bc337845908920b2c16c80190862131427180610aae3b3c42786ad26893b3e0e793130ed24c8c0f28029266e23b46d191af14c2297c7028cdf0e0e3b3c5d953458eba07fc99ec883005217440659326a4030a1487c91db00220b4416c8d0b24021bbc38e878920da4cf29a1c0291f0d179e2f38502a68329745f5533f805231ac5c9533d802a223c47b85d110da21bc0e6533b805239e499c88ed14c238144a0870524e9) (q (ReplayFast.packedGroup 6 0x50a63af84e2a78f064c9e35427914621dc19283231e5d509634a9421192a3942a11c0291b45508634a8daea7870c5c9e1541fa62e09dc3c4878d0a6e206aa0ec18f238d506e1e084aaa8332e343ca8b8ea82f31cc2098fbaa7eb0a149e2870b27ea4c5c9f4801908fe3ce40c98012a827170c6c5540f8c9a362aa06ca2d140e0d84521540790ee3a9c18d8074a7fb228465b447f802e14e423f53f5a81a4f149f484dd27fa0a1438e87190aba503ca09865126a6005c0c9863b0862505c3b3940727ea0e1c23883b51fca0b2c35386a90955505e0c994158d061a9c352808300254fd631d831527e64fd2a09c68127f9503ea0693c527d2137425b828527fa1c74385855d0eb6503ca00819319420e1c2388fe505a20b2c15894118ca6018aa07c19311461a4c685801305b21d5aa06c68527f94e06a0293811195502e5ee859b17d55026439831906363cbaa03c02927ee4fec9a494059c66500e5bb8e3f16e9500601493aa8bf31f642fc53ff86a60d341d680d0a7fb4fa425c8285002e11fa9fdcb99172e22ac2ff8b9aa7eb00a49fa80d1075a0d349fb8e3526914fe62ff88aaa7ef293466288ab273a4d1c6d9913d17ad4fd66ac9388a7e705b40b78352a79b01f49e653f187564e229f7ce3f17454fb69848b769a9b303c5e68beb1812353460953eb9fca331a9f4c2850c9a362c14244898912122c36852e1862a4b829f3c1cd00ed4f9680d8b6aa7c7182c3008b369b03244c6c04dbf923236fa92dd25b11594f865dd8c0914fa2de29efc3ad27114f762c280129e2b09d400886f91e294df618a937ca7b7063c0c58075064202a29ecc3f907e62d9a9ebcc2f18114f565cf898717654f4e7f2834e81070b6404153d187520d3a9e7c2150ead4f3603f8470a78b0a1432693c4a797157427153c9863e0c8403c447f88fe18e29e3c07d031628d431c53c5850a48862ae84e891f70be49ac489b823e4c9a23fc1630316051a142c28508fe226c91087190e161c7498b88fb09ba476c9e2933700f24ec29e2c3dd262e31fc684863300f209dc1ea83df0f120ac46a388370e7e206a1eed3c5120624043c483dd10ed4f16684863304ee0f7c3c488ff1a8d23ee9d18193113611fc910870b262e4cdc142936911f54f0e8998352a443226c6b8922108fe0a148ed9337200623ee47d858500264ec2910c89b08fe0b6480188fb8f160f8431b489b9136488426e828523b611fc38593170e321c7426f88fb1e724f0600793b1947649e60078029277d23ee98b84310c6618bc50c8129028e14dc501805d02c2057490f8c4d0f1229043ec88bb11f611b42388a3f19522bec8c389b114be3ab247dc62f0a6e23ec3fa9208a44311fc44d870b262e0a1491081931e72004c800522188fe226c38582851bf2400250cca19001d40069b4927909c1226e44d847f23b635c49108017001e16148005221850a11fc8ed90030c6e051c02f805d22a2488a800d0012442138a44dc47f05b2400444d538d97120e5c59d522180c2488293cc0612445226e16c8f53244111fe142889b0e3a11fc9c692790e161c649d884dd111e40e40a283df147621dc44393bf80f222ac302868125c94ee665a913ca7630a1444d871d08fe4e3493c8029276240e499b9301276f291c62c8a48a7631a0481c538d80fe0b441658a3522aa18dc03b83d5027a136c9c65337801e15f48aa53018d06004a977c31d09b621dc1b79134a08f28fc5238a49147a28ec9de8a2ca07331fc881862e98474b9462c8a4688ff226c38c8c2308fe38bc24288e488ff226c23f84df09ba40e461192790e3a1c64142904725de11c401482d5059601dc70b93431e8a22b42fe838b0ba2095c05f8046a5df13749a792790e1610c422792ef0cde4c0401493b1157623b43418a61001e46849728941003628f451d84f31c394c0622788a50d064eca977c02918aa4c02823c89b08fe137c26e9039184649e438e8719050a1d7c823847100ee4d0c70bcfe50636385a823c89b0ebe11fc26f84dd184649e438e8719050a113c9778ca9005222b43419047001e0e7c5034ca9862a0ea4654834ca5df0a14611844f0512226c23f84df0e3a18bc4478a350afe15cc881813b00c6412c17c8485056129ce77f8bda873b0c241ce447fa07249e4977847100fe28d4611889b0e3a1c6453988730c5e18dc9a8847f26861d6c34088a89d8f2ea460b8b7b26fe4602539d03925de00a444d8285276e29cc3408f45115a30846d98ec694e70a1444d8c2320724bbc9db927908e201fc51a82d505b24ee499b82cb05aa1c7438c8767076a29cc9dd80471fca136c03b831b017a11fa99bd03924f24bbc238807f146a308c44d871d266e35649dd53bd8b36455a9ddc34b26a218da9dcc70b0eae12dc2f385030bde34129dbc70b0e32236a7bacba11eea2d2a9dad06d0be14bbe6119279050a113c9778887114e4ed49d152ef9846113c93c828525de4ec401493b591561a0c009800f25ca180452353b3903246729d8c44f20da4dd2977d2ef275f00a49d6cab71d8b36cc76253ab956e4ea69cf93a78c0a18045df539da73a2f7a7decfbd16f54bbe93c8c23050a113c97793a720da4dbe2fa936f25f94e9e8e38d330bf54bbe93c92ef20da4bf281ccc2324f2226c38c828508a64e9c44793510ba217f481c889f1e6540e644d870b0e32) (ReplayFast.packedGroup 6 0xbc1cd83091f2a05e2a5cd48d0c5a05c4031827105d20ac2a4fc9230c661b3c0ae946a822b17443699207022a02fc081837f24de00f29f3c31507560d321e1c9cf0e16527c1e194b90eb63b049f394c1a6d23fb4a4a54bf9c1612a29f3c4df27cd52f6153842ca9730f0ca4f8c19139e1c2ca4884df1fca444c2829355297152ee9af85d0a97300a47a28c2118d63e829aac6810c1e4d52a48d36909c240043c3878d291a017c00a949100fa206a9f3cfe526850f0ea4f89cf0e3a1c2c38c9201084e4f9c3ad8ec109c20f0ca59c87306320c6ca0394b2878721dc39f87890542018c066835125960f0a9f3d201293e30644e7871d0e161c6427084272402444ca3f93e706320c6ca59c07729414f9e43b93e71152031415d53558c664d542f9549f939e1c2c38c82852966527c3ad88a5296a3f9418a83a90aa20e043a18786a96b21dc0149496a93f52cc60c89cf0e3a1c2c38c82850ece52d46f3911328fe52dc9f38873063e527aa5bc3af001e084485082ef01c64932a3fd1130d0e51fc31954b59fca4fc42a89450a92f0c7c190901b1471444e29b9112a7cf4f9c93e82a1292d4f9e3c491ab27ce206aa59c9cf084e32842138315240230644e7871d0e161c64270876727e251440b580c50a6e10ac15094871eb952c631986370d3228d2a57c3c902f604c2a56cc1d11650efe02383bf04ad0a5e4138297104152ae4559473a7c62f443038b34a8b70f341e582bf04d54e8e62a9472a6cf22eca2d4c19a7461a6ca55936700fa3064319855103025134a5688f3241152b69d1869b0c6630642a88285139e52ac0c0807d0e161c6443b890901224da42cc802912321b2c30a9326a6cf1a6c03e9366a9571a6c03e8c190c66154451a87f528994e8e4e793a30d0a18cc9a8906d207951e6007813b28f2018aa54c3ff1729529e5c08b8b14ba2e12a52c685122a524ca51c7f5121552868cf8e412215527e65b8321075e2afa785c1611e1552764479351260d526e52e8a48a7471a149d14a7f82d629faa4cc05d0276525e03b8280a92b4da4800948d0021524e51a94630d32242a0efd1e503bd4f2e5dc8433171d273e9e589cf0ec1361604e803a939f36144e7543f90f650fc35688dca8e71a1ca395491828e49f42c28634a91f5234298944f0f1209c4a29548d8f0e0b4c3c6548b87220e845965489a9121f7c5c78f09174952265d08f091715521e1388077290b082c0e65483971e2ddc1c88334a903078c0e6547f80f6206ca26547d86a24cd41dc9326a8f72e947198b76a8f320341388788a8ef050403a409186420242a3ac7a32301361676086f11b0a400c27193d50f0e48a402f8809031a492242ac89d10a936163788ec11b0a139c21480610f1a3fb493e9222a8e718d43658181028d50f6a38943ca8df1a14a37547184220e041c483b326c551be48694630c5d51b60f792aca8d7248c3678181035951a65c4822b171d519e1158bb8a8cb35c444792250ba1518e2bf8a34a8c30d441a99201092a124c369545f98aa369aa2ecb95086e2df24dfc7f5121e26fc4358906a8b70fe41e654598bee0274797544f8df249f43c453cba796513aa2bc6f904ea1e32a27c9cf289e50a402f80610aa213949ea863728a23fb478e801524b2488c3c5886d05021744178936ca89f513c4e7544d826e0504a268062a8ab3f446b6919ea8a7018c14080c300ed514631792250c6d513e80187650fe637f2a26cfa300e9512e9a88352a3a32fac6048dad179939f673e91d0a89310fc5c1543f911e369c912c18d26a1273e4e793d50d02489414284e309ca017ca1f8029115a3d142fe8c2107220e5ca2391491f41511e59b8605166551163ff82f3261d510e45694430c2a3d22a21c8ad1e9245247aa543f80521a0c51a8687287e1d9431b91cb162a4d449248211071221ac62a895aa88308447058380a87f229431b91cb162a492410e8388a87b003c82f8f9b071150ee45385f6a86f00a4a1b4f1b9806304460b8f1b186e39ca772c02917263b945a25439974e30246078b910fca1632a19cb89171a3d1c78754158bfa3cca9fac60f1a094fa65cf843517654f767058382a7ab400c271855d0c5d4f1e5d18435176d4f16179884ea493003c0a352258c9a36124e7d00309c615748ff489ba7aa233c7398e8887a30f443ef87dd18090f4660387e518190df63418586850b4fa49e284dd0e3a1c649fa93dd278e12ec25b84b9050a1574a0a865300c6226c1be8029139e4894454887707be0f4431c92ef2601489600b865300c61d6c92492ef00261a0c31c83df244a3e1a977c2d105960ac2924d1331f0d273e340863907c20f541ef82b110ee0b2c451924908dd0df625c84b709764f1c26e8653002e131422c831d285e2bcc977801310ee204c06a868306de0df42c385890d6e1afc0908ab7268e4f8c5df8bdb17ae273c5e8489b8ca6005c22f845d089a50cc009863907c20f541ef82b110ee0c0c12a888711fe227c86f858701f6035435b86bf113550ae3ca8bb8a82b4f1438e93f527d24f749e384b709720a142ae865300c6505431c83e107aa0ac4423942a9f8f116418e8fc6a7bb12ec25c878d262e30d41f0863903264f72a1bcf49115950d645185f0a867117c34c8012a8632e241c88b70a85f0c7482c542d84ee1e32a15d0b70562020c41b85870025))) (q (ReplayFast.packedGroup 6 0xf0c142938f1242345c33786831fd20bcc456838b212a3d22193c9cf022a1d643af83c3003a1c641428327183e18c292dcbbb07462d7a318c68109c2017c9b488a70c6218d48e58b150bf60e24282807f04410c9e4e783c3003a0c9c014925aa60719bc366525ba4b61c6430a937aa5770e040838388a4b722ac902d4470c1a181c5e05153972e10d45d5514b8c2a45221dfcd6b17d90c9e4e7811509c2155c9b48c190eb21d7c1e1801d0e3a1c2c38c8285064e379c7fd89211a2e19bc341802912423fa417983be9fd3004400790469e4723b479193c6864f0c9c9a886350d063e9418a83a91f560bcc98791ab1e8236141bf4fab9f36471c1bf4fa580524e3a791c7e5278132a66058bdf179e4e745f68fb50b7e454c4f24327862a4f7c30b9460822b0f0c00e8c19139e1c641428115005232a41934c1fa6f20aea193c327158f4da4539c6810c5d29be3ca882289230d44248835291b7248c34086350d92184ca3543278e320c9c79985fd26f51e5e70593ba864f1e5c014934f09c2155c46d875b15763ccc2fe934728e60eec0d5914b0d96095433784a1064e0fbc5308a5f1282337c6a68db314e5236e014934f0c32236c537866f064e297c5318cdf1cb63ccc6d9934716122a245ee829517b50c9e7918327174529be38c871d0052138402f93690c6a4d4458a925a91b72d849ce8ac717251e5e38c879700523ccc2fe85d1115a4a440658c1c8f2f00a42709201115a307460f831b1f49141e6058b6106c22e4a08ac3c3003a30644e7871d0e161c641428115114e3eac3b3850711b60ebc40a90e31fd21e5a46dc7670052229c49188db01d60aec340860f240e1b3246dc35722ba0c7c1908a6f2976236a283c767114e4da427085570a0e0ebc40a90e31fd24aea283c05f0a0d3eae3858719050a3eac078930300753eae453948f1f564ecc9e483888a0f1a04866946b0c69045660c83c3003a273c38e8719050a04543ad949d0a0d32a6447935126d5141e283881326d2138402f8ca92932155c9b490a1004e0df47cd4ca9805248049f3939a86e34e64456411b975e31645d64115803a306401489cf050a1c64385871d0786046c26f811519521d9ca4b8371260636149b54dc7a0362dda14ac7951dfe38fc3ee88231042056c2a3829486e322949ee4303814600ea08acc19139e0a1438c870b0e3a00741e1811b09be1d9c4528303022a1a0c98180791b0a028c2e886350bfa518c2bd875706e24e2494a449da40a2dda08ac92302361d9c45293b30b32087408a85fd0c2a03dc1908dc707010c0e4e782850e321c2c38e8c19003a0f0c08d84df0ece22944fc948f06064ecc14493c900f20e0c9d2838b1856174208dd4b309c2155c02f93690ece526403088a50052523c08d8cdb27660bfc6f394970d0643441c18617093a1b2aa59c92309c2155c02f93690ece046ca4cd1cb0c6d046e452948f27661a0c9e486c90d9e0e0c08d8616a91f27e4452821d00ee0c841c44fb39f662ea29e0cba1086a2ed21e1c01d078549de0c89276a6db41b42fa5277831218d27dacfb517bd385ea4488e8878701f451a8fec864f37ac5d2401d9832273c38e870b0e320a1400e875f064e137c87293c10786385ca478789289e49dc319892126d9523e3fc925922160af47e883951a59385e1e189cf0e160c9c60c801d0ebe1c7438c8e16a783273c385832709be306400e80290ebe1c7438c82850786439470b892125c24f043c4944f24ee18cc9b6d36d20960a8417c94538d66129a9b6c28128a60bcc9b685d0a7831fe492c8fd11eca2bea70bd0e51c2e1e24a2792770c660ef42e8948f27810ef635686ab077949dea4c8f4304e2492270bc7f924b2467c15e92771fa10f0e4e7832709be0d7c00e43bd8ad61e221afc6870c6651340c08833106a1b3a193c9cf003a1c2c9b490010f0e1e343fb8fed24f900764e7871d0e161c641e1801d064e1d6c76094c109be52cca5c875b1d820ef49a188730052385c7538a0706be290aa5ccec1077a21dc39f944f268600a470b9335019a051c03b8a3b277e18caa59c9cf0e321c2c00e83270eb63b04a6084df0d0e18cca26873f280e4d0a1ded34329660ef2357c6870c6a06043674327983200741e189cf0e3a1c2c38c82850ece524426f8326877f382c2514327a1ca0efca3f94b90c661a0445488770d5e1a04454887721ca00a4a628327289e004416694b500c606a4a63ce0b094153160148ea7147652ee03b93bea9734d44a5d43bfa8fe0efaa4fc0c90ba10efe8898599293e1a04454887729660efc357c0a1001e174435794b8877f0c9ca5081cb0392513c16682b1077e018ca61c0c92595527e491949f0c2a1b22872c53721c952d613893b785d60ac27d2c02906324eda00ecc19139e1c7438582851f4a524400e84df0ece444ca3f94b721c60c7c937927d0399438e01d803d004d3e964e7870b0e321d6c4528ca129693e5629b90e293730c7c03b417996f60e6c5de402f9f4a2ee200ecc191246273c3858719050a00743ad8ec1114a00bc26f8ca110ee1664048831f06422afc08a8615078900be76084e1200252542ab89f90d0e060c367401d9832248c1e189cf0e3a1c2c38c828500521d9ca4884df222651fc2cc93e7022a171c30a949f0d5e52e48cf80112362003c90e8afb057a0fcc21a801d1372) (q (ReplayFast.packedGroup 6 0x101ca439481148a468453e8afa8d5f00742728d0904ee31fc00d82850d5e0f94191831d28191abe272801d1a121c641a08c8d080e351c4438f6689cb523c357801d27ba139443d9120a92b2d643f28b5aa7bb0074a4c8f911fda4f741918285292a0f94a58c27929531a0c0085495a91e5254a14806106820074a4c8f910c6e04f4142842f05f629cc014949d924222b41c584a9115606ac902549b9806304446d8c16a9331abc9ea549787a223a2a4ac6af00361d92a48c803122e4f12a47c6af00361d82a3fc8a1287951868aa9447947200a439f46af80361c64385871d27ba511c3af947f003a0c8c43b8341050a51847c88fed14e622a434186aea8c30c8c43b888728c251baa3fc01d0d0a0c8c317946f146a09cc03f92c4a88f00749ee801b06820a14a2387190e160c8c43b88870e3a1d9ca1f946f1f223fb4a3f8683208d51fe937820b11521a4c7cd546f8c5e18cc2a8946b827a018aa1fc32304e64fe41f2926f287d518613983e528ab101c7b35447803a1c2c9ee83230e3a006c1a082852962050ca23862f0d32411c008820b0ecd511ea58813d0e321c2c19188771142221c2a8806304e60f94a1fc4071b454f7600e90391f22455401482850682388e51c873f915a00ec01e838b07220dfc521401b803a0a1400d8ec121fa1cfc191827f0022223e0a183ec8e7f006c9ee801d21fa1bc4760834109ca400c271922922aa3fb43c3878d147200f401d873f07c600a40ffcf7b1159006e9ee801d00364f548018fed06821d748aa888f09c601840ff83230d0650fa447ca392336281a004c87b0011006e9ee801d06820a142629447111e050c0a2945500361da471193d49dbb37ac3ee8edca8bf16042c287569c4719bc10786f506461a0c0148011287e09e4126824f07ca0b6c4ef83ef0fb21cfc43b887b2626432c9998e232695006e26290390cde006aa2ac89d28dd511e9ee84e4a87f1bd482382190021006e506801b147a40b451f53f984e607329eec75b003a1c643858341277750bc9a15397847e0b6a996c0291cb148fe91f8b8ea537248468b517da2fa414a93cca230ee945f601483709ef30ffc77f4edb94ba2efa6c5c6011ac110a613f83ec8683007414283170852220c1a0855d0b92494c8998edb278530de18b840525550d068368340946f2ecc3cc8bb68693137c9e143418852220c2e880c5019a452400e82851b160d0461b875d2006138c9ea8fed14e6155c1a48a37140e48146e543498d060d24008884505e6061a61bc285003a10a41a088830ba2362c06290030ed24f547f686850d0630dc51d8f79147d30de18b86f503ca083c8234341910617446c580c5229245f48018765008e4f547f68a730d0630dc18b81e5002209e410582f107ca0d0412b517d8ec2362e44183170e161c7426f8877226a221c70544299b1610a260ccc190c5d10a68368428986f28eca4d8a2c885310a42724349862e1bd4008821904f2411c16d83e506921cfc43b48db9e3230dc6e847458022411c7a082c9109d1abe0088217208d10a638e870b0e320074142842922aa104418b88db09c2017c2ab857122fa1c6438e8f9712461c2c00e91550d921abc34188770e8a411c51d807724f1411e996801091b7007418b82850852236c8aa87190e3a138402f8571253600a42ab80610ebe1c2c53993970c5e19bc3418687208e004413c81cd042e43829d9c8ab274b26e461053a3978e18145f25397a2aa3d8c745948d0fee1abca2a529b89c2155c8ff4571862e10148358570a3ff1a1494d48db803a104438e870b0e320a142149155062e13143b384e11caa017c2ab90df07de47fc46d4ca9a26e01e49d048db8052248c46d86c9030e19bc3419183015632a49d083d1262623a45308a5f1282337c6a693971dfe4e229d0c787291a206a8ffc01d050a10a48ff539997ba39645e6539797962f6c9fc8be8a7134d1c4554429862e154421491330e321c741f28cfb278605143aa827704e6440a93bd27701ed4dee10e8380a27f361489f5379a72e2f7a9b5c7df0e6d4d56a28888f146a01f49a851d7a3ae261a94acd93119d394e4c38d551ca54006a3988b0808722b41d180429b4f4f64a548b64803b503c00e49cf81ce471a318c8cf11963a243ca8ba5130e2ee208ac0752941010e5a98c5916a100764e786310eb6045400e871911ba2394385891f2002137c447943f0086409c3178a3500fa4d446d38a978bfa2a5a800c75b26d2307e0148c1e9bd32e5c72c8b98983f29cc9c74c198bd221da318c029022a273c00e871911ba239448d891f0ece18c4447943f0c5e28d403e935128bd18c638e871926d213847488a730c622b1ea538f33137330ec9d04631a8a24fc208ac115139e1d6c00e87190e16239446e891f0c62137c8138ffa8087229402188768c6300a4760936909c24004a4a805f0aae00549d143c39bd222ca08ac9cf1832007438c871d0e160a1408a875f2922137c4728ccd28fe43942829355204e00a4a1190e5115622b42fe92050716369c06480bf1f56018c4dc9486864f05e445641158e322374472871d0e161d9c6c388331d161e242a893690542409c7a1816b1b4e17f494a401d9832273c38c801d078604543af83270c62307c0148ac722963e1a563d2051e8918c65638c19003a273c08a87590ebe00a419384e10aae) (ReplayFast.packedGroup 6 0x1d74341801300521ffca218797914a3faa1dec0290eca22b41c588ab0bfa5194435886f110630741c18381049208449ba934c86d3248434184a705e6004a143c019002e12e431b8f1d00ba0a1c0ae805f1fda2c6438e84dd06d20ef43ad8a731fda00a43cb9400877b204c3b38683002616641de892307b300a462a86d2877b0bbc250824705b50da626e8019002e12e431b8f1d00ba0a1c0ae8fed16321d7c341801306d2307a1b9cf2311d10da63af875905e6129c250883305b6088c1b9836909c9042e00d84b90c6e04f408583bd082212ec8a084b700320a14443806107b21d84644840b0ed21d8401494231c16277a644c8e510d621bc1f28283059e0b4c3ab43d98036221c03084b90c6e04f408583bd1aa24d1425d91411fda12dc00c828507b21d74644840b2242246c43592bd0ffe213c16487569913238c472883310d621bc64487569aa3313426c926687b3006c25c8637027a042c1de84111fda0a143b28d5107b2102c341801322421a04435947128453546085891b11c5221e00d84b90c6e04f408583bd00c6104c62684e8877b1c6426d926711c9042e342810a821f0b24158410b803612e425d91410c6e3fb433784c50216043c44383bd215200a45399460988b44cc1f243bd8052221c3b484d9098a19bc8659329262612ec25b8d5107de44cc93588cd188a293466288e9077a1f6445293ce9aa304f426c8063110e1da41428d510d06004c13783e5063a22b46a9c3171839354617a8683002607ec1278ed90945221e25d87190e3a1d6c26d942f00524d0c422c31722664c821dec8ed1aa637ac91f41fb84de4eda087c10b0ec200a400d84b90976450408588130c6e04f47f6828509b61d9c341806300260ba49bc826f05b644cc93582111b45042e00d84b9097645047f68637050a042c4198845021e1d740fd83db110e10141de4887897218dc3ae8845106604f44438061124210ba443c4b90c6e0f6c7f6926b077b1a0c009802905b6087499841fb821e1d743ac8845106604f425d84b700320a140fd831707ca515403081f905060b3c3ab886b110e4c820fdc4bb03f6136444293ba83f700640fd806326020ac2087c845106604f43378285098a00a46a883ef07b6043ca4d917722661364341868100264f1416d93bd0402236c1de5177898a0fbca4d884510660a148bb926b09b24e5a8bbc0291ece508c341801304220b6a087c0290ebe136c899810e9aa300a41429211062e0f946a888ab115a4c341c584d9255a0a7c0314d51862e0f948bb80290cde1314a2a84d90d024f149de8d5128c336cc4554d5197ba2f445df8d5117ad4ef65fd8bc517c64ef45ea545580c64c061379300a42345dc014884510660a1426292110d06004c9bc806309b24e5ca14cbcf27bb39645ef539780524c4c33789210d024f149cb93dd285223a41b88a6116f2381478c5429a3fa1f9460483ff17694f761b88b70a72f0dc49cb53c597b231645f3539796e22de446d8b74a6f309bc9cb82b0a4231d948bbc71d09b61a0c031801304de42da085c01b097212ec8a08637027a3fb425b828502161d74908831722ee44cc20684050aae4af43ff884f05921d5c44388a5266322b4612cc25259b0e4c1ca8b4ca57b004c17e9276a2ef12ec1f29177058e4cc28bbc01922ee0a0a908c10b0eba006c25c86371fda12ec8a09211027a0a1495e868300261ffc96680610aae4f1421752cd8216006c25c8fed0c6e04f425d914124221d7414292bd24d63fea95ec01903f612ec25b92bd00c6155c26c8885285e4b343ff884f058e0b241f288730ead4b3600c80130506087c1f2887328bd4af625d917705da4cc41585177802649dc14e83e510e60c748bb945e8217006c25c86371fda12ec8a09211027a042c18b8029262619bc14284c50eca1a0c00982f126620f941f791332936155c26c884f0fb223a452f8cdf11564b349a3860917aa236c5ee52778aee1614427410b803612e431b8fed24221a0c340810b0025043e9358f66821700a400d84b90c6e04f400c8017050a1d94178937926620f9492892bd05e2084416d8835115a0e2c1bf825724ee042c08786d29aa72edc6a98b8ca66309bc169933100c54de63b282f100520c7495ec8ad293a3072908c13d0e3a1d7c26d802900c61a0c009826f05da0ac48999454a2833fb4872948d00251abe9ce937889cb1c643858876877b4c4c95e401b80360ef43b08285003a1394357921106824502908d1370c5a10a2521ce3b148545068a094290aa2518276ac3231da9450600d8765077b1abc272801b06820074142870b0e3a43941de875f2282523c2a886851ebb523c316842921ca0f5c1f6827704fa018c0b5944727ba4cda1ebc32507ae01dc7ae5141a9661a1439fc029274218b41f383250e7e48421dec71d0e161abc272801d06820a141de9487228252ce191827f1dc207328a0c029228218b4a4c83e6a28345547f691411eca28e21dec70b0e321abc272801d06820a14a438029291e15449b483bd29330c747c343bda91e18b41f682770f06018c204816b077a1742a47c63707b61e32a43c01b0ecd10a61918428a7bb064405446afa7aa0d04272801d1a1209dc63f801b050a1c2c38e86af27ba0f941588323063a0bd45169481983a30ba9eec62f0a6e18cc0a18d0904ee1e248d58c7f191a)))) (q (q (ReplayFast.packedGroup 6 0x18e20fdc64f0ca6018c3af81fb0be23414046863905d20514854801d0e362bcc43b83df24d907ee327865300c60be4490926b03f61aec309844728350a16327926b0ca6018c438886b10e6229c39581eb03ea299c93683eb08920514315940d050a130a422c75f0c9e194c03180291ece00a444081f510891c663af8ffa85d318e40a2827304de00fc142c4fb09c9044615583e8803b1bb4377803a8037006c2ae801d0c9a13a200ec28501aa0ba40888855113a2434a31880f0e822424905801b0eb61c6400e923309ba24647d24719a81e139600981430c71044686584e50036193406a87590eb61c74385871905d2006c2ae828526d2138400b8019096e18e40b18063185a472c0a3807d00f6060463080290222317c150829d298e4e3a088c02910325004650938f022221cc58c4c619146335a616c639002e50bc0a1802918464e3c2b88f86984750d43098dfe93bf242443588de81ab432c06a84e5a442006a1ecc8031215043e087822081ab006c32880d485db3c9c7d9428997462ea45d08b951b8a2df20fdc6530d761ae4827806281ab07ec00e84b70972005c86582e90036157431d82850c7204a40b1814700c601f403d818101aa48cc014828905da317c13082a1053a0f6448c84a687b34d2408d93fb27660fcc45d89871142293427289af060a0f32176c029102e242c486891911422b1a144c1fb003a12e417484b701aa48cc0148639002e006c0b181470302432c142875f122a242c41a88370da217f46308fa481ab07ec00e84b905d218e400b801b02c6051c0c0807b00fa157403191cb219612dc00c871d0e161c6431d828500520bb43b393a10512277c55d934907a24fec729811b05ea0ac47f283d901aa009c1d78249023a52aa4efc163239641b42f942ed805207ec00e84b905d218e400b801b02c6051c0c090cb0aba018c25b80190e3a1c2c38c82850ebe0bb46bd8c3518be20d441b82a10da2129c9c7802902c6472c2fd861310e644ec4ef42ed805218e40b18147030201ec03e855d00c60a2440e82ed1f4a248417c84a905620e2c7f28e6085db00a42ae816300c6472c2f985fb0d721adc30988732096213c89d82a713bd07ee0fd82ed0e3a1c6486582e900361574142936909c21d9c00b84b70c72058c03186bd184644cc18b90de984745f448c926b05ea356425146bd893e1ae4a1041fb8052432c174801b0aba0a140fd8063027a05bc616912907ce0c8c1928639220614e429b827d28263cbc03a8011184507ee865801b0aba017417680290e160ba4142936909c21d9ca168017096e204c8bb9267028607ec9cd828500360ba4865855d00ba4da427082ed0ece1c2ca16881322ee050c0fd8017096e499c38c8af3284507ee25b805d0aba49ac0fd82f50026161c35e8f078d7e129a1ffcbdd179a307495b43bd919e232ca01909707fe50aa176d0cb05d2006c2ae82850ebe0ef49b484e121ae006425b88a1225242dc11181630286004c031880305da3c1a1ded0cb05d2006c2ae936909c2005c25b863902c60ef4933c71d0e3244cc9e1831727fe44d4068811909ca041c2f988a8877b1c2c3af8719077a499a84bcc1116ea425c5db526d92420be493584a7094606ac1e05267a1964da400d82e90c72058c3af828524ce3fea1bec59506f9499e2ae806312420be493584a7094606ac1c5923fa8e622ca622d3c3062e0a7c62252118dae352a630cc61095142de400890b1086161a1ebd42d04ee18ac29b90b71a620f5c1f451d7807e00ec2f951778c7242dc6988325220542a617c926b056140b6150878ca00349ac1f442e98036194417444bb979639645ed410f859e043a1decaf326850d065e3860917ad0ba686584bb0cde006c31d84c50d0a1a0401483bd05d242a478d8c5917ce2fa48168be285d3006c31d86810d0a00a486583bd2692157432980630d521a9c1a08feb097619bc142900105d21d6ca00804302360bac7f284a685d300a49fd86af0ece22b48eb82e9071612a408d500180360d04014855d0ca6018c7f58629050a34c413783e903f6103418e8da29cc30f641d8900087b322a473043bda196006c2ae84e906823fac00d86a70d4a1574329806305da213c3ff82d309761a14989868100521aa4865866f0c760a1438e82b122ee0ef49a483d9149a38d28bbc01b0aba194c03183411fd60bb435386a5109e0b4c38e82b10ebe00a40fd840d1ecd432e326801a89770d0400d8627097652347f544e79c160d2a1a0c01b050a00741a0855d0c5244a432684e709ca0c941919446a16f0c8c13983ec9fd71a0c34380129e474cec5db4e9d9d3a525a78ec3e5058e128a0fdc71d09b649ac0fd806299130bcc2534c1f885e0f9258ccfe502160d4c1a68137076e0342085cb192895006e085801b097218ba4f7d26d0d950a1e15890b7050d277e1a98f66850f211c367410b803612e400b810b050e18dc7f68b1911ca313438c8fed26b5221e1ca8b8287b333144f78373179e2fb46058fb5273a36b21dec92100521a0c343801305e652fa1b4c89d24e10a1e342801b097218dc08580171e3a057402f84bb22823fb4142828706d20ef449186830b320f621dec0171e3a057458c87690d06004c01482ef298d0da6142801b021612e47f684bb228218dc00b8b191e3a0574143836900be12dc00c84e9077a) (q (ReplayFast.packedGroup 6 0x32a429b872b10d621bc1de8a3900ea01dc01d803d1ef528b6192814520c631fc31c941f262e14c429b8063225a003a4cbc53909861e1c2c193a0877b44dc13f81cd0a6e1e2416b881a850b043c01483c726260ef460b82b516f6220418b8285132e1bb4377870d147e22b4455838b261a03141a84997878e00a44cb4285877a0f1c014810f2626305c15a8b7b110228b437686ef0e1a28fc14288ad00c20e2c89a4a2d877a0f1c014810f2626305c4cbc2b51c2a2dea15acc11181630543ed86df26fe2a9c59284bb19be288c71f8eff1ef21e94790877502b6150c4a68991132e09a46328941146622b4411839f056a0b8a25dca1714621cc441088ab0a1e2f3a1dec10f0052006c1de8a2d1f0e4c4c337949714be337c53089410e1a1bbc3768871062e220445688ab071617f41a89135069a361403083ef219617349a38c9709763bfc6a64d579aae23aa7c3c70d0dde2204456838b226a0184142801c9c2b006c6bfc8811c9d28b61de801b11021cac0878e1487c7494c2ea4285862e05141428c7e877b043c014801b1ea20f8c43683bd10273e1c1ff43bd805221d4438886d07a24c4c00e814520c631fc31c84310c7602344758a6114be250466f88ab0bfa17c46a68f671b6601541de401d8dde1bb4438801d00f228b401f807500ee28ec2fd90e087c73d4408783d1262600a400d881307c610c44758a6114be250466f8029115a22ac6bf91290e56079c933d0cb18fe18cc317813d0286018c2fe852d0a52463e8eb807722ed44a62fe887f0b960e6c86586330c5e04f40468063202e153ca398f2320bf06ac3654d7f915617f445681f10e5621fc2e5934707360e846bf86330c7218ec04690171a9a36cc71f8bda9aff050c1ea83e125de0ac417a846f1e4621168668b30902700a445583ff0bfa21fc2e6872b03e2494a1ffd3130cde525c53088ab128212ec340930906e236cc02a43e39ea2043c00d83ff10de1cac0f8824d047e0f8c865863287c70c941918873102604f40a183e300c60b6c8c7450b8c6618bc09e852d00c50ffe7a883ff0a16079c38d8d7f07da0f940a2813d07be018c4228a3921c6290a6bfc87720c6417c299c6330c72154c894450b87fe3d4400d872b10d6142c09e814300c635fc93381cd041614ca933c13d00c6050c13c8533802214a42994d7f827a018c0a190631afe463e4228a3b00f228b484b90e194ba4b9282fc13d00c60a0c6bfc077108b14b4299d0cb0c5d0ffe7a8810f0052006c0f8943f1a621cac0a2814310d621fc8c783ef07b6101c1538d7f048e00f429983ff0422499a299c201262600a487082111f5614cc31784c30c7613ec42288ce9aff204c16d90e122ba0e0482f803b076614cc6bf80f6a31f21ac6988143028a4c4c01483e504de0a74933926d22ba463c82f803b040214cc31784c30c760ba49b190d1077a21165298941108a2c62936c143028a00a48709447115a004c1c585330942128c360862ea4cf30245e691b1148229742998d7f17d5488631d851d0c5d463e1378d31028605148ae838120be00ec1d9853301ee0ba426150e1983a34b2831c14518fe34c48654f51821e1d9a285c86f1a62142a503c98d20c5126e364849b0d95142e437850b07cd0446533811103ed043e7a8810f0dd6426c3af801b140e220418b872b03da08848c7819303221a5c781833f06fe43828c7c6eb21363dbc0148013001e4efc51d4479876e11e2503c6eb21363dbc014918f14ce1cac43f8a070d2e4eaa503cf6f2136004c503518f98be1e343168a07032652641f64a078022003c57d8f65140d44b60c7912c9ea3043c375801b1ea2220439581f521bd45f68bb88aaa25b05b40544f51821e1d7c014801b1ea22adc896887f275545de0088013001e4b943028a3aa25b3d9c9d55103863a44b27a8c6eb115617f47a8827721bf432c6844f519ede317c3c485050be217cc4398f510bd9426e3fc909a9ddb4c5c77650cb8c9e504285bc6131b51427604685faa12f004c8e390889edf14dc3fb8786821f006c0878f6f1102425a644c4491911425e014904fa75a3e1e7b388aa9edf043c3af8029275621fc00d80291cc24eaa7b3c5fd1e5f19342e645ff8bfe3dba087c681021d39ae5af83a7168512264538c9d0911043e087887f003639863268e5da0da17326ffc2cf06fd37163f28e6a9af714cc03c47198a66004a2b8ce970ad51226438801d0bf50a1631c8553226607ee67d83eb05a20a0a087c1fb18fe1d7c00d871909124a6c2cb82850c6604f4031810f03ea22042b84285a4d60a14a35863289131c640fd8c7f0ebe006c5398633027a050c6bd8881062e122472e85709af729cc04693b50052229c7c34cd78c2631860d589ee985b412c03147198ebe00a438c938e96334e8c45548459bb64f1238cc1fb18fe1d7c00d8a730c66023409e81430e32220418b84890bf6007443b4489910221c439581f503da018c294852d00ee475c50385fd0c26372c83a43df855610ba0fdc64f0ca6018c3af801b108a49ac0fd8285021e220418b81f5226a41ac2b88617028a38f469885950911043e01492a705f22484935926d094e0c7486881a31a620f949b18273053e043c1c4428590e221ac43988a90e56111c0fa918e83f7193c32980630ebe006c14281fb11020c5c0fa93350ae2051471e809d213a) (ReplayFast.packedGroup 6 0xe545a786090c0a2d4432688fd16a517a65c08c210c12222a2b8c71501a90ad63af80291ed200a49a182b516d22d1c69688ab074e181459590cd16d90ad69a180291a5a22ac1cf83a1169e2ca430290cd16a507ee08787090e2a1c5c38981fb056a1edc7e687b90bd215c409e884315e60c7486580290bd2204c1934843a4d61042409d3e1027a1e4401488b51a1219bc2eb83ef119a293466288ab11d236cc7b38fd7274517a609e831722664fcc2ebcf0d07d515c608782b51f9a1ee43db813d284649ac8658d090c6e1dfc29b853920020fac313909308920c8c9d843df96f20e445c842b583f6043c38987170e120ad41ef8af326261e44014876715764a4c9f385550ac20fbc317866f292e298452f894119be23346a643ff80c2382c95f43df856a0c5c0fd810f0e261c5c38a87090ece39541ef87d30aaa15842b883ff0c5d15c62e68877183222a21ffc0291e8a1a049d243df9caa0c5c030805d257e103415193c30772189c1f283eb01a2050c237887700fe22a42cc83df0c5217a42e643df92463dda1edc3d119350ef620382a307c90ad60fd810f0e261c5438480290ece0ad457983bd15761f4c2aa8561102618ba15ac1fb0ece4c4c08787130e2a0f1c0148571056a1f4c2b083db07fe4d7c2e642b583f615c41ef810f0e261c5402e84070546189c01485d70ece4c4c1e38029056a210c1ff457183f6043c2b887d30aaa23d62b0862e8ae30f7c203810f0546189c02e87130e2a15c4421c64d0baa17343a2c615019d15c601485710baf2de46358b908ae3043c15182a907be4c4c0fd8791078e00a415a876700aa101c989802907a215c42eb86af9b663cca2ebc3d100aa4c4c31786330a3a02340a185d708623ab452f8a231e8a4d1c30487730dbe2f1a2ebc3e510e617ec2f88613014915c631d88cb149a33147a288ad19360d141c584310bad0f7e98981fb021e1c4c38a87090f22508c5798abb077a1f4c2aa85610c5e19bc74e8a6114be250466f8d4d1e46310c9f643bd85460abc1de43db982e0ad615a8b7a877b4c4c0148619063a2bcc1f28abb08620f444758a6114be298c455894119be396c6d98f671a9a2f6c5848a89052a2f620fdc10f0e261c5c3d6875f0f861f043e7883b107e04f41de926b07be10441ed8317189607ec78184492951104618e92f287b749ac09e83db0326112420892530c6e41e4009853c882300a434093aa87bf49ac09e8633005205a49c143db8946129c0d283c0877b04f41de8ffb062e44cc0fd8f0329620faa1dec13d1ff60c5c9f98632867f494c31942fd90e21d7c14282fd08c2117422f800f14590bf648a88d8850b21c434290d683ef1d7c08783bd03ee21ac437887f0e362204142845f08ba11342308225067e1d1417e869918820732142d0d70d2a50020fbc3bd021e006c39581f703da0a1422f845d089a118417e833fa66e31fa17ec99729410a1600d872b03ee07b40fa8317077a043c1429133080a0cfc1ef88430ac60bf443b88f50c650bf68998529080a07b40a2814307b64ff417e43df821e0f7c1f685710a9e18da1efc14502860f6c4cb82fd11423a0c7d542fd8ebe088ca50880300ee0b6c296884720c10a1618b81fb07ca051409e8283132e018c03b88770a5a130c44f850883ef006c39583bd0ebe043c533828503ee0c8c20882fd122e0f7c09e8ffd07d90bf60fb801514ce1abc22f845d089a0f5451682fd1fa620042b9884e8d5f06fc19183ed027a050c1ef873f00221a64357473f90060bcc16d441186461cfc20842858ebe299c08782ab03d6189c4e38997050a28b622f84610e89265e6bd8c4e8e8b442c8d083611fa10a16533868505090ef63af810f077a21ac437871b0e8a432a46cc69911b11d160308685122a435c4828e8308ba118441a88010e8a38f4009940c877b043c48a83bc91df2f342798bea8e7f3ff41f246b19002213a357c80112150ef600d872b077a07d486543bd877a043a208c32307d60f9409e845f089a4cac03182fd10020f5e2c9884e877b1d7c533868521960a9415589c71eaa0a1422f846119e230bc8d0428587ca21cc86b410f80360a1443c810f0dd61cac1de83710822265c1eb8c730b221054031853122aa32a21ebc6eb0556507c1eb859088231bac3af883314ce1e221b8c879282e38ba087c28510f2006c087837108221bb43778a3f0d6238bc63f866f0d020db435746b1979e00a432b93dc88230dc4142887900361cac1de8b7b15762bcc99f43719ea20dc4376828510f2006c3288e2f0822239448f84150826018c35883d5264a476c31985290cde1a041b68fe908b2508a358c6ef10ea21c401486b1028a0fb4141944128451ac637786ed1c4518b622d845900210dc6142801b10f21cac1de810f07a200a47a881e703e208fc1278c731c5e239448f841500c618b4358843107aa18cc337868111de29844a0836d06e24fb2358c0290d620c9463f836d10ee1a04454837f01c652aa358c07900ea01dc51c8fab148518b6285852d0d624182313c32522b50ef620881f518e50a1614286eb021e006c6bf82850dd6043c1de8f952742189c29c862d262e064c99b8011276118b67ca93a10a7218b4313853108523d7439f43bd821e00a445588ad050a1bac00d8997145a32a429b83bd154e07ac86f4aa78bfa01d48c743bd8dd6))) (q (q (ReplayFast.packedGroup 6 0x175e18b91330bad3d3637c83231e993eee89b8ed51f5714c49354f87864a418a7bdc0070ec93dd69298d089ecf09d47674f51914e4352799c3172266380a47bc8830c6637e449f85d5289a23da793c87d204e23926b6c0291ad93c8e7f284a4985b3b346164eff8ff20bcc22491e9094d380e1f383e5027a380a778c7b1003635fa535c6f714d53a8e2a68700908b21145bf4e639fca0c54223914507ca380e13b80629aff1ec4298864f0ac51e9e66f8a0b0f4e0b7c2a48e709a4f00dc01a87349a4b31cc6844cf58a62158a324c4030c9132d62628e0301a9326614f917493af21f4328891b250512c645e88e914be288c66f8a611c0a47748ac8f191ba232642a4829902b615b44eb84b0989f102c4714b49830205740d64a65942e297c6ed88ad227a08041c58e629487288c66f8e7324423262520c7db14a629544a08e5b20e238724cdc029285123e61a28b350c1a2efa396c6812759122649085fd21961b3436481a90b2e018a1edcb970c122e62144d29324024f9a0fdc3a3074a2ca2087cb6b18c62eb2003c00707b6043c00388790ae200a41448bcf03f607cc2448ce90f960f8c9ee448990f21cb439590270dda1bbc32d8a3f127e2aec47c8a730d020234244493f818a175247ccbcf189e2f7a0fdc10f177a302c53e8b7a821f15c400381fb0f6a21e4375872b021e00a447c81f303ce07c4128824f244631cc298859125da018c0b581672846175445585fd1d8a049ca3948f98ae2001c0fd87b510f21bac395810f056a21e402b42b58f6a1cb47fd82ab0f6a1bac0f690270a62488a0fdc1fb021e001c43c8571056a0c5414483ab03e60d449f38423204e33a432d872b10e21bb437794511b0a14a48ae8cc923b6342a15ac007056a0f6e48f8ef0856b07ec15a810f11f229841ed48f9805222ac762870992824e8c9f68a7d1e450f6e08782b526a60f6c8a9802903f6001c43c857111563b1430486051ece2f42144c2b50ecd07ee00388790ae200a438481fb03e623e467484231f76247c14448f983e621e4395887511f20ed469348f983e621e439586ef0dda21d40148f45264e3d748c18c3b017a2912396c8790ca223920fdc709056a043c0038571005207ec6748717084622b41c582951e910a26456932707160a520fdc3d110f200a439688e507de106c0fd82891e4e299449f88f9259a22b247ccb8f169223e45bf472d90f200a432d8c73204e07d4395887526411c2600388790ae2122e0148d7a85133a8c144410f800e21e42b8810f0f6a1c2467487c90e2e1f2c09e865d082a3eec396831713360f8c89a8cf51a4a031c1c5848b265e222c2378c65247d222e34386328e5b001c0878ce9082a197409e87b50f9615c4396831d07d60f9c168845b1f8e41e4008472d805221e46bd4545944e298a283c3a3176d07ee7ba8cb50511001e0038bcf181607ec25dca5d17d907ee01481fb1e420ad400381fb0ae200a4991850709761bac999888103e60ed439585450f6e3f3495093eb0a7205b4a2844bb979e4c8c60b8ba9117630546058c1126fe1f6c36f84bb03e60ed444587730a3a29045298a551282396c3964a419dfe38fc1f7863b28a20d2a445c7db144a288c4a08a310e5b38747a2850f104112ee60886df182a1f6c60b937f1d8e337c25d45078a0e001e6bf80071102290a357cedb17a115160f988810dd615143954569910215a233fc0e3007516b65868ad10cfd15a638b87b7225d0a56063834a805f15a42b78a331282377a003cd7f110207ec98c82b50ae200a43b381f3000e1bac7cc872b1f9a0f8c6f4802f2731024e72c8bdc805f22040f98f990dd61cac7e683e30f6e1e4445588ad1eba432c1c58393072e00bc52f8cdf1dea0fbc1a580c7068a2cd2017c2952912024c017429591d23a8c049c66f11164faa003c881263200a430c83d11ea20a543c8872b0daa1bb437786af15462ba46048bcd28722e445208a5d14c20c3c049894112ba1cb43988e5909de001c2d646af91021e4439586ef0dda21d443883d100521864a0c830f087e163452f8cdf136222ac4568fe10bfa0e2c561834d1b0a0fbc64b8d9d1d4a1abc7b3854d02a62c245448fd4852b00a498c8f5107a20a546048c0f179a304ca1c8b911c5629844a0906f1bbd0a5630c802926323d441e88f7b294e3ccc21f858d1ece298c9a393f70d5e396c5ed8b0915120a527bdcf5107a222ac45685fd07163d742c68a5f19be3bd473883ef0c760d2c1a6945110e63dde0468eee9ebb2e042f4860d16593d465cb8ba114ba2e6c4558e590c1a2e642c78b2e948707ec2b8802911563b145214c87933a337c8c08cb10f22321a6bfc1fb0ae200a46bf8f5110fe3c849d64f51805215c4827802903f615c46bf8f2191563b163408e9d8bfa229c97e85f51c47023470ac62f0c72194c8e54db3a19a2cba6bfc8ab115a35343048cb710fe35ee45588ad0bfa35343048f2f196d35365b48391170132de5b58391170532a66d48b4498cb229c65b4c4f8c123d121f1c0cd07c531063268cd690870fe418483c890270e7c1d38b2a856b0ad43af80291026141c99c875f1c16210a60ccd6b17d52a9e326914a90270ad43af85710052204c440875f0ae234b4455838b1086290e7b38ec491171d543194843862a229c65b86ed0dde1c3489f8ac290273d146968f490bd2) (ReplayFast.packedGroup 6 0x1da532cb9711d223b478487d90862454c3d48b80940f22d45e386d71406298447684310b6a454a501ce05196a27762b788aa907f3dec1748029107e1fac4568b69073635345d5831d088e226e9358e02910b17342e7886d10de4954757926b237920fe13487eb0baf494c4418f331eb2018c1f083e30bae03523d4c3af05f61fac49084a9094606a40d181ab00c630b402382ab0b2a095c1088f9a85d3001c01482e9110a1fac27487a8865b0cb42df47a99fd24eb2174c0070052139c1748fd28b6b1fac3f642e98f520ba407780071ef600a43f584e9107e1b5c014805d0f660bdc0f785b514c2250445593ad0bfa23e430486811d3a091c5c18a031876078c20b8bac8b6b4c6447684310b6a37a47fc8e59175916d617b85b48f531b5c174931901de001c7bd80290f521fac274883fa75a1a0424447ed85f60ed44908fe509451fae2cb8ef08f53018427482f70f6601745cb87a914c2250445593ad11f2091c34088ab0bfa07bc74e8f5d140630ec0f1841717551ea617b8ff911da2eac21885b5876a105c49084a285d300a43968f7b113609a63d98fd081df19bc003802905d203bc5e288ab115a18143068be304d22cea077c2e90cde00a40778bcd115622b4302860d17d62d0c134c64d19ae2a9c7c28c1c81df0ba407793130cde001c01488ab115a09a492985b50b5a03542af87d48b6b494c2fe866f28de499c63f833f0c5e15bc2e685cf064604f404687eb019e21ac80b87550b6a4e8c2a78da914ca3072134c029000e39e43378f7b04d2035465a90030f2231ec52a8e710c7618ba134c8ad115619bc134864d0b5b22ac2b785fd0b9e18cc4f78fe703424d422b7c5fd11063cba134c28b071619bc1e387a90fd616d450b8a5f0ade39cc5298a551c0a289c78c8269178e2dcc9d1860d07362cf46208bb484d31e643f28ddb1bbe44f458587750a1a09a45828a068adf17f433786190c761734317886b011a17c49d18ddf227a2c2c2b785db02fe16b23f5cbc916ea1814306839b0c9a2f9c59f8cd7176d1ea6441840d03de0c5c1a643fb8f520fec77a45b599be282c2d7866f0f32290c87f87e50fd62c5c56e87ed178d0ba6003802905d2139e6318bc485d303bc003866f1ef600a4174883b107e20f49cc88ab0bfa1b24865864f055a0a8c15784e90b6a19bc45588ad275a17f447c86c90bd2433431d8c1d1eba0c5c2738c3b07ca297c218912285d3001c077866f1ef600a400d82e9091322ac45693ad11f212248668c1d1eba30ec4a1cbab0c122eb244dc029115622b49d685fd11f212248658a7313de4334933808d183a0c8c0f290170be6040c8c142e980520bdc17493990b6b19bc014894305ee0184989866f005207bc45593ad0bfa0f6c47c8f831eba30ec21f85b514be448c4908fe50bd116d69a38a0b1136290c2da87e517ad16d69a385b51e31226e66f89e71ce638d444d8bc917b24d1c1da84d322e109ce63f8061081a07bc158827304de41e2174c0290cde0ba44a1c8851af5007e4a189dd003e146a6bdc8ab275a17f447c8f831af50ba6337840d03de0ba415850798c6618bc0a187190b8301e429e42e980c222ac45693ad0bfa0e2c89a9017011a0ba2273c9e719be39cc5e48bd9268e134c2e080ab09cd03be0778ecd0f6620f441d866f1bdb432c6bfc6cf02ba18ca077c0ef003619bc0148d7f24a60cfc31785310eaa31542e74d7f81de006c3378029115617f447c90cb13de35fc0d380628bbb1be47b785dd002128660e7914c8bbb1fe4a274387924234fa123c6f70a72130c6f68f3a821f09c412340ef800e19bc08780ef00ba01843268ccf1bf20d7c0a3925914324d44138922d048f21b43c440ef81de006c08780071ef600a4123907883c7078c13a82b0848f19bc6fc82f703de0e1c12385dd11563e8c2fe8833106a1b221c3c1ef05ee017403083b512423f9482785e9296a0d2c50c80d0848f07bc17b86332226027c0a0800f24b209c43c4886d15864fc4123838705b5177601c803d0bb903be00d810f000e00a431d80ef20f3221445593ad1d8a35ea838c1a30d7e496498745e9877606ac25540ef8036043c3378f7b005207bc0778a4d198a22ac9d685fd07b623e476285e90b1a1f647d18a031ffb1bdc29c8a689407475ca0480bd01ca430c8c140ef80523dec0879319273207bc17b805d0cde38d407782b10dee14e41388f6f1d1618e479d8013106a060462a86d081df07bc17b805d263219bc0148e35056209d41388a031ffa18e429b808d001e22ac9d685fd01de17ca827c921034634fa7fec31b013e05041a98ffd2491280e501807500f200e401e898704ae0ed48cf410f8cde043c3d990de98c739645ea4a398a6244da087cf7b0052043c33790610c9a333c8898c7f1a12050c7e8904f1472318c127c64d2226413c7e88a3905ee09dc00d8d7f1242101c854824f0956128c0d58447291622b2831c32520c647cc007506f9eb214c43c650618dee14e47b7909b09c93ff64368f6e9eb30c5c7ac80629fa72f1c72c8bd6821f006c33780071ef600a47e990df110a35fc13b82f718be3ff4087504f8df2426c0084ffda4d63f5c02a410f821e51847f4cd7b1156433447c4fd78562189c0f18e5914753f4e7e890de9aff165c6bf4fd1881a0bdc7e84c6398c629127e8c27703de0ac27e3c13d0c65)) (q (ReplayFast.packedGroup 6 0x2dec63787eb1689144e490864d1106144c7f284190b2e1b3c0d185b5002e4f5449f45b5828e333a289c921179e2a9c5a2860d076a220c17d864d209e0e1c25181a911620e5c5c98315089e51b41a782bd00c64d44294863486f70dec06a8bdf09122ea460b8d9304e6001c6018c0b0dae00a45e7860909a616d45bd83091c1a335c5f68513253516d606a8bdf000e09cc244837b0eca2f3c3048921005222c42da8fe50b2e1b3c94d81ab0346120c7728315114e18bc6cb928d0a523e6a2dac273076a0bec49080d5209e0e1c2f484a303522d141cb8b93089e0af42ca929b2226175c419806286f703545ef84891752305c6c980071806302c36b80290c760dec5bd8309179e18242698db7168a16d48668ee7172516d65ef8bed1f6a37ba084c59f0212249a1bdc0d517be122413980071806302c36b89210ca6193c8658fe505f23dec82783b51a7e1fb40f785e9179e1aec1a5804711f2134c05580d10b6a0ba4772931d002a52dc1bd936f1f69122606a8273000e00a43d48b7b1ed212245ef8bcf12420d7c4eb8bed14ca181445781ab07422d124ebcbdf05f600a449085e906be2d149028d448f53035413987a9186e23de5a280291cca2f3a3d4c27301aa00a45ef88ab18b2182c5f68c6716890c9e2fe860b195109ce01480d5064e275c06a8bbd000e300c6058029182e280c529827307de23dc6c987a9084e4a5446688830c761e4400d85d501962d14621c3a5185d310619193f891ef305c1f78dd1182223dc62082af21bd310660b83ef1ba230446fc8c7f147e09fc64685dd226e050c29883ed2266116c99948f7982e0fbc6e88c1102de3b3483083272266154c89b8d35147d09ce5018a5301aa305c5de8007005231041398ba922ce1e4479287a9064e18bc29886331bf2006c47b8883106e1e0c2ea893f0eaa3b3c51f47a981aa266a244ce59179d09ce014800701aa280c5298c4118c209cc41d883d0f5109ce014800701aa280c5298c171e4a3f8c5de8c4316f6006c139888318ad09ce00d930b04e60bdc2444273803609cc2444c6198fe37e451f827f06463b541f5818b027a3b342ee4c41982e2ef431d8c61130e31045d44a03800e03546018c0b0dae00a445588ad02f22f3c501860917bd318678d8c61098a2f7c45588ad0ade05e2620c65321963b34620827720c21fdc3fc8627057a28fc0a18c6386460faa630cc031e36134c5e74c4184ee41847d18627147d30b60c98f9c96331944471883d1632347a60cc2d107cd2c663288d7e96170c244ac4a65880e49ac8658ed0940f0bcc3fc91e8906718bc2bf930f235a4d4431945b5a1960bec3298ecd03c616d41c382e908fe41c401e405b8cae21ec6cf808b11ba347c4b3816100b51fae30a8c608e5b166c5c145d785f60ed425185d70aaa29ca2ebc5970036158c98780830a522072289c5890a250dce76687f91ea50ba61da81ef04ad035600382e901aa00a43f5866f06e62fec5fe85d714c22504340927486e719bc73c883326a61cb432b8ce110f60dcc5308e05196a315a442c5fd0b9920ce396865710f6447441d801b18ad1fae3f5800701aa19440148833107e22ac45685fd0c12181447c8bd113ae3e0c65b48338fd6035401488330fd6001c06a8651005220fe6b885ac90672efc4eb88ab115a518474e8d4c8fd70354328802912363f1c68f88e324d2165c3d4cc550d91175e45e8ed685d303547bd802905d219443d7801b0bae21ec62b45d78ca21ebc48d89d70d021a0c343808b10da21ac43788ab115a51848bb838b196e4c5c8e042e981aa3dec01485d705d11e9e45383af049e205487145d78f5e006c32b887b0c6618bc6268df911ba175429888330eaa5134209935089632e6c1848b6c85d31ebc328891b0fd6022c471886d1ede0ba4319816100c60a8463688350ff21b3c0c0924885d31ebc8308d2508260bdc13b81e31fae189c52340ef90f6173206ac61901de035400382e9096114362868dde89634c4c01484e709624a747099274896312c458c44e798322f32258d31309ce29745f38a8d161a12c2273ca85160a2f24258c7e511d212c49c542e981aa03bc003835f0052139c014931327323f4c1748a5f11564d1c34087e514850ba647487e52711093e18f8e2681ab0ba400380d5178a2fec1af8a5d17c5035617480290f4e03541278a6114be381466f88ab0c0a00a400388ab0bfa19341af93a3240a2fac5cd86d7154e32d45b685ad0b9e46043439451017e1e442ee85391491093e06a931901de00a43d382e91ef6193412788aa86bf19345399003140d093e476843111d21f64302860d049e2e6c7fc8f09175e1ea4610424f9d8a1a047958cd71d41091e45390d281ab1e9c17480ef000e3dec014864d0fd6175c06a8a07107e29844a088ab115a17f430293a3240a173c5b686d7017e03241cd8ecd00c6091c5d7835f049d20fe32680d5107e22144554a078c9a1a043078a730b9a023480b48858c9a17f430285cd17d621ac7bb8a72907f193406a87eb116a23a447687d90862315444240d581aa400c6ee8ecc8baf09a42eb47a785d203bc7bd8029179a20fc5038b69172e22d45e386d7160a2a142d786190c9a444c5328a6114be38144a08cdf0f4e32d445588ad230238cc1fd85ad0bfa0e843c88fd50d021a1c2e78b33029e45dc2ee80bf048e) (ReplayFast.packedGroup 6 0x4d3c0fb8007001e118ca53830f0f5214f432792011c611ea674e863914a629340948941135e4cf21bbc0071c7a15c42848431123207fc0fb807d00fe119c3d4807d00fe119c218934f10ee4ff49e4837721d226cc53e47a9800e246471e81ff269e07dc377870d003a1ea453e89b327e202f4a398ab693671c2482993d91366294c4678fa7230d29f65d08b9714ba2e6a384c0290e1222aa3d4c07f21da4dbc04686b90c5d14263268e2683ff07dc0ff876684a7246488841ff9de229f40038e3d0e2621ac43788810dd63c1440681ff1e5615c4797850914d63da43c1871b00523d744848919084e0ac412982450f513da631c945728ed3d76014845708ca368a797c86b1af6127c797808d0c7218bc0c48f538d723412797c86b0bf61af483e41ff805246ac8e381ff15f529f60038e3d0dd61c4c782888110d6243498b8aff000e241448c802914fa0fc46d14a7da34229f48cf4f0590163c12795d0cb242e18ba78fc02922f93c6e2cc88ab0bfa23e4786c1a70d953bc671e85711d9e432c0fb91130c5e18cc298859900c60574772d06d0d95315662a94209daf160c91a4b2381462c8c31c85530c653a7643a870d0c7218bc9a8863b119e0fbc1a98e9c9d9f07c47cc4ecba89e51e403b4ec58dbe3c7a74ed40527de51ea732c53714d138f60fb87609bbb228448482d91bb9365e29b8ab2823700a408d4d8798da0a842154cd7976639045c44c8d830a063c0924c7980524fea516c3b503ca0d2a46cc3b527a520ee2988c789057115422b91b0873b0bd4250437180524d2219fccdf1446233474487730fb62e948b38bb885fb4d442e7428791760e72142c80308aa242a0fbc287000e2364142868503ed0a163df837083ef0a1c46c80071b2e1d7c19f82fd10760a140fb87c1105638f4516890a850b20ec0038d9710e21bb437782851d06323422694a09077001c6cb883b122e07dc37686ef050a323422f94a085fb001c143875f11b20bf401488011b0e335c485844d271d361e00389151b0d0cfe01486eb0fea1eb489590610f1231d413f833f22fa32362308f8700e90cfe44f8c85212d0bf6003833f05fa0dc6487837085fb001c19f8c8d05fa07da19fc7c30f9e04f419f42fd85fa001a646c6eb0fea1eb43c482771ee931d63758f6e91b3001c34282870ebe15c400388d921ae21c44358cd7121620ac41a88370e5631d448588010fea200c44f8e3521963e9464682ab202138d631986cf19e306040ae924898eb193466785d50d9e06049a848d9800e0a1c2b88cd718ea38d46c38e6508ae11546468d170c5e165c2ca88d8991b432c329864f0f860be46788c8c9ccb361c014875f271d31d63fa8c751615398629480629cb30e545c24b0b8fea1eb45854e35850e15c443f8e609c631c34a258632908722ec4214e278c6617540c593509a6b34d43194b0b8dd64c5c3c48a790e551aee29b86ba918b227c76545ad918a2c2a143c007050e245c2d68e34955b200c8e345ad800e0a1c48b8d870b5a2f8c6b58bc4949f10c448546599142293a2d6c659000e0a1c48b805b1b0e00a4342864d199e18bc80185ad089a050c4858803100237b48d88aad142d16b601485ac955b290c3ec890a8cb3001c14389171b0e19640148be71c622f2241fc39f155920f65ee860117d50a1e0038cd71c6a389c66b883f000e1a143268ccf229618bc0a1813d0eca06b4367883d106a153c485913300c60f840f78286941b00440098a0c9b2f11746cb4e279c4e001c66b8e359b0e4eba713c007107e19343428029115622b42fe8c1d23fe20d46f74e13802e14f2706c8830baa2a941a881e924a537be45092a49917322c4508de09bdb1f6440191a10022003c00992e5147648445064de180fa01fc40084671215323692480131bc1236638c853c907f001c66b88d9107e4eba46cc685093e227c6468d7b11b2200c84b483f800e1a14014864d107d37a623189069bbb11948d84d979142435a6c3c695113e323446c90d7100635fe84b8d7b8d2a063c0c586391ae3227c84e4d4583521b3a692c3bb0951316622f8f4d00ed196632c883b000e1a1462c4c57914246ea538d3d914e1196600387f518ae196448b8d450d0a34926a2c0070fea196448b8c6f18ae006c3268685120a18cc4358d35a6a21752692cf75120a09dc8104659800e1a140038cd70fea196401489051142368a66bc915000d277637b8539228119660038c5713ba3b3432c931f07c5277662b8029003627721f1c88300ba0f8a65ac86b10e60d3a39fc4550e7d32a6439886b018e39ba646c6951ca131be22b869b1215319e072803a98c307e49f94c5798ae001a62cc83d1d9a1ecc6f64c57922a1fd43428e51275d259e13b896718be28fa58ccbdf00524d5a532c87b23323e3a501d4510ba9275e5b283a1165d259e13b8626927f051403c48af85560a9c12b48338192256a3f5cbb507362dca3d4c3811b45035609e8f0d1eb1001e00380d50ec11aee5348f748417082c8b445d784fe07322dac6f90399144e1cd8b2a89772f6c1158bdc89132fa41158bea86f7259c46e42738c2a4a8a06ac0d504e62f3c605868109750c9e48e88e30956069468f427381aa0dec1398d8710fa2dec6708bdf123a194458c8ccd0b2e1b3c19381ab1b6e2d121bdc37b01aa12241398007005219343b28bcf0a26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x65a412c8a31049418e45e9070a0c3227c8304aeb88322baa4dfc7af137d37964528de49f4b227c8dc4d9586423e92543c40f150d26ee43e891b13763a4c9414a5190f2247c5288d951999388e44b8e2281ab03540314f35828a418a1eec6eb07b93c164488f04808700a402146319e6a18c265cc8a1248d17ae43e85ea89ef13dc65c4e2b918238aa611c4ff18453c762248f1ca0fb00a498d41979022065a83cc8a725bd20968e388249dcf2264773507191224a1a634c77f18d1418634e9146a0a7180492b4aeb80ba2baa6adc8791ab5281e35a8a069917243c6454c4580c23112827c5c926a9411e19190469a97225c6a54e9f91063a7a808c69524653fa649091f89c9300a47244cef90fe33ba7a1c87f1e8520ce30a883286e701741b94d819102360262cc80d18b1094e348825285d30bd41744fd7914a4dea47dc7c711f53f4e18493669ddf183c777447f88fe37e27e8c8bb230d0fc645083f09f8f1a449454fc1913e43a2528c87914a1325e4388c969bcb1bd46f24a91875e2a427c4c6131f1130a63458c28961f22845874fb78dde484a7d4c8a724953e9e44e920a9f4b229c90a4a87862a4512247c48f150d3e7648c90849f3308747d44f3d8df23cf2176c3c705d90a1648b8284856b1bbc15a44278d0a109a077c65701dd306e1948c1a9f1f0ea49ae45e78b02179a64ec8a71939040645281009ef701fc90c4f7990fa446a7bbc5c922753dbe44e910e9e9f1ba47a7490391ce4c621a1c90306853d7e25c8f5e8b570abc2d54f698f6a21e47db4c758f5a31d27aec09528b53d4e2aa87d09e5f3c6c0f9825f04b60bbc1134f2183e64f9a6eac5a71ba93c6e0f691309e0b1f945418a5f16393a8ea468a790f193a7638d890c9157003c00991cd1156017c2a981470c6512ee25d8bd481a3027c0af80d09d3715842ac88529c7b10640b68cb49c63134c5074cf599ea3c9a050c2ad235a0d3405080d09c473f046a54e13949a2342705c2d5044d368e2b087d69b031bbc74d4d7b8a9e16626b8c319232934de298864f0c5d28360078a0c9a57270c4bb4a1989a634a41828959141227946568a190b7d34a6269834f069a02ac0e78d2898d731ac2fa4af79416337c57b4cc9a8922e62635ce230be131568fe8b7a962b2f243f28bce95ff4a746014ac797b21f945ef4abf854a0aac2534a71a19638d24dcc65710f611a2284c905121621ac28449b386ee31ba41dca731c2a3d4a3b3c83b1565055e18788bb07e6459c2198156856b21e43e581eb0e55007600381f7003a0ad43b348ab8afe14f23d4c1f327e11d9e2138651122218bc234857f10d646cc4844763976e0e4c5c6471b80fa34aa386c8a108c62432384c3a5165515c62c886330556122e0b08062856b00740fb848b0ec6001c43c8d810dd61ed42b882b50e55122e00e80071c7a15c443c87b51d9e31cc1c744278ca22444855886b08d107fe2a48ea2803b07dc00e876681270eb407b401d9c7a00a400e887f273238f400e88810e361c4c43f886b03fe00a40fb800709161c24049891907fe2424a538c6b15fd024e00381f703fe38f400e887f0e261c6c440934f09161c240498029084e414c6d1837710de21ac386857f2366205ca1e82d3059a18cc15890ca8e1b21bc43591cd0c5e18e4051863b025245749c084311a6e2932384c0291dae46cc40b906705a60b3421382b1219618bc0468c5481272d9453e80931dae46cc833448b90d600a4482890d12322bfc45588ad0bfa23e460e839b1f06046a049c02917422e945cb8ba3172a1e545208f78803b38f40ff857103ee001c0498377003a21c443988a1158e122a00ece3d0ae207dc0ff809306ee1ea4014801d2731029e2bf8816803b001c71e857103ee07fc04983770f5200a400e8877014e1c24a53848b06320c6c38691b3121224644dc470d8b0615fc26180788e1307dc0ff8e3d000e15c404983770f5229f49a7802927fa0c7c19083ff0e12414c4d98a7114a638cc21887910c761cac8b6862f0c66265c11f837f157e14b478d91ca814f001c0fb81ff01260ddc00e887700523b5c8d9849f1e42029a1bbc07d00f6205a00ec1f703fe38f400380930dda21d42b8801d09160ddc2bf91b30a7a242402f80610c9e24642158e3086ef1c3443a80290c5e18e4327935128f9007671e81f703fe0074386887501260ddc9f883ab013a4d441c186390afe46ca1bbc00707fe38f40fb81ff012600741bb8a7d10ea4d3c38489b314a610c474e915d0afe2c8a1ffc9191af90dde76b8b2322c217ea049ce3d0ae2001c1bb8c09179a024c44f934081272f34014890d0a12024a1bbce3d0ae200a4003837710e221cc450848b03e60ffc395862f0aaa382c8974ac783e61cac1ff862f0aaa18cc5638e1302152b1e0f9872b07fe18bc319852926a21f4c157835287ff00a41ff90ca8f53193469a4377800e2414486891906ee0fc43d44a718e12294c53847a9800e38f42b88509005235ec56343779c7a001c48c83770f5215c428481ff005207dc43b8cc908c6029c56349b993722ada053c0a70ca61ae458a9421011a18e2053c62f0c6602346b880a728423bc630980f49993342c218934f08ce471c90e9097199226ca3d4ce3d086207fc9a781f70dda00748b08b230bf629f44d987a90316476431c864f0a791ea637688750862) (q (ReplayFast.packedGroup 6 0xddc0c5886b1219029e07f868507b2041c55383170c9a18bc521840d147622846f7922f014d290e3428107154e333c87b8317027a050c326862f00c614a451d88a11bde11749224a3ba40a26121eccccf028619343178915142a165c2ca853d0e32117c1ec4a15922a333c32691ff0d9e18545a443c58c9a40f480185ce820f1a143268ccf0c5e050c08380ff1429041e450831d1bde11742bf946323560e04a3f8389078a041c30a85ce942b30746178a0da7464dda4dcd06d18d5265e17b81ef04bd23165da8cd517150dd65d5839b16d10466024811c80b7245c02d863312162424400886b19e222ac2ea85cd026e3f9c08c8374904b2094438886b2379213637781eb0e49209601487d9100237b40088a0d2362285c5218a3c8e8b33a403188e505561c9235dcd6123411a5617b825f055a21322e0cd61181111fe1dc924086eb1294a5e84a885fb21ec00488e082ab46849728a5d212d03fe07f815506ea1a5417e864d10fe2154378889d18a218cc713818b0d32486217ec15501fe1a5442a837508fe22749ea864d27ea333c307818f05f90dd640286f10d2a495435d8c8510490b9e34a889d00fe140474e8c9d0b81055607f8695113a4fd46678eef0146062428084ff05ce00fc70a932b118903fe07f864d0d0a333c6288df910aa062c2818d0b14e903fe07f889d0d0a05543a2887f0dd221dc1ba864d0e7628543174375913a1fec482890d132e1d3c48b8375137128563749211146a1c8c89791bc8e8b055434280ff113a1934667862f20061d144848fa7121a24544078cf1156e17f46bd86ca937322744868e9d13721bcc90c49b9913a24342338e9d05aa140c3a84997913a01f494347458c5e389c3a2886d24211d163198e27031621b490c41558c9a055434c887f1cb91a6638a801a82ab1a1434c889d02a91a6632687690d0a03fc317863320061d1434c8919132e203c3a188ab156e3524902856f142a30724cbc6330c5e2274486818b1c4e119c43682151ace46723a2c63300f63e9c9a88463282a173a39dc91113711a663b4889d24ea2414484873b0316003c524405b921e016a07fc89d01fe1bc44028c590d321aec42a846123391a6644e86990d36467207fc7450ff6227434280fe8e8b2274342899710fe1ba48b8864d113a21dc18b8325207218cc2ea85cd027a1d124cbc9970ed21a1492a864d199e18bc63f81430e32292437a8a3a94931c6444e8a3b1e7e083c4078d66947728ec6b58a4885d7101c17584a0932f1a1492a864d199e18bc63f81431e3e227490886f5132d36d60cf8db4a53b084c4ba52938cae21ec2ea4e159c2a14f48ad805f23954a2e18b93c3081a0a7c1f55287921a062c8ad8639097a2bba74ec80f1d3917068e6871924421702941d0030f16453e801914f0f1d49d634c8d0ca4e311541b440cf94fe033a88ac8092229365e4038d96a4db140c9095267a42212f49094e8d9d1a2a9292cc8090f1d3cfe00c80110a06204479f525588be3e9a623cc470021492e14e8282a49316042c2874ca25744ac1f6524784ee1ecc3c4523597961f745e452338a6e201c64f52218afe15ec6f25219a426342c64a874e9e6b306479a4b1d85b220622a2c8bd0ee6151458e5215807a00fc3a95183802600448c14b8996e20c1c5c452138ea646ac3a652118afe15ec3a6520b8e9e160c3a952018aea1b4258acb15178d3426030864f1a1117b62f68ecd0f1547e68dd8b42a3e71b7c3ba46279832189c1918076a3db1654341885105f2123486586ce9aab22d44768d551de947a6439887104fa3aba581c8b51605477615681fc8a17432c28551d998fe09e4137850b00ed475e0d48170a39f1bac13b8fcd0f194706023825ea37b46d4391855500c51cb63968b849aaf22d46ab448989122f928ddcb3d168208ac59d50eda1da2ed28dcc5ab07d546d639482ad0e45446e5c9911b1715139627281431f0e10a403a44e580f601f42725195889a24228c8cb7316f62de48f68b70a31f02cc19c518780be01743eb4ac7958e2f5a4a9ca9315b22c4c4a95183807e00ec2fd517d85e2084412e51759812300436b8caca2e31bbc8c84c1998320faa8b6c79916e9458607991c6a2bb0bc412e4fef86463fba8adc639239e18ca8aac31d08b247028a9d3b91bbd4536472856324d1451e0f88724a28b419431c51418be20234317513f855e10ba6b1c0eb1ac544ee2af84e89ddb0aac7764e019c0223aa898c5370c6d038605e80e1015112ee25d8bd699271f5c6d18c92a25f017c02e87d2a25b01740fa8ca4947f455451f5103862e44cc89a834f03ea031c0314f598f6e3d627cdc72b00361c9273acf9b0026471c88591031ce944ae6988282a2531a6c891c4611211316662c8325028a42e288ec45f08c2467a272c53909c93166406827d18b21bdc29c878e891312245f1511ba8d22e4225dc4bb17bd443e45d88c1182d43b6a338bb29feb1bac7fa50e9863201da05bc95f016d438e1c090e1864203da86ac92105e61eb43fc884aa1a70ecc16050c394f21e22854cba3243a427622a91b4a10b003c0099084a12f003c0098011147542160088a468b7b1bac3d69316873325144a4892712f602bc19a83390732078205ac0b50b7929060148a4087bb21fc1ee45eb923e17aa613c3a3184d13de44b84f6a0e300a4a30419788c6) (ReplayFast.packedGroup 6 0x3b5c66086390c26117483244278c6230221afc8c506be109a299c68508c2050c2999128884f215c00e8beb17ba1a1444e9275120a24246ee882b18b10d7e0498685084e19441af89091aa632544558cc114e615fc8e349dfa342327484248ab9156354c04989df1922365e8d08c9d9b164b92648c6850ca2324421349df803a3272455cd53084e024c342927513be22aa6a9c68506be242432891da93bf1a1493a835f1212024c89489df223a39040674c778c162ada35ec45d1bde15fc2c186bd14e523164888c7681271a1404988c51a4b127c16c8e50937337d45f443c39d860f0a462c0930d0a231400e89b90d5f1abc8298d608d5f00743574c51985e37d487449b997ae37d45f248c5913a2044482485798120074318c83d1ac111a602282e3133227821afc86b0d0a19442344107913e1a1431989b90d7217c2049c093113e01ec342810708c61c3416b8d9506be31446f693b486bf024c08386850e1a0b5c8c6838b219a007419fc8f926ed041e0498911123224541af934f18ee215c19f810718090cfe014889f174a2ee45c7830f07260cfc4d38dd319aa035c2fe8d04867f2e949e58cdf13623492083d34f00521e5408386df067e285c70e8d2309d6508219fccdf067e18c428e863b14e5041e34288c5020e17f409489b92841215e44f807b00fe1a146118e151a0a17f442b4d258d0a2e945dc8e75171d31de00e90c317b90d7e48c868524aa0d7c602c763185e30121afc91512320d7c5dc8e41171d0d7e48c89110d0a495403d809308be3e1c4e184eb18ee00a46928e1d142e337c1af8d53185d349648c801d0d0a49545eb8b8b176a0e4c95c4c779722302463b8bba9387227c3428cc11de217c2049c919138600a46928093003a4e6a049c6850e1a0b5c23188a100f601fc0494d259386007448c8c7398e62ebc5c28c7717c931ce71c860118e530ce3008c32990b21ac4388f9a86bf1a1471f8f010c760fbc1af49c3803a246434288110e1a270c71c860124fe2eba4e1c3c31bea321247ac19f1a491a6e450869b1cfd178e4018cf08a7b1bc48b885371d8223d46cb4147801e456c8e6800f028e14f2294c9c30bc50b9e03e850105ce14a480851b18dd21d643a65183831e062c4dc8cc09ccb003c8c14a438a6e21c4732878f14860054140519d826206cc1e65185922e528a8b8c8a110aa201437884652339449e9968d4ca1d32e141c88b6ca18b2e3c1c88b76a1874cb45e6503982620f3281bc89d0ff6245c4824fa7817a1ea27bac465014d3da64508bb523424ba423280a716791ea644087a89e7f21b437a8aa498e7358446249df92261134205890913be21ac43983bd18e6466278fc29f05053bbe0f983b90699029e18a80a69d9708544ba40a781ce029a74ec6f5041e482a73ac30f07e64b62628c07f1c2a314403b4e39975a38d67208b829c4f2f6c9968bca96470e4c5d94093862a024c591838881270c541c08093071137b625e91cc9bd31ba49394d7b872237ca06ec03301b90b061c582c11ead359e3da88791ed21a643954d35894612a49358fe5055e059c2164d15a65a2f1a678c8a11bd132765e88edb17ad32165d78cd5170931666f98bbb07262e42170c2e116bd26e64dc863898a322842318217063e0e225a4c883230929261e084a0948701f429b91cc9477522c8f58b2a942b07c412c49b98af612f48ad452d86ee062c486414780be14b403a814687bb07b4893435fa3b243120aacb791c762e4208acc0f0db23002085cb7516ee3c045bc40ff858e29e202dc455101a242a00ec68500b603fc3268ccf18a237e43178531003a1fd448a81f7146a2414438886b021628543d68ecb1371042e9238f74803b016c342864d1bf2333c07f815510fe0d7c1ee801d148619341ee805b0dd64ff443f86850c5e14c46fc8c51199e34d408a880d0215045602d864d18a21a1431785310b3237e400780111c6a246408a410b8dd63b2c7e68721027643a408543dd80b61a1431785311eea3ccc3dc83dc86bf055443f805b0d0a19346fc8ccf01fe28ec00e835f14873cac0a087b9109a01d21afc6850c9a18bc51d835f199d28ee342805b0c9a314466780ff18b2050c06791a11c722bea0aac05b0c9a3144342862f0a621664667815503023b921e2cbcd17d6345460041558d0a19343178ccf02aa0d7e9a8906d0789055607f835f00b619346288c5902a928d66fc862f0c6614c409b8ecd289928566fc93d51a6926e68618724904b3ffc319473b913e1a144dc47199baa278a284c9131b21055e3c8878a820f2ed46048ba102ae2e2a067ce751142442a053c3ad0705016e34280ff0c9a18bc046805b113e3bba02dc0a712321a14326862f0e76333c07f80cf03ee0a1408385091002518c6788e351156165c41c813708ae018c253841700b5142648c864d0c5e142448591ed14690f6630a9036820f0a1448c844d028a050c09e94a51216242438c8824819f1a1405383ff01fe033ca0a8106819f2464326862f199e11340a290811216524c484857f10d6205c2e685d523b20b3430a83e5080a033a053c0ff014e2a9c9029236814f029c342864d0c5e333c1ec8915142a165c2ca853d146a1424401871919e2062c36689090c2a21ac7ff43d9814e03fc08385fd1ac21fac50641078d0a19343178ccf01fe0f1482793510b9a))) (q (ReplayFast.packedGroup 6 0x43ca71ac8710f7247ea713c16f0cd938562ab855d0d9d37b630a8d149bbb0c549204d9781d20394623803a9b2b228c2f78191242527e608084ff042a1d6c45186e924163b2c6ca9215063e27e47db91609b1721cc43883b5248135fe4398881019a44626a9c5ab02de1bdc2ae84b9205a018a691c87f09ba17542d5872a9a2b21fc7e24a3f93ba28fa62fcb11003a2c9204ecaa5013a3a324c2cfb5003a317c4c28bd085db3ecc176945c99eb3d1c5c84cc19e4a305a637cbef17ee1e645f94c6b979a134c6004c5f930a3ae2628cbbb0c7e2eb2587c68b0d9117de1088b0e85fb198417e40f58bee17c40c880f48cd351b403140f5a46203d42e880170cd2138a61fcb93181643e41018db0980b07d403144f189de13c461f4a7190d62392532c8a710de3e0c1c283830d1a1a246854a4587224ada3d5d0870dca1eaa521c23306161eac37389e293f71ba4688810108a232524efc8750985270e4898457094926e605e89fa93670ba40314007803a001a4c2c59d0b362f8249fcfe5073a018a41dc23b0ea520e648b8d3e8e773f9444680628e1b12245f6432b83ca083412d40fb802e03ea0ffca0b22b207547258cdf0db239cc6e881ff0656100c4f189490b523f5235dc5790b0a1b4235cc59d17f11abe33290268d3717d40748e648d0b0c5c1a79135019a14f615680628a6721cc43a93ce8a0b2df48c08b6289230724439887524161d3c40487771fda00421e1c5c702be3f9c6298cf486bf0e5c6a442a5923e1944532429f803a4c3455b41f7956e07dc1c98c2083ef2ebc3008bac823739045de40a7a61a4dda049cb91008739045dd401d81261a14021801d00fe202c1af8a43120900760498043003a1a14083811b014e07dc639829f10e221ac4398d3700b60f0c47f85051b2e0a946288b8b16e60e440a042a58d0a3cac0d1805b020e00747f284a7094a0bd4152829d055212441db92c518be361406881948a0b024c021801d053e0f0c47f8685020e046c05381f718e6016c69b8bd7210a068c617838b1e4632da1e1c685003a041c08d80a703ee31cc02d8c6f13bd0a7e00e8685020e046c05381f718e642741e18253053e180435d41f798ae14ca08dc685113e127c6928d7e814f11cc3428107003a31cc62b869b014e4682083c89d1cad010e04981070a6e0d7c342807f1016290c0fb801d1232010c08d41f78d0a20ea021c6af0126041c48a89191222010c0fb8be4808701fc1af807d0d0a202c52190a708ce007429e8ecb00850d7e29b880b0d0a327c86f86391ffa24fa083c093020e141434286b9003a2464386835e8a0b1a1435e86b9114214140798e648e1b024c08389190e1a029e05386850d7a2284617839b074a362c9728b6d1eea2cda053c6850d7a228400e908508ca30bc1cd83a516d6029c59a470d8d0a1af435c801d17ae2f946f98f690fd51af6406870c8d73215423191708a0b227c3428d0519821ae46fc850486bf1af45d74107803a041c5c1932d1701041e48c801d1c823852067c75b145d024e3428107019e024c1af8ed71ca10d7e1af801d1bb90d7e083809324ea07dc6fa801d1db507de00e8df517ad051e68a8bd68127041c0498685028e227c24f91831cc9051e083801d012607dc299835f028e2f449728baf08ae26cc0d192b3170a43a41ca8d4116a5051e067835f0126041c0fb801d0d0a051c35e8d5308ae26cc0d18c6f1be60e2c254883905f229c20a3c685028d1af635e8bac86bf024c0fb889d06be0f0a299c68507fe1a6c8cf43c3a5ca094c5d7435f803a024c44e8df5053f42141298bac83ef033c08380930d0a07dc34d8147802600440a341f7803a07dc5e88b8524ae33520fbc01d08e637d41e140cf820e024c34285330c62033c44f849f1ca2399464a94250afe33043099144819f00a400e93c501260d7c00e8107053e033c39d81f7118b26e45ed473b81260074083853325ca37d484241f78d0a07dc2ca88011092214415490cb0d9e18bc319815d1cc10b9e3cf87a112910a7e06788b70d0a18c4299801d0f2a2314173873b089a4204484890b0fb215fc317863b0c9e432c71f926b077a29541f28a2704c20a7c8f98eab190a2fea39dce39175e1af66c58bb485cf007434280cf05ce18c6450845d12110b9e2398e3902820e4c5c28601186505066f99280819f14cc342801d113a49d448492e5210a033c009800f002211343008cd51489041e04989190c62041c39d86bd130a2edc44f8685003a0b9c9a38e6519aa460c0c48141171a33044fc8fae8d7b041c44f89190d0a05140a18e651bda1af4602473b8c62024c4e1873a930b348c635473b930a1cea635c89f0d0a31aa4c2c107113e246434282e71cca460c0c481411a0a33042fe86131f5e27e44c249c3923200744e18e1597564cb45d649c38c621a1444f8093020e050c73281450d7a37b41af8915003a270c71346bd8d0a1af24e1c029003a270c275857b14e618ec71f8a53128238d49968e1d178d37b6280906908ba270a51ec013001e004451e4ddd97a24cb45e04dd39bea2eb25a6cb4d074e2cc26a9c01d193b35ac5df4c9187262e0262ccd61176930ce6b08b8a8c632adc00e8631003a4e9a462d08525ca30cc06748ab97b218045f34857a74e18c692b8bd086bf024c34288c506be227c24f8e512306399464a857f284a) (q (ReplayFast.packedGroup 6 0x38842b0874702da331c235474780c60bd42f442438476106c1da82430eb611ac3a383171a5e158439d806305ea12ac2518113033e4f3468582e88e8f090c3ad83b510fa106c944834c8d0b21d437986f5137235e2121c23b04860ab40f987470fa1090e20d83b50696031c697856100c60bd412f8113095508ee43e841b076a247c46c80530476247c43e841b076a090c1a58cc7069e32d45168f8f062e34bc03a85610e7605a469f84ab08d60bbc126848f13861a12121c91f00a63af4697423b923e21f420d8053076a265c11d875d0eb639fc3a382428477228c48f887d0836014c1da8d2f0ac23af41a5834f145a1cec43a8faf02d21d4c11d84aa932f247c43e841b076a236618d8d79069a030415680630e8f1584697474391f22ada342d4731e8919a65c7839716810d7e5a2835f1725171678b88e88a13064c73d448f8de2003c933907a854b1ba4920424388d602843e840f58eba0bec12c405380a601e42af85610d0901de45292ff1ae501d603a807680f30ed47a58fe50cd1014e1da887510e60c6418d8053242a090c03c80f509ba157c839873b01960cf428440f580f2014c1218883076a390c3e682fb01ea15842ea80cb067a470207ac07900a6090c72187cd20e60ed439d80630196011c4cb407980a6090c439831b063221d490a83b519c201e4721846b054a1f4439d82ad019603d2152c5610a7d03d624787d080f30ed426e855f08d61f4439d82ad01961422029c31510e6220c1da875d0eb601e42af9035054a014c235873b0196171c07a84ae80a7398402942a58eb6157c271875d0f9a0d5456780530e86032c02382e880f31d6c3ae831b063221cc43a8883054a01842aa85610baa032c19e80470a7e1f342e289df280e01de03c8077001d17163ad875d0f9a0ed43a3874104ae0bbc883453f923e34ba152c75b0eba0c6c18a831706320ed47f285c50f9a11ac3e889f70e760bd4065804705d21d1c3a189df11b232a4152853e99534f3448f84a291b321cc43a801d122614fc79889048b8b3f9418d831910e60ed402980cd0196018c02382f505d2084c3a3803d13be14d400785c50d0b220c72e45c58b8a068c25081930be212be9028ab68487014c19e831910e6033462980cb018a1bc41da92150a12090c25745098abe12be031848f808e3592121c8730de244540308555220e130c3a5804704b5014e3788883048612bc439911500a6490c24744af91060ed41a788d90b560902247c3b5235a4fac46c87d70fe6441a029c243076a46b437888830f6a314c02987bb1d2a35e41a58cb5145a1a1418d89f714f2175425b914f0ea6201c11d91ab033605c41dfc18b0941090e1da91ad11060efc12184af0a12314c02987bb1d2a3e3c1a581710d0a0934250818b08e10efe3ad875d076a46b4441880904260efc8d686f11106014c3dd8e95196a1d5c81a85d484871d743ad8243076a003c40384af18a6014c2478d7902ba28b467d831b13ee14d479b44af8eb61d741da91ad11060efe6d182410fad090e1da91ad1106066c629873b1b4609062af85d48237017c8138ca880b301647ba8b931242046a0cec1370c6d01667ba8b930eba1fcc37883bf05f60bdc1788bbd0726090c0318059001e357c2ca8bed197612bc0d38b4480b30efc17b87f30eba090c0318f7517260bec5de83930de2090402c874f11462fb47da819d0f0e2104257d3771be617f45ef922b0da5090e3d88597109109067ba83bf05f60bc417b875d041e09041218b93177a33543f986f11f8a1e1c424854f1f6a2f3c257860511462fb27e2c5fd1d9a21040ce86d10da640bc0c8922b02da0474a3943bf8eba1fcc4258efd10a21654808800f1f8a2f3c3d987f30de21e3c7da83bf095d3f163ae87f310a216544258ecd2022003c3d98efd1eea2e4c37890131f8a01643a788a30d8d3f160ce820f1f89404e3f9875d10963b3442885952022003c0ce87b31dfa3dd45c980191f8b3f1408d5011979e1bc488b83bf91460efa7e2c07b05023ede935844b094d3ed690b921a9eeb229410a875d1ee91ffe3ff87fd001d3ece288882082ef21ac0bb4f87923e33342524f758de2416a7b4c4a509523c2ca5e4f47923249c2795c29d05fd3c961d68fd89e472454345890a9de3190c468421f837e087a76dc0cb1daf185480f49f98b3a41fa048c8a31d9627e410a8101192a063c1c284ff01211a7e34f869d001d280e9298a029d8700cc01a8db115793ae61db841b094933de1dd8cf69d572634494812f28b5388e2d18e229c5f003c34791b68bff167433985fe9b8b19cc6e24d5b8dd61ed471787230aba356a746c465001d39fe47086671f2513063c58c6d109e13042ca853a9ceb157c2e64e7380fe11ba732c4d3166539860668c529caf17342e8855f0ea934963458d24807321ec01c4e3b88423ada6bbcbc50f262f2257dc4311aed1abe488838f0d5e237a523c8c3202509ae752828f04d5048e62988e480b31d7402c400f801e2ada01fc45306fd00e68af8661055e0e3a007c0110026003c01c8a470c12425a01cc5fd0022004c007803f238e00e484b91770c1a50ec83a910b0b1e395a01cc03920ea183484b403995f617f40088013001e00e48e385c91ab2048a57dd1770bfa452457d80110026003c01f91c7287638ec8854e579c762bea71fc05d04ee) (ReplayFast.packedGroup 6 0xb8600780291fe621dc94e831b043f4f949cf8f551be5072e93e925881ab087c06a8fcd027a00743dc90cb0d0e1a0c00786370a720c946319333043e1a1c3418fcd027a1ee4865800f0c6e14e4192827d0dd61ddc7578d0b0f6e072c93583ef1eda318c340802901aa1ed43d6866f06de304c5bc8b911776306c65a80a900ea411c0e781e705c20cca65acbeb01f237cc5ee861520791de6214924f193d0dbe3c885390efe0c941f683eb08620fbc6aa421f9f9a04f410f875302de18ca10fcfcd027a334419287b911b2430c03a85ab02da3cd206acfcd027a1ee41b7877f0c721ee41b787791f9a04f43db9133062e3064440801d1e06003c67680d5226216046a38e551cc64fcc10f87170ea222a21b7c6eb1eb241ba06ac6eb11020c5c00e8f951a8e1edc7e691331e6603540b68cb506de3512861c8d90a6e18e40b1814500c6415403a432586460c92860c8a107020b2473050bf8ac2129425181690552018a853ce210ac23ada532c0eb14c9425e06593de9f2723843358f929f630c1c0ed8fb0a11f113425240e581ca4b0239ed08f0e7a03947b95091883212827e7cfcf0e0d370643a8dc1211f1bcc37a8074a0ff05ac155834708493ca65db88bd177932e65ba88bd16f510de794907f181d0dde9328e950f96447a051c31d08ba18c4483858506ee205c65c82d3138e0fb420a80a30291089616a822486670c1c21b8332a10f01f40d1868d247942168768bbaa10347e45a2469d8d3a2004728507f91862fda83dc80b101a003a80ccb7720322dc2734d2f90d99339644e8ce492ef0c244bb4dad89e639a46d650758cca3332834cd01095533266648bde9b3f39e480d89e289830a8415384c086f7367c330837b203d417e84889710bc63a3282dc0a900e925c64b88627151d416648381931209414e22b84a6a05b2e845cb8da1173103b65d4830916f500ee076803aa03748e45d188c717e51ae635c8bdea0332da480c8b6aa02706ac49084aaa02315841568ecd0f9e1f527e2c5e31cc13ed6179845509513ebe5ad879916ad26e62b085ab13710a7618e84a11f5e0a741f24faf863a0bfc16383e49f1f2d1c7bfc0292035340e6818e929e6f1f645814d03883a340a77cc8e3090249da52cc2f314b139864508d7d04a63982772c8a108a637ec12989070d1e0b340074aeb835624741db887d083634fc2558aeb05f2347c7498e7a9ccb399459a4ebd9d1e11b4365807d0b313ace37890588d8f0c64363429587720a5273dc41b1ce7247c4714e618d1e003a723c6e91c8d390e18c831b00e937e606383ad069d36d63e58e929b2b030403a46278d1e189a363c3170636488c25c80748d2b129425582cb05fd189e348800e8397189c60c81cb064b0c9403a45298a5225da071c2150eba383c94c818f234e3acc96086f50ea203c407186c7008e1a540fe825a9af30ecc86040ff9092212c2ca8f5f01fe1e2a3fcc7f70ff2003a6b2d2171fd9351603e8e72899724a426589469a330c5c9994ca9900e3be22aac7890f1e155429d4c8d8326003a63fc3af19e5318e22c90be959f03240b785d0952701f403f846c93ef2f2c5e68bc504562f1a4efc7df1d01270e230845f001d26e61f383bd02c6018a4cbc0c300e923666fc8c7f00e920ee9018d19218d1d4e13f8c628e9b1fc42208c9a8e8f24846a246858dc23dfa247c45709071154007432789064b9a16dcb410c0e2fa2152c00f043249f440482da84ab1a3486742518de613fca1a86891ee63654a1a424da4564b42124c8830e4a1c8c0fa84df00c5091644180cd0cc61742121c55b0fa108fe9249212847b1d6c152423b956e08ec9d38a7317a108ee9d3860914e62f02070d0ff152500f6081811b1f9a1bc41da80e1017a00f411d8075041e0c640f281cd04960a8c3bc874f0fae368c2ad823d0a0249f483680e9033e17d4092819304aa091211ec5030b022adc2fe905e847700f427f8053275d00f607080bd00a6040c08d8fcd22761bc41da823b100e08f41258757041e3aec01e423b81c202f4029810302363f3489d86f1076a08ec11e824b0e9a1d5c1098249048608fc007424b90d621cc1a6423d855a07943eb80750aaa130a11dc0e1017a014c081811b1f9a44ec37883b50eee20243bc800f047621ac43984c3069a079403a423b817a1bc411d823d10de277ca03423d898601d410781cc8477067c37883b5047612841258753047a08fa125c251047f2adc2fe8c8c8477093441d41a5900e0476404800e81c306ac1da810302361cec2ad855506963f348d68da300a644ec070824b20da049a070c3b5069628b465a86f10942047407081a5100e08ec2c08ee484771d3411f8756834b1bc40d29259001d038618d818b01c104761da84a1145a1bc403a84c309fa04740d2d21f05a20536225800e823b1e3c64a818f2729046e02f805d0832031c66387d682070ed420d887d04761a1419381030f76314c3de81a50236031c23c834b145a3e3c18b831b00ea1d1c48988d302e20474250925d031611c40a6853924b10476177824d0496123c0c4811c8e8f12ac25282ef049a092c847848e864f106c1da82fb123a347c69f8169064d040e48f8102848b128408982568487084c1228db5001d040e1da823b0d0a21f420d874704860c5410a92e31ae63e3c9f38103234e093425547478836)))) (q (q (ReplayFast.packedGroup 6 0x205a2b8c627113a3434129921c883b00a45ca841d0ae230ec5be4571922200a45ca8c29165e0e94456446798c62e5220ecb971ad62e6a077c38d01de0f0e56d901a871b2e9c054801d15a503be0778ba9122210741c640ef9e2e1944233841d0cae03bc2b888e507862d94793853114e631e21e1c3291d220f0a2b8c65710fa15c45b24657883a2e547bc8c62883b119c02b891f10da195c5d48f170ca2444c4718ccd083a14c4061948d2439195e02b886b123e1dac48144678ed61ebc3de8c530f763a4c2338057123e06a4697886b10f62d945cc865716fa0e4434c8ba91207094c4ef46999e2e444c6f98b9b0d02482232bc4670f7a3a4c48f8d2f16ca314c0d484c117523c5c88980c3233648745488b4a88cf2e5423384c117523c5c3dd8c5301de2e6432b8b6510fa409c34c8de88caf0e6c6f993051b662e6a260c8a11491119e5be8dc51a910e367bc8b9508ce00745698ba714922df47bc838d16c9119e4509422811700743d78cb50fea022c3338e930cca119c2608e7e88cf32d40458e930fea1ebc436886b0f1225c482c827108cd022e3fa87af011626fc436886b262e416423343c391823c5c48186511e4e0f0c5b245719182240c1e1c91f272503be46088e726a63c5c481887b0cae015c6fc88e511ba03bc1e186eb1ace137c2b8907f0d5a407a1e1c65710f623744ee8057172a34dca288d490a620e6c1e14d378cae21ec916901f0d5a34da1e1cf2716c903be32b887b252603bc1b686150d860f0c3194df990f6015c5ca8c53106637a61b78b2e9b8b0e4c1c88b9516ca36b643e80569b03390c1a94d65a3164ad4108902e9ac7348443c87bf199a3e5c47181f11d2535164408ca508320a52676c9bb196a2df45b28ce1173229145cb4cb59142417a631d39116c917e633785ef0bf223a2628c75b13f645aa56dc01d26a52926488814118ae28fe313890893bf42a440589a089973ee4381870103aa132a4dad181136a210a4e4c1a30d9d259e0298a2e909b093442680be8aeb16642ba8ebe918b1b5c46240a3803a028a3d5c0010f55231644b8dac8787195c1e148958dbe3712449c01d147d20969888e16902b22547004755803a259a296c18d0a591d3600e93a08e4322444ef471f91821d3238bc89321e90b061608c1c8e270c7c6b14699862a37e2301c8931d01179e00e930c8ad30c746314321862a3c920a4c8051bf9031618f814880eb031403a4139827201d2099c13300e904fe09f807481e303c403a40bb817601d205fc0bf00e902f605e8074828b051403a409f813e01d20a4c32100e9005e00b8148802b00540a440f7802a03da2a3c0d30e85124659a8b3921922d0a23fcc511761034e18a88a71e4a03ac8c5846508c63f0406990791b0208847d3807486df0e946a4435583ce4932199c88122690c6e5dd8d4907460e941c9839b16be2d0c5c88b79018e1ea2170c0290c050596331907702ca39a210cc2190f6a30247e682e110fe198c83b80c9179a2d0c3068d6085c31ed46048bdd1ac218245e642198f6a0864604823b97d62d0c3038d6084331ed43dc82191f99087e48c821e844b2fac3028bcc843f315c7304219884e21fca6141cb97ba22e45e9419d864a351a0a3c1a92061050662b84651c5d04ee56d8cff00e9046e4528ff31fe201d207cd32d16d1029e4538815049e01d2008c0a71f9a004443f8833095d030e8658d64814f00443d688c50186004405380290f6a1eb406a8fcd0f721edc0a3801d219602a430c80f9003a2c6207cc791023603e41b8411b8fbe29545268e5b198a358441088e90bfa51cc2c4866f1e1903e663c879111961f7c8f19009230203e43238547175a2dac715888117060c546b0847928e503e60a780f90276046c6fa8b08827737d4544411b9bea3f5207ccbd1175e2db44408d6127c6046c23c8b53062a3962061c011014e05044e440118f72432c7e68a730d0200443198539018304ec03a40a9a21e364c5d34011814e1ee4865801d1f9a1edc3da87ad0dd629cc3409113242e1dfc31980110eaa05840ae9209124602a4060886b10e6030c07c819d03da4d0a0cec1cd266a089494f8a4881f3079ca4240c38c264b3a060c6810c66006484490650c264502054c6eb063e085c45381cd0e3e21da053c6eb014e02a406085370efe1ddc0618011043203e44518d81253a1d3c3898ff1268503e60088219003200a46f48873114a07340f681e7043d030e06087b9242d030605487b9219608ea054c0a70f72432c7e686eb222602a40ce81cb002102a63dc90cb222621fc7e68833014e006437592170efe1ddc0088219015217341f188250c1e179c6f4875110e61c5c0e640a98dd61a6439084910399029e3dc90cb01aa3f3437580a710fe20cc88980c100ea04ec0618637199e40f42ea9077242e1ddc2f38699001e1e5c9368f2d10e602a2060c87f0a72137450140a78f72432c05380750a7208ea053c7b921963f343758017027618cc88986810d0e029c435871324d9029e3dc90cb22263f3409d86330d0e003c34086370eee005c3da80d50f6e1e4437580a706aa140c3cb8d4907163d5418d8568814f04ec86586330d0e003c00e868100520b8443988a50666030405480f9034e11e423f817105da0fbc61286870d0219bc00e8cb51aaa029a199c029002e140c3a88213043d) (q (ReplayFast.packedGroup 6 0x3140208115198224344528357032e418208ac04111fe13fc06288a5022a3e6482e8380822b23fc27f80c5114a0104079905d0705010647f88c90a0208fc0078193114a1ac410a811501e60102358c8ff0a0208fc007819301e613fc06288a5070a0e2c020423f91fe1a8c5738791119201ec23182cb198224a411f8ae70eba1d2a11fc501114a08fc358884b0d8617d2494c8ff043a13fc06288a50bde4d821bccde5114a03c41bc86f30ead240e165800e91ff232457386a310ce231608a8d4890cf1d7410a87508e97232441546a390ce1a8c1e284ff018a1d2a433cae70ffe1a8c1e2868d01e622942fd474b95ce1ffc35183c501e622943a593609057045469646a395ce1ffc11886050d45207651b87991ad208c23cccae70ffa22944648115074a0e6c74e90f10c7a216c379867f25c51db63ff8d0b0ea11ac63ff90dd001d1a8e4649377022a085435180e71af24b8c228885b073628da351c8c9022a0e2c573863d008e0e944f48a368b27245c358451b909638dc40e4507822a22ca1bec9210ffe2b8c1be44b588ae4baa1ebc9210d121a341bec7ff001e0bcc425423f89fe140445180f3188e03c2072c8a31ee617c407480e5047d074e27f85011146365a08ac1151f5e0e5467a876d06fa074c19083c51ad608c20e9d32903a61db408a8faf072a33d4283837d062a22946cc87ff07161e4497f84b504620f5c880932d0469145e6b583c487af3f9424083d6896b141c490932883a70df408a8faf072a33d4283876d07164ca43c884b50a2e24848c583211b1206fc0e980eb0a360be4240834b018e018c3b285931e22212228dc7651c6d145e08a83c5156e04543028230896b0c5443588a7096a44040658417259512d61e28df504690f165f3879917c50df608a8faf073e216a11acbd90f322f52118cbc90f322f1208acb5f022a0e7c5bc411596be04541ca8cf4822b141c9948921022908b62278451001d074e45392ff06410456283822d022a20ac60b41158eda141c994838b180201241168e0917d60c544528d990ffe303c3cd81150f224abc0e98fd719b60e0400780d7043619fc27e823117ba220c0658aa48463166c9578bcd0c0a00a408a850707164ca42ca86250a4e0df42c38c6f0cde43644f884b513c5074e5e68beb0c0a0c544528d990ffe00a41c58c0116be2a8c574881f088e4bfc5d3859520964c3c240910117ba502c6358d2910da074c6568a0f142218ec49e8d170b7e517c05586a30695074e1c581cf03a608d41a580ab0b7e27944f5895913a60c4c6eb8c5b0a3508b6024876d0a0e3824604932907161db42838c010eca2f34014831516be0454607879117d61814279822d17ba220c84b91010196073c20b86a3046232f42628e0d18de168c44a9197182d08c65e68beb09e628245088caf13aa0f146a582310fb247c428c422d98122f345f584f3180231ac28b83c5045a08c474291748a2f285c50e8a0b13aa32f411a85168a0f496c7d7850707462eca283cfaf0f32141a42dd16d16e11db67358faf074e18f659f8799167518964908fe5094a128c0d482f900c51596313890a896b2f3430c8b5f2652248442d8867060a21846008c0f0f3a1e6c08a8aa316422ba43c889f113ea27cc4e28a6126ee0e2c1ca839f074e33d45bc8b43035629644628c09114a23fc6cc8ba7001e1ffc18883130aca20ac2ca8cc1261e12d41c18381043619fc2568973125218947ef876d11e112d61888bcd10b6219c182886118021e745518b2115d210c424088f122021db45ee8c6b0c7a13b425a48c590ce0c148ab88c5182e08048cb482b913a4ca43fd8917120e4ca43c88453105633d45e689710eba240c5af8bdd0c12373a4b8c9170ff621242bb903692074ca45e6889d0eba2d7c6e7860517d61a243ed48ff950e0ea42238cf3189622b64568189002922b61818189002d225e48c8daa8fb7183c28085f08f7b068c82945e58c2617923ddc75b000d1a663098c308caf06ac4908cf68bcb0ec4532457190de21b410a916b075e469a08dc6f1023503de0c780f689273a9c03a446781ae179220ecddd0f523c6c077c6ed00e900fe077803f10fa119a077c03f10f221ec43e886f10d6244434c8ba501de398431385710cae24243dd890481df2e645b289111ede34945d08b9b01de17dc8cd8b4a81df18045b28ee716f900fe20e87bd122234945cd845500f601fc45680ef16fa3b944508cf123561e4c59786070fb61aa4470849321c600fa3edccf913ae4dda3c9c1ab076212a2077c41d0f7a3dbc5d089111a4a2e6c44b801d173a168c34c8ba514a22e7c22a8ba30f261b640778979165e06ac75c88ff16ca0bbc3ed48ad883a29445cf87bd1ede2e844888d251736225c00e8b9d0b461a645d2845517461e4c36c83ff12162df416688ad11ff03bc0d58eb909522d941dd87db9f622d2a3dec41d14a21a645d289111cc2189c5be85710cae1ef45cd92970f7639423decba317421a645d287db113229445cf8793003a2e742d18979165e1ef430a8b9723a62e623dec1ab14a22e7c48886cd0c7619841ed902c8f7701f45be801d192a15e447f87bb17361ef46df88ad92f22cba3decb9d0b462e7c5d187930bfa281459781ab0c2a1b3c31d902c8f772df42f885fd0c2628145974699922233b232bc9110ae2189c247890b19da) (ReplayFast.packedGroup 6 0x263ca2d45a193ba318c05f820d04b1057e0af93911601057e027804b00ce01a40268065010e254c66f83091176152c8c087a3163e0fe446780410f22267441f8af50c7621b40148b09155601a40338065009e29b4025804d13620f1c4908b05022a2c942d087d90ff21fcc6fb86d713c61b6c588864b13ba1a1c0af89fd199e2c34a3b81af1ba91b6e711861d161a3a94307823515f91686034806700ca013c025804d1362450c3c48c630eba09845888df7079a1b5c30e89e2822b21ac12987f9213a0452118ccdf011208c41c8839b07422bf45808af11f122c346b58b048463337c2d08b11133a013c025806700d20134032808712a600a42a58b0911760c2465886db13c6168c1188b0c8db71bfc8c045a1810e152c5848cdf11760fe48c088cf008218ec4ee85d10bfa4ddc2e885fd00d2019c032804f009601341c88afd023635846fb459b90fe02ac19c81cf1f361c9c375904e810f337c45d83f9010e233c31d91810f22152c5848b1110fe35241cf83a115ea2bc43dd86151bda20cc426895a846341dc31d8e3281131e448c0408799be46042a58b090f223f6c31d859b1a920e6c5808b1f010e01a40338065009e012c044804d073e0e441d08af515fa2bc430a8d15018a31446fb85a112322c943ef823113d62c322d0cb050c2a06ac1ec8a910da615dc6b5800f210e2c322cdcd49073e0e441cd83a115ea2bf45808af10ebe0bec49087931c6e08b22a5ccdf1c6618fc588899d07f20c249828af10a96166c2d98b0d066a43341c88afc8a97152c57a830907f218fc9828af119be46043c88029162218ec4ce89e71176278c36d80af066a0ce41c881cf0dfe2bf458990cd0f762c3439386010b411b6e01488bb0612278c66f91811622019c032804b13621b6c4b6898f026206ec7e946db805222ec18489e315ea1e445558a6d009a26741fc897b18be39dc6de839116022bf436d892d0dce1b8c1198b1b162e2c4c4ee80c518a11b6e25686db0dc203145898c51162d317e37f90428a9718fc7e18c5e8a93152c2a488d09a1b247c6c84cf985e624840d59013095216ac0414cf5862a462c6c48fd899e30d3c1a5888103f133be00e8c0b0c9a2f7c65e8d6099db37d45ef4cc199fe01d265ec609179d32561cf8b609903007463ec64d133531e65c9839516c131c63ac800698df050c63e4c638eba001a62dc31507524ab2623c449291a14c444d47d38e4646d43e94c3b8622256260ccc1924c63e4a60cc8dd18e223824e7c8a51fae273c1c14bf18c9a050c4454b47845a4342590cbf30c7e2f62573ca7900fe3d7a571c5d10b9a03246298d5095b7224ca1692529547032c4ef4a658de2509a524c0bf0ba128fe7a0881a846308c44134a3787ca116c22c800e943b02f482d45f380ea0d3a15dc3a9062a220c1a794510a7214c474f807482bf1a04307864d199e29cc50e886b0576057c8e5808d0be52876340864d0c1e4502507c0c90b9d28165028c190c6618dc2be800e940b050c64049cd8802401c4e649f58c2a27ac5f449f390de17324f6cd6b179527ae07582351f0a4284344800e85ff114c1d881ab0f26129415382ff215a33c24f4c89d123249c451f49df884207d443f8cef0ba60d3c26e8e42884321fc1a884210695275605c80051eb926fe43c88e11b6a237a4d1c4291e9a48cc0a1811c92f321fc1c5914920ee345460e80bf114e1c4a335c4f31755108643a8d231c850ad674a8421056903be37780ee856b220c3358e9519d207d415a835310ea390c4bbc4dd0e550ad674a81f50cd633a444185c90e560ad407749718c4e448c0074929960e4624a2c48ff8e263592462c6451291216e3458daf240248f2415c06324561b242ab85cc903b0b64a0e47db8f46459a22fc907120a117c31347998346003a3a5c6d709a627b44bb463d96e62fc45eb89a31679145e8f0856481672ce40598bd288cb2d1c69693431ff6204c1e2c0491c1108c67148602808301041184235914e1a348d4404188ca28dc46483c51982145c55b85fd0c1208d46968e41008233d21e2c51708ca28dc5938ae7122a23242328a370c7a30a41e242c58e6a0b1439846b1875a4402020c465146e01041d2839b0c7a216c7c1858f20ae30c2232c23108ca18f43068ab688cb2b9c49088c903561ac411a86150f321a8c6d4806105f216542328cf70bd208b47f28cf50e9635223ccc1ab15ce248402087910f32189c179845519ee19623ccc8c9118a2324660879115ce24840d582fb19ee49dc2f4822d032633d400780830b2e34b47f2874b8722216a358d32d04611a8e91583d88cb3200c3b2884a8a0f16542c944b5922a3a0c08ac6271209010608a8a37119201041e2ce4119e9065e45187da822b23245738197022a010467a87911242068c23282fb10a6165c11883c526ee0e2c1c884ab1fca216a1e2c5fd0c0a18341e2863d11461a348e144659192231211fc6910969065e3c88ae706fa045657388c90eba2312020cae70f2223243518041022a33040cb882b0eba43c417d88670de63a620cbc8c9022a33044158041078a1a8c573875d21e2219c379881d0a05045602083c504622b9c08a845308ca118c51b800f0c0a065c3ae879926ed065e30288c90a0d04564648041078a1a8c1188ae70c0a196451b8dbb10b635cc28340418d46229446488ff09fe))) (q (q (ReplayFast.packedGroup 6 0x2cc43d18615176625e40dacbaf1ad62eaa033c04f13c5016e345891900b62032028c9190166007402589c51362267466f88bb07f20c2401482e70c7a3dc465883350156019c31386db1afa041c406883510e221ac0288ae517ea2e3c6038be90d0a168c4f181b50dae2ffc130880b121610c42d088431fa21e441468ef112e509865fa85a315ca073c45d800f034620dc468879105361cac7558f5f0f1a09841e483cd087625cc338851f0c4120de31d863f0d9e2f6c80e85d4906b246411882531016003a406c919113e3e94129800e80a326741848f711176337c3d2804b07f2233c8c0854d07ee0144500801d101a192c5c38d7b17c1203645d8cdf0f4a0fe446791810a9a012c4ce83091ee20fdc4a689911266258c31d8335015626c486489d501fa4ddc2fe85d128e51b6e0338627133a0fe418488bb19be02cc173863d066a02ac48c801d2696233c31d8b2110fe0f6483b8659a40a4dda033c99d07f20c2445d8cdf01660b9c31e833501563dc400e804b1362019c6068bf32696460446787a52192153431d83f7164224cc4a6887f12c6264483b89d519762f9a033c45500fe26741fc83091176337c173863d066a246400e88c9101a43ec84e887110d6233c03385b71ac2397a033c0b3003a26c466f88bb07f20c248c088cf0f2218ec0338f5f10b2321c5ed87a317a918f648c832907160e7c1d08f8f119e18f4313845505de12a40d58b3f18ae522a31ec63b0722246400e83291afa522c5c383d9219232da173c9190166337c1fc88c906520f1c78082e707160e7c1c883a116ba2e3c5a0845303561e4c7b484a515220bd47e3842d0c4e003c2b2851782de15e436742e7803a02cc1fc8cdf1e022fd45728a9f0052267465881838096337c45d83f92302233c322851705cd02ce00e804b133a337c45d83f90612207c8c088cf0f2215340c180b30ed61e8402080290c7a3dc4658833507ee0b9c0288a2b0cb21b6c41a8ad521922b3241ac8bb0612145c5e985b3015e1b9e7e589e28db71e842a688bb0006290c28b85b317a5196666f91810f22060c059876b0082152c31ec91506520e2c1cf8f8f05f61d7c283884b1006003c22b90ea8a97337c8c0876b008221fc2d780290f420fe46e888bb119e18ec2a6804b133a0c247b88cb1066a0fdc7ea80ab05ce17444bd85fd0c2a145c0018ab11b96078228bc54d009626c445d83f90612019403489e28307152c0c18cdf11760fe446791810a9a245440f804b136226741848029073636f44f18f71066a0fdc4e69083036a1b544a4908b0ed62a0c372876f00820f241e68431086602544968add157a22743fd87590a2d152e0c18cdf11760fe446791810a9a1e4448a801d009626c41848a81158a2ec401489e30daa152c0328bb70f12098431e8a4f079118f618483f9117626c448a8cdf23021e440c180290a96012c467854d15022b1400e8bb113c601945db8067119211fc31d868f0c4e18f462b89071ebe306c435885880cb22ec37387a100c918f636a87910862210c98b876f176d152e3fa87fb176e2a0c5da418399be22ec1fc88cf0c76245400e89b111920c242a5847f1762168c30e8baf07961a2c3078cd908622c3c3668f230b2a060c556454b99be22ec1fc88cf2302153402589b1133a0c242a5839b1b7a3dc419a83f7053616cc7ea8949159a01a22a5c9150b5e152c345889f0c1e33648e48dae8a97337c45d83f9119e46042a6804b13622674184839b1b7a3dc41fb829b1faa25242d18ad100d1147648a890b091e141c2ca82f9091a48ac3674231920e241422a86268167007402589b1133a337c45d83f906120f1c11880b300822fcc5708a9b17fa1b6c014883f11a232c45ad86430c8a07744a480691b3e1d7411f837c8167245400e88e7138a26c44ce88bb07f20c2419487f500ce045428e85a113d2419c8c285650a9600a4337868f29220bcc1c58f5f0d4a1aac32c83350b9a0eec4c29205016618f44f186210dae18fc5ea45a188621154421862704c24084482454b8fea24548c28565140e3ed2118c915133a0fe419485a10a96073c73b82310db7245436d83a103562cfa419c6eb0fea1e2236dc329073e0e441d08f8f171a2cfc2298cf68b431bf448a881f003a012c4ce8cdf13ce22ec1fc887f022a3f145908bf315362e345ec88d1072216747cf8cb10536422c2a493470b75152e48a854b08ae115400786270a0e165440082f9091a1b3c368922b0b421cac43889048b43504c9b48587896e161a2a5c9151192152c14291851216200451e85a10db61c9443889088db724540d18e15003a20dc41a87bd0d9e1b442e18e268b431cac393887121ad152e48a88e7133a22ec1fc83090d161a3c31380291006524417986a50d561acc254838b066a02ac2a5872b0b9e1b544c289e28a9700744d888bb07f20c247af806717ce35a45e442318dd61fd43c48a6702bf1d7c8a140878afa3d7c395406593623e043b7806480d318742d481b31fa5019e3c5878704c221c470c83c880cb25cc1e6404f8536479462f404d80de04c2025c99d07f20c240af823101560cd41d08af107362c041c88afd009e012c0338069009a01940438953067207540e7838b107e2bd4014854b16122aac53689b119be22ec8c088cf1ba21e4402087a30dfe18ec58f89e305f61684588861d0b52) (ReplayFast.packedGroup 6 0xa6c011804b13620c24499804f12de278c0598443086a2b14033806f000a4672059ccdf11760fe4467803b1362210c7e881b30c3a01ba058c03b0046337c8c088bb07f2233c2a6829b00962514184818313c6167c7ea4099816211cc4d8899d19be22ec1fc83090652233c1e6847f02a60fdc7e183cb1f1e10c417d80ff017101be01d8cdf23020a6c45d83f9119e15340258023129a26444a4897b126625bc4d8830903c23744a2d8099026201bc0bd80b288ff00ec0118cdf230222ec1fc88cf0a9a0a6c025893312de25141e68029016226c41848329124206ac7e1804f13c63e3c67b843110863f440d980990c3a3f54098806b0b3d0f3666f918111760fe4467854d005202c401d802300d2012c4ce830906522b947b2806717ea0f342d786490006013c19889e32906433497d43cd80d22fd457283c700520ca46e38cdf230222ec1fc88cf0a9a00ec14d87910046012c4d8899d06122f6c7ea861502b2054ca418fd313ea06cc0948bff0f760b9e2cd903c82530a6c01189b119be22ec6e886ff28b6278c4c885a70b4a24c2058c069025200a45728b411eca019c9828cdf230222ec1fc88cf0a9a00ec14d80230096267418483a101623f52148c7ad0b4104a61738291133a337c45d83f9119e3f0c094830387ee000a094c92106520e2ca4581291f1d000e01488bb0612012c01d802319be0fe446791810a9a013c4f1829b129a26444d8899d066a16cc7ea80670c3a000c566854b28b50b9e7e1802906062ac4594806718c62ce2033c03b19be460414d88bb07f2233c2a680230096019c4624291852200ec01180690096337c45d83f900524604467854d05360b9c1818ab11672060c322908b1292076c0334303874234b2173c79118e2001c76080408523165403e89210076073c66f88bb07f20f1c8c088cf0f2218ec71b884905f21fdc2c2857f0b0601043a386c905221c9c03185fd09b6345c1738635190a381c18185fa85cf337c1fc88c91b6e1242148c59512420a4471b872705f2137c915874700c50a463e187cf24561d1a010c0210c8e16cc3738948846706ac026901282530bec11684a90346003c04bc04722f901362ca8e3710a23bac2d5882c8077267418483f90672008473b8069009626c466f88bb2302233c2a68159009a1bf404b803b1266422c4b7896300520e844f1876f07920f340bd8095046604c201dc99d06120fe419c8cdf1176233c0ac89b123020a441e680951fc205ec01d863f026225ac2db918f0b5e10c43d0828b012e01341738e7700a2012c4648329073e36f41c88f8f0ebe02e40948b3f09222cc463a90d50186003a094c5af086222ec46483c708762ef423f93c7158a21147ba8fdf175e13dc9e040b986520e7c7c783910a3d00ee4ce830907f20ce445d89b119be460414883cd012a04a47f0817b08621e8404b804d119e05643c882e7015639dc1948029073e36f41c883a113c63e3c05c86d512be25a409886190076147e5bf8657291500ee01d8b35175a10ee17d80ff92421e4a01dc75f078e21fc392872303ce1374062905b0cfe00ec59f8b310ff2248407f4097933a0c241fc833919be22ec4678159230239dc02589b10b66025c21d82911fc20f340bd861d026225b44b0851e8877025c2d981590a9a008449989630a3d01364ce830907f20ce466f88bb119e05640108e77005201342d980970876147e1d080b88877337c45d83f9119e46042a68051009626c4184895f12c625a4499847505223f8460183cd08861874098404d933a0fe473b83a111760c244f18cdf230201043b5899d07f20ce446781590a9a0b9c0108e7700d2014402589b10652013456c8c0321160e7ca1882911fc23e3c7ba83cd17f6025437186e1125e24c44b78963132210ec119d0c90171013666f88bb07f2233c0ac91810a9a008402589b1061211d41198933129a25bc4b1899113aa516c31f804c85cf01a41fc899d1cee0e845a08391171e36f45dc8309067202ac7c48be900d227b2130c6150ba101a602589b1133a337c45d83f9061246044678f010f4a153413085af0a3e19141738e7706720084499894d12c6264403442e78052147c4d88cdf07f23c0445d87a5119e46042a6804b0c8a008c4a6899105ce18744be830913c63d9462f45a18dd621fc7cd426184c2147e66f91810f4622ec3d283f91e02233c4d880290a3e3d942d081531fa60b9c0d990bd131d16860118cdf23021e8c45d83f9119e15343d28f01009626c41848933129a013c4b7897d1322278c0f082e7013206cca57404d99be22ec32483f9119e46044d883090b6602bc4f1813102f6013228fc02919be22ec1fc80511192207c467863b230215343c887a51e02012c4d8899d06120ca41e38e7706720e2c1cf83a1004205647c78933129a25244b78963132227542d980af13c60134218843b15da3b1c5fc938513ba031470790e7181510ee2208443037640e2026c8431fa201340dd426199be22ec1fc88cf230215343d28f01009626c44ce8309219219145448acd126625344a4802912c626447b280671cee0ce4034c3a113a9019e66f88bb07f2233c32291810a9a012c4d8830900d2019a059d0451085014666f80b300a200741308d4885cf22ec1fc830907963f4c15f904484c322ec1fc88cf0c764604464832907363d5c1d08bb908fe)) (q (ReplayFast.packedGroup 6 0x32f45ef40218022300c3c8803b1752008401480511d9a01945bd80ed2302466c5298a4d16c2352455b8e0500b20e842fe8c0b168a1b5c16f8959098a16c45078bde80cb0144766806500ce1ddc29b8069057a0a7c51a406988320bcc6a4838b12423c4a033c05100ca0a7c31740659d9a220c066930680a30044464805100ca019c88986370c66324c29885390efe1dec3438681055a390c0078b19110648b443b807523aa22a2033c03b00a2004446480670fae14c42af8a7317da33b44418a0280cf00ec0288d590552105c8d6935103460efa032c051119200ec18a83a92226019403382ad082e0aa48d692ad168e0342033c22d07520c5400887d70186017c7039351001e472c66d90a110d62a92032c3a90022444c31b8633192608b4298841705523b6469a405196f6352499983a1168a433499c403b816200ec02886f70df21dec3be8145237218da028c03b00a209f422483ed137231a4539933880a300ec02880651372226c46c85310c6e3fac0a2406580a2112c15e853700ca29a43c783d307c2281431c9253053d019629b844b00760d0c31c90df015a0512028c27f01fe112c447403b80760c8c37c8fbb226e311c2258537057900ee04a806721960c940a2803b1f562812010c8c91b263f8c913802100a2019c1928065226e00ec04a90ca80a323246c98fe3244e01a40288099015e3b5422480ff857a444c9198cee813323249138fe31b26014404c80afa4d60a7c68440999192489c7f180111b2600847668069013202bc058c31d1a3102be05690df1fd609f422483e4815b14e47fe83bd08920d0c15e862f100e33ba04cc325028a0fac1518c928043489c329813d0812008204ac4070ea901a6343844b09c9019e37b853913ba50b486540658a62019c9358063188e31bc78a875480a301a45b08bcf1192489c7f18d9300ca19345f89113001e11246a48d6b00a22fb48f4877714e501be1da8405062e4ab2034cbcf1b26466c5bd8c371bc5019603286f70df20514033803b2452494c935875480cf1bdc37c814510ea1e14298926b07d501960328c4700ce14c429b926b18de003a033d13715b5019619283230a722b6a028c38b22aa2e4c9c28397154e2d12027c2f500c5012e3038ab6807744dc44940218c6e281429c8324800722ec1fc830919be26744d8804b00a201a401d81cf0046013c5768c150052000c5b08c95107e074419a8c030156019c010814f07ee370c7cf8151015a1f3c4688b4517be0f2c7e981ab0c2a21fc15f903d179e01247cb8bf9023e414460580d717261a1461f8203087a24b44d584f1131e286c0dd87348043019c4ce83f9061201440278003192a0cd40558b61107e300c01d81d107ea00a40348c1515da008c0e7804b19be279c45d802100de25242d489e300ca234431d863f17be21fc5e790771ad22fb2032c065211501be30c8c95066a02ac2a4864311a21e443cf8c1100de2f7c35c8cbd0b7501be3758c9516c221fc5e780490e56137496b8b450356185408f93770c0a2fb42e88c6701d24b2c33182750ff20be42f6930f0ae63d7a010c99d07f20c24028804f0006325419a80ab16c220fc6018069182a00ec0e78cdf11762fe4638802100de23443238bdf185640f2037c54119021e443cf872718220a444ee84e080430144027899d00062d8441f8c0300d230545fc8c7107f20c2464a8335015600ec0e883f500522bb401181cf0096337c45d8945004223443c8806f17be40f443f860f0e4a2fb436a871880df008c4a68a29128a07442cf80af13c61eac0eb40218076008c4ce8051009e000c5b083f5009624cc4b7894d1322251441f8c0300d230545fc8c7100ce00a41fc8309192a0cd40e88aed136222ec7ea859f015e278c0eb80210dc23044a2d8c0b002204c40b9837c80cf01440278029000626741fc8309192a0cd401d8b6103a20fd441f8aed004601a40258cdf11762ef48c088cf0a9a0564499908b13fe060c058864b0dca0e62001c051009e0ca4114806700de05e4001406f80a201a40278c1505f6019c01d804b136222ec1848329124201bc1c583a1270a2d1421d822d086208cc4218fd118c606cc1468bf9025e0262037c051009e09940288069009e30540378c030ebe0fe401d81cf133a0c2419a8bcf0156248417d80670452008c02589b113ce06ac1dd8657046609642188d0b1086063c0d9828d024207842fe86150c2625f45ef8985099e2532037c051009e0fe445d803b039e01a460a899d06120cd403780950156248417d8067009607740ea809901fe2d140d583bb0cae08cc12c8d0b031e30ac09040ff80a2013c969406f87f20c240288069009e30544d888bb00de0f2a059c4c50b9d01be218806e813308a40148aed0046282c631875f0eba2fe46018099179d01be32b806e8133302c49286851bb23172037d2d31689019e0288069009e30544d8899d19be22ec1fc83090652233c0a983f707960e840bc9385086210ec5a2404f99be22ec037822900ce1924027406f99be22ec1fc8099119e26741948f571f860c0a033c02919be22ec1fc8099119e18ec8c08791007601a44d8899d06120f1c114804f02a60fdc32283cb1fa60e2c1d08c1b07362ec421881b316622ee45d68ac518c618547e48baf02520b9c9f4404f8052337c04c918111760fe4467854d0076) (ReplayFast.packedGroup 6 0xad457682bb15a20d845588c43158a35241cb800b15790f4e850869e86c30ad457680ff05762b446148abd185e0e2c57282bb15a20ad4576889f005203fc01a803707220e4c55c8ac506862b0418783611c3a1cdc57087d9079b3e94247890686c30ad4576802901fe0aec56880350066287c4d683670862127a1a1c89f080a0c5c8ca8f1d0d3d0ad601a8033056a2af41b08ae5068630bc50f839107260e5c4d68ab9158a2ac47368ac1159230dc9968acc86c30ad455e836115620e5c6964361856a2af41b080ff006a00cc1e689ab1cda2b04696838b07220e4c1ca8ab9158a2ad42028cd2879b00a407f8035006200dc49d8a1b1496344c39b8ae115b21f643d6884f10920b743af8ab5072a08e21b0c2bb15a2184c15a8abd005203fc01a8031006e16242cb8ac9077e24ec4e98a1b06c2146428a8a4b1a261cd430484c515c22b6436a8acd0f5a21fc2c7922b0e562ae476781cf072208dc55a43bf957a00d401989ab1cda2b047208d49158a0e441ca81ab24d62ae469f8ab486c300a401a8031006e274c50d85190a2a344c30484c515b22b3443f85cc86071a2495a42b5856a350a164c8a707661c4a15ac3030bfa0aec5688ac90c122b347c282350d1234b415d8ad101d603fc00782b506420b0455082c90f250ad61168d0b158a462c15a43039562091e6b0860d159103fe15d8ad1006a00cc0148247157203fc1b083bf15b2247c48c8ae915da22d43ef8343185e287c50d838b135a298c55b8c9b11d217f4218866f06062ad472a8ac11cda2af44538cdb251a093c079937286070e9c1ca8302878f0e9c1ca8ab1256a2af21dfc36101fe247c48c8ae904562bb21b0c36101fd044e44081f3076a0bec3af8f1b04be09641de8cc727ce382c02381131a710ef61da875f03e60bec12f8f1b1102106465286ed158602f402343999c822af207fc24715720aec5688d49158a0e2c1d283a307262ac455a80ff1579091e12393911589091e123891915d9091e15d8ad127222b14617838b07420e445588abd048e2b0448f8ae90006285c1a1836192422b921a1c029006a00dc9b5433598da09fc6c3430395620c8455e42e790f2356a15ec87b24f50aee52e8ac8856b0e6c55c42a38c2636fa14fc7e522a612cc2a2429195a6231c5fb413f84fe09dc09f81350a5e018a146c41b1d6d0a0639484b71945098644e819a83af197c61c41d19232216a0d9c2b50baa137c26e90271b01066e48a84b51d0620044b841398272018a0c1c86b0c2a4b2c064824c82f70eec82441598546395a0a9c581045900ee01d8d4882a3245c43e841b1a0220e2098c0471b3504a631d85611c8a2c0a08fc59712423ed422b8627001e1b3c2b0859281331d7c690403b80762ada04ac0cb023d00ee1c5803b15ea025458083a507260e6c5788afd15f20c5407f8b0d0c020264584811f91062d240f792ca81ff229c47f40958bfa0e2c01d8af501fe2c34582860d0c122bc458489eb15fa0e4457c80952292091432f873a81ff181458240c3863a4982058c31510fa106c96340ad9106425a04ac6090c1a025201dc229007602b455b85fd160a0124304860d16122bc4057c3b70356387a056cd6d160102663038601012b2c240658af08077466c57c402185720b8a00dc02118fa277400d886d10e21bc437c8c0b00762d1404a8d610bfa181c2e88bed1b0a341204ac03b168a31dc5ef403b80361be4436802118fa27744cd80bf04c1006e0108c7d13ba006c5bd8d4926660e2c1d080c5168a43941168fd92671006e00d802118fa277401d8095013207bc75185311fca02b204ccc7d00420254872801b076a277405882bd291a14c47f2834b296a365403140958036008463e81e513ba390c04c91130129026604c84170185026606182f51ecd0256a278f410579006e0108c7d13ba2d848cd8b7b003602543c387890a6214dc057409593ba390c43686eb0df2025404f8075053e18ca04acd591549006e07f8c0b00762d848cd8b7b18fa006c43686eb0df21e041b0945126fa2e4a00dc0ff0036008463e8b6123362dec889881b059a0b4c4ee8e430e9a14c47f2809505623d04056409596c2006c8cd8b7b01fe008463e91130e9a14c47f2881b059a0b6400389dd023e025460180990159025601d802118fa2d848cd8b7b0dfa02540fc411f9fca3d9c03181a91ab2424207fc02118fa27745b0919b16f6390c3788ec101fe20240078687023e030c058863303d206240c581cd0e92466c5bd8cdb22f22e4a08fc0211d8203fc404800f0d0e31f43c1862e81ff008476086f116c2466c5bd8c7d13ba1e1c3c48531015f3f9405780b1057a09c405640b1a8ee222a057cfa3018649f2056c0631b2a03048eb401b96c2006c8cd8b7a803702b437880210fe61e247608c7d003609c400786871469006e05686f100421fcc3c3853118fa3d8c4cd83e3019a006c057837c815b2d8463e80210076001c8cd8b7b015a266c07f853128a202c207fc88313ba390c5b0847925ba2d12058c9dd1c863fb42ee87f924461e2c43686eb05020b1c64c8aa51096125444440af80c63f9409b819b02e102b601d8b6123362dec0108c7d012b02544cd40998dd607d44408724812b01844ee8fe51c860aec955943680d30c549e840679c8601e2032c1a30d7e1fe4987402198fa008202cc64d00a3))))) (q (q (q (ReplayFast.packedGroup 6 0x2f8a1facb7507222e321f1c27f0b690f860a2863687af49e451843cd98ce17d21e3c88103da41aa1dfcef317ad0a6e19d82468077134c65687010536077a018c031007642ca1ccc03b0062132a1c6c031007613320ffc03b006207fa0efc03b03bd037601d80dc86fb00ec4954109806204221b2c0310b5100b6018803b00590d8e01d84f486c300c47dc4343806224b219dc031124d0cde018803b18790b96018803b12a90b8601d803112a10b1e018803b12690aee018803b129501c6018803b00e10ad601d8948852300ec4a3424780762512121cb5916ae08ac5ae40f7870a03dc1c0423f91421fd462b81410ac908e69159076823b228c654811c83cf44e46c241c385220e320cbc9171f6900d648b869d0069054605e8c67024103fe20d869501fe38ea07dc917003a0edc202831719ba113407d8f0b0946067c17c8017002a02f46784133858e3caa07dc405211d03d60d58e4310e60edc07d823102421aec19d80f481f721cc7ce825301f503fe25582a90d2903d6439891904a612ac48184a4815f2204881406b8d121a340074033a46202941a94031959200c455c8d49006608e2018cac90062091c56280ff00d62b740298ab500924b5c5588615015d00c65648239159200c407f813315da03d455c815122962ac43068d4282a32b24018813315da34b41c580ff0c1e03d455c8245048e2b1432f8ab70c1a2ac40d580cb1c3e1cec0244033873e00cc55a4133826603fc307881f048e2b140358add1232336434590872586120c48540f59f862ad4696803381fe183c1238ac507220e8455e89eb156100c65648ae501fe00c44418ab91ad62b441238ac500d62b7407a8aed00660f5c3ae8fc3156900ce5728ac901fe00c44418ab910d635ac568860f0bea01ac56e8247158a00cc1be875d23362ad2019c0ff0c1e08d4074948b1a9100c65648239048e2b14019892101fe01ac56e88a30c1e00c40d1868d0d9a075c2fa85f12456198c074818f09fe0be425384e323ea3f948c485d2806304cc018800e826703fc0358add006f1a240cb403180d62b745648033048e2b141be875d156a1ffc07a8aed01fe183c4908031006e51142c4859702661a942e684c522a240d428a92d70f2e274c1df8ab082670f1c6a440f581fe091c562806b15ba08fc3458197006b0a14007403380d62b743ac803301fe21fc374872309ba3e5c7a78247158a0df411f81a315da00d40318133132e03d496590771fca2ac49028db7157104ce0f381ed156a3f0c55c40f5932e04cc0b84035848e2b140d1807d124201ac56e875901fe21fc37482f9055644b40f88abf095630b411683d9078100ce07f887f00d62b7437487590e4617242e180f50c7613747cb81cf1e9e2b240198ae9048e2b1401a8ac11a362ae489680cf1c8611e455a92d7156100d607f806b15ba3d3c1238ac524d6248401a40f5848e2b1407f838b13be2ae41cf83a1156a054455840358c7601ac56e80ff10fe3e5c0e787591e9e1ba40198ae9048e2b141be922b03460be489684ab1f6e2ae41c58d1b158100ce019824714a22b12019c0ff10f6091c562891f0cc223743c88247158a247c07f887b0cc2466456082b515720c241218ab51a1a2b8456c806b15ba00cc55e83af006a0aec2af80f523ba0ab400c81c301c61f4215dc5cd01fd03d61218ab5048e2b1407f887b15b219846868ae1056a2ae448f919915820c243c88033157a0ebc0358add042a03d42af8ccd0fa20bd42f4924c806b03fc2fe861526ee0e84558403381fe00a401a803307220d8c4d38a0b1e1e4ddc2628884856b090c55a80ff0cc2091c562806b15ba014c73d4243848e2b1448f80ff10f619848cc8ac115b2343457086d904862ac41d382b5157238846968aec856b0e9c56c80ff0612076c8149377130617f419b424395b2091c562891f01fe21ec33091991582343457086d90c2a090c55c839f0612076c81483371305090e07f86610c2a091c562891f03561b4c6868e7b01962bac1db91ad0485091e12383988527185448880390cc2457c76d887b0b9a2b3c0048424848f091c6b68ab4848f01ac56e824725c64e4455c42479592091c5938ab0848f03ac11ccd6b15a102461d78090846f0bec3ae8d6282a301ac56e86e90eba054455e8391157207cc6a241518dd21d7410a90f113f635e43ff40ff959a4cb4564406d92323f1417f406b805203fc15d8ad1006a00dc15a8aed06c2207c1238ab105c211cc1e68ae10dbe05441f08abd00d62ad41dd806d1356286c39a406d957a03fc15d8ad1006a00cc761836315720c3c1a18ac080d700a40368035006201ac0198d27143e26244d68239046e0a4c1728993136e0d941b1830f08890f866be83d38bc61a7a0a8c2bb15a2054455a8395073e2af48b98ab882a30e2c15d8ad101fe0f3457086df003a2b5446180290e5e0f4c55e839115720d0c0a8811315822b245748ad900820c3c4ab8d27159a285c2c78a0b098a3c621e9c0eb07a635f2170c24715620ad457682bb15a203fc56282e1072630a455e42e1958a091c558836105762b4415a8aed113e00a407f8035006600dc3458c2903362af4560843305c20f844d58ae9143642ac04587d915c21b7c39c43e1806600a401a8365135226f44d38cdf158a261c66a83f30c7617f4857847a879b227c3fa83cc86c3) (q (ReplayFast.packedGroup 6 0x1b2a370c5611ce91b6e3c38c350a5e2b7c03145e18b4634ac2f046d58a763d7c2a985d4838f41ec85d4161838e058477045a58df2169235fc31d19fe3fbc07843d587aa416a35cc31d1d651ade43d8c188d631be4716434981de220438883488d2b220477743438dda25da186c30d068507e6202831706a60d3c1da81f8806b227c48b80350d3e200c8864035922e227c888803487030ea418a8380828322840a089088a9b153489046858c2a0eb45514671863a28dc0b0c16107d907ee946832103f63522333c3b1063a273a331c82f106224843e28d1f199a199c0d484a70d9e192e16c864983261614007464792423b4421d409985f6026231ec92112163bfc2b24635924218d466686650b2e1f143678497109d18d6490813f0c6a347c4208ef68c6b165c4908fe90876211c783413f9242150c47187471a3d04e613e8277027e003c2958f7b0271013e48f8ccd1f0e128c0d4804e829b11240a64285924216542cb800f1fca0a1422a82f328a5188e17d83b50945186e06884108baf227448c8f4704a6175c118454b913a24642a58f4704a6175e407800e8b67247c6d6887d051a0b1c1568d8c841335241c582090b662f4c2eb8bb10c362d541d38b39035618540248e1e8c3708242d98bd30bae2ec4441861b170e0e5c59c862181964b2c20b83b88c37082418a85b317a6025459c8ab70c1a2f0a2f6c88319d60d6a2f1c883068e17422eec1ab0c2a075c70f8fe5070e01222ebc3a307260e945aa8b8716720d8e18a8094823f047c7f2420996de0d8c1d08b3907222e1c1cf8b5507362ec410485c38c2a27aa1b1c3a116720e445c3839f16aa0e6c5d883630b6f03ac85085b580d64ad22d9d32d178516c617d901286c72f4c6fa8be084132f846b58bc281b303641b1413b910604ea0d8c1b10411117e0b083e48147244445084c108be028c48488110c4d16a64508a8f191606da2d3cbef003a300a2d2c3230bad040e1da810282cb017c3078164824721ec091435b91060d6a2d0c27d001d167e3748967057e4a420d9c1b30b8e03bc395436986d2189a2cdc8831c8604ea2c9c0ab0b9d160668a85d10b9a02fc06484df0dde1d122b6c1fb169912e65aa801d16c10d7e2ca859712421fb47f28d3f030a06a468589b2853b06ac1d68405088e1294490829c8207220472a81f31b1628bc6ee92410e521e442af83051c864fac26e9139097212dc05580d1008e3ddc797825b04be18dc0818aef04020bec0e1912f0fb220142c0835f19922e0c59a856d17bd16065c88b43174e160460b435f91f20d7c41d8b8716722e742c0c43f0adb0e5c40a447988f22b0a2a6c86b0335120622a8457001e12042d585928a9721cc11840c79102031c23c8ca48a930eec77d45458752165c2ca822d0c4914961e888e7123a14940d58ce11a062b1c1c585448a4b0f4448e854911c61494666454987a2247447387bf1a3e107c670852115d62b1ca4a91fd073e1522292c3d10356149461c454991ce151695b8b148a8723ec749452587a21f642928e930d6e23ea292c5fd07a21f642a187c50b2e39ec9ac91fd05f614922a1c5fd07a22474666843b0f7e2bac8fe85210a4b35d4a4a452185f617a228fc6f50de602f479f45198342039c0924515801e165434490b689f32704311429b960e2a52131ca2112b21dcc3ba83110a461484131829a89ef2694641901e87c708341f142218326342a0dfc1bf044113d622e8f4c89e3410425244e5984a352218cc881063240920b0c16111591386321824686bb14a450b835d1a25133e22b88f4899b2ee41c98b8e89972f2c6b58be885c721ec17144b589f63aea081c41b02062392059c0ab016512ce43d88dc892b21b42e84491a3d2159219ac6f90669120e3f0833688ef12f427d93a088d30c5c858442390fa05b4211834e840f0b944bf8206830f061c0d6916f124510ee6668e72863f13cc44a40f7863e03da21cd2691899107618a86b087730ee444643d7862a0eaca36435b80ea1742171c8d3293e314a163c41b21490afe06583b903e6108215cc4df08750ade452874e853f0eac20e428f980a4b820dbc4631d19064610688ae82b707ec45940a59abe1ffc8f0800e808b0644052402f8df21e32000c02f0dbe1f7c448804502b637ac0008a25144625045188ee882b7298453189411cb63ba2017c6df117a1f7c448802f11d2298452f894114461cc42b68ec4808b22f43ef8891053e01146f58001144e288c52a8a31119626544104001856e0ae40bf82e512fe0b1c4ec8337117a1f7c76291f30002294c52a89411cb6376c696882306b606dc117820680033bd4465815b051e150c30d829100021492022ca5f14c6337c5118e5b11963b14410854300890a7e15c82b7117a1f7c44889db13c20a7c170899911d235248318edd0872297c1178cdf14460b8c77a828f23e50ae615b86df117a1f7c44888eb1aae454c617854514c2297c53185430ada250466f8a231cb6376c55b8ef523e6208c410828f08ee08bc2878468853f1b7c44889cb05c205fc33e9153053e13e215bc6df117a1f7c44882b714c642d415c82bf07ae29ba15bc7df1cb6286c41182b71bb511fe5b49181172d11eea1a8501247911e637686ef017911164528eca887b01fc1d7822d1a7910ee3e08726886b30949bb443383ca01ba1fbcb3b0c0e) (ReplayFast.packedGroup 6 0x21c08a86eb0f5a1e1c58589010a3a4da2054c9150dd61fd43d68787013e00742b585951ebe02a42de8627001e2414230886b161502a648a87f50f5a027c2b585950dd61e1c00e85970a76159c025890700b2242c2b2886b0d5609c405486db0ebe215c21a4087813e1fd43d686b10dd61e1c09c801d089a245c0af8cdd230a05dc088808681531eb4375872515ce3fd204fc7ad1065012e48a823e8037189c1ff4013863a007422e809f0026007404f807f08ba012c33840138026058400d4013a256004c22f402f805e302204fc45d11420c746ac838280970b3c00dcd592319004e895828300ba22b2003c007086e00749894007800e082445c92270026201460481c320f6118400d80d5013e012c0c480a881ab001c91381c3002641ec23082091172201460483e7031206040178b911a920e2c1c98bbb12321292054c02f17220e4c1c88bbb080a2de204fc007041222e49138013100a4f5a025c007041222e49138013100a30240e1907b08c20e2c0258b9111420e0c07380f3047500be4508a5b0705006e00382091172070c18b831d02a9004e0039227038600bc009801b0dee02a43c4401b800e489c0e1801b064a42e401780070c4e489a00dc02f000e489c3458007041222e40e1801b0026024c37b809f10da00bc91380a90f1615f436a8370815309f431340938f1204e43c3402f800e082445c81c3244e37bc5c8809310e200bc4864093800e082445c9227038637bc5c8801300361e243c381391a92012e1c98391177633745bc40438176416a009c007041222e491380130432175c00382091172004c18d8fcc8027006c00382091172070c913804b230e004c18e88a108ba37bc054804301aa01ec13e85690d161a9c35689c71d5e005c157842f0de20d6c2134043800e087c9134013800e082445c8c010386489c42f885d1722004c0cd81c70086003c0498d4907160e441cb8b7916860c5c66e8c37080a06340e5883d179a24344358d288087001c10488b91722004c0e1922723d2241c48c8042838f004c0039227113e13420cdc07f000e082445c8b910026489c04989190ac9024e00382091172024a06ac627121902ae313885481532284554404b800e070c9139105000e082445c8b911d9a070c913804b0085016648a84910335012e22684090c7900be22680428037001c10488b90386489c27a8b911e9a004e00392270386113410488b90085004648a86ce800f0074054804b0286001c192814504fe1be4008878f1d5e1ac46348537029a18b42374011803a02a40258007028a09fc009862b002200ba009c01d0152012c0a18059000e0c940a288b500361be409e801322261ddc007862f1e820b641568ed5156e10bc2fe85e30bcd0166025801d0152001c0a28325028604f4117805901aa004a02cc04b045e007405481430ff2001c0a286f9064a04f430c886110ba07f400987910eee18bc927858513463b5451f83ef055e073c0318703156e157c50985fd00b2269472b85cf110602ac19c919080271be451c90e500c6003c7768f408023004400e80a90096050c3fc8007028a0c9430c822f0b56368c45a8ed5055a006c0e385a507c62ef410d84b907464c52003c00700262ada003c01d044a18640258c170c52277400d8681177a2fb461384b9156e352472080070bce05e45c982af07ad089645a804b045e006411241fd980222d42d34059803a179c25d88b50e25004e00e804b0a7218bc11788b500b1001e00e80a90a160074054804b027a018c2fe87190a721bdc00c81430c5227742af8f31002609f492c878f000e192c8d582cd066a22d43898bdd13e615bc2e783e5227e07f48f78fe70776096219ac6f70a72018c4ee855f1e62004c13e878f0c9600742fe8c170bce006c4f9856f183d012e1ef801d01520c9402583eb04ee432c502404b9a92007402588b5066a006c0bc4335803a0fb40548405081a44cc2078531066a0f82025c3ed003a02a41928583177635241d2839b07262d0c5bc8b910852012c50e458387da0074054840724d614c464f83e08097007405483ed085219fc0788b4300962faa214cc9f085214dc31643ed803a02a419285830a6214dc3c087830eee0fb41f59317029a44cc007845b2845160e31c801d01520c942c1877907c3432c1f04649874a2d122c1cd3105b2192431c43df803a02a429c8cd10c6e432c7fe85850dee09dca1682af07d2424c16c8012845f0074054813d0c561ca40a286f70e3208bc79d8766845f00740548729028a1bdc3158143182e08bc00982d9291a15842d58e031e6634b418e83de845f00740548729028a1c640a187f918261f6460086f70c5604f460b885d0052201c2c18c09000e29ac262855d00c650b415482ad0f221c045048a0b195e28c43998d2d104608041c5822f04b22d7a394c62b003a02a40a1813d182e2174191827f0df2327c01787d90ff21e442b085ab0022304c0318e0318020ab462082011a1648cc6048ea9142e25045058a330e022adc410851117991c660a1813d0a721bdc06a91cf291a018c82a800e844b2adc00e80a9028a089429c8a728e2716bc539883c8e23200c0074709a6ee1bfc3848b668dff0e6c6db8b3089e313c425446e79aee2f2a372c01d04110cf619e8cc0808b50d40228f728a3f21d428f41c183823c7a371c5850af2))) (q (q (ReplayFast.packedGroup 6 0x30a49f644bf985e2dca25cc10d1a91127e36f87e7197d0676307887f0be2067468a84bd092248aa15ec2bd02ab05546a441418282315c31342bd96e624444df82bd19d205ac24f91a32065127e17f849f16cd0af648882ff16ce0af424fcb6b290230bc1d28b2b185237d45b6415582aa0bfe24f84b905fe127c48c8c2916563f7455b44b98396127a25aca3b0cae3d5224fc4b51232127c0a544b5896a28ec6a444b588aa189c46b8919035612d42ca86cf090214849a144b58356052c249c61303a111767aa891908aa0bbc16a42ff96da2adc48c8607165606ac17f8a9100350b561c5909514750b1634f80f301e236bc27d800e85830ca41d089d700062d0a0ccc6e90a3d05de8c582d5064103760148b6702ee30747ab83a1176a2cc40cc80dd175e04e495a80eb0b6a2edc337868b07fe0b0446186df177a10c43f28da511e103765d5817726e1001639a82c5040e001406e419989d61a643358bae822300a40884021804206621bdc3a906f50dde27f8376853f1d6c14f40f5923203d219ac87b0669028602e80a081271ac404940018f2a0002051c45d014509fe451827e8477244c11d449180ba473a246c6190d41005630c8014802f186400b44878c3214ea104c637041111de317820888df18cc1044461a8ee08220a2c14504110306060820888bf195410444378cba082221ac62b041104de09b8208827b04f4104414382860822217c65b041110a634b8208884f1a1c104440f8d0608221ffc68104110fb6329820887d7194410443e38c9e08221f0c64d04110f7e29b820887af1a4c10443b38a7208221ccc531041104a62ac812883ff22dc0ff438d913224da1bdc3152181021e450808686ef1bdc23b4373a1fe0e621aec87b0b010a7e14f859e81b7220c24940d981b6036218fc5a3063d03d618a80f484672484119435b90f62b8a0a3c05f028d0d0e48e8ef8866b246c1bd40a1855e0282195c0291d4106ce44181b2814b229405240b9873602e2193c3ad19e90bfe48c82fe864b247c681424d90fe09320efc3b5127d0096012838c8047008c0ef432380c24a2a18dc06b270d0bae22791e6859f0c8c1f142cd845a199a051c54d01450b261db85dc855b1bdc25a428f91020a3a13fc6f325e10476378811c84e30c7451b426192321ef211fc3ab065508ee20d90a6846316ac85f422f85923592112c87b1f25088e43c8376844321b46e0421990ea1b1a0fec9111dc9072e48b8fc4838f0ed439d41c390f640520d6c75b13f5069e22482ea83371bc488a4169876605a20b0cdfb02c1065e43f8342831b243c65a418b9a3e4042067c6e9019d06160c2832682ef2eac1c58c1d1eae2d9c1d08b3102d235ac5d7416f8ffe038a0b4c0eb02d104567d48221022905a6453821525320dfc43a80c509fe4bc432585fa82c3243c31885a882ab30747ab8b67074a2cac086813902972db46b58b68827303ac95a869900d60844869811505a20b6443a80c5097a1e3a086cb67022e001c1d28b2b0fd63d5c0148c1d07162dd409c82090296229c07592b50cde1a2c035817918aa084486991550b8a04542188b651b4e297c1828e5313620434782414b96da40343f5413996ce0e9459587eb183a433481940e38eba0854452886712ea344425f887501c5045e5bc839b1775045645380eb07660e1206ac8c111d9010e633804281170794a42401d913e220c753801d07560c5467f80f10926416c1c1834f0316052a043c69f21b6243202cccd51865012e04387f5003a082402589150ace00a404f808b000e035402c8ce5022e04545ca8bb316fe2ebc1878111175504563fa804b122a159c04f80d5120e21cc7208b851bea35248d78b83183a0254612408b813e24542a6808a81ab035404f87f5122a159c025811504c2045e08b8bb4822b035404f891500961fd438d8107022a2ed208bcb8b2746335208ac0d50fea245404f804b0e36041c5c5839301aa1fd448a85671419041e00e86f1020e064c3138d0b05a229d492c84bd0aa903563fa80870096245404f80d51386022c2b3811482231b5c2d18d690c0a13cc08841159a9204545c08d6b170904560038029003a08241c98b9517662eac5d7830f0dae13cc2d186050223278c1ae410d8c3a0f2a06ac09f0fea24542b3808700fa1a3c2ca890510d6035436486cf021a06b430b920700be175491690030b0d04363fa89150d1e24144398871013e012c6f081a7021a045c79e8ecd1e76024c29a905a81ab1fd404f804b122a1a3c6f0890510e2491c439886b0a9a16542b38087245603540b4816302de1b443a985fd02de05b430b94ad1cde318206ac7f5003a19b42a98f3a813f035404f85d7091e16543fa891504622404043804b0eca21244288ecd090e12343a38e3d152e1b4206ac09f091e16543fa8915046224042b382fb0a0e3b343d981a90e8e1b44240922b0a42185a04fc087122a04543fa823110e2159c8c28565140e0bcc0cb84a70716027c1b987871e7616ac53f80d50cb24b2c89d40d587161754054c85726ed027e48a87f50aca4614503819707161a3c04385d70ace012c00e80a90f621dfc29d873f0032027c11140a987160bcc48a884b0eca027e1dd8658810f1fd400e86eb0f5a027c3c389150152057c08a8087230a15942be869129223d7c1428aae810f1fd448a80a90462) (ReplayFast.packedGroup 6 0xbd41778e930a39026e51d8c1d0356071486282a5270a00446a6943116c600a41c580071722446c3d1809b156e23b46aa860918422984531832f07f22e0c7028e5b0e0e2df401b8511029a402c414409b838a4314a188b910f460a9488d80111a9a2d8c51d802914f63074337809b14be337c6b58ab7265a141487485fd170607fc4519435006e0fd42fa84ff029a3b54633409b8cde0714862943117221e8c152911b270a004451d802916c6307485a83f5013605cc33e817d21d20a1c30988a318462df4a1a85f518ce14040a68ed48137071486282a5270a00a400388eb0fc633f45b18d4d28622e443d180df14f63d541148c1d08e60b8404d8a3119be35ac28f88cb0062100c27040df851611d420081dd14a63f3c702899f098a134c3818ab7170621942fe922b0b260ce204dc02911d61f8c67e82e512ca0b844c983370f460e8401088290b160a4420188cd14a6295c7028d6b156e00c406f85110e023f3c431886506c20cc4095809a854b30741528b91002235348af85d7196e182461942a5838a4314008943114762d8c7aa8c1d071623240d5891908ba17a425282dd089a141c1fc8b7c838b28ec1c58011183a16c47aa405b873211da008cd4d28622d8c51d80291eaa30741f7805b038a2e3c17d875d17161b5c05c81ab124210c400893850106001c5c882a50c7604a44678b0324d629343f88e7d16fa33144d7895901aa35ac1e5817d0c3e00c2152c92103562d8c152866f20da27ba152c43100522adc476850b14be112427c40839242333420f840b1a3e41d42cb93cd010632343234011947630740d5845d0c4e123c2ca8481002107166a68c1d038a333483a82a505ab35ac87442a5983a247c51d81ab1a9a184c56b850304b34cb465b41c5983a016c40f8761147606ac1f78d4d28622e4428f8a5314aa381472d8d6b156e43a42fe81d1270a07141fa94330fba144481f41c5903e30746a683ef0a3e35ac8748ab70bfa28ec0d5932d170607449c280370e7a29346628a551cb62e440038f55038a09642c48599207e153c2ad87d90f0d096601b81ab0052126c12a86d300d612642428213224a0a9413f85f9017e4a8a0e2ca3b0e7a228c7aa8c1d0b5648ac17a82a1038a1a9c2f887410f11071660e8a3b035607449c2802908f62bec16a405b87de3534a188c1d038a2e2c12c90c509ce2e4488d87a30a3e29041fa8d6b00b643a2273cc1d199a41d46a68a3b183a30cc2fe860918422e0c28181ab123e2b5a12cca3b183a3d5412c84e70b2e3332281c87b1ef909667aa8c1d05f62d8c51d80290716001c5c880b9035624840268431091e05349c28b7d0a62000c52f8ab711da17f498141c5a8623d5460e838b0a720bbc1098259039e023c92881c50032140c25a82d50a764312281c07b00fe0b6490c87511146140a29dcc1d1eaa0fbc6a6891f090a001c5c890a30f461f647e78eb10a222ada29ccd4d147635ac55b932d21d217f429bcb830a6b01ac45180370d3514c61f780290c760c942d58b911e6e212a294c8a3213d147e0038e251721147655b850b8bfa308403586cc8a0f35340038b910f46233452a8e5b1ad62adc41490e90bfa162403586d089f3000c5be44f5923e3a4c36944e7923a0bec88487c51a3e33342a444d186520e7c7c744bf914243ba25ec3a1166d12e61d08c2e857b190409682bd0b75118e4538fd722c20e0a178c75f05e2212a21bc5fd14924812084cc3b021110be37984ff09850296374875901490fb61f183ed00c50d0e1a1822c885324844718e930d521a942a182f90b0a08b42534027842a009a1f8c5950e8d0266490809885af0bcc16b884e87cb0bcc169884e87bb10c432b43d78bfa470c47c43d39fca165c85b4379897a3fda1a4c75f06910dc636f84f30a510dae3778e8686d321fc37684dd0e450d36374875b228d0d260f9919306921c9a133c43704cd0d2e0cb807485ff22041ee42bd89f22792061c44707ca030c78e84a31dc2492a133c42f00c5081648e8c4e83f710a41eb800e837b237c46e842f199906de43788dc83331b6413381d5040a06f20b0c477244a08220adc6f50de602fa043c6f5284d00be0ad8791052600bc04393290d161af2017c15b05261a7c0b0802f256a0584994821f03321e8c17f419997660dbc59d41618f22021e43e86ae805f1a7c043815b11420a4c18a9329181200bc96a845317760c0c6218b4282b7021c149804b0082058401a8bbb11420c540ad81b703f600ba0adc9150d3900be0db800f01e600ba0a4d2050d0a215a043c149010e22840db880f1341052604389110579021e043829302920af40db8d0f194201042734149810e0a4c65089152651041e1bc85fa81571bd43798315075a19fc94c8198810f0a4c18a808708c635647eb40878f221bc440287890292012c45083150bae041c1f886270156003c6f7857b0a6a488490f8a790eae166c150821506d6021c1a5834d017a220447c837102b60bfe5a0836f1771056e3d1815b17650a4e6a48293156d0af644e836912110a4e0aa82ff16ce30747ab83a5165605a47d04107900a227448889a1020e43ea0aacd4902aa0a4c17f84c118390a4e5ba82bd05fe2d9c1e98a17141612fc60e810d074a0634595829320310f4e17f8b670972134425f4161921e0f4c0b044d1983a0e94488818d1656)) (q (ReplayFast.packedGroup 6 0x228c01b819b034d00c66a68d6b02fe28ec874861100ba3d54008839105262dec018875d23fa307417d810b0fb2020c1c581ab096a4c3c80981d70b961654567806305421e2c8018f7d07c2121c37b8c6c8063042ca18805d02fe00441c88a7705262dec0148083147630748628fbd1f7e1f8c3f08d4d0c2a34340038b790f4623345298a4d198a26bc6b590e9114600dc0d390fd1cfa2d9421f8ea51e1205f419b8031025e187c1b0895c834f01ac34d410b80ba3d54008839105262dec085875f0eb63efa085c17f10fe017400883911eaa0a4c5bd808314760da41b580bf02163efc1a692ca8217020c7aa805d0fb240ac60e405d9a9a0e2c60e8f55002200a41c8817f01722de41498b7b147606ac0dd8287218a2adc2fe8007010635ac87482990cde01ac47481a714be01740648cdf02e6173c24a810b200652320ddc29316f648ac17a81ba853328ec60e81ab01061b2c2c48eb10f461274a18887f02e637b483b8061017e09d40e241bb8c7648ac6ce8b0316ca10c420384a0834f28ec60e81ab00220e441498b7b02fe02e45bc838b037618ec9158d9d034e2d920ddc17f00220e441498b7b01722de46b590e9147630740d58287218a2adc2fe800700520e2c0dd806102e650c43d188cd1d6229342c48cc519ce1b2a0ddc2b300fe29dc03185990516069c3658e7d16ca19bc1ff843f1e1236746aa86450c86297c12389b113163a941e481bb0c3a477a143c17f01723d54008839105262dec5bc8ab70bfa001c0148083147630741c582fb096a24840d590131a9a10c42e581d724d635ac5818ead21d218ec52f8acf110a1b3466f842d00d6233415082d905e20104801878a8173020c05c8c1c841f0b546a640b9923e1984259408394763d5460e838b010602e417d80df1a9a12d4490901304a2083c12c40238e021c1c36e82990045083e2d581ab124218540eb86a30da6018c3ea926b032620bc064809f08e2173c1689282833b228c07281d30be9037e17d8d1f123a037a0b8c6890a0250d20a3c1ab0f9a247c12887d10ab613d2090c13d0ea605c405d811d8766082205cc0b91eaa30740d5891f04a20474749891f09ea051c2ad8062823b00441c8829326bd02e6836838b183a3d540418029218a00441c8829316f62de400381ab017206748c887cd023a4694475858d0cde10c45b286cb0ab61f5c935839c823b00441c88c1d1eaa1e440418d4d000e2de41c58a5f14c6337c72d8d6b265a20848748cb70b1200dc0908255235604720cec7910c7616ac6d18d5708620e7205ccc1d00220e447aa8083052635340038b79035646443e686f100520e2c3ec8d6b1e8a4cb487485fd196e00dc05c8121149a33140ce83e11b46197c12886a7286a13fc2438ab2833b0a4c5bd82550d96003c337821311da3c2413f843116ca46fc5324121806e06ac1498b7b0f2239c4466863b07de095400782ef0426128413f85cb152a3df2041d127196e21fc51d8083033a1f3a041cf5500220e4414383f5224e32dc51d8083183a0e2c86281ab0c2a04843e587c90b3213d2090c615035621fc1498b7b16f244bc0008b730eb61ba412682f5055e28548da84a1041e1374685818f017e0482143d127196e21fc51d819d1f9902e62ad85988107004404180b884a30bd415785e881734e1405c8011183a28ec1c890c514a22de40bf887f033a3f341fa80011a9a2dcc0d7c0371ad62db20cec05d298505fe8938cb681bf107c2a440b99eaa1d7c7aa8c1d05f60e2c1198a3a81070e441494011983a3d541c58a3b0022037c5c782fb0ebe020c5c98917099e02e43df87c11a6a1154119800e8173245c17d91431c6e1c4204cc3df0f0d020e0418b91000e3d5400880df171e1d7c60e82fb16c628ec014838b017206ac4909013013210c493585311cfa2df40018a5f01aa3ab433787d90d9a0f640af86130f221eb43968505136a0fd4529877112b9020e4738f5501be2e3c60e82fb16c628ec1c580b90356020c80940df947630740d58d4d103e037c5c98d6b156e43a42fe81d081bf05fc0d78b91033a3ab43ec87df171600446a68a3b1eaa35ac55b90e901be228c94e419d835e2e4451d8c1d035635340088b631eaa0e2c52f80031ad62adc9968b7d21d217f45c1812b02e60e740d3814d01be01ac5c5800107ea0674248857f1c6906be51d8c1d0356353440f8011123e35ac55b932d21d217f45c186610a060f6436984df25ed05fe51d8f55183a0e2c218817f0356247c02784a90cca0bbc28e417f9722001c218881f02fe06bc55b41ff87da07861ef840f08ed06be51d8c1d035600446a68b631eaa0e2c2fe860918422e0c43f81d102e64e14030839d24d60abc5be834d0006297c412417f947630740d58b91000e10c46a6881f00221bf45b183a11eaa08a41c5866f02fe35ac55b932d21d217f45c1887f03a24e140b9828b00c207c41ce83ef24d60abc1508e7d16fa0d340cb8441171600041fa8ecf038a18ec1f085c91c6619dc0908a53149a01c415d8c67133e26bc4be899112c606bc0f0945b20760ce20e2c6cb0b3215cc371878a82e721fc12680c9047104ae20384090499026e30982508023353451d8f55183a0e2c00881c5054a4e140d5809b08621294250891f05de446c6a180df8bfa182429b8c20813728ec60e81ab00223d5404d891f0bd2) (ReplayFast.packedGroup 6 0x19848cc8d0d037a29440e182af1ea633340b0824085430efc7c68b98853704541494299862a0eac11e42639c8602f41a841d98db21e740ec8702829f167436f8ca709a6368438083130c82098c50440258f22347c380814f004902d62ce8641016909b642b8bd917ae2f4418f8bbe844b0e2c0918f572532039c0b742238c122e0210bc393172507ae18e8fa908b216d20b9d25f1ba60e8c0b941cd969604e459741a1824604e47ab419587fe17c20b9cdf516a1047650589e713c60cb465640c5823a03120adc59d09aa403a051c3ff07d611da004c0090146056c996811516d1056e08a8b6a8147028c0ad932d175639045c08d49074606cc1178b4e82b700245d68e41170635241d183a516a208bc59a4159898e148c276894e814700249d7408786160c32040c8a3286a17d427f808718cd00e614d8c5302d60892004c08110f619841808009031a457c0518039071e130474880630fa205ac43d85d509ba1c3c06284be80130564307833500110566040814b022b0db46a440bf96ea2da45b68b730b4619cc8ab40098602198443d80092346229c30782350b9a0564618830301d612dc00780c5017e085c95d82d1022a05cc64b81eb039904561808009114e0564330887b0c1e173461884b7018a08d4181800f234602fc10b92bb1f060454699876902b648620acc0811a92048e06e83a50a25002609183010cc221ec00481590c2a37b476b835d0b9a031405f80c90e2a1c7438584df24de09340e6826d054229c495d846d03423af20acc081240a1c22004c1230cc2002430a832e801321ec180812302b21984040800904461ed42c8841324d2105426f824d032a1752111d205044629844a093ed0dfe4dda111d20506d62aec1e88603097a4dda0acc6e9285d0026111866110f600242c88c4d057604f46744123895e1854330808110f63b5c2e680c9098a400c0ac81610532314c0918e91084a0a841b4429980520a6453082d502f2352214cce051b9208266a48d6b06e90566330887b095e18542e69003098a3b5c180808105fa0564104829905c60d6c198429995760f441598a611c0a37246b5829885670dac3019391175d08260ad942e82b3198443d84af0c2a173417e8301063a400c76b8081069a08243378427081e003c22c815924d2235426c80bf042e4aec45282b300522aec1c894971a92298406e894107364fb21c8cf29272232e20acc87b189a056413841958d6e198436286c30d5a313420a926910f63f9c2e3904d0ad24534295800f08b606521b6c39b01b90dae5b68b7b16ea1c5c5bb4369a00645443c6434da00a11da159c39905660cc689b80be865f21ec2e6835d09be1c5421c4301810209da178c60f06690b7e0089376853711ac14d42bb88de0b7c1b640098cc221ec93482bb191e00247ff820885bf08247c8846e85bb155c2ba42d585aa2edc5d7871717710b5616a8be717d245945cd42d58ce62a647fc93c70e2e2e92040c0811a910b2e2f6806284b70c540f282ca83672ccc1d28baa81033b6c1788661010241b42f1408185be017c030838b05aa15b402382f113760c54040825b0f9206cc126425b808e1d8416e825b04220c02178c66105be0b5418a838b083a4ab42b681e505cb41b42f642df85aa0c541c5887b204e10741a792ad019a018c0f7856c85bb011c3b0825e81ef083407b42cb841a093c1c28257031e0b2c23642d59db64a42169c1ab0c2a075a15dc2b31fce0824237855106d90ace2e885d50d5a154423b42b1831a3042152cdb7167d0a665e38bc50dce0b7a0a9cf851f92054c70842879ad62e5a13bc0111a9109ce46e88e1055e11dc2378c8f091509661ef847684672204790420f9106390c942807483ff220c43a86f90dee17ca0f8c63f13f1024e0498c4a83c72c7440c82d308d106ee202803121fa0534007814319f506be1d986f70f0d069e37a8e6682ff1d7417d8657205608cc3ff881d0d1a14a20bec277285a053421a90008173184c0d340998c2601ac04d88a30799020e37581ab0106053404c8407073902660d583ed01320e64935812100c50266a46800f084e11da041c3df092207fa02ec7e3090500c63788807013100466a68011072201745b280b900620fbc7aa8a3b183a0e2c0d59127196e185404184a105de05f429a90e882fb35ac6a64083835e053202ecd4d04b20174008839105262dec21f817d16f202e40418a3b02fe3ab478487d91f7a19bc1078615114600dca1a85f509fe03a4a278c6682ff28ec00883910c2a30740d590c5006205f45bc83fd1eaa0a4c5bd80b907de08a41c58a6114be381466f820f114600dc0d38d4305de084c25085cb05b24a7413f943115961e8c31d8885098a138c2a0802282fb30747aa8a3b010600c41f7810b923e17a447182f51d2502e60bf801107220a4c02e810b01724642085c01107222dcc51d810b02fa018c0bf887f019235842fe92c882fb05fc008839116e63584085887f09be48ac442410b9eaa00441c8829300620fbc0418a3b183a0e2c17a81f11a9a0ac408583f503c609dc9968cb7032e02fc0d584a105a211c40c78272821700441c8829316f601748628b7300022de499680b9196d01767aa803107de0e2c51d85b1183900c67aa801107220a4c5bd8c1d010601743ec8031205605fc7de8fbf147618546a68d6b21d2)))) (q (q (ReplayFast.packedGroup 6 0x94016843b095a4712076c0090356247c45985fd01be03b45c183b114b20c94366806b10ad03b6058860906122e5a06fc0ff16d502d600f8265067d02c62ce81db0db216e49bb40a989a222ca01dc6dd0e05007e014800914a200cc01d8009003e26ec0088ce110ae22c200fc033003e053c0c681fb1cf22f3c05889bb00762fb42d18033029e302c2798605182204c41e18357045203b45bd8a471ad2388c0548371142e0e843f38675000902c60048ce102b502a601981310786168c0a78c0b01da177c2798bce803f00cc00f8009007626ec67080110151007e004803305f600ec1d780b10262037c1e1814f1cf2215c0ad82b304da02d45fd8be517422f1c339817f017e057c1848525003d05fe0c28008816b02c406f8033029e00ec004815b04da0acc42b8e7902620f0c1d788e702fe2bfc29287e5162a02d40c2c87d03f905fe05880df0066053c01d800902b609b415988571cf204c41e183af02fe2f8c5f38b9b178206142f58b6d03fb106c50c41858b5a4ddc3a58a091f5905fe05880df0066053c01d800902b609b473c813107860ebc33985ff172e26ec0afc26d056639e417d80bf0612007c1ee91de82b7002448e82fb075e06f401d83eb027e21ac43782eb001e1654207929a829f00241d782fb0eba15c4004891d029e33343e28e9b11b9053e004891d20d104fe004891d02fd04c600483af0816111c54e40df83f600ca058c00919c200ca051c8bf0ce6178201dc0290066013c051803b001224743af82e70f7e057c11b821c8147002448e887d0836340469f403b801200cc0518ce10075028e00481ab01be0eec3098325187210ea01dc033009e00ec120404f806a002201dc1fd0066002409882fb123a02c445383af009e06f401d83eb014609cc237808d10de17ec175815b23960fc4007403b8162013c4538131006607f447c803b17ae042c665403b8012247417d83af037a23e400f830505d600ec00786350b2a150c09f81850d9d00ee004891d075e0c140ad859d117e39e402382fb04521f649bb814313ae0c24189831116e229dc5b48b7309a6053c3cd879d0462285c50589e7007619042dd42318b3a377c6ed84ef04020cec12b8247039e1904718415b8012102c06140b5854a2dd200fc59d117e39e447c89e312b2274450b8a0913ca4ddc6a78143003e2cec5b88a8b1789007e40f8229003e2da45b98cad1bb6073c100924c803f23e40ad8e4b016a0e841488b331cca007a0a1c14316e9087600482fb123a198c28d910905b2165c6668f07087507f601980b103f7002402b886f10d61ebc17d891d075e0bac0de87f9001e16549ac41bd83461144254417f837a1f1c68f82671b0504c601982f1006604c400482fb0eba00e405841318012037c1dd817e816323e416f40a1829a129a01cc3af02d204c2019c0090072244c0be8e21014229442d98661016200cc17e9473255100ce004817d083600e46598e211d260aa41308a510b6602c44898f790bae21f4833889f0d16159c6c791b30af20a8c01985fa8143002401c817d047632cc43e8913076a07ec0fe806304a202820fec009007205f4710891319660ed4118845508ae003c226841b1c7a108c0b68875198e28b42358f3920f624120fdc0090cc238820bec03905263dfc0048039122609dc22988a1003607f400582530bee0586850879321c1054e1168462828f1bac0be83df0921050e1d08b3e82172cd41d08b6a80f707ec12c846f0286003a028cb9f173236e45cb404589fe011201cc1c300722adc02880391806305455b85fd0012247c239887b0cc23d848cc810b16c201ec10e8b7b01da32540a9407b8072042c5b08009123e21ec3309199175211cc7b08c03182a2adc2fe8b93061e0e540a381ab00f62dec0a9ce4d03b613dc5094147807223da085c0090072343455b85fd028e2d143068bce81ff18245b4407b851a002201cc1c302162adc01c800900ae343447c85e510ad00e60858009007201ec07f83c5156e00e447c40ff956e002448f802928e606ac1d880ff275101ee55b8857009e4ad447c404f914e00241d7891f00d6113c17590a1014e013c43a886f0bde3d6a01cc10b156e17f4004891f0cc2058401c82af03560ec40a983d90da615dc116848d00f613c2157c21d1a9209964098f8e80732adc085821d0cc221ec2fe8009123e051c01c82652346229c1574265956e17f40a39204807300e490241478cc2002448f814709650876004841b043a1074902410b80120c34180810b0012247c17e8264851b0edc07f42659e9234b2085c30104ca2adc2fe8009123e21f420d83b502160c7c74980a105190c7e29f8008861b36b4180430b8d12140480b4301802234b217ec3b7035603fa132c26504ed04d6004805710de247c0a68ec91dc63a4c09a42e38012247c1f580a307fe0654364854f06f1042e004814702150b565ed8609179504d609a85a085a332541d08b45058f06ac54885b485772f6466490b48567167476941358012102c22588e307ce04d462942af8c1e17340b282dd0d921b4c34481ab1a6624a210ec60f2346198443d80091cf602c406686e10a7900e60048037045a183c11a800f043a2a8445383810cc221ec2e691a3123e059401c904d036e0e22132c87b0cc20b1c004424184ca2dea0e1ca5100110586004891f10f6) (q (ReplayFast.packedGroup 6 0x1d7c04b831a80133524086801112420b441c58099074204c459e82650052001459d809f13ae00241fc8a171ac22ccc04481430a1a236a044cd49071600440868099008e0994002809f0012285c4eb83a1167a2cec098892105f606f43fc80a309d6023468982010162095c63d808f14aa02243c5410d802206841b6810c81cf08341aa40bb803e24840d583b114b202ec03e845101ce06f4252811905f205ac16680fe817722943ac86e90ffe003c15b91b10b2a086c27e88490cfe1f3c05d8118801b116c006423b8426457211bd26b00c609bc138409f813e111c0af84fb0f4d08762238e1a818b04bc0cc406587c207841168065043a45ac01391cb018908c633c80d483e3084c404844904fa42620afc31d114e31fc1759160810f38146ec87030e020ad40ea84c906ca021c0af4007800e07c2004c0090581045e0048116821b0024086422380121702088c007022108760049186830f00240c34021800e0082102c0090fa5080e004923a83fb002484041fb801242120edc00913ed0766004870c83a7002469a41c3801212220dbc009223506a600484ba834f0024144419b80124ca20ccc00728b50636003934a831300246f34185800e46920bfc007127105f6004907282df001c67e415f800e25720adc00712b10566003832a82af001c64d414f800e23a20a0c009172104fe0048bba826b00245bc413180122d0a08ec00917b9046e0048c08821700245e6410980122faa07fc009085903f600383ce81f3002421540ed800e232a06fc0071199036600388d0818700245af40bf87c211da05acf511689027e30788a7063a0bac04f40b1800a0bec1d785c30146493404681cf011e055c65540a38c1e229c2f8806b140e2a42032c031045a45ac013886f018a01940c481a481432e6c0158b84813f01ac2f8405789d6119a012c1a90049013e179800e8067001c19b805d1a0e40fa002c009000e00a4019800516d62f545ee8bdb27221e8c5d6804f077e12ec8cd86e516a201545cc83092302294c6a4895d0022002c159404f800a2dac6a48011021613440b48c9d17a100160198005009e0a6c00481152321013e0028d490022048c7ab816920e100160048007005200cc04f86e512320014600804f1a9200440a080571cf24ca40f8404f8526152c0518d48800b002404f86e50b3a24641498029006602846a4838b002213441d081410026114c73c9329000a18fc02781ab0f262a4425282f50c4e159421680a98a2e205a002cd490022027c14989190282028400240a38716004484684d08143175c04fc009013e03e401993af1a92004426883a10b6e420204fc0f91a920044268907102d21d0a04cc921035629642da40338066026404f8bdf1a922dac1b6801109a2042c2298656813f2dac75a88f910ae34b41b680110b6e134202bc29317120c240098b9e800b002473c86e50b3a00a45e68c6b1812303c3048a451516015c5c88b4313e2285c61491d1093e332c5f588ef0cea0e7c0028e48809f001c59f804f165d026607c93af156e352447c836d0022134449082c680af001c08e404f87f216b47094033809e0a4c3fd89150066015c5df8d690ace2f4202bc04f122a1fec02b856710ad015e1498dbb00664adc2eb8baa809f013c5b58bdf006634b2027c74300ae03e40278609013202145e78fc3169d026642b804e810b228c3f9875d0336069c04c4065835e046a02bc009000e00a43a180f9009e17f4304885711462f345e2934700821b648cd8b4f0eba05a40728b8103a60c1c0f8803e809f03e40199376807f0ffc2fa403386da004400f84d0805b0ecc21740258812028200fc92105f60ebc0de816e800f001c004c029038600244dd80328013007c0048ce102f9007e0198009004a027c02b802d003e13440428b7a805b00940048057007e21ac43687af013e247c00f802c807f002402b886d0f5e081409a8e930fee38fa016c8b30bfa00b483a8e9305f2019425584a7262e00fc9e683c10172215a01fc009123e10a43688595045900b63d78009123e238c21d859718721b240d18a07092e49dc0074025804a00fc00f804f015200b2027c025027e013c042c01f00120e2c26885ea809f22cc01fc13f10d617f41718856804b007c012802d09a2021401f8b6116a2013c6f88b52810b007c012802d09a22f54601804f1be22f8a01fc01f004a00b42688085007e304402788ab116100fe183801f09a2002446186d901622f7c544804f0a9a175c4c28bd1007e2f5c1508869040606641c689a7142e36c439a87e901b1021600f802d09a2028c04282b11719028e0048bdf03962e0a042c8c300124ddc3058601010a03b42a69121172617945f64085965a06345a2402d85262dea012c02506ae007c9a14025803e3e3c00f802516e22f5426892b71789009600480b5123e007c012840b224221ac437802d09a2028c04240b784462e0a051c3b1018500b60048b63076217aa012c01f004a2f645ba84d1256e2f22012c009016a06ac45f891f003e1b64076838b0022134452c832514ee2dac5b280df0b3a01245b48e0909a62db405f8673114a0af40128ca701461e4406b81b70c8e0d0c1c1402589a6167400486d9035603f448f830506220c4c6cc800f0b2a1b3c2be80251412284449e81590b7e042405b40258db200240ec8dcd0e0a) (ReplayFast.packedGroup 6 0xc600186f11146390c43b803107fe02e430981ab08de016c40480b5038902ee0018fe500c6071c17a8f67017902d60d780b500c6043c13a8461001d02d60d78137289e0302059c0030642462c10d8d0b017a4f6a058c2db0f460fda054c06100f1029e0d584928147000c0d583b71232114c1bd88968143000c45088830c1e336407985cd048a0b740c3408fa296000a046cb310fb62cea043c00301062464441868b0c1e33640b28f9d210e20ac91881f5082e0d4a041c0030c2a032c1db81ab01ea049c04a804880f7000c66381f3076a065c107406580060bec1da81ab0cae047c2d84057800607cc3d480c711f100ae375802a809f000c0d583b70c260492026c0031102393c124403b800624844408315075215147a587cf051e137c32f82ff0baa158c07780750a4e1cac1168347094a128c0d1804e806716dc1e2402b98ca000a013c0030a8a24841d481bd00431e4402087f9109d004649080030c1e09144418235002208b422786891ade4dcc415865f03d24b82008c0030a8a0ea4453860f048a220c1c0862500c21b8441582d700d5002e00181ef03ca48ac165400980060bec16483b50c1e220c3f686231a82165c32f86e10bc6068c6b7930f23564932002c3290007002400180051a9200447ab812302d2052a004c003000a3524086820916d9001608a80038006175c0054003800604d46a4838b0022134403d80208007020c99c80830296352400880830012002c01484d1005601340d5808d000a18542658033007601942d186731ad600ac5e28b970f46000c1fc8d5513e2297c218814f22d6009c3ec80570a6500ee6b58009033600a45e28b9708fe2f240018309149a1b6455b8a5f02b617646f540338012002c01584cb000a0d5c0148a8d014212c45e08be300060fe43d194751462297c5298a4d156e408c702899f135e023c3b58065012200cc4c680a3010e04b40cc81d50075028e14581dd24560ce40598706810f263470283f9010e0dcc36e80c48123110c118408f97ce37243ee8fb2811b1d6c3748009114a00ac10a8445035a04042b88d791ed6482c25b81a5001e08140c4843c810735241c5801100f613442328b7a80f7002c45180910b6e0854002860f006e08d4116800f014e093c17784ff249a17c4928843d0d6a128a026c3a1097a35ac599401b8dd221fca17400b8016046c09a801b097204c200dc00b026a3dfc005801b004304246b5810a8037002c08d85b7002230ba005c0091a920e2c008800b16e613441d08b3d0356006c6058919043e114c44b807b02f62a4417a86270aca02a407f401b801635240088b7309a20e8459e85b70145002e0059033001601340aa8b7b00022dd46a48011156e006c1e28264803704e48fb400b9a9200441d0800b0036008499c807b843e004a010c0970169006e6a4801100160e84268804d0716006c010807b011e2cda03dc001088e0c740d5808314ba35845e485fd00f64e9a041c1ab00022f9c55b85fd10ae01ee43f8d4702560e740c140219a921344005801b0012070c52e81da803735240088447114e057c3d3868909f64ed2005cd4909a20044010800b2672246445084530036094c2fb82ef02c1002e26885b70742002c5a2402180f635241d0839f009a00441ab802908e61f7c041808d142e28c452f8ab7030a1c843f7867917361c7c5e082e11326008428780ba80430a5c0108826811b000c53e40838fbe00041ab8029114e020c0018a1714be2adc0c2871f0fde17f433786790be213ac05d4083839a2e8a03dc6e500f63524008808d09a20e845a281eb267101ee6a48011011a0e84268804d00120004115807b0162020c2238a5d1ac217f4300805507c204ac68a8bc908223b540a24083897a020c5f340b1801201ec37281d914ba2f1203dc4470dca3d4459f807b03f902363728d49074200440468b4526720ffc95a408d9a920e7c026801106ae00a400087df011a02fc06e867d0cf62adc2ed80c9142e297c39b87311d5a0b0c05840dd8fbe00a40a78a5f0193000c14340bf801212f45cd8be70356000c5e08a5f265a2adc0c28bd10bfa19bc1f080bf0d9607841cc859881771cdc39880b18372081a046c011114e0ffc95a8ab70bfa065404680bf11f101ee18e807b07da0f8c4dc814681474e8c6a14097889a419a03dc3ff08de04f403d805b03c208da026c04d156d020e1dd81ab01061ee47e683ed08120482026c00916ee3dfc004809700222ddc1d0804d1681025e2fe8009012e06ac0518d2d03a23052051cbe90c0a2f2a04bcb410c1a2f2a026c2d51796170c3028be8803f22848bd80128013352400f811700220024452838b00520db406e82251eae048c149887510de0c743ae82151eea038c0b4817916ca312490587d923c64d943c88e470081007e0048d490022007c7c788131a920044004801f12420e2c05d81ab000a296430a82d30092049c28c80c90ffe003c031859505f2412c36985ab202500266a4800905260db40048d4903960042004c04d16e60024819404d80123524268836d095e248417d8d490022195c29081ab045a01342ca875f000a185435d86d30b564c3a047ca5d166500266a480110716043404c800916e647dc6b0408987fa191494a40099a920e2c08689210022026413282fb037a0e8459e800901ce022447c8d608113))) (q (q (ReplayFast.packedGroup 6 0x12400181ab00e5008e0228743008a4ebc0228023023a00b6996810a8047000c02280310c26008c44086e90eb6033a011c04513362adc00180090c2600c44518045045211cc6a4838b07b60b540218a6114be298c7028cdf1cb6008c1ff8195007e00b41eb84ff0a0206340078c6707de079410581051459008e01192030c121e8c5e24023800a402405f8bbf17aa1e8c73880df07fa190c0118511104220a43f1837c805b0ffc0164043808a002416a804307b600a402882bb268e18247c58b8080a300a40048031008a0b5402183db20461dac0288609150a2f145c087a3061e10fc2c68f090cde00b404880072406017436e8361149a263409789af04d603f2028c0310c2600a4004804505aa010c1ed902311461cbc1148a8919922e0c5ea80d502ae05bc18787a30cde00b4048805d00e226040288a531c0a26a40d8836701ae17d2028c3fb1ce202243218290805b00b41f1805a808b010c01880091a920e2c01c84af000600e430780b52456197c20b946d008a019a021c0430e86010c01993ae8087000c0188d7308a201dc18a92f5114a35241c58883006e00e403c80f7241a197c21b8ab68063010c02880310e85014e0728d4880a304740858609044500c602193af00123524018804300a20e2c029899b00122adc1a082d500024d1a029c0030c2607cc23c81ab1102014c03087b70e56155c2ae84db04321b2c131806b04f6022a029c00303e622047f2917f052a092c7218fcd00c6077c1bb94b50a1211c2028c043001206a4996804d83b62f3a021c031001235241c580390042011c257800303e61084066860f049a018417a841705d201e4033807b0392345470581d30d820e7201cc00311061882018c03100724eba018c003007200c40f98881062a35241c588a7045e0bac8b1806b26d900e6001803104663f9420c8009002341b40084031801200c40fe803918ee06a201cc003001200c418a80790cbe1d84023823f05c900c60018315006602549d7402d80063f94274803d005a390c01880bb02da058c5168042804306dc1cb81fc8023000c3d4888101de137c370804c8013352401c801100120bb408c80210052309494881210eba07dc0018883012a1854065914b10e6390c96585d30c760ee425b83ef1e6e2bba010c0031a923094948875d02420e2c309809b010a0084721823d00a2297c0ac866f033900e600180390022352402980f31e91014e0018039002200246a4838b0eba0bec490809d008e0d7c42888530ffe041c02985610346185c61c409d8006248417d875d0592195c2d88fe50b2e3bf474d87ff03264a6a01cc003002235241c5802900723d2463c8049013a24840d58613020102760618395028100e600180091a920e2c3ae80c905f600e4490804706be08ec12f885110a601ac3f987ff02fa062c4e4409982820e5c0984039802235241c580f480233524008838b001200e404c811b0ad9026600183150eba08546b992e31526469c0c7876d0156483a01cc00300220c540048d49071600e42b6807d9fb205dc5498e8f01d6229467180b28073000c6b992e301ba2a4c40e4011807200246a4838b00224eba01cc0091a920e2c00880c1156d004600183150132004401c810300fa1ff42808689014a379406380c5013a03c4312886d25b5040e001831502a500e63ae82fb0071016606183a7026100266a48009021a0bb408c805918e6000c0908119252230940148883012a0afc06586151c86452c96585d30c760ee426283ef1aa62c0c3b188db15fd01666a48c252522048401080b700b2352461292910242008462c80b792860e4c05b40218006184c4418095057e032c47e858f10e6390c11c84b70be20bdc1dc866f0d1a1a9c35280210205048609f83930281046610b8bbc821b00246a4810d0ada046408dc11b02e5047e1d18b508237000c047c41d015a080c0474119800605dc1908613046a11b2086c119021a4eba08cc10d156e000c11788f8822f2cec1d28bb2821b002455b80031a920e2c070810c822b19245de410f967a0e945da410d862a025490240e180060c5404a860f046a091400592ad01f20bdc926820d04220c6a00cc0031a9215b41938177064200645498e8f01d6229c84440098012042c070822282070fbc0814109967a0e5c5c5410780063f943f68387279a0b643cc410380523552004c009095e000c00480f385924eba004c003124235241c58029001203cc7a48c790c2606ac0248101824a03a428a82f3095612a41f78fe5086204a461c40ff96c20e9c5a240099a920e2c07980f5001203fc1a28ab681ff2e0c1cb8b348013000c07a82fb1242183c122800b001249349e68e0b1a1600640d181d700cd03d600186130356195c2d880f5032611c47f2859719f230e207ac00307a616c2079c01100661d0a072cb2f072e2df2071c003076a08f2070c0030c12183408e82c90261037600188a507560854971816904fe011c12d80f0814f23e40538856819f03940f982808193000c3ac86e9019e040c0f983bd052a1f3a063c00307520c54451838519b617ec2288f9880a301045058cdf01be3a2402883f317562ecc5d686d91b7101465cf86d900a103164518d5d020d030600182c9240902fe66180e0816b000c3078245001600dc1da8883114623f42e6804705ba0954007821322d1) (ReplayFast.packedGroup 6 0x44f200cc0050017001c004800b235d0016002800700120144052807900de073c00c8e79013e35249c68ab70e0617f463d80b314aa18ec07640198012014403c87b100310016003801d103e00140588ab6800b00743d18bfb103e01040038009001600140108c2e803b0104003801d009600b4002c0090046001c02880050172227c37b80ad047233648328084803b0104003801d004e00b616d8ab6804f001c004800b0cd2352200ec0410f22001c6a48027003a043c0da83a5166e29740d94027800e002400c800b2521007602080090102008c17d80a500de02ac05a80271151002e01180510066002c57988a70d7e1bdc05e8383015a0f5200cc0090102008c0038051009a00f417d80a500f202ac05e80bb15e6426c26c852f044e0ab40a68047015e3a2c12e40078072006400e8039005a001c6fa907c803300e400c80be807300240288095005a4eba00ec007003900b6016804f000e00e46a4402d8012014401688a700e63f6400683031a15013e00480510046016c04a8239009e024405fc00709c9000e1a480028127024c00140bd83fe000a05dc20f000500be0a48002800b001401740b988fa000a05bc13b000502d619e8002816717b400140af8c46000a056c0db000502ae0fc8002815308f400140a7850a000a052c4330005028e234800280d301a400140a18632000a04ac095000501be0378002813b316c001409b81de000a048c41d0005023e66e800280eb01d4001408d8666000a045c221000501e603c8002811335fc00140878f52000a042c3230005020e57b8002810309a4001407d988a000a03dd3c3000501de6b8800280e7462c0014071950e000a036d135000501ae7a5800280cf395400140659a76000a031c3a90005017e066800280b7032c001405586a6000a029c34f0005014618b8002809f1034001404d880a000a024c1f5000501160f68002807f07cc001403d876a000a019c3ab000500b61d680028053220400140239106000a00ec0671a910066001888301961854056841d05564b22005c00303ca0b3a003c00300120c5c20283b7000e220405783c70d2a0d3c02f80bd00161b9407d8cdd089a005c234819f02661282005cab7000600242028317000e1a5414e8c3700322f7c01f8d2c800f000c0038009186e0a740058ab7003318240228d48801700fc6a440078006002461b8055005a000c0048405000e113448c817a800f000c0058009186e015401480190c7e2adc42b8609003a3d445e78b81178a48d45e480411a92355c36c8359000d00760018009186e015400585fd10ae182402688a303e205c405c4019956e000c00481ab186e015400583b70bfa215c30483ff009a0204a1a801911460c2c27f80b9029a078c0a88279214500660018405007a06ea005c0190092002c55b40198006002420283b70b61002e0018009186e101442b81ab1242013c64480e90a2900260018d490716002400c80230ada4a44005888103e61ea41198299034e05ac08780f9054e039c00e854728e6358200ec34b0005002e0118743156e00140018d490032008c948856d071601440198315001217f402381b3240a1834122802f003a02845978b41011a002c947922b14824ab44578215021d014601180191a9204fc1d281308067008c3a18ab71a92006401192910ada0e2c0709204804700cc6a4802300323094028800902e6034c00140518006352400c805b0067000c01182bf00662adc02880191a921824648894280a3006471c402380323524011805100ce2adc996894307462d3a028c0030046352400c805a804700646a480330072000c44180cb012a185401192cb0ba2174c7218d53077100e605b8ab68047000c0198d490032048402087631106032c30a92cb0ba2174c1dc863b098a0fbc06c8a531c0a50cc7878b228033000c00480191a9200e47a48453071624640e5837b0952128c0b38417156e17f405392051106008a01cc0190012352401c806d00a100e60418008803300e400c8742807300e400c8009014e2ada01cc0650011006600180190012352401c829f057e044c04384ae807300242eb80191a9200e40848053271a01ac0318175156d01ae001888300122464307868b1f3a0914054882a80c700243728d49072e0c3c5998111166d008e345882a8033008c00c84ae8047000c00483151a920e2c4508453049e17dc68e906d0589006605180099a920e2c01180090ada3094031801902e6000c18a807c80333524011800900c605cc6a48023001200646124067823e2eb2031c0031a92008c004856d00b7023c612400980b61d0c0018d490046016c948838b110600240f987a90466069c0cb80cd008e01d40c880f88013000c6a4802300b64a44004805d1ae64b8c549881d01ba12ba02ec11503f60e940fe405b80b635240118033016e3d1202dc0031a92008c01981210012133444182bf0196025430a914b2596390c2e9863b0772335c6a984c502fe1b643b14033800600cc11793ae80670d8c001403196a20e9c59a402380621d0c01880231a9200cc028c03f265a01165a78395170100fe4438b5080672adc01988570063000c0118d49071600c47a483151e9600fc1478061095e010e307824c807f008c6a480311e9203fc004838b007e12bc01b8102807f01648dd83a7048500c66a4838b0046)) (q (ReplayFast.packedGroup 5 0x240338001089a028c001813300261134047804d00a21bac76a80b70016024c83d88f30302414a005c6eb00a2013476a80b71f9a26e404440038012000422680a3011e01340028029000e0144025891700060344050805500fa3a5c0e0890b00fe0bcc64486b3004a1f3ca4840038002245c0258009089a028c04786e5000a00a4001815d03021f3c00a8017014e0f94141807500f9000e026802900a2129c64482f91dbe070402a805f1e85000600380010262000c08e860b00160004003813100060474002800d00520062000c005000e00240288d490716000c00080a91e92009c2b64001800635240028007001e0454087929100220004002802b005e2ada008c005000e15b4948875f00ae2ada000d28f004600041d28b40801f001c014800900ce00647a440039a920e2c002800700120144001800f002202a47a4856d005a0072008c0031a920e2c0028029000e002400d856d252200fc043806d00be004200dcd490b5e0014003800900ce3d2401084ae801f001400380090062019c007801b1e9100c61c580050052001c004856d007e01b426f845f1cb9003e004838b0052001c028804d00ce01940298f490136111c5798411043a003c87b8dff0381000e6a48005000e00240018f49007615b2013c009009a00a400388a500c601c4034807703ce33ca00ec05101c6013401488a500c6111c0388069013a00746798fd7008a4ac46c2828309420fa40c0801680472ed45db800117710086004806700c601c40138043003b0184024808c800700a401f875f00060ae43e7805f00f50066004804d000e186c034400f801200740268007013a018c2238411037e43dc1bf400da5d204fa005c09926ed001600280070262002c63b811c801700140038131001a0014003800b001241b402880a500f2197c059400d86de04fa005c0591a9100160038743000a001c0048021003200160058005000e002400691af00460144026803d014a01e4045805300ea136427f84c30aa6183c059400d800a228c0048051006645540068037001d00b600480230d71004e0099436804f001c0188d2d17bd0066003802c800b00640038005004e00b62b68d48804f001c0028009004350dc026821d1932027200ec44904fa028a002c0050033001c3a14005800a002e00384ae800b002400280190016001c0048013235d006644f805101721b94026803d014a00d4035808f017a1bec2968016800b001c002801900ba352200cc005000e002404f80211a91001600380050032009c8d78033114e0072013c0071806045c696401d8046001c00480511a920454947810f0106285c52f8ddb09ae) (ReplayFast.packedGroup 1 0xc00391af00020014014801f0011000e0048001000a001c001800f012e48fa001c007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2431688 : (runProg 6 (evenMask 217) (s2431688,get4 s2431688 0) p2431688).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h52 h58 h60 h64 h100 h105 h112 h125 h188
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2431688 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z2840,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z898,Z3749,Z898,Z898⟩,⟨Z1499,Z4151,Z1499,Z1499⟩,(R u60 Z2226 60)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 Z2981 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1051 u69 69),Z3913,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1615,(R u112 Z2409 112)⟩,⟨⟨Z545,Z3256,Z545,Z545⟩,⟨Z1213,Z3989,Z1213,Z1213⟩,Z1789,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u71 Z714 71),Z3505,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1370,(R Z4065 u100 100),Z1370,Z1370⟩,(R u71 Z2002 71),Z2738⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z2880 u52 52) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z947,Z3801,Z947,Z947⟩,Z1525,Z2297⟩,⟨⟨(R u65 Z402 65),(R u121 Z3038 121),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1091 70),Z3932,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1634,Z2434⟩,⟨⟨Z576,(R u112 Z3310 112),Z576,Z576⟩,⟨(R u121 Z1258 121),Z4011,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1860,Z2586⟩,⟨⟨(R u112 Z772 112),Z3568,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨(R u60 Z1391 60),Z4084,(R u60 Z1391 60),(R u60 Z1391 60)⟩,(R u57 Z2074 57),Z2762⟩⟩,⟨⟨⟨Z141,Z2901,Z141,Z141⟩,⟨Z982,Z3840,Z982,Z982⟩,Z1549,Z2336⟩,⟨⟨Z453,(R u57 Z3118 57),Z453,Z453⟩,⟨(R u7 Z1126 7),Z3951,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1685 65),(R u112 Z2477 112)⟩,⟨⟨Z619,Z3341,Z619,Z619⟩,⟨Z1307,Z4028,Z1307,Z1307⟩,Z1905,Z2626⟩,⟨⟨(R u65 Z824 65),Z3620,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1425 u124 124),(R Z4103 u100 100),(R Z1425 u124 124),(R Z1425 u124 124)⟩,(R Z2143 u58 58),Z2791⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z2925 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1004,Z3883,Z1004,Z1004⟩,Z1576,(R u112 Z2367 112)⟩,⟨⟨Z501,(R Z3207 u125 125),Z501,Z501⟩,⟨Z1181,Z3969,Z1181,Z1181⟩,(R Z1741 u100 100),(R u57 Z2502 57)⟩,⟨⟨(R u70 Z667 70),Z3415,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1345,Z4047,Z1345,Z1345⟩,(R u70 Z1951 70),(R (R Z2694 u100 100) u124 124)⟩,⟨⟨Z868,Z3696,Z868,Z868⟩,⟨Z1468,Z4123,Z1468,Z1468⟩,Z2193,Z2814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2845,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,Z3775,Z921,Z921⟩,⟨Z1510,Z4156,Z1510,Z1510⟩,(R u60 Z2237 60)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u60 (R u57 Z3000 57) 60),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1056 u69 69),Z3917,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1619,(R u112 Z2413 112)⟩,⟨⟨Z557,(R Z3260 u125 125),Z557,Z557⟩,⟨(R u57 Z1223 57),Z3993,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1797 u100 100),Z2568⟩,⟨⟨(R u71 Z723 71),Z3515,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1374,Z4070,Z1374,Z1374⟩,Z2011,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z2885 u52 52) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z951,Z3816,Z951,Z951⟩,Z1530,Z2306⟩,⟨⟨(R Z417 u105 105),(R Z3050 u124 124),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1099 70),Z3938,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1638,(R u112 Z2465 112)⟩,⟨⟨Z580,Z3319,Z580,Z580⟩,⟨Z1269,Z4015,Z1269,Z1269⟩,Z1880,Z2591⟩,⟨⟨(R u112 Z781 112),Z3575,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨Z1402,Z4089,Z1402,Z1402⟩,(R u57 Z2081 57),Z2771⟩⟩,⟨⟨⟨(R Z190 u100 100),Z2906,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z987,Z3866,Z987,Z987⟩,Z1562,Z2348⟩,⟨⟨Z460,Z3158,Z460,Z460⟩,⟨(R u71 Z1142 71),(R Z3955 u100 100),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1696,(R u112 Z2482 112)⟩,⟨⟨(R Z628 u69 69),Z3375,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1313,Z4033,Z1313,Z1313⟩,(R u6 Z1923 6),Z2638⟩,⟨⟨(R u65 Z832 65),Z3635,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1450,(R Z4108 u100 100),Z1450,Z1450⟩,Z2161,Z2796⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R u57 Z2929 57) u58 58),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1025 u5 5),Z3897,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1582,Z2372⟩,⟨⟨Z507,(R Z3232 u64 64),Z507,Z507⟩,⟨Z1190,Z3975,Z1190,Z1190⟩,(R Z1745 u100 100),(R u121 Z2516 121)⟩,⟨⟨(R u70 Z674 70),Z3441,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1350,(R Z4051 u100 100),Z1350,Z1350⟩,(R u7 Z1967 7),(R (R Z2699 u100 100) u124 124)⟩,⟨⟨Z876,Z3710,Z876,Z876⟩,⟨(R Z1478 u125 125),Z4128,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2202,Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2850,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z929,Z3782,Z929,Z929⟩,⟨Z1514,Z4161,Z1514,Z1514⟩,Z2253⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z3010 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1067 6),Z3922,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1624,(R u112 Z2418 112)⟩,⟨⟨Z563,(R u112 Z3293 112),Z563,Z563⟩,⟨(R u57 Z1234 57),Z3997,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1810,Z2577⟩,⟨⟨(R u71 Z730 71),Z3524,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u60 Z1379 60),Z4075,(R u60 Z1379 60),(R u60 Z1379 60)⟩,(R u112 Z2039 112),Z2753⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2889,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z959,Z3827,Z959,Z959⟩,Z1534,(R Z2324 u105 105)⟩,⟨⟨Z433,(R (R u60 (R (R Z3076 u52 52) u58 58) 60) u188 188),Z433,Z433⟩,⟨Z1105,Z3943,Z1105,Z1105⟩,(R u1 Z1647 1),(R u112 Z2469 112)⟩,⟨⟨(R Z602 u5 5),Z3325,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1283,Z4019,Z1283,Z1283⟩,Z1886,(R Z2615 u52 52)⟩,⟨⟨(R u1 Z795 1),Z3591,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1407,Z4093,Z1407,Z1407⟩,Z2119,Z2782⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2910,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z993,Z3875,Z993,Z993⟩,Z1566,(R u112 Z2358 112)⟩,⟨⟨Z469,(R Z3183 u58 58),Z469,Z469⟩,⟨(R u71 Z1150 71),Z3959,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1705,(R u112 Z2486 112)⟩,⟨⟨(R u6 Z638 6),Z3382,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1319,Z4037,Z1319,Z1319⟩,(R u70 Z1938 70),Z2643⟩,⟨⟨Z847,Z3653,Z847,Z847⟩,⟨Z1455,Z4113,Z1455,Z1455⟩,(R Z2166 u105 105),Z2802⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u121 Z2936 121),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1034,Z3902,Z1034,Z1034⟩,Z1586,Z2393⟩,⟨⟨Z516,Z3237,Z516,Z516⟩,⟨Z1196,Z3979,Z1196,Z1196⟩,Z1752,(R u121 Z2525 121)⟩,⟨⟨Z682,Z3469,Z682,Z682⟩,⟨Z1356,Z4056,Z1356,Z1356⟩,(R u7 Z1978 7),Z2713⟩,⟨⟨Z884,Z3718,Z884,Z884⟩,⟨Z1482,Z4134,Z1482,Z1482⟩,(R Z2217 u105 105),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2856,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z937,Z3787,Z937,Z937⟩,Z1519,Z2276⟩,⟨⟨(R u1 Z386 1),(R u57 Z3014 57),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1074 6),Z3928,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1628,Z2422⟩,⟨⟨Z569,(R u112 Z3300 112),Z569,Z569⟩,⟨(R u121 Z1251 121),Z4004,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1824 u52 52),Z2581⟩,⟨⟨(R Z761 u48 48),Z3551,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨Z1386,Z4079,Z1386,Z1386⟩,(R Z2060 u100 100),Z2758⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2895,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z976 u52 52),Z3833,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1544,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z443,(R u57 Z3111 57),Z443,Z443⟩,⟨(R u7 Z1118 7),Z3947,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1673 65),(R u112 Z2473 112)⟩,⟨⟨Z612,Z3333,Z612,Z612⟩,⟨(R Z1294 u58 58),Z4023,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1895,Z2620⟩,⟨⟨(R u1 Z808 1),Z3613,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1415,Z4098,Z1415,Z1415⟩,Z2132,Z2786⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u57 Z2921 57),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z999,Z3879,Z999,Z999⟩,Z1571,Z2362⟩,⟨⟨Z490,Z3202,Z490,Z490⟩,⟨(R u71 Z1156 71),Z3965,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1724,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z651 6),Z3388,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1323,Z4042,Z1323,Z1323⟩,(R u70 Z1946 70),Z2674⟩,⟨⟨Z858,Z3670,Z858,Z858⟩,⟨Z1460,Z4118,Z1460,Z1460⟩,Z2171,Z2806⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u121 Z2977 121),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1041,Z3908,Z1041,Z1041⟩,(R Z1609 u64 64),Z2398⟩,⟨⟨Z525,Z3245,Z525,Z525⟩,⟨Z1204,Z3983,Z1204,Z1204⟩,Z1768,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z695 7),Z3488,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1365,Z4061,Z1365,Z1365⟩,(R u71 Z1994 71),Z2730⟩,⟨⟨Z894,Z3733,Z894,Z894⟩,⟨Z1488,Z4139,Z1488,Z1488⟩,Z2221,Z2836⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2841,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z907,Z3756,Z907,Z907⟩,⟨Z1500,Z4152,Z1500,Z1500⟩,Z2227⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z2982 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1053 u69 69),Z3914,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1616,(R u112 Z2410 112)⟩,⟨⟨Z554,Z3257,Z554,Z554⟩,⟨Z1214,Z3990,Z1214,Z1214⟩,(R Z1794 u100 100),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u71 Z717 71),Z3509,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1371,Z4066,Z1371,Z1371⟩,(R u71 Z2003 71),Z2742⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z2881 u52 52) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z948,Z3803,Z948,Z948⟩,Z1526,Z2299⟩,⟨⟨(R u65 Z405 65),(R u121 Z3039 121),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),Z3935,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1635,(R u112 Z2462 112)⟩,⟨⟨Z577,(R Z3312 u124 124),Z577,Z577⟩,⟨(R u121 Z1260 121),Z4012,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1869,Z2588⟩,⟨⟨(R u112 Z775 112),Z3569,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨(R u60 Z1393 60),Z4085,(R u60 Z1393 60),(R u60 Z1393 60)⟩,(R u57 Z2076 57),Z2764⟩⟩,⟨⟨⟨Z161,Z2902,Z161,Z161⟩,⟨Z983,Z3841,Z983,Z983⟩,Z1550,Z2337⟩,⟨⟨Z454,(R u57 Z3122 57),Z454,Z454⟩,⟨(R u7 Z1127 7),Z3952,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1687 u105 105),(R u112 Z2478 112)⟩,⟨⟨Z622,Z3352,Z622,Z622⟩,⟨Z1309,Z4030,Z1309,Z1309⟩,(R u6 Z1914 6),Z2627⟩,⟨⟨(R u65 Z826 65),Z3627,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R Z1426 u124 124),(R Z4104 u100 100),(R Z1426 u124 124),(R Z1426 u124 124)⟩,Z2154,Z2792⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z2926 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1013,Z3884,Z1013,Z1013⟩,Z1578,(R u112 Z2368 112)⟩,⟨⟨Z503,(R Z3208 u125 125),Z503,Z503⟩,⟨Z1184,Z3970,Z1184,Z1184⟩,(R Z1742 u100 100),(R u57 Z2503 57)⟩,⟨⟨(R u70 Z668 70),Z3417,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1346,Z4048,Z1346,Z1346⟩,Z1952,(R Z2695 u124 124)⟩,⟨⟨Z872,Z3706,Z872,Z872⟩,⟨Z1471,Z4125,Z1471,Z1471⟩,Z2194,Z2815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2846,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z925,Z3776,Z925,Z925⟩,⟨Z1511,Z4157,Z1511,Z1511⟩,(R u60 Z2239 60)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u60 (R u57 Z3001 57) 60),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,Z3918,Z1057,Z1057⟩,Z1620,(R u112 Z2414 112)⟩,⟨⟨Z558,(R Z3261 u125 125),Z558,Z558⟩,⟨(R u57 Z1225 57),Z3994,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1800,Z2570⟩,⟨⟨(R u71 Z726 71),Z3517,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1375,Z4071,Z1375,Z1375⟩,Z2023,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2886,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z952,Z3817,Z952,Z952⟩,Z1531,Z2311⟩,⟨⟨Z421,(R (R (R u60 (R (R Z3073 u52 52) u58 58) 60) u64 64) u188 188),Z421,Z421⟩,⟨(R u70 Z1100 70),Z3939,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1639,(R u112 Z2466 112)⟩,⟨⟨Z587,Z3320,Z587,Z587⟩,⟨Z1274,Z4016,Z1274,Z1274⟩,Z1881,Z2592⟩,⟨⟨(R u112 Z784 112),Z3577,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨Z1403,(R Z4090 u100 100),Z1403,Z1403⟩,(R u57 Z2083 57),Z2776⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2907,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z989,Z3868,Z989,Z989⟩,Z1563,(R Z2351 u48 48)⟩,⟨⟨Z463,(R (R Z3179 u58 58) u64 64),Z463,Z463⟩,⟨(R u71 Z1144 71),(R Z3956 u100 100),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1699,(R u112 Z2483 112)⟩,⟨⟨(R Z630 u69 69),Z3376,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1316,Z4034,Z1316,Z1316⟩,(R u6 Z1924 6),Z2639⟩,⟨⟨(R u65 Z835 65),Z3642,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1451,(R Z4109 u100 100),Z1451,Z1451⟩,Z2162,Z2797⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u121 Z2930 121),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1027 u5 5),Z3898,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1583,Z2374⟩,⟨⟨Z510,(R Z3233 u64 64),Z510,Z510⟩,⟨Z1191,Z3976,Z1191,Z1191⟩,Z1746,(R u121 Z2519 121)⟩,⟨⟨(R u70 Z676 70),Z3443,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1353,Z4052,Z1353,Z1353⟩,(R u7 Z1968 7),Z2700⟩,⟨⟨Z878,Z3712,Z878,Z878⟩,⟨(R Z1479 u125 125),Z4130,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2203,Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2853,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z931,Z3783,Z931,Z931⟩,⟨Z1516,Z4163,Z1516,Z1516⟩,(R u112 Z2256 112)⟩,⟨⟨Z368,(R u57 Z3011 57),Z368,Z368⟩,⟨(R u6 Z1069 6),Z3925,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1625,Z2419⟩,⟨⟨Z564,Z3294,Z564,Z564⟩,⟨(R u57 Z1235 57),Z4001,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1820 u52 52),Z2578⟩,⟨⟨(R u71 Z732 71),Z3545,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u60 Z1382 60),Z4076,(R u60 Z1382 60),(R u60 Z1382 60)⟩,Z2040,Z2754⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2890,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z962,Z3828,Z962,Z962⟩,Z1535,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z437,(R (R (R u60 (R (R Z3078 u52 52) u58 58) 60) u64 64) u188 188),Z437,Z437⟩,⟨Z1110,Z3944,Z1110,Z1110⟩,(R u1 Z1653 1),(R u112 Z2470 112)⟩,⟨⟨Z607,Z3327,Z607,Z607⟩,⟨(R Z1291 u58 58),(R Z4020 u100 100),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1889,(R Z2616 u52 52)⟩,⟨⟨(R u1 Z798 1),Z3593,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1409,Z4095,Z1409,Z1409⟩,Z2124,Z2783⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2911,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z995,Z3876,Z995,Z995⟩,Z1567,(R u112 Z2359 112)⟩,⟨⟨Z471,Z3198,Z471,Z471⟩,⟨(R u71 Z1152 71),Z3960,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1707,(R u112 Z2487 112)⟩,⟨⟨(R u6 Z642 6),Z3384,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1320,Z4038,Z1320,Z1320⟩,(R u70 Z1940 70),Z2644⟩,⟨⟨Z849,Z3656,Z849,Z849⟩,⟨Z1456,Z4114,Z1456,Z1456⟩,(R Z2167 u105 105),Z2803⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u121 Z2938 121),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1035,Z3904,Z1035,Z1035⟩,Z1587,Z2394⟩,⟨⟨Z519,Z3242,Z519,Z519⟩,⟨Z1198,Z3980,Z1198,Z1198⟩,Z1754,(R u121 Z2528 121)⟩,⟨⟨Z686,Z3470,Z686,Z686⟩,⟨Z1357,Z4057,Z1357,Z1357⟩,(R u71 Z1988 71),Z2721⟩,⟨⟨Z886,Z3719,Z886,Z886⟩,⟨Z1485,Z4135,Z1485,Z1485⟩,(R Z2218 u105 105),Z2833⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2857,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z939,Z3789,Z939,Z939⟩,Z1520,Z2278⟩,⟨⟨Z391,(R u57 Z3015 57),Z391,Z391⟩,⟨(R u6 Z1076 6),Z3929,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1629,Z2424⟩,⟨⟨Z572,(R u112 Z3304 112),Z572,Z572⟩,⟨(R u121 Z1252 121),Z4005,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1825 u52 52),Z2582⟩,⟨⟨Z768,Z3563,Z768,Z768⟩,⟨(R u60 Z1388 60),Z4080,(R u60 Z1388 60),(R u60 Z1388 60)⟩,(R u57 Z2067 57),Z2759⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2896,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z978,Z3835,Z978,Z978⟩,Z1545,Z2329⟩,⟨⟨Z448,(R u57 Z3112 57),Z448,Z448⟩,⟨(R u7 Z1120 7),Z3948,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1676 65),(R u112 Z2474 112)⟩,⟨⟨Z613,Z3335,Z613,Z613⟩,⟨Z1301,Z4025,Z1301,Z1301⟩,(R Z1900 u69 69),Z2621⟩,⟨⟨(R u1 Z811 1),Z3615,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1418,Z4100,Z1418,Z1418⟩,(R Z2138 u58 58),Z2787⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u57 Z2922 57),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1001,Z3880,Z1001,Z1001⟩,Z1572,Z2363⟩,⟨⟨Z493,Z3203,Z493,Z493⟩,⟨Z1158,Z3966,Z1158,Z1158⟩,Z1725,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z653 6),Z3390,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1327,Z4043,Z1327,Z1327⟩,(R u70 Z1947 70),Z2677⟩,⟨⟨Z860,Z3689,Z860,Z860⟩,⟨Z1462,Z4119,Z1462,Z1462⟩,Z2175,Z2807⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u121 Z2978 121),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1043,Z3909,Z1043,Z1043⟩,(R Z1610 u64 64),Z2399⟩,⟨⟨Z526,Z3246,Z526,Z526⟩,⟨Z1207,Z3984,Z1207,Z1207⟩,Z1783,Z2537⟩,⟨⟨(R u7 Z700 7),Z3491,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1366,Z4062,Z1366,Z1366⟩,(R u71 Z1997 71),Z2732⟩,⟨⟨Z895,Z3735,Z895,Z895⟩,⟨Z1490,Z4147,Z1490,Z1490⟩,(R Z2222 u105 105),Z2837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2843,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z913,Z3757,Z913,Z913⟩,⟨Z1508,Z4153,Z1508,Z1508⟩,(R u60 Z2231 60)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z2998 u124 124),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1054 u69 69),(R Z3915 u100 100),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1617,(R u112 Z2411 112)⟩,⟨⟨Z555,(R Z3258 u125 125),Z555,Z555⟩,⟨Z1216,(R Z3991 u100 100),Z1216,Z1216⟩,(R Z1795 u100 100),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u71 Z720 71),Z3510,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1372,Z4067,Z1372,Z1372⟩,(R u71 Z2004 71),Z2745⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2883 u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z949,Z3805,Z949,Z949⟩,Z1528,Z2302⟩,⟨⟨(R u65 Z408 65),(R u121 Z3040 121),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1095 70),Z3936,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1636,(R u112 Z2463 112)⟩,⟨⟨Z578,Z3317,Z578,Z578⟩,⟨(R u121 Z1261 121),Z4013,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1874 u5 5),Z2589⟩,⟨⟨Z777,Z3570,Z777,Z777⟩,⟨(R u60 Z1394 60),Z4086,(R u60 Z1394 60),(R u60 Z1394 60)⟩,(R u57 Z2078 57),Z2768⟩⟩,⟨⟨⟨Z162,Z2903,Z162,Z162⟩,⟨Z984,Z3854,Z984,Z984⟩,Z1558,Z2339⟩,⟨⟨Z457,(R u57 Z3123 57),Z457,Z457⟩,⟨(R u7 Z1129 7),Z3953,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1693,(R u112 Z2480 112)⟩,⟨⟨Z625,Z3372,Z625,Z625⟩,⟨Z1310,Z4031,Z1310,Z1310⟩,(R u6 Z1918 6),Z2629⟩,⟨⟨(R u65 Z828 65),Z3629,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R Z1427 u124 124),(R Z4106 u100 100),(R Z1427 u124 124),(R Z1427 u124 124)⟩,Z2156,Z2793⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u57 Z2927 57),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1019,Z3886,Z1019,Z1019⟩,Z1579,(R u112 Z2369 112)⟩,⟨⟨Z504,(R Z3209 u125 125),Z504,Z504⟩,⟨Z1187,Z3971,Z1187,Z1187⟩,(R Z1743 u100 100),(R u57 Z2505 57)⟩,⟨⟨(R u70 Z670 70),Z3425,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1347,Z4049,Z1347,Z1347⟩,Z1958,(R (R Z2697 u100 100) u124 124)⟩,⟨⟨Z873,Z3707,Z873,Z873⟩,⟨(R Z1476 u125 125),Z4126,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2196,Z2817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2847,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,Z3778,Z926,Z926⟩,⟨Z1512,Z4158,Z1512,Z1512⟩,(R u60 Z2243 60)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u60 (R u57 Z3002 57) 60),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1063 6),Z3919,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1621,(R u112 Z2415 112)⟩,⟨⟨Z560,(R Z3263 u125 125),Z560,Z560⟩,⟨(R u57 Z1226 57),Z3995,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1801,Z2571⟩,⟨⟨(R u71 Z727 71),Z3519,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1376,Z4072,Z1376,Z1376⟩,(R Z2033 u48 48),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2887,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z953,Z3823,Z953,Z953⟩,Z1532,Z2317⟩,⟨⟨Z427,(R (R (R u60 (R (R Z3074 u52 52) u58 58) 60) u64 64) u188 188),Z427,Z427⟩,⟨(R u70 Z1102 70),Z3941,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1640,(R u112 Z2467 112)⟩,⟨⟨Z590,Z3321,Z590,Z590⟩,⟨Z1277,Z4017,Z1277,Z1277⟩,Z1883,Z2593⟩,⟨⟨Z786,Z3579,Z786,Z786⟩,⟨Z1404,Z4091,Z1404,Z1404⟩,Z2086,Z2780⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2908,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z990,Z3873,Z990,Z990⟩,Z1564,(R u112 Z2356 112)⟩,⟨⟨Z466,(R (R Z3180 u58 58) u64 64),Z466,Z466⟩,⟨(R u71 Z1146 71),Z3957,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1701,(R u112 Z2484 112)⟩,⟨⟨(R Z632 u69 69),Z3378,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1317,Z4035,Z1317,Z1317⟩,(R u6 Z1925 6),Z2641⟩,⟨⟨Z840,Z3644,Z840,Z840⟩,⟨Z1453,(R Z4111 u100 100),Z1453,Z1453⟩,(R Z2164 u105 105),Z2800⟩⟩,⟨⟨⟨(R u7 Z293 7),(R u121 Z2932 121),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1031,Z3899,Z1031,Z1031⟩,Z1584,Z2380⟩,⟨⟨Z512,(R Z3234 u64 64),Z512,Z512⟩,⟨Z1193,Z3977,Z1193,Z1193⟩,Z1748,(R u121 Z2522 121)⟩,⟨⟨(R u70 Z677 70),Z3445,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1354,Z4053,Z1354,Z1354⟩,(R u7 Z1971 7),Z2703⟩,⟨⟨Z880,Z3713,Z880,Z880⟩,⟨(R Z1480 u125 125),Z4131,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2205,Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,Z3784,Z933,Z933⟩,⟨Z1517,Z4164,Z1517,Z1517⟩,(R u112 Z2262 112)⟩,⟨⟨(R u1 Z373 1),(R u57 Z3012 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1071 6),Z3926,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1626,Z2420⟩,⟨⟨Z565,(R u112 Z3298 112),Z565,Z565⟩,⟨(R u121 Z1246 121),Z4002,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1822 u52 52),Z2579⟩,⟨⟨Z735,Z3546,Z735,Z735⟩,⟨(R u60 Z1384 60),Z4077,(R u60 Z1384 60),(R u60 Z1384 60)⟩,(R u112 Z2045 112),Z2755⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2891,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z965,Z3829,Z965,Z965⟩,Z1538,(R Z2326 u125 125)⟩,⟨⟨Z440,(R u57 Z3106 57),Z440,Z440⟩,⟨(R u7 Z1113 7),Z3945,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1661,(R u112 Z2471 112)⟩,⟨⟨Z609,Z3328,Z609,Z609⟩,⟨(R Z1292 u58 58),Z4021,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1890,(R Z2618 u52 52)⟩,⟨⟨(R u1 Z802 1),Z3596,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1412,Z4096,Z1412,Z1412⟩,Z2128,Z2784⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u57 Z2919 57),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z996,Z3877,Z996,Z996⟩,Z1569,Z2360⟩,⟨⟨Z472,Z3199,Z472,Z472⟩,⟨(R u71 Z1153 71),Z3961,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1710,Z2488⟩,⟨⟨(R u6 Z644 6),Z3385,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1321,Z4039,Z1321,Z1321⟩,(R u70 Z1941 70),Z2645⟩,⟨⟨Z854,Z3658,Z854,Z854⟩,⟨Z1457,Z4116,Z1457,Z1457⟩,(R Z2168 u105 105),Z2804⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u121 Z2943 121),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1037,Z3906,Z1037,Z1037⟩,Z1589,Z2395⟩,⟨⟨Z521,Z3243,Z521,Z521⟩,⟨Z1200,Z3981,Z1200,Z1200⟩,Z1760,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z688 7),Z3472,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1359,Z4058,Z1359,Z1359⟩,(R u71 Z1991 71),Z2722⟩,⟨⟨Z889,Z3721,Z889,Z889⟩,⟨Z1486,Z4136,Z1486,Z1486⟩,(R Z2219 u105 105),Z2834⟩⟩⟩,⟨⟨⟨⟨Z35,Z2858,Z35,Z35⟩,⟨Z942,Z3791,Z942,Z942⟩,Z1522,Z2283⟩,⟨⟨(R u65 Z396 65),(R u121 Z3036 121),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1086 70),Z3930,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1632,Z2425⟩,⟨⟨Z574,Z3305,Z574,Z574⟩,⟨(R u121 Z1255 121),Z4006,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1852,Z2583⟩,⟨⟨(R u112 Z769 112),Z3564,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1389,Z4081,Z1389,Z1389⟩,(R u57 Z2070 57),Z2760⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2897,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z980,Z3837,Z980,Z980⟩,Z1546,Z2334⟩,⟨⟨Z450,(R u57 Z3116 57),Z450,Z450⟩,⟨(R u7 Z1122 7),Z3949,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1679 65),(R u112 Z2475 112)⟩,⟨⟨Z616,Z3337,Z616,Z616⟩,⟨Z1303,Z4026,Z1303,Z1303⟩,(R Z1901 u69 69),Z2623⟩,⟨⟨Z814,Z3616,Z814,Z814⟩,⟨(R Z1423 u124 124),Z4101,(R Z1423 u124 124),(R Z1423 u124 124)⟩,(R Z2140 u58 58),Z2788⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z2923 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1002,Z3881,Z1002,Z1002⟩,Z1573,Z2365⟩,⟨⟨Z495,(R Z3205 u125 125),Z495,Z495⟩,⟨Z1163,Z3967,Z1163,Z1163⟩,Z1727,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z661 70),Z3408,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1330,Z4044,Z1330,Z1330⟩,(R u70 Z1949 70),Z2680⟩,⟨⟨Z863,Z3690,Z863,Z863⟩,⟨Z1465,Z4121,Z1465,Z1465⟩,Z2179,Z2808⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u121 Z2979 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1045,Z3910,Z1045,Z1045⟩,(R Z1613 u64 64),Z2401⟩,⟨⟨Z527,Z3247,Z527,Z527⟩,⟨Z1210,Z3985,Z1210,Z1210⟩,Z1784,Z2541⟩,⟨⟨(R u7 Z701 7),Z3495,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1367,Z4063,Z1367,Z1367⟩,(R u71 Z1999 71),Z2733⟩,⟨⟨Z896,Z3742,Z896,Z896⟩,⟨Z1491,Z4148,Z1491,Z1491⟩,Z2223,Z2838⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2844,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z919,Z3763,Z919,Z919⟩,⟨Z1509,Z4154,Z1509,Z1509⟩,(R u60 Z2233 60)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2999,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1055 u69 69),(R Z3916 u100 100),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1618,(R u112 Z2412 112)⟩,⟨⟨Z556,(R Z3259 u125 125),Z556,Z556⟩,⟨(R u57 Z1220 57),(R Z3992 u100 100),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1796 u100 100),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u71 Z721 71),Z3512,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1373,Z4068,Z1373,Z1373⟩,Z2005,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z2884 u52 52) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z950,Z3806,Z950,Z950⟩,Z1529,Z2304⟩,⟨⟨(R u65 Z411 65),(R u121 Z3041 121),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1097 70),Z3937,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1637,(R u112 Z2464 112)⟩,⟨⟨Z579,Z3318,Z579,Z579⟩,⟨Z1263,Z4014,Z1263,Z1263⟩,Z1879,Z2590⟩,⟨⟨(R u112 Z778 112),Z3574,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨(R u60 Z1395 60),Z4088,(R u60 Z1395 60),(R u60 Z1395 60)⟩,(R u57 Z2080 57),Z2770⟩⟩,⟨⟨⟨(R Z189 u100 100),Z2904,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z986,Z3861,Z986,Z986⟩,Z1561,Z2346⟩,⟨⟨Z459,(R u57 Z3124 57),Z459,Z459⟩,⟨(R u71 Z1139 71),Z3954,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1695,(R u112 Z2481 112)⟩,⟨⟨(R Z627 u69 69),Z3373,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1312,Z4032,Z1312,Z1312⟩,(R u6 Z1920 6),Z2630⟩,⟨⟨(R u65 Z830 65),Z3633,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1428,(R Z4107 u100 100),Z1428,Z1428⟩,Z2158,Z2794⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u57 Z2928 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1022,Z3896,Z1022,Z1022⟩,Z1581,(R u112 Z2371 112)⟩,⟨⟨Z506,Z3211,Z506,Z506⟩,⟨Z1189,Z3972,Z1189,Z1189⟩,Z1744,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z673 70),Z3427,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1348,Z4050,Z1348,Z1348⟩,(R u7 Z1965 7),(R (R Z2698 u100 100) u124 124)⟩,⟨⟨Z875,Z3708,Z875,Z875⟩,⟨(R Z1477 u125 125),Z4127,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2201,Z2818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2849,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,Z3780,Z928,Z928⟩,⟨Z1513,Z4160,Z1513,Z1513⟩,(R u112 Z2250 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u60 (R u57 Z3003 57) 60),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1065 6),Z3920,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1623,(R u112 Z2416 112)⟩,⟨⟨Z562,Z3292,Z562,Z562⟩,⟨(R u57 Z1229 57),Z3996,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1804,Z2573⟩,⟨⟨(R u71 Z729 71),Z3521,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1377,Z4073,Z1377,Z1377⟩,(R Z2035 u48 48),(R Z2752 u125 125)⟩⟩,⟨⟨⟨Z88,Z2888,Z88,Z88⟩,⟨Z956,Z3826,Z956,Z956⟩,Z1533,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z431,(R (R (R u60 (R Z3075 u58 58) 60) u64 64) u188 188),Z431,Z431⟩,⟨(R u70 Z1103 70),Z3942,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1644 1),(R u112 Z2468 112)⟩,⟨⟨Z599,Z3323,Z599,Z599⟩,⟨Z1280,Z4018,Z1280,Z1280⟩,Z1884,Z2594⟩,⟨⟨Z792,Z3589,Z792,Z792⟩,⟨Z1406,Z4092,Z1406,Z1406⟩,Z2117,Z2781⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2909,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z992,Z3874,Z992,Z992⟩,Z1565,(R u112 Z2357 112)⟩,⟨⟨Z468,(R (R Z3181 u58 58) u64 64),Z468,Z468⟩,⟨(R u71 Z1148 71),Z3958,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1704,(R u112 Z2485 112)⟩,⟨⟨Z633,Z3380,Z633,Z633⟩,⟨Z1318,(R Z4036 u100 100),Z1318,Z1318⟩,(R u70 Z1935 70),Z2642⟩,⟨⟨Z845,Z3652,Z845,Z845⟩,⟨Z1454,(R Z4112 u100 100),Z1454,Z1454⟩,(R Z2165 u105 105),Z2801⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u121 Z2934 121),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1032,Z3901,Z1032,Z1032⟩,Z1585,Z2382⟩,⟨⟨Z513,(R Z3236 u64 64),Z513,Z513⟩,⟨Z1194,Z3978,Z1194,Z1194⟩,Z1749,(R u121 Z2523 121)⟩,⟨⟨(R u70 Z679 70),Z3446,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1355,Z4054,Z1355,Z1355⟩,(R u7 Z1976 7),Z2707⟩,⟨⟨Z882,Z3716,Z882,Z882⟩,⟨Z1481,Z4133,Z1481,Z1481⟩,Z2214,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2855,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,Z3786,Z935,Z935⟩,⟨Z1518,Z4167,Z1518,Z1518⟩,(R (R Z2273 u100 100) u124 124)⟩,⟨⟨(R u1 Z377 1),(R u57 Z3013 57),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1073 6),Z3927,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1627,Z2421⟩,⟨⟨Z566,Z3299,Z566,Z566⟩,⟨(R u121 Z1249 121),Z4003,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1823 u52 52),Z2580⟩,⟨⟨Z739,Z3550,Z739,Z739⟩,⟨(R u60 Z1385 60),(R Z4078 u100 100),(R u60 Z1385 60),(R u60 Z1385 60)⟩,(R u112 Z2051 112),Z2756⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2892,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z975 u52 52),Z3830,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1541,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z442,(R u57 Z3110 57),Z442,Z442⟩,⟨(R u7 Z1116 7),Z3946,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1670 65),(R u112 Z2472 112)⟩,⟨⟨Z610,Z3331,Z610,Z610⟩,⟨(R Z1293 u58 58),Z4022,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1892,(R Z2619 u52 52)⟩,⟨⟨(R u1 Z804 1),Z3606,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1413,Z4097,Z1413,Z1413⟩,Z2130,Z2785⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z2920 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z998,Z3878,Z998,Z998⟩,Z1570,Z2361⟩,⟨⟨Z474,Z3201,Z474,Z474⟩,⟨(R u71 Z1155 71),Z3962,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1715,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z648 6),Z3386,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1322,Z4041,Z1322,Z1322⟩,(R u70 Z1944 70),Z2646⟩,⟨⟨Z856,Z3661,Z856,Z856⟩,⟨Z1459,Z4117,Z1459,Z1459⟩,Z2169,Z2805⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1039,Z3907,Z1039,Z1039⟩,Z1598,Z2396⟩,⟨⟨Z522,Z3244,Z522,Z522⟩,⟨Z1202,Z3982,Z1202,Z1202⟩,Z1763,(R u121 Z2531 121)⟩,⟨⟨(R u7 Z694 7),Z3486,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1360,Z4059,Z1360,Z1360⟩,(R u71 Z1993 71),Z2729⟩,⟨⟨Z892,Z3722,Z892,Z892⟩,⟨Z1487,Z4138,Z1487,Z1487⟩,(R Z2220 u105 105),Z2835⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2859,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z945,Z3792,Z945,Z945⟩,Z1523,Z2289⟩,⟨⟨(R u65 Z399 65),(R u121 Z3037 121),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1089 70),Z3931,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1633,Z2427⟩,⟨⟨Z575,(R u112 Z3306 112),Z575,Z575⟩,⟨(R u121 Z1257 121),Z4007,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1854,Z2585⟩,⟨⟨Z771,Z3566,Z771,Z771⟩,⟨(R u60 Z1390 60),Z4083,(R u60 Z1390 60),(R u60 Z1390 60)⟩,(R u57 Z2072 57),Z2761⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2898,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z981,Z3839,Z981,Z981⟩,Z1547,Z2335⟩,⟨⟨Z451,(R u57 Z3117 57),Z451,Z451⟩,⟨(R u7 Z1124 7),Z3950,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1682 65),(R u112 Z2476 112)⟩,⟨⟨Z618,Z3339,Z618,Z618⟩,⟨Z1306,Z4027,Z1306,Z1306⟩,(R Z1902 u69 69),Z2625⟩,⟨⟨(R u65 Z821 65),Z3619,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1424 u124 124),(R Z4102 u100 100),(R Z1424 u124 124),(R Z1424 u124 124)⟩,(R Z2141 u58 58),Z2790⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z2924 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1003,Z3882,Z1003,Z1003⟩,Z1575,(R u112 Z2366 112)⟩,⟨⟨Z499,(R Z3206 u125 125),Z499,Z499⟩,⟨Z1172,Z3968,Z1172,Z1172⟩,Z1736,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z664 70),Z3412,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1344,Z4046,Z1344,Z1344⟩,(R u70 Z1950 70),Z2686⟩,⟨⟨Z866,Z3691,Z866,Z866⟩,⟨Z1466,Z4122,Z1466,Z1466⟩,Z2191,Z2811⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u121 Z2980 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1048,Z3912,Z1048,Z1048⟩,Z1614,(R Z2404 u48 48)⟩,⟨⟨Z540,Z3255,Z540,Z540⟩,⟨Z1212,Z3986,Z1212,Z1212⟩,Z1786,Z2548⟩,⟨⟨(R u7 Z706 7),Z3501,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1369,Z4064,Z1369,Z1369⟩,(R u71 Z2000 71),Z2736⟩,⟨⟨Z897,Z3746,Z897,Z897⟩,⟨Z1494,Z4149,Z1494,Z1494⟩,Z2225,Z2839⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2431688 ok2431688)
