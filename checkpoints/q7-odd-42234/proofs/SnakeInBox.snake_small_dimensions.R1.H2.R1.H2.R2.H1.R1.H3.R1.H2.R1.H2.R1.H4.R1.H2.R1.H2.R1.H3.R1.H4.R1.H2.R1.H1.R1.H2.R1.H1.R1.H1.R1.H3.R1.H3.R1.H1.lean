import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2314365 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424537) (lf 155653) (lf 155653)) (node (lf 169328817618964) (lf 16107044904) (lf 169328817618964) (lf 169328817618964)) (lf 12544200348022960848916) (lf 16980484331)) (node (node (lf 1677893651) (lf 3342661) (lf 1677893651) (lf 1677893651)) (node (lf 4228341791) (lf 136355548954736) (lf 4228341791) (lf 4228341791)) (lf 51133398212635) (lf 141303419363565)) (node (node (lf 10404369013426501148690) (lf 3195245) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 98531217821735768159698950) (lf 8523604055) (lf 9187586568371679461560)) (node (node (lf 88521156264080) (lf 1187847) (lf 88521156264080) (lf 88521156264080)) (lf 14027432133) (lf 1108016365787996358) (lf 141304358756543))) (node (node (node (lf 10201727113) (lf 3375401) (lf 10201727113) (lf 10201727113)) (node (lf 135252682399894) (lf 116560715481146) (lf 135252682399894) (lf 135252682399894)) (lf 9002984002601856041108) (lf 69826572574799)) (node (node (lf 47830433718291) (lf 3440973) (lf 47830433718291) (lf 47830433718291)) (lf 105015911309471) (lf 121510733373595) (lf 811091)) (node (node (lf 4093878293) (lf 3424627) (lf 4093878293) (lf 4093878293)) (lf 12101532530700077023300) (lf 140202699612319) (lf 16980599019)) (node (node (lf 58827831877675) (lf 10201735192) (lf 58827831877675) (lf 58827831877675)) (lf 7449731143) (lf 16712016103) (lf 141304291885304))) (node (node (node (lf 385031) (lf 3309873) (lf 385031) (lf 385031)) (node (lf 94905178124557991190806554) (lf 138551887888456) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 135804653084887) (lf 140203907735783)) (node (node (lf 117658348617879) (lf 3490135) (lf 117658348617879) (lf 117658348617879)) (lf 175926021586976) (lf 51133398294605) (lf 2007253)) (node (node (lf 2214846491) (lf 3342715) (lf 2214846491) (lf 2214846491)) (lf 8560262138234951729288) (lf 1585318752055590944) (lf 14020088513050138345532)) (node (node (lf 3154468903) (lf 15436226662) (lf 3154468903) (lf 3154468903)) (lf 7583965263) (lf 67627280850987) (lf 3514795))) (node (node (node (lf 401425) (lf 3522875) (lf 401425) (lf 401425)) (node (lf 68723570860077) (lf 139652339056726) (lf 68723570860077) (lf 68723570860077)) (lf 119311441764505) (lf 9372026984762097385646)) (node (node (lf 101715094446217) (lf 3539297) (lf 101715094446217) (lf 101715094446217)) (lf 117111747322053) (lf 139103053766861) (lf 25233924200)) (node (node (lf 12819095707) (lf 139269) (lf 12819095707) (lf 12819095707)) (lf 1679437) (lf 61029808365639) (lf 2089087)) (node (node (lf 7583703087) (lf 117657945423896) (lf 7583703087) (lf 7583703087)) (lf 6107619411) (lf 137454793089226) (lf 3260687)))) (node (node (node (node (lf 73733) (lf 3162395) (lf 73733) (lf 73733)) (node (lf 1499191) (lf 102266795671606) (lf 1499191) (lf 1499191)) (lf 121510330785989) (lf 16175177933)) (node (node (lf 5704425491) (lf 3342663) (lf 5704425491) (lf 5704425491)) (node (lf 8523341879) (lf 139654620758136) (lf 8523341879) (lf 8523341879)) (lf 104576584825608357357961290) (lf 141303419347153)) (node (node (lf 120409073901723) (lf 3285391) (lf 120409073901723) (lf 120409073901723)) (lf 127008023109831) (lf 52232909938767) (lf 8523849851)) (node (node (lf 56628540203047) (lf 12482723847) (lf 56628540203047) (lf 56628540203047)) (lf 15906480325) (lf 62129454243913) (lf 140204310388959))) (node (node (node (lf 630801) (lf 3506473) (lf 630801) (lf 630801)) (node (lf 136351858475160) (lf 128655343566906) (lf 136351858475160) (lf 136351858475160)) (lf 52232641470535) (lf 61030076833839)) (node (node (lf 30238650327059) (lf 3342673) (lf 30238650327059) (lf 30238650327059)) (lf 140200551833775) (lf 120410684874907) (lf 2023669)) (node (node (lf 10805813403) (lf 3252619) (lf 10805813403) (lf 10805813403)) (lf 12101532530700077006856) (lf 1004422578034032798) (lf 17114816731)) (node (node (lf 3288703019) (lf 12215001142) (lf 3288703019) (lf 3288703019)) (lf 14027448519) (lf 136904835915977) (lf 3162371))) (node (node (node (lf 647215) (lf 3473717) (lf 647215) (lf 647215)) (node (lf 1126004373065261210) (lf 126458065109076) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 118211661586583) (lf 140203907735727)) (node (node (lf 1253401) (lf 3440987) (lf 1253401) (lf 1253401)) (lf 5570601027) (lf 68725718605853) (lf 16712130743)) (node (node (lf 2080595991) (lf 3441021) (lf 2080595991) (lf 2080595991)) (lf 58829979623499) (lf 6913024067) (lf 141304224768221)) (node (node (lf 7449468967) (lf 16107315312) (lf 7449468967) (lf 7449468967)) (lf 7583965257) (lf 109412288176133265261609034) (lf 3211529))) (node (node (node (lf 1450129) (lf 3350935) (lf 1450129) (lf 1450129)) (node (lf 1024061) (lf 136354072559706) (lf 1024061) (lf 1024061)) (lf 136903762026697) (lf 62129856946257)) (node (node (lf 7969714099905612644488) (lf 3424615) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 116561924391109) (lf 1135028616763703500) (lf 141303956299993)) (node (node (lf 14966841503) (lf 12214255621) (lf 14966841503) (lf 14966841503)) (lf 7315497035) (lf 13208364209916567371846) (lf 1720444884832075838)) (node (node (lf 7583703081) (lf 131951596797976) (lf 7583703081) (lf 7583703081)) (lf 6107586579) (lf 62129722712141) (lf 3522835)))) (node (node (node (node (lf 188423) (lf 3391773) (lf 188423) (lf 188423)) (node (lf 1396146124410372118) (lf 119858981978166) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 134705007239381) (lf 1957999)) (node (node (lf 5704491029) (lf 3457353) (lf 5704491029) (lf 5704491029)) (lf 34638576148511) (lf 104576584816600607743361050) (lf 9445818464107210014896)) (node (node (lf 1286173) (lf 3408241) (lf 1286173) (lf 1286173)) (lf 1646665) (lf 69825364451359) (lf 8523833451)) (node (node (lf 26940786663433) (lf 14630469639) (lf 26940786663433) (lf 26940786663433)) (lf 5436465227) (lf 57731273269289) (lf 9445881521099733975230))) (node (node (node (lf 9887797121271134814212) (lf 3260715) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 34638710399003) (lf 139650460008506) (lf 34638710399003) (lf 34638710399003)) (lf 12617996332616565440534) (lf 69826438291503)) (node (node (lf 84022336846697872777953286) (lf 3424597) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1144019320927797406) (lf 9224371956933029609626) (lf 2023635)) (node (node (lf 10805813397) (lf 3449251) (lf 10805813397) (lf 10805813397)) (lf 128107668906183) (lf 9371950412022486253726) (lf 16846119099)) (node (node (lf 7315267629) (lf 13422960712) (lf 7315267629) (lf 7315267629)) (lf 14966972619) (lf 136905372803273) (lf 3227907))) (node (node (node (lf 1695889) (lf 3408183) (lf 1695889) (lf 1695889)) (node (lf 1548349) (lf 138552693194836) (lf 1548349) (lf 1548349)) (lf 9076798002144061571270) (lf 140203773485263)) (node (node (lf 1261021641035644936) (lf 3318163) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 6644359235) (lf 8389369933) (lf 16577781975)) (node (node (lf 6375596055) (lf 3359103) (lf 6375596055) (lf 6375596055)) (lf 12175256455500821782594) (lf 1941737) (lf 141304224522429)) (node (node (lf 16040468655) (lf 16912621692) (lf 16040468655) (lf 16040468655)) (lf 941365585509941392) (lf 109412288167125515646877738) (lf 3195149))) (node (node (node (lf 3422724115) (lf 3473729) (lf 3422724115) (lf 3422724115)) (node (lf 8389107741) (lf 131956831289446) (lf 8389107741) (lf 8389107741)) (lf 1117012018962530504) (lf 62129722499121)) (node (node (lf 7969822190145161560200) (lf 3211625) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 47834058006599) (lf 9298154428528259072156) (lf 141303956283577)) (node (node (lf 2214846489) (lf 14362001413) (lf 2214846489) (lf 2214846489)) (lf 6241755205) (lf 13208364209366475784230) (lf 14093884496544365527102)) (node (node (lf 450611) (lf 12214255656) (lf 450611) (lf 450611)) (lf 14698602707) (lf 68727060930637) (lf 3277077)))) (node (node (node (node (lf 40134926082057) (lf 3162407) (lf 40134926082057) (lf 40134926082057)) (node (lf 104465954168982) (lf 136351656640566) (lf 104465954168982) (lf 104465954168982)) (lf 134704470204565) (lf 62129856929839)) (node (node (lf 14228324501) (lf 3195211) (lf 14228324501) (lf 14228324501)) (lf 69823216672815) (lf 138003676373211) (lf 9445818463007429755056)) (node (node (lf 6241361947) (lf 3506545) (lf 6241361947) (lf 6241361947)) (lf 57729796874311) (lf 122610245099727) (lf 8255266875)) (node (node (lf 1333122667058085896) (lf 16643981319) (lf 1333122667058085896) (lf 1333122667058085896)) (lf 5302214727) (lf 66527500509225) (lf 141304359002361))) (node (node (node (lf 13691486352) (lf 3440941) (lf 13691486352) (lf 13691486352)) (node (lf 94902964506261946789871642) (lf 126457259802696) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 12617996332616565440534) (lf 132507192090855)) (node (node (lf 118208171548823) (lf 3359063) (lf 118208171548823) (lf 118208171548823)) (lf 4094042145) (lf 6241869909) (lf 2040053)) (node (node (lf 14832345237) (lf 3162491) (lf 14832345237) (lf 14832345237)) (lf 128107668906121) (lf 6241787937) (lf 68726792364093)) (node (node (lf 3288719403) (lf 14362484822) (lf 3288719403) (lf 3288719403)) (lf 16040845519) (lf 67627415085163) (lf 3350935))) (node (node (node (lf 113261375897744) (lf 3522871) (lf 113261375897744) (lf 113261375897744)) (node (lf 8389107771) (lf 128657222615126) (lf 8389107771) (lf 8389107771)) (lf 9076798002144061472918) (lf 9372026984762366017742)) (node (node (lf 119307280507029) (lf 3440993) (lf 119307280507029) (lf 119307280507029)) (lf 46734412128323) (lf 105181121517887267174711324) (lf 2039929)) (node (node (lf 10805829783) (lf 3473791) (lf 10805829783) (lf 10805829783)) (lf 129207314800843) (lf 2007237) (lf 9445872513900345131196)) (node (node (lf 3288719405) (lf 100065759117336) (lf 3288719405) (lf 3288719405)) (lf 5839167571) (lf 1126030764565946570) (lf 3326221))) (node (node (node (lf 5570224147) (lf 3178821) (lf 5570224147) (lf 5570224147)) (node (lf 16912982172) (lf 131957099724906) (lf 16912982172) (lf 16912982172)) (lf 1117012018828214424) (lf 13577312605488510795824)) (node (node (lf 50031738707987) (lf 3441003) (lf 50031738707987) (lf 50031738707987)) (lf 56630687883331) (lf 6376087631) (lf 136904835801273)) (node (node (lf 270365) (lf 16107044869) (lf 270365) (lf 270365)) (lf 14027432139) (lf 1108016365787996358) (lf 141304358953183)) (node (node (lf 3691405331) (lf 14362001448) (lf 3691405331) (lf 3691405331)) (lf 51132995510293) (lf 13429788193594314162220) (lf 3277079))))) (node (node (node (node (node (lf 155655) (lf 3473689) (lf 155655) (lf 155655)) (node (lf 20669939732) (lf 16643981352) (lf 20669939732) (lf 20669939732)) (lf 1531274456545656852) (lf 15906726093)) (node (node (lf 46730922074131) (lf 3162439) (lf 46730922074131) (lf 46730922074131)) (node (lf 8523341883) (lf 138554572243056) (lf 8523341883) (lf 8523341883)) (lf 52232909905947) (lf 132507192107217)) (node (node (lf 102815008792731) (lf 3309933) (lf 102815008792731) (lf 102815008792731)) (lf 118211393167559) (lf 6376054815) (lf 9445854497302006923448)) (node (node (lf 30239724216359) (lf 10200743943) (lf 30239724216359) (lf 30239724216359)) (lf 14832771277) (lf 135255904018630) (lf 140204578824415))) (node (node (node (lf 13422952585) (lf 3408169) (lf 13422952585) (lf 13422952585)) (node (lf 136901614297241) (lf 117660227125306) (lf 136901614297241) (lf 136901614297241)) (lf 9003002017000365523092) (lf 69826572574767)) (node (node (lf 30238650343447) (lf 3490127) (lf 30238650343447) (lf 30238650343447)) (lf 140200551866551) (lf 122610245066955) (lf 811059)) (node (node (lf 6241361941) (lf 3473779) (lf 6241361941) (lf 6241361941)) (lf 12101424440460528091144) (lf 140202699579599) (lf 16980599003)) (node (node (lf 58827831894059) (lf 327697) (lf 58827831894059) (lf 58827831894059)) (lf 7449862223) (lf 15638257865) (lf 141304291885296))) (node (node (node (lf 647175) (lf 3375413) (lf 647175) (lf 647175)) (node (lf 105016045559963) (lf 139651399532616) (lf 105016045559963) (lf 105016045559963)) (lf 135804250415255) (lf 132507192058063)) (node (node (lf 117659959230615) (lf 3539287) (lf 117659959230615) (lf 117659959230615)) (lf 175925887369248) (lf 68725718605909) (lf 17114800375)) (node (node (lf 2214846487) (lf 3375485) (lf 2214846487) (lf 2214846487)) (lf 8560262142083443769480) (lf 193520355377184) (lf 14020088513050138345532)) (node (node (lf 4228243499) (lf 15704342545) (lf 4228243499) (lf 4228243499)) (lf 5436448841) (lf 59930564976683) (lf 3547567))) (node (node (node (lf 663569) (lf 3162431) (lf 663569) (lf 663569)) (node (lf 68723570860061) (lf 126458467762266) (lf 68723570860061) (lf 68723570860061)) (lf 136903762043081) (lf 9372022478413690945710)) (node (node (lf 119309428007061) (lf 3228003) (lf 119309428007061) (lf 119309428007061)) (lf 13758963909) (lf 139103053766813) (lf 25233924200)) (node (node (lf 14966579355) (lf 1187845) (lf 14966579355) (lf 14966579355)) (lf 5436448843) (lf 61029808365607) (lf 69827243663423)) (node (node (lf 3288703017) (lf 119856968712216) (lf 3288703017) (lf 3288703017)) (lf 5839151171) (lf 137454927306954) (lf 3293455)))) (node (node (node (node (lf 172037) (lf 3195163) (lf 172037) (lf 172037)) (node (lf 34638307581975) (lf 109963377180726) (lf 34638307581975) (lf 34638307581975)) (lf 121510330785941) (lf 139104396091597)) (node (node (lf 1946361877) (lf 3375433) (lf 1946361877) (lf 1946361877)) (node (lf 8523341871) (lf 139654889193596) (lf 8523341871) (lf 8523341871)) (lf 104575551798932480008470554) (lf 141303419314385)) (node (node (lf 102265185861787) (lf 3309935) (lf 102265185861787) (lf 102265185861787)) (lf 117661570236615) (lf 69825364451415) (lf 8389615723)) (node (node (lf 10846928735012546469894) (lf 13422362631) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 15906611405) (lf 62129454243881) (lf 140203773386943))) (node (node (node (lf 237573) (lf 3522857) (lf 237573) (lf 237573)) (node (lf 16644513944) (lf 131953878499386) (lf 16644513944) (lf 16644513944)) (lf 47834326425623) (lf 69826438324303)) (node (node (lf 47830836371475) (lf 3227987) (lf 47830836371475) (lf 47830836371475)) (lf 140200551833759) (lf 9224371956933029675210) (lf 2056437)) (node (node (lf 10537361557) (lf 3375481) (lf 10537361557) (lf 10537361557)) (lf 119310502125765) (lf 1144036915530088606) (lf 17114816699)) (node (node (lf 4094009387) (lf 12482723857) (lf 4094009387) (lf 4094009387)) (lf 14966989007) (lf 16712081641) (lf 3187075))) (node (node (node (lf 9961593105864873607174) (lf 3506485) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1126004373065261210) (lf 128657088397396) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 122609976533143) (lf 140203773485287)) (node (node (lf 18143619768341) (lf 3490139) (lf 18143619768341) (lf 18143619768341)) (lf 6644342851) (lf 6241820749) (lf 17114783975)) (node (node (lf 4228112411) (lf 3473789) (lf 4228112411) (lf 4228112411)) (lf 58829174300739) (lf 7181459523) (lf 141304224719037)) (node (node (lf 7449600047) (lf 16643981329) (lf 7449600047) (lf 7449600047)) (lf 101553901283135817486237712) (lf 109412288176133265261609002) (lf 3227913))) (node (node (node (lf 1712273) (lf 3375425) (lf 1712273) (lf 1712273)) (node (lf 8389107757) (lf 138553095848026) (lf 8389107757) (lf 8389107757)) (lf 119311307448473) (lf 62129856946225)) (node (node (lf 7969822190145161576596) (lf 3457383) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1630279) (lf 995415378645057692) (lf 141303956299961)) (node (node (lf 8191210140627843104918) (lf 12482723845) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5436448837) (lf 13208364209916567371814) (lf 1720444884831944766)) (node (node (lf 91882494582086001678942224) (lf 136349643374616) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 102157552558725185994768402) (lf 62129722712109) (lf 3178773)))) (node (node (node (node (lf 319495) (lf 3440925) (lf 319495) (lf 319495)) (node (lf 1396149973036613654) (lf 126456051843126) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 134704738771141) (lf 62129856929895)) (node (node (lf 83418980732527781374738436) (lf 3490121) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 69823216705591) (lf 104576584825607806998102042) (lf 8892402629997261095088)) (node (node (lf 2214830107) (lf 3441009) (lf 2214830107) (lf 2214830107)) (lf 44535120453701) (lf 69825364418639) (lf 8523833435)) (node (node (lf 57727649128487) (lf 15435874311) (lf 57727649128487) (lf 57727649128487)) (lf 5436465223) (lf 66528037642313) (lf 9445881521099197104318))) (node (node (node (lf 1286289) (lf 3309867) (lf 1286289) (lf 1286289)) (node (lf 33539064487979) (lf 116561655005256) (lf 33539064487979) (lf 33539064487979)) (lf 1540282755446358038) (lf 110620845065368920025317422)) (node (node (lf 84023517438318590189256710) (lf 3473749) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4228358193) (lf 9224362949183415074970) (lf 2056403)) (node (node (lf 12684894365) (lf 3473785) (lf 12684894365) (lf 12684894365)) (lf 119310502125705) (lf 6376104017) (lf 9372081034554964132026)) (node (node (lf 7315365933) (lf 14227767313) (lf 7315365933) (lf 7315365933)) (lf 16040714443) (lf 1117024664621465800) (lf 3260675))) (node (node (node (lf 1433759) (lf 3424567) (lf 1433759) (lf 1433759)) (node (lf 499771) (lf 139652204838996) (lf 499771) (lf 499771)) (lf 8191327264458147414166) (lf 140203773485231)) (node (node (lf 1261025489527685128) (lf 3342687) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 6644392003) (lf 8389369885) (lf 16577781943)) (node (node (lf 6375858207) (lf 3383707) (lf 6375858207) (lf 6375858207)) (lf 12175328513094859710530) (lf 2007273) (lf 139104664395965)) (node (node (lf 16040583343) (lf 17046683665) (lf 16040583343) (lf 16040583343)) (lf 1080978823360118928) (lf 109412288176132714901618730) (lf 3244301))) (node (node (node (lf 5570207763) (lf 3506497) (lf 5570207763) (lf 5570207763)) (node (lf 139100906021021) (lf 136354877866086) (lf 139100906021021) (lf 139100906021021)) (lf 977398781112287384) (lf 62129454063665)) (node (node (lf 1269787) (lf 3309929) (lf 1269787) (lf 1269787)) (lf 56630151028807) (lf 1135028616360984732) (lf 141303956185305)) (node (node (lf 270367) (lf 14630469637) (lf 270367) (lf 270367)) (lf 7315497029) (lf 135805726957799) (lf 141304358985967)) (node (node (lf 483379) (lf 12482723880) (lf 483379) (lf 483379)) (lf 119861130461395) (lf 68727060930605) (lf 3162391)))) (node (node (node (node (lf 79790579942186610048679940) (lf 3211559) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 135252682408119) (lf 138550679928886) (lf 135252682408119) (lf 135252682408119)) (lf 9003002018649834406084) (lf 69826572574823)) (node (node (lf 14228357269) (lf 3244363) (lf 14228357269) (lf 14228357269)) (lf 69823216672799) (lf 122610379350171) (lf 1007715)) (node (node (lf 2214830101) (lf 3539313) (lf 2214830101) (lf 2214830101)) (lf 44535120453641) (lf 140202699612375) (lf 8255135803)) (node (node (lf 10920940892388331929608) (lf 16912449543) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 6375989323) (lf 13282196222757367775272) (lf 141304359002353))) (node (node (node (lf 253969) (lf 3457325) (lf 253969) (lf 253969)) (node (lf 94905178124558541550665770) (lf 128656283091016) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 122610110882003) (lf 140203907735787)) (node (node (lf 118209782161559) (lf 3408215) (lf 118209782161559) (lf 118209782161559)) (lf 175926021685296) (lf 6241869901) (lf 16712114389)) (node (node (lf 14832607389) (lf 3187075) (lf 14832607389) (lf 14832607389)) (lf 8560262142083443769540) (lf 193520355475536) (lf 1711436586065690716)) (node (node (lf 3288719399) (lf 14630469649) (lf 3288719399) (lf 3288719399)) (lf 1712209) (lf 61030211084363) (lf 3416479))) (node (node (node (lf 1187857) (lf 3359035) (lf 1187857) (lf 1187857)) (node (lf 4094124077) (lf 131955757547606) (lf 4094124077) (lf 4094124077)) (lf 9076798001593970114710) (lf 9372026984762366017710)) (node (node (lf 101715094462601) (lf 3473761) (lf 101715094462601) (lf 101715094462601)) (lf 46734412161093) (lf 121510733455565) (lf 25233924200)) (node (node (lf 12819112095) (lf 3506559) (lf 12819112095) (lf 12819112095)) (lf 119860593524939) (lf 134156258181316) (lf 9445872513900345000124)) (node (node (lf 62125695688749) (lf 102264782405656) (lf 62125695688749) (lf 62125695688749)) (lf 6107603027) (lf 137454927315179) (lf 3162383))) (node (node (node (lf 3422773267) (lf 3195205) (lf 3422773267) (lf 3422773267)) (node (lf 1564735) (lf 136355146301546) (lf 1564735) (lf 1564735)) (lf 1794139) (lf 13577312605488242360368)) (node (node (lf 10404224882845128286226) (lf 3457387) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 56630687948871) (lf 8523604059) (lf 9445854497302812360920)) (node (node (lf 270361) (lf 16643981317) (lf 270361) (lf 270361)) (lf 13758980293) (lf 135255904026855) (lf 141304358953151)) (node (node (lf 3959840787) (lf 14630469672) (lf 3959840787) (lf 3959840787)) (lf 1531274456545771588) (lf 16175177963) (lf 3326231))))) (node (node (node (node (node (lf 548883) (lf 3490073) (lf 548883) (lf 548883)) (node (lf 169328817618964) (lf 16912449576) (lf 169328817618964) (lf 169328817618964)) (lf 121510599237843) (lf 139104127639757)) (node (node (lf 1946329107) (lf 3211591) (lf 1946329107) (lf 1946329107)) (node (lf 4228309039) (lf 139654083887216) (lf 4228309039) (lf 4228309039)) (lf 52232909840411) (lf 141303419363561)) (node (node (lf 120407194837147) (lf 3342701) (lf 120407194837147) (lf 120407194837147)) (lf 127007486189767) (lf 8523604047) (lf 9445854496202495295672)) (node (node (lf 56628003282983) (lf 327687) (lf 56628003282983) (lf 56628003282983)) (lf 15906513101) (lf 1908841) (lf 140204578824383))) (node (node (node (lf 237585) (lf 3424553) (lf 237585) (lf 237585)) (node (lf 12416630936) (lf 119859250413626) (lf 12416630936) (lf 12416630936)) (lf 9003002018649834291348) (lf 69826438324327)) (node (node (lf 47830836387863) (lf 3178833) (lf 47830836387863) (lf 47830836387863)) (lf 140200551866543) (lf 122610245066907) (lf 679987)) (node (node (lf 6241624093) (lf 3506547) (lf 6241624093) (lf 6241624093)) (lf 12101532526851584983048) (lf 140202699579551) (lf 16980598971)) (node (node (lf 1342104577880981547) (lf 1187880) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 100949364644900102929465414) (lf 136905372803303) (lf 141304291852528))) (node (node (node (lf 385055) (lf 3391797) (lf 385055) (lf 385055)) (node (lf 104466222637210) (lf 117661971955796) (lf 104466222637210) (lf 104466222637210)) (lf 122609976631495) (lf 132507192058031)) (node (node (lf 963870386419859607) (lf 3359067) (lf 963870386419859607) (lf 963870386419859607)) (lf 4765294659) (lf 51133398294557) (lf 16712130791)) (node (node (lf 4228128799) (lf 3391869) (lf 4228128799) (lf 4228128799)) (lf 8560262142083443753096) (lf 193520221159456) (lf 1711436585126035516)) (node (node (lf 7449468971) (lf 15704662122) (lf 7449468971) (lf 7449468971)) (lf 62127843418185) (lf 61030076801099) (lf 3383707))) (node (node (node (lf 1187977) (lf 3277119) (lf 1187977) (lf 1187977)) (node (lf 499757) (lf 128657491050586) (lf 499757) (lf 499757)) (lf 119311441666201) (lf 1974385)) (node (node (lf 119309428072601) (lf 3359079) (lf 119309428072601) (lf 119309428072601)) (lf 14295834821) (lf 139103053717709) (lf 25233924200)) (node (node (lf 12819095703) (lf 10200743941) (lf 12819095703) (lf 12819095703)) (lf 5167996997) (lf 56631493189671) (lf 69826438225983)) (node (node (lf 62125695672361) (lf 126454038577176) (lf 62125695672361) (lf 62125695672361)) (lf 5839151123) (lf 1941613) (lf 3326223)))) (node (node (node (node (lf 565253) (lf 3244315) (lf 565253) (lf 565253)) (node (lf 1396149973036711974) (lf 116560447045686) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 117112149942421) (lf 16980484301)) (node (node (lf 46731190542357) (lf 3408201) (lf 46731190542357) (lf 46731190542357)) (lf 8523341855) (lf 104576584825608357357961242) (lf 141303419314353)) (node (node (lf 119857371906203) (lf 3342703) (lf 119857371906203) (lf 119857371906203)) (lf 126457663258823) (lf 52232909938719) (lf 8389615707)) (node (node (lf 10847144907794660253702) (lf 14227767303) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 8707854109071898132676) (lf 66527500755017) (lf 9445881521099734106334))) (node (node (node (lf 368669) (lf 3162411) (lf 368669) (lf 368669)) (node (lf 1531963) (lf 136351925076026) (lf 1531963) (lf 1531963)) (lf 52232641372183) (lf 69826438324271)) (node (node (lf 47832446984211) (lf 3375445) (lf 47832446984211) (lf 47832446984211)) (lf 860289795624386718) (lf 8191345281055680184474) (lf 2007251)) (node (node (lf 12684861595) (lf 3408249) (lf 12684861595) (lf 12684861595)) (lf 128106595147973) (lf 1144036915530023070) (lf 16846250203)) (node (node (lf 7315234859) (lf 12483436602) (lf 7315234859) (lf 7315234859)) (lf 16040730831) (lf 16175145161) (lf 3195139))) (node (node (node (lf 1302673) (lf 3522869) (lf 1302673) (lf 1302673)) (node (lf 137451571470490) (lf 131955623329876) (lf 137451571470490) (lf 137451571470490)) (lf 135804653068439) (lf 131407411994831)) (node (node (lf 18143619768329) (lf 3178845) (lf 18143619768329) (lf 18143619768329)) (lf 5033746499) (lf 8389369941) (lf 17114783959)) (node (node (lf 6375596059) (lf 3506557) (lf 6375596059) (lf 6375596059)) (lf 58829979639883) (lf 1594332549051342914) (lf 141304224653533)) (node (node (lf 91277957943850287122169894) (lf 16644186232) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 114912858317001) (lf 109411845445267746617638954) (lf 3326217))) (node (node (node (lf 1543675923) (lf 3408193) (lf 1543675923) (lf 1543675923)) (node (lf 8389107741) (lf 139652607492186) (lf 8389107741) (lf 8389107741)) (lf 136903762026649) (lf 62129856913457)) (node (node (lf 7969822186296669536392) (lf 3506535) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 47833655337027) (lf 1135028616763703452) (lf 136905775456473)) (node (node (lf 1318945) (lf 13422362629) (lf 1318945) (lf 1318945)) (lf 6241787981) (lf 13208337187768711561254) (lf 14093884496544365527102)) (node (node (lf 11879694480) (lf 138548666662936) (lf 11879694480) (lf 11879694480)) (lf 14430150867) (lf 68726792478797) (lf 3195157)))) (node (node (node (node (lf 581639) (lf 3522845) (lf 581639) (lf 581639)) (node (lf 11437260579116744491030) (lf 128655075131446) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 119311307415701) (lf 69826572574827)) (node (node (lf 117108525703317) (lf 3539273) (lf 117108525703317) (lf 117108525703317)) (lf 69823216705583) (lf 122610379350227) (lf 9445818464107209818288)) (node (node (lf 1946378261) (lf 3457393) (lf 1946378261) (lf 1946378261)) (lf 57729259987013) (lf 69825364418591) (lf 8523833403)) (node (node (lf 1333091880732508168) (lf 15704342535) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 6376005711) (lf 66528037642281) (lf 9445881518900173848766))) (node (node (node (lf 1679505) (lf 3375405) (lf 1679505) (lf 1679505)) (node (lf 33539064487963) (lf 117661166649416) (lf 33539064487963) (lf 33539064487963)) (lf 1540278906820018198) (lf 110621361578709332567638062)) (node (node (lf 84023517546408279781031942) (lf 3490133) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4228358177) (lf 9224371956382669815962) (lf 137455464251602)) (node (node (lf 14832378013) (lf 3506553) (lf 14832378013) (lf 14832378013)) (lf 119311039013061) (lf 6376103969) (lf 2072701)) (node (node (lf 11068532865974057410602) (lf 14228267092) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 14966972615) (lf 1925227) (lf 3293443))) (node (node (node (lf 1695903) (lf 3473719) (lf 1695903) (lf 1695903)) (node (lf 4094124077) (lf 119861129461846) (lf 4094124077) (lf 4094124077)) (lf 9076798002144061571222) (lf 140203773452495)) (node (node (lf 1261025489527668744) (lf 3375457) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1613893) (lf 68725718556749) (lf 16577650871)) (node (node (lf 86441664369572614550798358) (lf 3408255) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 120410416455883) (lf 1908933) (lf 139104127525053)) (node (node (lf 130854635831471) (lf 17046839422) (lf 130854635831471) (lf 130854635831471)) (lf 1080978823360086160) (lf 138004750246123) (lf 3260685))) (node (node (node (lf 1812127763) (lf 3522881) (lf 1812127763) (lf 1812127763)) (node (lf 12685099164) (lf 138553901154406) (lf 12685099164) (lf 12685099164)) (lf 1117012018962530456) (lf 13577312605488510992464)) (node (node (lf 50031738724379) (lf 3359083) (lf 50031738724379) (lf 50031738724379)) (lf 56630687899719) (lf 1826911) (lf 141303956185273)) (node (node (lf 2214830105) (lf 15435874309) (lf 2214830105) (lf 2214830105)) (lf 7315628109) (lf 131407277777095) (lf 141304358985951)) (node (node (lf 417811) (lf 13422362664) (lf 417811) (lf 417811)) (lf 1744981) (lf 13429734148749316948012) (lf 3211543)))) (node (node (node (node (lf 79791760533807327459983364) (lf 3227943) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1107989974287310998) (lf 139650191573046) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 8117540287063797563540) (lf 62129856897103)) (node (node (lf 1237015) (lf 3260747) (lf 1237015) (lf 1237015)) (lf 96114251522628260181950494) (lf 121510733439179) (lf 1007699)) (node (node (lf 4093911069) (lf 3359091) (lf 4093911069) (lf 4093911069)) (lf 57729796874309) (lf 122610245099679) (lf 114248139091603012690067514)) (node (node (lf 1333122667527872520) (lf 17046683655) (lf 1333122667527872520) (lf 1333122667527872520)) (lf 7449731147) (lf 13282196226605859799080) (lf 141304358969585))) (node (node (node (lf 385041) (lf 3440943) (lf 385041) (lf 385041)) (node (lf 94905178124558541550665754) (lf 131954818023496) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 119311441748167) (lf 132507192090831)) (node (node (lf 118209782210711) (lf 3424599) (lf 118209782210711) (lf 118209782210711)) (lf 175926021685280) (lf 8389369947) (lf 2072821)) (node (node (lf 8117414157133615939732) (lf 3195259) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 7969930299079227113608) (lf 1585318752055590944) (lf 1711436586065690684)) (node (node (lf 4228259887) (lf 14630920282) (lf 4228259887) (lf 4228259887)) (lf 5436465229) (lf 61030211084331) (lf 3449251))) (node (node (node (lf 139273) (lf 3391803) (lf 139273) (lf 139273)) (node (lf 4094124061) (lf 136353804124246) (lf 4094124061) (lf 4094124061)) (lf 119311441764553) (lf 8855513644349823500462)) (node (node (lf 119309428007063) (lf 3490145) (lf 119309428007063) (lf 119309428007063)) (lf 11953832472922519257092) (lf 139103053766869) (lf 25233924200)) (node (node (lf 14966595743) (lf 3539327) (lf 14966595743) (lf 14966595743)) (lf 128656686547147) (lf 1892455) (lf 9335178535360133824700)) (node (node (lf 3288719401) (lf 109961363914776) (lf 3288719401) (lf 3288719401)) (lf 5704933443) (lf 130857723322570) (lf 3211535))) (node (node (node (lf 82814444134824463330082835) (lf 3227973) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228341815) (lf 138554169589866) (lf 4228341815) (lf 4228341815)) (lf 52233044189267) (lf 13577312604388730732592)) (node (node (lf 10404368998033204142098) (lf 3506539) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 98530627489893313900199942) (lf 6376087583) (lf 9445854497302812360888)) (node (node (lf 88521290514576) (lf 16912449541) (lf 88521290514576) (lf 88521290514576)) (lf 14832738507) (lf 130857454854342) (lf 141304358887647)) (node (node (lf 4094058517) (lf 15435874344) (lf 4094058517) (lf 4094058517)) (lf 1531274456545771540) (lf 139104396091627) (lf 3375385))))) (node (node (node (node (node (lf 1161964988953313284) (lf 3522841) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 20670021652) (lf 17046683688) (lf 20670021652) (lf 20670021652)) (lf 119311307530389) (lf 16980517101)) (node (node (lf 46731190509587) (lf 3227975) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228309023) (lf 138555109113976) (lf 4228309023) (lf 4228309023)) (lf 50033349713947) (lf 141303419347177)) (node (node (lf 120409073885339) (lf 3211631) (lf 120409073885339) (lf 120409073885339)) (lf 127008023060679) (lf 8523603999) (lf 2056315)) (node (node (lf 56628540153895) (lf 12214255623) (lf 56628540153895) (lf 56628540153895)) (lf 14832738501) (lf 66528037642343) (lf 140204578693311))) (node (node (node (lf 368657) (lf 3457321) (lf 368657) (lf 368657)) (node (lf 16644513974) (lf 126456320278586) (lf 16644513974) (lf 16644513974)) (lf 1761367) (lf 61030076833871)) (node (node (lf 47832447000599) (lf 3211601) (lf 47832447000599) (lf 47832447000599)) (lf 140200551866527) (lf 122610245001371) (lf 1666398938913718322)) (node (node (lf 85837127663781805736280084) (lf 3539315) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12101532530700077023240) (lf 1144036915530088654) (lf 17114816747)) (node (node (lf 1342130966160048171) (lf 12214255633) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 14027448523) (lf 132506789404873) (lf 141304157634800))) (node (node (node (lf 647199) (lf 3424565) (lf 647199) (lf 647199)) (node (lf 137451705696443) (lf 119860995244116) (lf 137451705696443) (lf 137451705696443)) (lf 122609976631447) (lf 140203907735759)) (node (node (lf 117659959279767) (lf 3391835) (lf 117659959279767) (lf 117659959279767)) (lf 5033730115) (lf 68725718605901) (lf 16712130775)) (node (node (lf 6375612447) (lf 3416479) (lf 6375612447) (lf 6375612447)) (lf 1663051) (lf 7181492323) (lf 141304224768237)) (node (node (lf 4228243495) (lf 16107044881) (lf 4228243495) (lf 4228243495)) (lf 7583965261) (lf 61030076801067) (lf 3178761))) (node (node (node (lf 1319057) (lf 3309887) (lf 1319057) (lf 1319057)) (node (lf 499741) (lf 131956025983066) (lf 499741) (lf 499741)) (lf 136903762043033) (lf 62129856946281)) (node (node (lf 6789122479188201341064) (lf 3408231) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 14295867589) (lf 139103053717661) (lf 141303956300009)) (node (node (lf 14966579351) (lf 327685) (lf 14966579351) (lf 14966579351)) (lf 6241755211) (lf 61029808136231) (lf 1720444884832075870)) (node (node (lf 7583703085) (lf 128653061865496) (lf 7583703085) (lf 7583703085)) (lf 6107586627) (lf 68727060930667) (lf 3424531)))) (node (node (node (node (lf 73735) (lf 3277083) (lf 73735) (lf 73735)) (node (lf 1396149973036711958) (lf 117659958689846) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 121510599237829) (lf 1135039063399416012)) (node (node (lf 5704458261) (lf 3424585) (lf 5704458261) (lf 5704458261)) (lf 34638576148527) (lf 104576584825608357357895706) (lf 9445818464107210014928)) (node (node (lf 119859250970779) (lf 3375473) (lf 119859250970779) (lf 119859250970779)) (lf 126458200178887) (lf 69825364451407) (lf 8389615675)) (node (node (lf 10847144912193109417990) (lf 14362001415) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1695823) (lf 66527500754985) (lf 9445881521099734106302))) (node (node (node (lf 630829) (lf 3244331) (lf 630829) (lf 630829)) (node (lf 34638710399027) (lf 138550948364346) (lf 34638710399027) (lf 34638710399027)) (lf 1540282755446358086) (lf 69826438291535)) (node (node (lf 47832447049751) (lf 3391829) (lf 47832447049751) (lf 47832447049751)) (lf 1144019321196232862) (lf 9224371956933029675162) (lf 2056439)) (node (node (lf 14832345243) (lf 3424633) (lf 14832345243) (lf 14832345243)) (lf 119311039013063) (lf 1144036915261587614) (lf 16846250171)) (node (node (lf 4094042157) (lf 13422362641) (lf 4094042157) (lf 4094042157)) (lf 13893198023) (lf 16712016073) (lf 3219847))) (node (node (node (lf 1433745) (lf 3359031) (lf 1433745) (lf 1433745)) (node (lf 137451705688218) (lf 136353669906516) (lf 137451705688218) (lf 137451705688218)) (lf 135804116066455) (lf 131407411994799)) (node (node (lf 1261025489527685140) (lf 3342685) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 5570617411) (lf 6241820701) (lf 17114783927)) (node (node (lf 4228112407) (lf 3539325) (lf 4228112407) (lf 4228112407)) (lf 58829979607107) (lf 15906709701) (lf 141304224653501)) (node (node (lf 12819243183) (lf 16912449553) (lf 12819243183) (lf 12819243183)) (lf 132505178595533) (lf 109412288176133265261412394) (lf 3178765))) (node (node (node (lf 1812111379) (lf 3440961) (lf 1812111379) (lf 1812111379)) (node (lf 8389107757) (lf 128658296356966) (lf 8389107757) (lf 8389107757)) (lf 136903761928345) (lf 62129856716849)) (node (node (lf 7969822190145161576584) (lf 3539303) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 56629748359235) (lf 1135028616763637916) (lf 136905775456441)) (node (node (lf 2214846489) (lf 14227767301) (lf 2214846489) (lf 2214846489)) (lf 7315529805) (lf 13208364209916567142438) (lf 1720444884026638398)) (node (node (lf 16107577488) (lf 139648178307096) (lf 16107577488) (lf 16107577488)) (lf 14698586323) (lf 68726792478765) (lf 3227925)))) (node (node (node (node (lf 1122313) (lf 3408159) (lf 1122313) (lf 1122313)) (node (lf 105015777091735) (lf 131953610063926) (lf 105015777091735) (lf 105015777091735)) (lf 121510330671253) (lf 62129856929871)) (node (node (lf 10470228117) (lf 3162443) (lf 10470228117) (lf 10470228117)) (lf 69823216705567) (lf 122610379350219) (lf 9445818464106941382832)) (node (node (lf 4093878299) (lf 3482023) (lf 4093878299) (lf 4093878299)) (lf 40136939708425) (lf 105785658223678075989245982) (lf 8255266907)) (node (node (lf 1333122667527872550) (lf 16107044871) (lf 1333122667527872550) (lf 1333122667527872550)) (lf 7449747535) (lf 62129453998121) (lf 9408965512754617893054))) (node (node (node (lf 1679517) (lf 3391789) (lf 1679517) (lf 1679517)) (node (lf 34638576050203) (lf 119860189937736) (lf 34638576050203) (lf 34638576050203)) (lf 1540282755446259734) (lf 110621361574202983892762670)) (node (node (lf 100615985504407) (lf 3539285) (lf 100615985504407) (lf 100615985504407)) (lf 4228259873) (lf 1810525) (lf 16980582645)) (node (node (lf 12684861589) (lf 3539321) (lf 12684861589) (lf 12684861589)) (lf 128107668971721) (lf 6376005665) (lf 68727732019293)) (node (node (lf 1433647) (lf 14362001425) (lf 1433647) (lf 1433647)) (lf 16040714439) (lf 61030211084387) (lf 3326211))) (node (node (node (lf 1695919) (lf 3506487) (lf 1695919) (lf 1695919)) (node (lf 4094124061) (lf 126458199326806) (lf 4094124061) (lf 4094124061)) (lf 9076770979996205891734) (lf 140203773452463)) (node (node (lf 101715094462613) (lf 3408225) (lf 101715094462613) (lf 101715094462613)) (lf 46734143692867) (lf 68725718556701) (lf 9372063017957162926262)) (node (node (lf 10805829787) (lf 3441023) (lf 10805829787) (lf 10805829787)) (lf 129207314784459) (lf 1941701) (lf 9445872513900345131228)) (node (node (lf 1450033) (lf 10200875032) (lf 1450033) (lf 1450033)) (lf 1728595) (lf 131407546245323) (lf 3293453))) (node (node (node (lf 3422740499) (lf 3547567) (lf 3422740499) (lf 3422740499)) (node (lf 16912982202) (lf 139653412798566) (lf 16912982202) (lf 16912982202)) (lf 1117012018962432152) (lf 13577312605488510992432)) (node (node (lf 50031738740763) (lf 3391851) (lf 50031738740763) (lf 50031738740763)) (lf 47834057990211) (lf 6376087639) (lf 141303956054201)) (node (node (lf 2214830105) (lf 15704342533) (lf 2214830105) (lf 2214830105)) (lf 100344827939109294114947140) (lf 135805726941383) (lf 141304358953199)) (node (node (lf 3959873587) (lf 14227767336) (lf 3959873587) (lf 3959873587)) (lf 51132995624981) (lf 13429788191944845393964) (lf 3227927)))) (node (node (node (node (lf 79791760605864921497911300) (lf 3309863) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 135252279746710) (lf 109963645616186) (lf 135252279746710) (lf 135252279746710)) (lf 9003002018649834406036) (lf 62129856897071)) (node (node (lf 30238247673875) (lf 3342667) (lf 30238247673875) (lf 30238247673875)) (lf 105015911309487) (lf 121510733439131) (lf 1007667)) (node (node (lf 6241394717) (lf 3391859) (lf 6241394717) (lf 6241394717)) (lf 44535120437257) (lf 140202699612367) (lf 17114833147)) (node (node (lf 58827026571307) (lf 10200743953) (lf 58827026571307) (lf 58827026571307)) (lf 6375989319) (lf 16175145191) (lf 141304224751857))) (node (node (node (lf 647185) (lf 3178801) (lf 647185) (lf 647185)) (node (lf 94905178115550791936065562) (lf 136352864600136) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 122610110881991) (lf 132507192090799)) (node (node (lf 100066162573463) (lf 3473751) (lf 100066162573463) (lf 100066162573463)) (lf 1441185969645944864) (lf 6241869853) (lf 16980549845)) (node (node (lf 1302559) (lf 3219847) (lf 1302559) (lf 1302559)) (lf 8560226109437932765320) (lf 193520355475488) (lf 1711436586065559612)) (node (node (lf 7449485359) (lf 15435874321) (lf 7449485359) (lf 7449485359)) (lf 5436465225) (lf 59930565173323) (lf 3482023))) (node (node (node (lf 270353) (lf 3440955) (lf 270353) (lf 270353)) (node (lf 8389107771) (lf 138552827412566) (lf 8389107771) (lf 8389107771)) (lf 136903762043093) (lf 9372026984762365821102)) (node (node (lf 101715631349909) (lf 3514795) (lf 101715631349909) (lf 101715631349909)) (lf 11953868503918561476612) (lf 121510733455517) (lf 3080313)) (node (node (lf 10671579287) (lf 57349) (lf 10671579287) (lf 10671579287)) (lf 128657491869899) (lf 57731273482279) (lf 9445872510601273245884)) (node (node (lf 62125695688745) (lf 116558433779736) (lf 62125695688745) (lf 62125695688745)) (lf 5704933395) (lf 1126030764565946570) (lf 3244303))) (node (node (node (lf 1220629) (lf 3293509) (lf 1220629) (lf 1220629)) (node (lf 4228341807) (lf 139653681234026) (lf 4228341807) (lf 4228341807)) (lf 52233044189259) (lf 132507192107241)) (node (node (lf 10404369013426501156891) (lf 3178861) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 98531217785703672605851654) (lf 6376054863) (lf 9445854497302812229816)) (node (node (lf 88521290481808) (lf 17046683653) (lf 88521290481808) (lf 88521290481808)) (lf 15906480331) (lf 135255501365446) (lf 141304358887615)) (node (node (lf 20670021682) (lf 15704342568) (lf 20670021682) (lf 20670021682)) (lf 1531270608053633044) (lf 132507057873101) (lf 3408153))))))
set_option maxRecDepth 524288 in
private def p2314365 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x306e282854318330e5c3b34bdd80122f7260bc5af0df530564a3884498270f244bc4b4b81aa2d2c3ff4c11956a2082607c935181b237c4024c0b8d8e2c62604ca910c362de2603c72b049d30161f686bb0d69300e58e88d4980316c437d4bff8c4a15c25fec84f17f7254c4354481890225c25fcc7bd125d202649d880897e324bc5f7c93110dd2ebe5908975030e259a57dc2e5083519b65d7886c890325a40bd809d001a002c00480d50ffa1ffc40287c50f761f044278951108a22bc49a848104f619b436f897b15f61b1c4bf876b041a13d43528b1917a12bee00582030d9a258c006800b0d4a07dc1ff896b12de2bec2918b188cdb09ec40087bd10de1ff43e28951029219b44be827b12c600ac4b0800112be0af41608259037625ac07d880b0f5e1f74025838f15f625fc47ac76b07461da2336c8050f8224d440087bd10de1ffc3dd88af0ffa1f144a880f3001a002c5f788f512fe19b44bd86c70d6e2fc422f896f08060af425b84b904a225cc5f5c7230eb523d640287c1126a1ffc3dd88af001a002c366871f0dbe25ec35b8bf108be25bc20184b7097225cc1f8851b095d120640087bd11b221bc3ff87bb108a1ff43e2895111ea213c0a48beb090225f43ff87bb108a002c5ef4b438e560922240cb43090225fc5f6c289178f07c4106448181e6002c38f848104fa2f1c4b54b43968625fc1448769058206fc5f64b438f321e6c4bd89791686259a5f5c14904162fac4be88010f7a21bc5fbc26905792fae40287c1126a20043de88d910de1ff43e2895111ea00ac4b0800112be2fbc240897f05821dac3b481bb17d52fd602580fd0fba2fce49f880a97e3200c3df88270df6259c562c5850012061c0ce897503d216944bc466d85821da437281d70c22161433689790c0e1a42240c9630d9a1c7c3c787910c2213d429285230a362b1402c897312ee195c324897512f2151c16085430a7e19c424085c897df0b040dd8bed12fe1e6436f897a97db00ac4b0800112be1dac3b48beb8746012c3ee87af101613ec07e4be98a022f9e5b0876a97cb10bc1d0876697c718843b34be1832a259a5efc269040d2f762c2819912cd2f6e006800b17a52f664998aeb0ad52f5e1738038968700240f48595168606525eac72504912f4e1ec83fe97a30ffc4b74bcf84b21cfa5e6c84903322f2e3df882697931b3c1104bc784922f161288206978713942738038978313342014bbf84062ef65c78844977719043c74bb98e7e2ede4968bb5928e25125d9c6df176324b45d7c7bb108a081a5d6cb7510852eae35d845f0e012ea622f86fe965700340058b2a974f0fb422b4ba588c61bea5d1c00b03e2080c1068ba1956a210a5cfc723095d2e763dd88e6973713ec3b54b9989ea11525cbcb4303312d965b28826972b147422d4b938ed625fa5c8c6110af52e3e3dd8b8d925a1b7a426c7c310992e2e28d87909713181c34c4b87969624b25c2c7c111692e0e1018b81916a2dfe46f884a96fb22345bdc947115d2de63b48b7792562dd64a9895096e715a45b8cb1d12552dbe497893112252db628d845a96d712f439f4b6985e615a25b3c89116cb245c4994b6384f608825b0c95116bf1f145aec92b0dbd2d6e4b0895f0096063c3ef881d925220725acc9510f8a210c1014b578476216e3e2885a96ab258c150829f00b11606320858096a707cc5a44b5192da2ca61838b2896872d0c4134b4f85ca0d125a6cb4510512d2e3dd884504052d260058202968f168437d4b458f82224a5a1c7bf12661b825a0c6010e421d6259fc6d1167b0c1c5934b3b88d21bea59cc2fb085e0e8c2b44b37917a24c44ab4b35860e15fa599c7df110f24a44434b3187c2142417d842e965f10bc596c2eb0afd2cae1ed83fe96530fb422e8456964f168c2bf4b258c821a5a579caf310892c8e0068009064a0e4c1944b218da20c1c2d4857e9063203c4848830963f07cc12f81fe963b254c4724b1b827613bc1be838b0bc12bfe1be8afe96330fb422f8454962f07c44a889570f8a1ef4421886b10a6080415e80cb041d2c560dc81a496270b1c1b2835105ba2c4644b893b10f12c261db8b08961f195c1db8058961b1b1435a4b0b92a623d2584c1d300b12c1e361879d0f192c163bc86b49607065c580c8e512a6208257fc37f0ead2bf627084e300712bee15382a500b12be635e86b495ef191c3cd878c95eb244c33b4af3928e24b2578c0af015a2ba2577c20d0ad62bb642a8aeb922e23aa574c18915372a6c0034ae78d9a0a9c292879695cb01fc1014ae3814e083a570c18704192b7e56a88b895bb148428f805895b71eec422820095b31b2c35a4ad78f7622bc1fe4ad58f8a22b2569c2a5049d2b461398aa6955b176c55685e2959f18042ed4acd8b0e2b2e36e8ac9925a2b1e3dd884503fd2b16329865100b12b0e3ee8ac180621ebc3e84abf8c2615aa55ec7ab01121ea63d480069577001c01887a912761f3a55cc20d156f24ac55ac953109d2ace3068038955f2abc3ed4ab1854a091a557c93b11492ab61bf8038955723942b44aa9820e00e2553c60500712a961ac851f09552a8e35f875c95430a4c3b44a9f84d21cf254ec30708a12a6e02587ad127e1f7254cc7dd00952a5e39d8a958f7a2522549c0bb08ad2a462c386dc951f29242c38a4c951b04ac085804d0071) (ReplayFast.packedGroup 6 0x88c4b489670406210c42287c50f762544411886d187e25fc384828912fa2e8c3cf818712f225d40f4857f0af6067430885970ede25b4280830712e1304e2c2800d001211b4237846712de25b44b88c1317b532163e288b9085d31c635c870096ab1cec5a5cb751285202e4bd8b55000225940058c8512e2322c5a586a90d921b144b4897503e2080c422884b0f761f0441188b510161c142d7896d18e2259a5a5c00112ca32144b88c8b001a00245a585850d721bfc237880b12da304e45787bb111a304c1944b4b96961bf2645c00b044625a44b381f10406211442587bb0f82208c45a8ac50d72202c37d86c50d8625d44bf8c89830e0a245d1480b88da202a643c63b160d3216000896508ce1b1c64286b90dfd3216363800112ca119c005822312d2259c0f88203108a1eec4118ac516961bea562c0090b0a2b125a5c6bb0d6e2d2c4b74c838ab61d3420d4c778bca19e25aac97b18ee2d5263cc7bb108a2c7a63bcc7912d231dc3648c81813a087a63fc3ef18fb1ca435a4c7b928e208a63cc00b03e2080c42188450f8a1eec4a8882310da31444bf8c3f12cd31de00089650016088c37586f512d2259c0f88203108621143e287bb12a2208c4368c3f12fe0a245d18769030e18442bd8974987f00243ce897903d206541058799187e0aea628c50118e52d564bd800112ca02744b8846718ee2d544b78c5116972d2c4be4c5196aa25bc5d787bb111a1b1c00680090d6e1e7c38089790b0a16bc6284baf801a002c5d74b4b84d213345a54b558d8e0034005800907da2c6435d84570e020bac1da85850b5e25b4192888d0f7621141018b5503e225a2609c5ab18252d563638b5312d62d5410e4b4b80162d2a63bc00112ca119c04e800b044625a40f882031086211c42587c50f7a1f044a88949116a1b1c006800b18ee2c6422a896f07ae0fc420084b912e531de27a8c7312fe1e6428d897d12e631d61348b6a98e70a243b54c718012061c2c8819898df0bd42808c3b18db2cdc2174c6b926222f2634c50118cf2b7c2174c6592a622e2562cac50331318e004858b18c307a40ce48658fc224244324c5f96b6065262ec5470b0e313e17a8568986f0fbc35a4001800230dc4bd4c3f84d225f261bc00b00121b7c49a87c1100a312a5a8c58f0b322d4260cc39518312d465a88974978300340048593189d1f96006800b17811ee602587b90fc9000661f800097c30f242a14b8b91ca254c44540019716029c052800117c205ec61b4c5b871600e261bc00d0016002406a87fd0ffe1f143dd88c5115e30ac61b825104a625f44b586b70e4a1d6c25b840312de13744b98c4d87c213dc2464c4596a625aa61bc26918552f860bd80090016035440187bf104e20043de88d90ffa1f144a88c2b04d225f43cf879912f225fc280876b0a861d9c14582b30782186c5ad8be0971730fc5c54c27984e100a5f5c8af128e235a5c5c9711716117c4b7800d001600240bd80d50ffe2f763dd8baf908a22bc10186a507fd2e2e62689710d8e0274006800b00122ebc4b78bdd04f62fac4bf817b01aa1ffc3dd88af0806133425c897d12e61c7c5c54beb813a25c46268bdd04f61b1c6224bdd975e25bc006800b001205ec06a87ff10021eec3de88af10de100c15e84b7099a12e4128897d12e61adc5f54baf801600245d787bf1006312a5d7c6c70d761bec2c283ed08ae0bac0068009104e2244192896d186e2f745d7896898b31cc435a4c4d92e21b1c04e800d00160024626897f0f3225f40bd80d50ffe20043dd87bd115e236462c8b19178225ba62cc4f50a3614fc25e8972989b313413d89710d8e0274622c2891889315e317876698ab1cb435a4c5383e2080a626c9710d8e0274006800b0012313422f846312de25b40bd80d50ffe200440187bb0f7a1efc45788d91122100c26684b912fa25cc3cf83f112f20f242a1832309ea0bac22d4c4d80160024626897f0f3a25e40bd80d510021ef443782c103d2259a628c96d189f0f241944c4d92e20274626896f0d8e0034005800902f603543fe87ff0f8a1eec4a888af080612e44b983f108aa13d43b54c4d92e21b1c04e800b00122c6427a876b12a21f143fe8c4b82f60352624c3f10d69311e3048038988b08844b44c43926e0664415c7c3105531062fd8692904b24c44124b4b840e2a5439f400182f62d2c0004c3f82f62d2e34f800b00122d2a61ec5050edd30e6172855a97ab181c3ac460b8c1600e24b0c6410af500060bd896100012a5654a884692c309ec0798c2b04a208c4134896b17aa25f2240ca95116100060a4817b0902029c000896890172f6c4b747af8d7611a4015c5af0e0100066158001187a25fa000c0090016035440187bf104e1ff43e2895100562584004800112be1dac61c87690a26142c07e880b0f5e1f7402581c917c130f607982511686094c4b54b4385462d0a61dc5010ed530e601589610002257c3b587690a26142c0df8bf4986f1b2460b4c358a4630ce32a878c98630c1c2bc4c2f8ece30b65ba88d49857002c00480d5040e2fbe60a87fe890302742408bef04f625c4614c6d50441309e4588c258a8a308e3de88d895ab2b544a84bef80560524000895f0902082405a87f50f5e202c07d817b17dd30863dd886d0579307e2d286fa97df2d4c129884717de0af260ecc1510d9)) (q (ReplayFast.packedGroup 6 0x1ac0328307067a11942984d7f9afe273436f892b0f8a25443b386110c2a178c4e24d858b26360e6b88d8198461b6a6bfcd77138235f44d88d7111aa1f144a88c729afb01ac0328d7b860e16a423183429af3118c3804d7783e235446b44d75811e080a6b9c1870ad535c61e4853a9adf07c404789a91adb088c4d04b9d830e1a9c2b58b9d123d35ae0f881871ad30a246398d67841a35964ab88539262214a6b1c9571ac324c44744d5f92b62e141fd4d5d8e4218042ec4d5b8bfa198a6acc58f13492e3e1fe8b8f115d32f60478cbd0dc1355e2ec89c4998700d401984f2892b0144026852f006a00cc27989b51372330c35e84950d861b3c23a89cd07b213d425b806700ca1b7c495892d0f8a1eec45c88af0866348c04e807f0f83089c07344f19a0e1f0448c449589e2125435a4d559182237c42b4d539176251c48f4d51830e26926a7c42f15be0fea298c08f134113c6028804d006a00cc24c84f10e3e14c26a6c17b0dbe14fc611cc23125d319e6338d229a97061c6a4c1e90335330e66189b909ea12dc4da806700ca00cc6a289a11a8f026c0744d45811e348c45787bb11ae35060bd853e998702744da89b907b213d425b806b00ca35044e6843311721f14456892b07f60b543708585068a330a6a0c04d0182019c03280331a82088c6a1c09b01e1350602680c69a7f31944954d3d809a00cc0864d3b814e10ca69cc343136134de0338065009a03a40788217018d34ae6958200892b125401a803309d534d639385da9a6732942ec4d3180d601a431d85fd0d2934be0f486769a5b0f641fd4ba19742083a695cc65108534a630a87669a4f13742554d2584a21d72691c3d907f934860b885429a3f313c4e047cf80620d4444b87ce9a3b05ec5f04d1b8e4a1c8c4d689bd1a330a0c5cd4d178e3e1e6c3ac4b6d8d9a2db268ac71f0f361d5a43ac95d057a1f0e3e188749a2718942b44d118a021d9a687c3d9099a0ff424087429a1b1cac3c74d0b83ee083a684c3c90ce9341e1e4867c9a0b0bd42b64d038c4a15aa680c3e30f5133fe13e820e99fb12dc16a842299f7061c2b64cf987ba0f7c55d4cf7909e254c3fe4cf58e4a091a679c6110af133c60ba808b019d1eb649f87ac99df05ec1614ced82f22b0e561804a99d72e2c1904aab85ea0f2433a890f12a62aaa674c1f1041d339e2e985cb06d20d42672c7110c4a2d92671c173050e0b02670c08b04012f4e0478bd299bf05ec2a14cdd84a60af266dc1f304a607fa592c06b00d21e6c5924cd9848e26b23d5c6bd0f55335e3e780308f571eac4e289d10e16133435c8cd31399335613d824699a709a439f8cd1971e2512667c92d199b1eec4a28cb49997118c23789b9134233261ec8cc7811e0ff2662c35d0955330e65d89b08f571b044da47a98f561ea2660c2f5085d32f665e8934997f253465ecb8507f932ee2cc89a4997325143dd8cb7925a1b6a65ac2690e7d32ce047820099630cfc4d84caf809618cc3f188d11215329635a8ca5093a1d5a656c1a1091a122407a80f9069e0d2455d476d85061db244bc93b112d32ae1f784ae99530e141c0855a994f19142bd4ca595fe0d6a62fc30918bd328e1c382e89943191434b4c938c82270263dcafd0ead304e00c80d497ab298422f8a5297271c7c3918a8916b713ec5344b5188aa0cbc22d4b23860a15e2562cc7b108922464b3880b112225c45c98ac49123202c4b38b5112da16640008965013a003400580090dca24ac49689330f8a1eec3df8951115e209c4488199033a2c8c19281bb05d62e9c4b783ff16560f5c34e897308b613d428d897f0ed61d9c639814f0ace2d6a5d3c461174d2d464b3880b17262d444b88ac580161b7c5628c13125a25e44b787bb108a081c5a9825104d225ac4be8725175f1afc5ea4b5196a2202c4b3800b0dca24b43dd8845175e080c4b7869f19252d46000896508ca202c4b3809d0b0a2d442ca858f12de25e44ba8baf060e1eec22c857912aa13d430886390c8225dc4bf87110ecd327e2d3857a97a32f443704c9d8e261daa64dc71318e532664ab8c9797f21b6a64ac91711212e4e405800b17261a7c5df4b9390162e4c4b78b8f175d317e32185789727202c648800b0012259c64989710dbe2b14495892d126625e43e287bb0f7e22e44a88845104e080c10386a504d225f43cd897f0a0230ec3b38b93085e053c14582b30b1e0e8462f4c93901600044b2809d08c20fb45a8845509ea2e4a648c00b191f07c45df4b939016027400586dd125624b43e287bb12a221141018b5303e225ac4b4822104f60a8c5c94c8d8bca156a645c0ef01da04c404d4c8989ee14fa631c2eb0b0530fe1498c3a98271b7c5e8cbdb17472dec4964b6585121da2562c0090b2a07a436e8b650339202e405897b000225945d18ac50d921b14361896912ea25fc6448966958b1a7c0058bd11826080c42286b90f761bfc411822312d22b144b34bd18d3e1a74006800b0406212c35c87c10df622d45e84ba390161a7c4bd800b17461b2436386c50d8625a44b8897512fe1c24144850112fa1e7c4bc861b16b21dba5d1c97b10161a7c0058ba3040621143dd88230b5625e42d0897518c6259a5d1c80b0d3e1a744bd800112ca00340058ba30406212c3e088b50d721c045e8c46d17a12e8e4bd880b0d3e00044b2800b0012) (q (ReplayFast.packedGroup 6 0x37fe497893111b237f627b8d409bf71e6c03580691bf616b45c44dfb93622c943724daf934213ec6d74df9926224bc36f4ddd8b321b92062c09d018a27546ee8df78e2613ec25b846108d611b44dc89b1139a0f8421988b91182254c46f88d51256256c6b88767139218446f38d949bbb03144ea84fb013a12dc4d08ddd13720f8421988b912a623546a04ddd88be27344d08daf896e3532221cc2d0a7d03162028411018a26b46ee84431b5d30960bd8c249b0305ec6c0853e964b16142c6859313822c944e44ddd9bba1b3c6d74ddd937213dc1f0809d135207dc21988c111be215c67f40c58e3e125402680c509361e4436786cd018d031604e804d054637744dc80c507c213dc2368433139a2d7e5af88b89bbb0a8c0268461017d36462a28d5991be237269bc6b5096e102c1f68d371372268427b8d4c980700d40198c0309dd2a761f68a9c9aaf1c2c2f3873a9807126c3bd872b006a00cc3de4acd867a26c23decc3709e5126e24d872b048d1eee5db87448eeb24b4548449b8ea200cc13c449983e22b3224ac775135212646ee804d006609e424a89ad1686126c08644959bba274413487751352355c4e684951806272427a84b7179e07cc4a289490f761ef446b884700ce019429d853f079205ec4d889a108d2088c422c0f10f8b01fc10047759bba274424c8d59096e014402680330f8a1e043ba8529093609e413481f11ba22f3c6c847c59ab226e424c8d57139a1b0c24a86bb1bba274427a84b70f8a1bec2368df113421a746de47c5896e13d46ac89b91bba274460189c90b0a09a40f889a503d207fc4218845108e1f143dd87bd1172208c4368949032e0aec39f820b1beb1a742194df39ba21cfa6f8c46d134237ae0bd8d3b1bd337b429f4de58f7a211c0ff4d5799a237744e884b7196a126425b8ddd13a22f3c4d6872b0e161c344e289bd092e355c6f1c2690e89355e2f285e09807377424c8d59096e01440268c030efa1e743ba8529139a125c36f892d0f7625146ab4bcf8e1e2f3a6abc9d104d232d43a2870b0bca355a601cddd093235644dc849509ea12dc6f489a91bc627342d586bb0d9e01ac03486fb0d2e11b423486110c8237844d089b1134a27040bd82f50b2214fc60185689bc7274403580691bca1844320863b1bc227044e2870b1bc637aa6f7c58d0db53796367806b00d21a5c34a85e51bce24b43dd89451bca1cec12c8707135a0a8c3c74de9896e12546ac89b9093237744e884f500d601a46f489cd1bde1a5c6f3892d0f7625141348de49bdf1844320863b1bc227046f78de38b0a379c49587c511ca15a417a8de29bdf27444e2870b00d601a46f5c6990bca334439d4de98d8637a43208de1138237ac4d24ded98ca23526f5c6bb030e16ac37d846d08d226844d8817b05ea164429f8c030ad937a603580690b561a5a6f3c5850db9379603580690e7e1d1438585e5138a18ec34a4de38b5a26c26f0c6410c7627042a389c49bbf251439d4ddd9ab21254028804d09ba14a26edc051009a14ba5d4c6c70d762ea26ecc61b0ecd370e384806b00d2370a6ebcb1d12853756351856a9ba7013406b80be9ba3253c42681fe9b9f19d46e6c9511b97254c4874dc998e6371e4a887c5128632d26e2cb4b0e7d370e34c86970bca18446e0c73b16961d9a6d8c259135935666ac849993aa36c44e8870909ea12dc028804d006609e4134873f12861f144a8876b04f60a0c4d6852d093612641244dbf8e5e1ad26dec17b1b7709a46dcc53f0e7e36de5da88d69b6b019c03280bb1b67088c0774db1892a014402684dd0a592b1e563886c9b5f1c7c35a4dad8c2636ae2a385689b5307c40ff4da79b360b026d2c27b0f1d1efe3df85e5122a341a278c4f111b9368e068809d08ad367669a89c49b3709ec6c6c6110f1d2e9e05d8ba6856b0ad429f4d59806600d428d84ef0e3e1254599c6bf0ea71b341f686b48bbf181c34a4495806a00cc24a85df0a3613aa2efccc3092a13d401a803313aa13ac1f884970936126459989c91b1a177c034806b0bfa1a543088d590b0a366c3a98d9d0f8a25443b782891b4326a46cfc6d50d6936762c2892b0db616ac4e64d9b8eb2366435b8951139a1f1449586da8bbf35642fe86850bbd35662fe806b00d2365430886390d3227043a8879f139a36644a887c51256356436d4d998ece1dbc38a827b1b2136361f88d8d1389365e2d28b889b1b27543888d8d0ece184431289c10b3e365603580690d2e1d343494d938b4a1a5a6c6c5b500d601a44a887c5125636344e6879f0b562e226c6c6db0b0a01ac0348051009e1af430386930cc6362e36886b4966700d401984eb0932125c24a83f113aa330c27a84b700a2013c3328b3313521b546c589b11b1a27346c489c50cbe34a44a887c512562a4436d89c10b0a30c26c8c249135934a63888d289b1f18443b34d8d93aa13d42318d7d1382363430d87110a8e1d9c4ab87bd11d216bc035806506860bac2b4858b1349362e6c28d8b139936366c489c49b171adc35a4d898c021782599c9d5136a13d459989cd0d6e361e36386b496672ccc36f4d7f860e2702599cd85136235fc34e869b084e260402d892b125a24bc3e287bb0f7a23944a888af11b20ff41fd853b05aa0f046c389c10c36161c3b7856b0ad2071c14d82c505fb0bf4599804a9b0f) (ReplayFast.packedGroup 6 0x13c0288d951ab61a6260fc6c5183d39565c482ba9ca7358c3b34e5181d22682062c033006a031427744058b0a16342024ddf84f6086a6bfc65f0af535762d0857a966716bc72448278da615e22efc9470bca377a202ce49136103164de88271c7a273420287510e9203144e48d950f3616144ea84fb0e261b94497893112ae177c3b5441180d601942c285871afe0d0a062c41113622ccc4ea8827018a26f40198035096e13ac72485850b4635744e04b33880a1d2471e89cd018a26f40358065006600d427582e51c920cf42c282eb166626e41f084f7085e34de69f86e4882338f44e684050e92209c35e80c5137a12540198035096e394427584110d9a34dc3cb4e519c7a19943d284048bbf09ec2ef4e4b8c2a360e2ed89c48bbf01340198283135a043412444059c7a273441380c5137a12540198035096e13ac2ef89c91b0639244d88593080939260358065169d360e2c28e491382168c4d88405880a275427d8d829c9310144ea8d5d8c363572202c06b00ca1c7c70c89b907c213dc372892b080a254c4d888b905ca0cf4720c2eb085d357603580650e2613ec3b3895712aa2544498894712a623a446388d51ae226c4172833d05d615a43508547091227141a38d5c9c7b209c4de84951c52272471089c50e2e390471e85850b5e16844d889c1134a184c1e48e4b1c92393e38f878c9c9327242d789b1079226942c28e489c9b07a433d4e4b8f3239264ea84fb0ece07a44ac8e478cf6391648b89149c7b39044138e21138a38a44e486bd018a26f424a8033006a1bec3cc874d13aa13ac27d8e45081215ec172805113820c342288d291c7a26e2722c6bd0ab539064138e21138a38a44e480c5137a01ac0328033006a1b0c36286c90d8e27544e089a9137218542a3850b09d634a44ab8931111e23a471f8e41068a26c4721c589189d39062c28d510ad538fe16a82e51c7226c271ec95705aa0b9449889b1111e38e62c48e3585ea0f241904e218e422b3a413c0c51c42209c4e68e311c6a1c847124ca58e4201443cc86c3194a178271ac6bd009e014432f865d0d961e645a34e318d7a013c028874d0c02197c32e86cb168d209e71089c90c2203140358065009e00cc0288035104e1794300865f0cba13ac71a8e311362168c1a24e3585ca26c4718cb25079238ae33a8d4f992e244a413ce211392184435e80c5137a01ac03284b71c56270471889d51c6a26d41ed882705aa38e471d89b106860bac18389b90a16353a71dc5931c6d38e62c28e378db62e8e5d183fa904f156c2c285a3136226940f486db125a24cc4a38917115e245441383fb0cf60c7c0ce4e358e261af425b84fb0ece25444a988d51ae226c4719c5a3187138c606286bd006a00cc24a84eb1c56270436589bd096e38c42ad85a30aea26c470f84109c631af438f8035006613ac71589c10d96102435a441193720f8427b84109c570144710804f0aba1984715865c9c5f37b42174e2d8d9a1142715c71f1c4b014401a835b0bc1388630886bd137a00cc01a86071c4218ec31c89d5138238a44e68e2509d538a6303806b00d21e7c713c5ab0d31389627d87130ece255c498892f0db616142c6855b05ca26c2710c6070c221af44de806b00d200cc01a89c50e2e38842cf86410ab61a644ea879f139a13ac27d82e50ece26c4711c957126224bc371ccbb0dc538864e286070c22031424a806b00d2013c0198051006a270433185470f361a6427585850b5616b44e689b10dc224cc48b88eb1a3e15a44dc82eb0d9a387e1f6845096ff22d45bf82009c3b167c34c4e1b85061da270cc6cd0f19385e30d82f51c2b31b43b34e13814e34ec1448d55041d384655a88ac9c1f082c2b74e0d841e2bc410645df80d601a42ef47df8fbe012a705c5b30ab537de00387b1125226943ef81850095347e30886411bc2347a6f8c2f508692dce5b986da9b5f164c3caccb91aad1e4e3c986af0f29365e2cf855a971307a44d243198b2a2692062c9bd092a00cc01a84b709d613bc062846108d611b44dc89b1139a0f8427b831913aa104659286e1080b1c7c497892b1262254c46c88b91ae210bc4e482f50f362e244e086cb0f190c6623689cd08c226e427b846b1362032425b8df7063236144e443198e2612dc1f084f7063230ec0a78767039618444c0805b1b2a1614371892d1256251c4a988c711721224246842f073201d402587e112121fe463980b08633255c4a8893112a622f449788d5085e1b9418c853a818b03142028411092a12dc4d08daf139a11a422f89b113720f8427b8df113aa1c4c7058d9713820bd421788c111be256c70685ab1b2938366c789d49b2f1e7c03580691b2d382e4ea84f707c227241e4853b11b2237449888df117a256c69d8d29135227143648e098e421ad26f8c45f137211a44d8871f0f321b0c3c68791171237c44e44e07864e381600c89a49c07168437e4df188d226c41e4827b08be26e40bd853d1be223744d488df054621cc66e89ac9713184403580690c8237844e082f5085e22fc48b88eb171215a26ffc6071a2d2e262c28b889b5f268425b8daf13921b7c4978dff126226e446c845d136238061e48dfb82f615126d7cdaf13aa1c7c4d08405092a12dc3cd8dfb1266245c4758dff1372117436689b108b61e3459282eb0c2219046f085691381)))) (q (q (ReplayFast.packedGroup 6 0x1ef2620c06b00d218e46204e9d88d22cca74dc8b112623a664a48cb49d2f1cec74ac48107f53a4e49888b09c3b0c2c2bc4d398c961e3245ac9c913aa14046b847ab8b421eac4e286c5080a03140198035096e22d44e8870b1b8634e427983ef0d76371c3ce89d50d8a30ec1418e1c9b8700cc01a86fb0d7613ca69cc6c5138a1eac45a89d11392179c3858405096e34e44da86bb0e02370c60189ad04b21d044a2894710da395413e89a9044626944d08e9183d233ba6e1c9d11392179c38589d50a022d546944d398d8a27143d588b5006a00cc1fa84f2916b1014062806b00ca12dc26e86b7136a1bec1ec87990f3e27544e486150e2214043b3895712a224c44a988bd11aa10bc6b882eb1a711eae2d089c5116a27443858405006600d425b8dc309e611b44d087ab0f3a2754747c5011b791eae0198035116a13cc20787ab0c1e156a6e1c8b50f5600d46e1860f006600d4279840f0ab5370e03580690d2e19044ea840513a212dc2808dc2916b38a420280c509ba26d42d083d9138a1b140278051139222d43cc89d50cbe140430a87110af21d9c1758c6c9adf31ac21748b5896e101436280c50e4613744da85a10f561bf42138d6f1d1e2684239808f199622d446f884b018a080c0f986b5135a127c1264e8f8d8a01442378e8d861615fa6b7c405018a13744da83d9096e09443aa855b05aa0fec45a88df1096081c6b781fe9d13088c4d44d5b8e463a244dc480192622002202c0c5137210144e68d5b1d170fc436386b71ce935de6bb89589d131b1c6244d5b9ab610144e689b9006600d422f84f29ab712dc0628405139a27446ad89a9092a26e436383f108aa027466186bb0d6a1cc44d68e890e522752744c70905263a0a743c1e905813a161448e8383e2213c65a4e819262211c1034e1d98b226b26adc9b9080a273436380c507e200cc01a84b709e61aec6ad8c7d13a938162d587009ab7274422f8db5134205ec35d86c707e21ad439889ad179e09641418c2198422512698c949082324c44474405937212540198035082234c436d84f3080a27044d2859913622a7622e8a9c9a63274469889d50e1212dc6674cd980d601a42f28e1c915f1b0435a484f9292214c1074411937234c44ea841113920314027804d0e46381436886d5138226a436f892f1262255c158828919ca27142fe884f0ea235443b4871519b1213e4ea8289018a13744da86df125e24c44ab8933122e23ac4968947115e27044c0805b12c612dc6ad8e57109e16143b4876f0d361a7428385050ad215ac1fe83fb058a01b45744e059c0a26e2738c6110b05213e4e089d51ab6395c2c286db125e24ac498895312ae213c738485990ee2162702c0c507e2381273fc2d50ab539d639186b49cdf1c8c6244d7795d615a2698c411139203141f887290d9a39bc3cd8d311aed39be01980351cde13ca202c58d136211742024e6f8d820314612c7290d9a3122208ce6f082211744d883c90b2611844d084b70db630944974e6f9302016c4b184b7136a39d44d48e6f0da21b344e089d50b0e2a4430d892d126624bc4958947122e24c44a988af11d6255c42782890ede1da428385050d361a742b4856b07f60ff41628ae900da39c273ec7110ed1126e24a849b0f2139ee1f88af89c0b38140624e798cde0b025b3cb67064139de36a8c489ceb1b54737c0c507e2330c702c72315f135de3d586b499ab07c46ba48058d3a32d2208c0c5092a12dc6bb8cd5100a27041f886d508aa02ec4d0845105d627442088a91125a24cc4a38917128a23ac6ab89c50e5a1ad44e886c1136a32f434e86a10e7615a42f28d518c22176a402ccd5092a03141f886d508aa02ec4d0809d08a235dc4e88411096e0c1c4d886e5125a24d44a388df128a20146ab89c50e5a1ad436089b5011e38140684cd59aee274420880c5092a12dc4d48e751aa2270436e892d1256251c4a98945109e355c4e2872d1aae2714368809d135239bc4ea87090e7e09445e781f1135a33541074e6f8c9639e26a8c9a91cea027420880c507e2125473784511cee275439486dd125635444a98611109e39e63cb827b19d135461758d51135139de17589a90c361b746a8c933122e23ac6a8856e9cdf15746bb89d10822199402780510d5e1b347374e759aee27442088665018a0fc424a804f00a2115435786d10d9a2704737c66113aa186c36e8709018a12dc496892f128e24c44a289571aae1cec39f8769154227142f2825104f626b42ec8e6d894209226bbc411018a0fc424a898100ce019402d8963096e13744da86db125a24cc4978947122e24c445788eb12ae39b44ea8e6f08a6115417586d10daa27044d4861b0ad215bc34d86a10a921da46bb83fd0536141403f8ae901d2020c4d04e6f818a0fc43918e6f1ce71b5457c4e71841e1a7c3b44e6f9cda275420886db1256254c42789a9013a33a414489a89cdb125406283f109ba26d420886db126a237c402892b12a6213c39186cd08aa027473680bb135207c4107827b04fa1e4424d89ac9cdb268404e8e6b82f6023c0674e698c262712208c593082226c254ec6d11539399e3cd86410d96393a732c7131cb5398e21785691cc32bac45f4e5f80d601940288e5d861e0d0a72dc6db1cb32ddc3b34e5780d601a430886250d2a17f44e24d959c8a21c26adc06b00d2) (ReplayFast.packedGroup 6 0x15a26e5c67511cb372c47248eb922e1844475856e9beb0f84523492f8d4210d245cc92b12a622e4497893112ae37d43b34edb8cee3b6639e8ed7976a244276ac2e30ab53b4e1278247025a2ab2768c04b0fb61f1a441c93b11053b3e39685da9d9b0fbc26e875b19563b2e255812d15fe00e2764c3050afd2c660b2816916312fee5fd88b89d8f163417a86db1a7e10da762c94911b2134c39f811d0a7d3b0e28a876a9d831b4c2bf4ebf814e10d275ec247049a0a840864ebb85422c2275cc69f1d6f2b2436f4eb589fe150c759c393085d3ac601b82749d5f1b1c11180bb043d3ab6361879d0df53aae1e486130b12179c33a4ea98e521cc45184ea594da1cac5124ea384b228a2750c38507a13a7e0fb8e8f84fa083248fc91f0d4d3a2611286fc95df061c57748b1830e22c42b44e558c920a943c74c018d8e118c6004e3f8a4a0162718c6071a2938be15587909b870aa402c4bef97de08026a9c1f303e22822699c3ed08be107a665c2ab0a4a1e42658c6c30d9a2972652c35d09611f6e49d87da952f29a42348a3691d304dc30548dd8d4e354c21748bd8f4e1e3245ac04b01621f8448487f88f5707cc0ff46e785460882250c4a1152e101406286e709ba26d41ec87ab1382109c035806500a212dc65889b105ea22f44ea88b50a0238ba45ec4a1152e1b9c35c87ab092a013c0288cc30cba38c465248b195da0832250c6e709421e6406287230d8612543c8827b0f562a5c4e484b7080a13744da8dc30d7222c446e88e891632a5c4e480c50dce12843cc87230d8612543c8827b0f5612dc20284dd136a370c35c88bd116223764988d32917b2a5c4e480c50dce12843cc87230d8612543c8827b0f56270425b840509ba26d46e183d90d7234cc49888bd199610bc17a89b108de268469d817b135214fc15188dd135a237c4398d9984a61ef2699c86f0f3218043ac82511ca9332e06286e7092a10143d589c10d721c8c26e89b5152e272425b8dc309421e6475084ff199626c423789a1018a1b9c20284dd136a0f6425b8cc6999722f444787990d861e441ec898100b600cc4b183c905ea162419084350ade0b5c578860113521d644a8c2a304e91ef60bd82bc894312dc24a84050f561b9c06284dd136a2a5c6e189c907b2013c028803513aa19842808ccb0ea21d3437984a112ae25443de893112a60b5417488b1117a2354201846f086614fc06589a089431eac4e08a971392186c06286e7080a14043918d9909421762665c4050dce031426e89b5096e2a5c699895712a224c44a988b111aa332c45a89b09a6710143d589c10d721b9c062872309ba26d425b8495152e370c4ea8051009e198428089c90c361dbc14489a90d9234cc3d58a97018a1b9c20284b7092a13744da86011b8727241ec89c1009e01444e2865d0c26330c4ea87110a021d9c4ab89511262254c45888bd11aa10cc45a853f136211bc4d080cb1a45330e3cc86c31c9d2a5e71486e78dce27240628cc3080a1eac4e08495096e370c2368469134226c42d589d1152e27543848e8e952f274403580690e521e74583863b0d3227142f2870b152e23a474f8d1e9c0f07c45714dc38dce27242d58e0713aa1b0c3ce8dc29c0f1b9c4e484b7080a1eac35c8cc30b5627042138e0713620bd44e8806b00d2019c03285011c7e1a4c3088d1112ae25442ad893112a6105c45e88d5086e14fc04e817b1ca138fe38485e50bf627143128b551a21381e2d88e5e9a231c246884c038e121cea373c0c519861ae43d589c10dce184c30d89c513aa1b0c3968c3696671794449c1e90cf91b9e2028cc313a203141f786b9096e3a8c4d886e711ce23944a38953128a23546ab8d71138a14043968e068dcf1eac4e084051d4626c417a84b713a2330c0628c03084e3a241f786b90ad21a6c2a389c50e5a2ccc4a389451c7e224c75586e70d692cce45d8b329d473a746614e89938216142c48e5f13612cce46b898100ce019402d89630ade15a43508549166626c41e48d711d4a10d427f89a1013a2bc474480ee959b01ac03282eb05ea2b3271fc4b7080a1eac4e089d11986031460184951d421ae47548ea311271cfc5998e3f1362224c44783c90b12237c498891911b219ec15c85449d5327440628cc307de1ae438387091c0d3a8e754858507de355c4e2872d0b5e26c44d282f51d4615bc0c389a91d4f1b2435a4ea391ca254c46a8d710a02381e35a86c313a9300e4e880c519861ae420287ab1382125425b840f08da11a44d089b107920bd42c48c030d3a1a847038ea10ad223944a988d51bf5381e2c486f31d522524498888f1c0d300e3d589c1198611a44d88589080a0bd406283c908da268420789d107de1ae424a84b71d4a251c4a28ea31d4e1bcc75585690c3627546018bcf13593aae34d8ea9991a1cea753c58905ea3a8475385689d4723944758953122e235444588bf1d453a9e34d8547138a1cb439d85e50ab61bb435a4ea5911a22ec46b8ea3864e10d406685449d431844309861b138a275439686c30f193a7e2c889a4996316bc72e4b2f8d9208823dec06b00ca255c4a8893112a622f446a842f1ae20bac65847ab8f56168435c80c50d8a101425b87bd13a2137430089b50ab60f6416a83fb115a254c45c857b0c9627542808b2e8f7b1eac35c80c50e5a1b1401980350e6a)) (q (ReplayFast.packedGroup 6 0x1b7c7e2cfbd12593f0e0f48d069f833d947dfcf831f6b3ed47decc1519b53eee2f58ac09f733e0c4a04fb78dbe24ac5ba89409f6b25544a04fb383be19ea7d8c297052a2b0a7d7c5a50df93eb63648fa89f3f1b147cf4fab8d9211b47d4c2230dfd3e9e07c8aba9f4b1eb43fa80b09f471fbc3e94fa187920c9a7cfc5a90df53e76031805f0a853e6e4de80589f3307cc1ec84b90dbe24b4495893516f6228c6328f979ab210bc7cacf8f0a753e4e1298f9183d2232a7c7c2d107fa0fec044831306d63e027c6c1f311453e2e7b780fa9f131ec44064f87828601d408980fa9f0b088c37e4f838e2a1c6c5364f8185ba3dfe3d488789efb10bc2198399062614ec46a8b750ed624ec14a88b49ef71fdc3ef4f79914625527bbc01507320bfc00388889eeb291c27b8a449ee729643258a569ee33a4c4644f6f97e62a627b6c93d1ed71c543898a249ed31c5449e4f659eca3d9e27d850114a93d9653084f714d93d8e0fb820c9ec312f45344f5f87560ed41a14f5d878e0f045614f5b814e10da7acc01903393d5e25e8a6c9eab17fc2ed4f538bfe17627a8c70f0e1628a27a7c17b0a813d364f4889313ad3d2e1da830e9e931c343858a649a07151c6814953897a299249ec9411279251e3de89e692830a0c3b5493f8c26172249ecc73141124ee149876a92730f2400c83269263149c1dc852d00a6059c330857508ad14ae029852e8a4f14ac02a852692531c3c3848a30924f059c060492580ca008a491c9e3014e2842462c91f12422312480c4210272106a26dc4db1201248612f873c923f1c343878a24923b00dc0854917914615b4484c42b0421240626f8038918b2314512870d0e75238e35d846911bf16a438048d184fa0aea465c1f704fa061c10688c797fa0aea462c4bd144923062a089150cf921a63698220803b017400e401b80ba006a00fc05d003d0076007801c8037003c00d401f801e007a018c8690061001e43480068ff721a43fd47cd90d21f32025c8d100951ed646887b48fab24243ea47b792121eda3d9c9090f652276484889c8a9b24a42a643eb92520faa3d8c9290f611fde49487f68fdf24a43f747cb92521f2a38ec93f0e3922ae49f8900913324fc44c47ed927e1fb241cc93b1071218e49d8862905b24ec4164819927620623f9c93b0fe5205e498881680fb24c403e48a3928e247a408c9471021049e4a381269143251c463485d928e217240ac953102921de4a988c48fc721dc3f147d990ee1f62430c87710c1201e43b8806874b237c1d2483d91be232a41dc8df118106d648b81b48e3b24f438e483992721c7241bc9410e391a9e49386a6906b2494353481792421a9a40ac91d0d4d204e49186a68a9b238c2a643eb91560faa1d2c8a307490dde4508376839b20f40e641b5907606d2408c83703691fa641a81b48fcf20e40da4155902e0552093c811024d1f8e40a81268fc3204c093407d8fce01f23ecc7e900f9012e3f1804a8fab1f8402540318fb200c23e9c7d300611ede3ea8030800f1edc00347b58f6a001a3d9c7b3000d1ec63d880069e8f1cbc2f14cad8e3232b2769c72f1da5346e3838d1a99071af46414af180222bc2574c01315d13d16397824689371cac24d476d8e2a1db261fc715187d31763098c5c97ff151c5ff4f338d963cca764c5a31d9102ce00880b283d701840f540938016024a550c715154102d600880b481630044058418d802606320c5c0130315063e009818e8603005418042ff802a0bfa16ec00d05b92c4e0068b1285bf003416f4af78e3e2bda552c72d15490076004801c8037002400d43cb80c60f2a00fc009003d3d0e3848a9e9e831c243b44ee78b5e3b9a58cc6c716313a860358ea09b6b119c6da4c878e4e321a620c59f188134ce35d8d3296531b4459443d580d60f52573c72b15cd0f4603583d087a701ac1e941ed80d207b20f7c06903dd05fe033817e8303019c0c04b1583522c520bec06702f93cfe1bd835c9d4b3aa47524f3d827609e279dc3090b053ce66e687689e6f0d642ec4f358d220eb434c4f338c823432616cc2d0a8523ee48b88fa9e5f3cbc36f4c5f8da2317a618c6d118613c8e5ba8d28908f24c442348f78a16291a3eec94711ed1f463848f270c56012c3ee893f0fa23c8c2f785ed00613cc630185d906f6156a797c945125917fe2ff80389e5b048c39f47db8fb6012a6d5c2f51b553cae2b3820c9e530c9c19482c505bd3c9e2698f2584e21cfa791c73d0e7609c413784d100613c860e581c904193c7e14d8f1d8a0e1daa78dc08b04e208023ebc03111a21f5a78cc50b1e2f0f842174f158e163c4e2f3873c9e2312f45234f0f8a86245648a891711b53c360f880a70422355421b4f0b976a22ea447c931111e0c9a76cced90ce93c266948b4b1aad3c1e04e82109e0b1c2439e486590ca012a3d6c7ad000d21fe468887e90fb24a443e4f03837a06ec1064f018d4a34ea453c8a710f724fc43d4efd8c221d9477e4eff8256026a77ec43705d615f277dc2eb06853be617585789def373433b4ef58e1a3bce25e873a9de3029c4ef4945928e251439e4eef8c221e5a776c5e50d313bae3128766955f2abc0254e6589f63992229c6b108a53ba612881fe9dcf1b1c2318c709dcb1b1c6384ee38bce292a770c51b0f2d3b7e084816a9dbb2dc436d492f925e) (q (ReplayFast.packedGroup 6 0x119c3fa86ff0166088c10789f0a05b13d404e8c0aa0570fa43d84301858a0c02549c6d5152540a635d9024a04f0f2430a8674a04b117c36386faa04726fc4c98ac2a04333bc46889ef0446287280fc4b70a754076189853aa0373f1436e500f87da11844dec0bb08a91d7e3af89bd201e13ec80ccfc714d1405e0398202a01f26f47e44fcd8a963efe1f388a29f2b061454d475f937a209c7c18fbf151227545038a8b14da3fd40f98a7f0ebe29dc2c785470dba24b445183e907ce3e548078a429f2b163c36e892d182a274c7ca8fcd15093e562c786dd12662bac722892d182a151c6c283c90c2612ec33d856b03ca3e527e6c1f313aa1b0430381ff04a23f32594c1710fb621e23afc9d51fea29fc5038a6d0ebe2ca45218fc51bb93fbe230841a8ebf07cc4e9897f07da0fd42c2859f0b461b745428a43125a24cc49a8d850792305464a8d59096e12fc25d875f08c227bc00c8fef110200c412d81e5034217ac0da501597221d9a807c6c107da0b9422e900ea02712ec808c3c30a75403e5e1841a96532a745948c310772059c296500d8c0e1a3a805cca907a11d7e360875f083d402612d81fe9fdf14ec25d8f289c7b220c43c49bd8d82209c7c1845f0d8e1bec37f85ab0b4226f45358a0515162a0c53a84fb1fde186c50d8767044625744f687c304a63a424dec6c108be1b1c37d85af0b4216ac2c28f831c7a13d470f82eb137a27545038a8514ee290c7fa83c914fe151c3098569163a3ff64878e4c937b13ec4de8a6714c6186c7fa8a650a8e15a457589591c353f060c38d029f273e4c50e4f95802607cc5a487b10f5609743e94e3d83e6117c36086c70df616bc2d58e3d13aa281c5428a4307922f0c360845f0d8e1bec2d08a770b562a142c283ed08363e542a788490eae39143908a7f0c26393271ec1f31f0625044ab88471f2a38f45e14f9994f20f2451d4f978b4216ac7f383c914e13e5622f86c10d8e1bec1f68d330ebf106c03f854f040209443af48279f063d947e0882714a229ac4cd897d14be2a2c25c81f312822d661ec895712b63a4c6358f97102d209e7b28f8316b2209c544897f133a29845298f9914d9209e5ac8f651f06209c7db8a5c904f3e0c7b28b591ffa400c7ca81f3148e29a453283d91fb61b7c531892b18ca2dd4217893b0ece0bac5088611104d3e560f98f8312820f844ab895b1d2631ac5fc88171ab210bc36f8015149e25ec7ca4c85990a24aa803c6d30af540166ac853a9ffb07cc7fe8585148e29a41ec86db125a24ac4518c6516ea10bc3b386110ac23fc45318a650b3e34a45334ffd83e616144a083e112ae256c7498c6b17f2205c6ac842f08661b6c00a880b149e3e5625c8f949fe31af439086010bb21d5c3ac8aff20012d6635e8f651f062d645308a5314da12e41ec81f31fe2400c53f8ffd0a8e2374451881505d60bd445d88d7115a290c219853b0a7e0ff41fd83bb01960b5419d846f13dd3ff60f98a6114a60f6425c897f14ee1b1437d86fd1ffa27bc239808f0622348c4568c6510ee205421784330912152c0508f769ffb07cc4e9899d12fe088c50e827d04a63f4c7e5c85f11923df6656823a96b33d947c18b59148a27e44b889b7131e29541ed81f309723df48018a591282255c4aa89591d26205c45083fd0a9632b4244809101121ea41a485bf19ae096c0f181b49efb16ac2d085af14b6295c51a8f6d8c3630bc6b84b599eca3e0c7be90030d7a3d947c18fcb03e6291c53283d91fb6298c36286fd1eda278c0478b5912813db611682231fca3db27e5c1f320061af47b28f8307c23f2c7ed8ffd13fe28ec7f78a150d921bec237828304a630ec7fc8946a0071af439086010eae1d642ad8387200304ec2754ffd87c20bd47fe842e9f973d947c18ffd07c21b64217843305d6202c7e586c50afd3f2e00a81f3149212e47e589409fff37b46b84f7d8b5e16842d58f7d148e28dc5338a6307b2385a7fbcb370ecd3df61f081f30b5e16ac36c8f7d1ffa10bc219880b1fed3ff641d895b12813fde1f0801505ea28cc51e84b90c361d9c7e5c95712b63a4c40b8d591f293df61f085a10b5629247f38a71137e264c25c8d7111b2235c7498c6b11420ff41fd848d0912023c04480f71ef93f067b28f831f963f045358a5f140a2a2c1f086c11fee3ff450d893b1fde255c53a8c6b0d8a34ec37d846d13d93ff636486fb08da0a0c12989ed1ff730ec3de8ff98f8625727f7c93b0526061c7f74ff78b5616842d78a8314ea3fce70b8a409f833d947c18fc1140e298453681f307c227543608ff104a63fcc53b8ff514fe151c46e881505ea210c521820108d20b9403f86fb0d6210827fac6c10e4218045e187569fe71b041f081f31fe2094c4e9899d12fe1b1437d846d08d227bc5218fd302f6094c43788d90f7a33bc29f854304fe0a040f184bf09760efc5614ff18b5616842d78a8514ee290c17a842f11ba31942a388d514fe35c43908601096e1d5a7f7cd651ec53fb617a8e629fd73f543b54fe983d20aea7f3c5a10b5e28e27f2c9571fc7211c66d4fe192ae25544ae884710ba1f0c7efc201047a1ef415e811300de05047eec0fd01261fbc4064fdb8a8e18944518fd992aa1d9a7ebc25318763f564ab8fd3908e1eaa7e8c3b706153f3e2d086c50af13f365e1875e9f973f047e4ca891f8f) (ReplayFast.packedGroup 6 0x1adc5a84c7b93aa2d46391860118f5044e5a881f3210a044c4f78f9384a63072089d085140e3f1c54486b713a626744bf847b04a63e4c5309087143a044c3d5508f8d8a29da841c46f182d044e12981f31086212c60a8ab510b62e14436820f047a415415e82bb015a044c0f1908301f9421e35b8f9314c20f64843508d87b22982845c27d143942165038fc71512274c4ce897f03e6421453083d9211627bc047825304fe0a040bd82011086212c60a8c65170a35644368d231d6a33bc26784cb0fb6078c66b508b940e3f1c544908514c20f6435b827d143a421e36482230dfe1bf42379087148542265bf8d22a10f094c0f987ab1092210c7228bcb102a16142d585a1150a29dc0f483c9032e158c33d50858d6e07cc129827d143a3ea44f7808f02f608044258c15181a21b46098cef148607a46008a849f531b1c2338fa8a107203440787b10f6e132c83150818da602ec232830708ad41fe0f986df125a3054101808f011240248288b4912562dd44998bcb10ba1da43b585070a0a41b40df81c503920654120819701fa166440687cb003941f602e8061033941ee07984aea0f306fc0e48196a0db1b7c4968b7b20d941de16588a2a0db1f6c3ef8a9919ae40f483187b120d70f7c0448b8ea0c70f7416c83fa96a33ed428084f51fca0a0c3b48b51045a1af4831506997f2217a831c72320d200cc202906a96a307cc1418253183a11ec831906d1fca1da43088fb50a02141428384f50e461eac421884d182a216c49b886d047a08ec15e82bb01e6044c0e2805f03ae07a40f186df150225ec4cc89eb14ba41c434a87db07e2286466b84b50daa02ec1b083a716a20f42838c1f31332272c8388843156a216c107907500ea08f2838c1f320a208040448999139641d48388850a0eb083c7908f7b016541ce36a89bca0e3217411e8bf5047541be60c853aa0db07cc23d89a3130a280c14182531fca1b7c3b4876b125a141c2828c1510ba4144100823d047602245fa506791ae35c26dac9a9134236d44dc5063a0c61adc391822d20da419c27a850120d241ba833c22d0e4641b435b906712ae2502833c723108e419a837c6b70e4608b43ac875709c609d2836c6b700661284835c2750eb541a6300860715fa3b2c1f88a5b0c2a2962418c0fd1062069a831d0631c352e963638ba4a0cf1eac128906595fa1d6a831c957108e418c12887aaa0c71adc391875b09422bf2830c46f1f3d417e2318344a0bb19dc33a81df1eb9416e2d586fca0b30f742a58816983b023c3de8c1d0401415e1ec8432a0ab094c0b982bca0a70f6440b505183e60974827c091040140e64ae87c312aa21744ab884703e60a0c129823d0476080415d806f01fa06e47b74ecd84b63b3438387150e322a2c5298a7f09ba1afc30087569d9b096c81c8ecd151611ec820ca0520822a1a826c201022a08f2825c5cb06d2174a824c06f01f9411e00c8328a083273c4cd8a5105063f7c61d87690ed6297c1d184f50a0e3f8436e858f0b3229d454e8a409fc324b449b8c1510ba1f0c81d4ecd845a1c8c76689d514a60fbc26e86bf0eb61d5c7658601208209d2766cecd0d7a3f8281dc1f30506094c82347ed8fda024a766c6bf0e4613743ab83ef045a40ec4a084f51d9a32ac255803500a22a3421186011e7d40ee35f872309ba1d6c1288fd4a073096c23d903914a22a2c35d90490a02297c8128fdf0b561684541903b14e941264a08fdf92ba1f0c4aa885d12ae211c0f9828304a63f7a81cd03913aa410c52950398d6e40e47f0c9b51fc213d42808a4507e22bf47654bf5838a2fd2823c201047a0aec3de82bd00de044c0ee80930fde1f7a765c7230eb63b2c2574fe183e611ec14182531fc21daa7eec06f1fb941165538758a07340e4821c6b70e4613743ad875707de3b34300860d0072410609681370966108c81fc3b11e7d40e635b872309ba1d6c116803304e940be09b82749fe30c1c7604fb78a922a6a413c6390af11d7e430895c84b71d7c413825b151629b47db8fc896831af45a04fb794a612e41ed8a0703e61adc7c98b8313dd3e4e36384670df61bfc2d085ab044629dc7c98a8484b707cc3af88271f0640bc12d8fb709f6141c2828a4712e626444dd8a6b0dbe24b44958b7b182a2dd47f88a990fbe40e44519009207a0fec1fe82cb01121ec281ec4cf09962b02804c1f3201140e6523899112e60f741ef87b09f731b742c2858f0b32292451986d11669096e7c1825b14a229ac54384fb12821b1c25c83db12ae257474987c3198e27b423386b90df616ac1418253057607a4541425b83e63e0c7f28fb909f6141c2828a4712e626444dd8a690d6e3fc454c87db10f640f44f190391706023c0f98535099e132c66b825b040e210c4258815170a30341ff8c1305960b7281cc4fb07ba0f7c81c503d8d8e119c37d85a10b56298c533903b8c36386a81cc99112e61eb27f8c2950ed218443168ff114c940de40b88a10b8a12225c1c08f1706331a81ac7211b1139361e48e4ca067132c80850319ae227a2817c1f3140a27dc4fd83db09f640bc5018b610ece18447f889ff1fb634a44fe8a010b3e30c462f900d0d7a402a817c9fb13ee12e41ed86b70d8e13ec4c2896703e6109c14182530ed6255c4aa895d10a6205c42e88a10f8608f424487bd01f203dc16989d70f5a))))) (q (q (q (ReplayFast.packedGroup 6 0x2a1c4f58a5d01e61c8c1f886d5017612bc25a845b0e9a13841d78ecf06b942ce437885f0a0a141c23d871503e6094c15d823d03ba443c4cc8a9917e603f48598b81215d443e85286dea0ff1c5483f510d8dbe2bcc828429784c21cf40d6823a852b0a5c14a8a98a2170efc1788326a2130a0c8805107813a21a2882c46b15f530e63608c38a2070de41e8510184b21ef287fc6b918a9439e2cf857a865b3e542b5411382260cb4873825f1eae2ef2877c283211d43b65da8bce9e23133478850e7865a08b40898929050641348478973132226ec58f8843109a2dd44a790ef0ed542c656087d310fa43b2847c4bd09f62f3c5a5876aa093292430d8a4c977b42d45e7432da1620cb452983ef140e274c4bf847b03e6044c12f822d1252439c8268bbd15122c7c42488431096213464a8ab510b630344a7823d04762f3c39e81ad09a21edc40790c1041e28747d589ef211e11a4521801901a603440b890489f571aec7d550c1829201d407e4bbd977a430487eccd1179d430612f81f3040201fc8048a530d8208b4494904d13a625fc25b84d11bf2108c3e9885f05ca1fbc11e86df148643040378935029205040498c0d0032034a873d0b1065a044c12f90b514a6281c1f790d715121aec12f822d12522f3c793873d09a217943d588491086212c64a8aeb18ca303487385ef0be629fc542872d0b5640942ad8a6105ca3b3c35a8a430c2218e43648a77143a164417a81870add439e52989d3133a25fc56087d310fa439c4f7908f17aa11a4521801921f609fc876d0e915320bc4876842f05920b7a87dc14f028a034a876c3bf05e20c8a874c15309fe2a62847c4b70d76107c20d8afb00fe0b545218019182614e419485850b22423c37d50e78d7611b47d6908aa1af2ef458f50c9926e1b7a5d0d00903622b140ce432da16211ec089822d12520a0c5d089f707de097c7f5904d130a268c0f9825f0a0e141419689491286211c42d8b75040208f411d876900de2fd2196c50113f213d40f9825f179e12dc29990a50dbe280c35d86c708be34cc812841b1c3e01fc2c282d505d60cb410089f5109232541904ba1845a24a45d04c2b840a01bc0494bef9432435c4f54ba1a1d20fbc23d825f209a432485a8ada96af16848124adb84be3fac5e784b70db207cc12f850117de2e845ab89a7136e1b1c22f8d3304b601fc56d4ba190162d245d0896896af141c12f873d16ae2f3c268904d03e643bc3db80030022261c407820f01fa214442e823c97df2f3c29a850109ea12dc0f9825f1856439c02e89b7201e34cc605899f00fe02745f780d2a1cf2f3c29a85010a0e13d412f873d16ae134482681f321de1edc0018011001e263c407900f01fa260c11e80d31002217a826c1f304be4132864c25f21da42d423d825f179e12dc8648feb21ce25ec648cc9112d143b612f90b508f6097c5e784b721923fac5e7825f09ea140429a90e7185730ac4b8900f12c9439e87390ef0dbe2662874d0e903e6097c8768a0d21f2413679389491286211c42d904ca1f326cc4b7847b03e6097c87c876b12ae25544238853176a21741078bcf047a052426890c0a1f326344d9896f08f607cc28090ef21e629145da89df21ef0fc4363846704b543b64c689b312de11ec0f98fdf18761dac87690f321eb3c9c54a8f1aa1e7141428381f304be43bc4a48943108e216c5ba8201047a08ec3b490f181022fd2877c5050a0e07cc12f8bcf0e7a13445ab8ac10fae2a6448190ef0ed2255c4aa884710ba430411e50ef8c5a188c2fa4b5783e62d5a7d1cfa3012543b6104847b219613d4875cfdf0ed543a64d9896f08f6293c36f90e783e6097c496892b176a305442e8b75179e3c9c11e876b09a2141c86050e5929a356429f501189a24042871c7f30161438621b842f00f202c286fc09321bb01b41f28432a1b7189453950d9877e150a86bc4f50a02403c52e50d580fe34ca869c45f08da2782868c00b0012000406850cf813a0882866c7d7120617d2865ca0d13be26f4522500f8daa403a864c1f304be272c4d983ef0d82017403186df125a24cc60a8c95040201fc21182d505ca26bc2cc8328a18f212c60680d0a18b17947674afb8d822bea861c3e500ea10ca860c1f3201208043db806f101e03f285fcbbd201142f60a2853ea1773e2407e50b1a146044a016c1f31292250c423881710b608f411d85c7034e00b485850b98112081285bc80919ad2d5e80481ad16ae210a85acfd3129126f636483f108ce26f2859c1f320a242c6100808901f942be1ef808907f942b6575881297cb144c5f250ab874210ba854c51318da315a853c25f214b24b460a87aaa1471334850cbcf213f252484ec847163d41be282906e9f0b1f6c7c28a98a137023406a5099896e09443ad50658e46419284bc5a718613e1666b90630f593b36280905698f71b247c2411383e63b340898a8b18f627b41418f92a12b0f741ef87aca127118c22a50918fb62a643ef87b119ae40f48315087811e42160f98bbe9faf1ec40a4880d01f931ee38a8a051f8e2a1c141825318f63f5c52f4c7b8d721b1c2338fa90df6286c2d585a115063e4453a4b99908630545ba8c3b0ed6297c27a83f10d8e119c22a825b0176286a12dc85112aa083c3b5809d1731044e766825b02261c5438c8a7f1f8e2a2435b8c7a96a3) (ReplayFast.packedGroup 6 0x3b9212ec0030e2a07cc12e89a3130a0a0c1298b9913ee3fac27a84fb0a0a14044fd89f90d8e0fc488c89d708ce26f422a89f1013a096c1078c1510ba21648288bf512ba1da25ccc00304ba281435b822d1fd613d427d850113f627e41f7872309ba117c60584af083e057c859809502150976001871503e6044c12e8d191336273c528828304a644644f68feb09f6141c282850114d6297c5cc83f122921b1c2339051143640e4550825b10ba2fd27f5c28304a61c547f5402b8d7200aa7e9c3d9085d3ed61e4861b0ce934663cf8fb51fa61c540f98a4d14ce265c4bc89c71a3213ec1ed84b90506094c4aa885d114208ec656848914f245761a390349f6b3ed47f2915ca2c302ec23380ee91bf11bc46f4db38176119c6d9515f85a20bfa8aed15d1fa70a0c12981e905763f4c437515d88f61c540f98a4d132e271c4f4828304a61dac61d876911ea13d452d86c707e226f42338a1704b6305442e905117e93ed67f1886f226933862d4857a84bb1c54670825d14d613ec7da48e38d8a238a8adc87711a909767f2825ca2b30a0c889c2531fd1097612e811300061e7c38a81f31a320a0c12981e90ed60aec27a84fb1eca21bc4f18c0b10a6403c04e820f1421346638a8d1914cd09760898003226e097281dc6bb08d216bc17283450ab60d041c28fdf87520f4a12ec79f05061c540f9876b0ed223d427d8507132226ec5338253226a444c311886f0faa211c407825d0402020407e4ce180060fd423d828319c23f7c81d51578792411a8aac72d22a30fbc878c6bb161940ee4e7899b07de0fd438a81f30ed630ec47a84f50a0e297c363845f1816027487889ed201e286c107825b17322ad442e886b207543c638a876b0a0e23d43b489cf133611ec0f98253226a444c437886d108e217412e820121e208ea670c283000611ec1fa8715045a45447ef8ce0a2a709445514ce187de1aec26e87230ed630ec27a90d319c1454626e872308f60fd438a8fdf22261dac07984f51955452627a85012291453e49280f0a29b0944100514b88d22bea8a4c9bd14bd451e1f78d332166025c65584ad006e1cb41d7835ca247448c25540038226000c39a87a0a28b16b48a1c5fb0ab545063f78092a27f133487e513d897a428289dc3c70a7544ae1e4912aa27320b40d34ba78daa2e9a897c4bf225d44de4ae87c3226b0a0c6cc40039fca000a7efc7151fbd44ce1e48d71023e150a898c3c50bd219d2897c0f50919000e38a8003128144b64508492a257165c823512980320c92893c61121cd449685984b2a247058c25951218da61ad288fc5fd0bb544762a1836d0a7d446e5728422a0ff08ac10d4fe18e422be214ac7210529000e001871503e608b427a84fb1fc2280c5438a691726137465580f3050641fc889c1f304a61ef411e90bf90ba21b283fc4fb14d20fbc2808a5d09ea2fbc4f5846120fe210c60a8ab504b60834368818714e54106859841e9fc313ec00183f50e2a410436f892d10ba13ec27a80030e2a07cc7f089fb0e46137465580f305063ee27f0c6df125a141428384fb00060fd438a8283217e26444dd8fe0860300641938301065142fe42e84f50e2a07cc39184dd195603cc7dc4fa1802a003c7d0898aa16704ac04b508785262ade2c781870dba2adc7b14ce199563384255507f8d7e0fbc39184dd0836107c65584ab00fe04ac085837b04020154026825106ba2a9c5514ce18836107c1bd8a8c9863168c6184bf583e6080411e823b011205345fa40038e2a000c4a084fb132226ec4fd8a4714d20a0c83f40038e2a33840018940852b1af4300875c800712dc0f984f50a02000c5028a0313ee27e439183f1095e03cc4c2896713461414283871505061da414a90719bf2217a14ac241047a06ac0e2903d1531000e28285070e2a000c14a90b29ce70dd4560429585064462001c5050a0e1c54859853508f6000c14a80611396269c36f8293126e1f0c16042958a021414283871520e214140f990bf0dbe24b44958c15156a2d4c81e8e730526261c14a40038a6614d428084f5096e421c36f8003126601744cf89b7192a0fc436a80bb08aa116c23282eb135e166419350878e2a07cc5438a5d0e460fc425780f30506094c11e885b10d60af2001c4cb099e141c23d871503e642fc36f892d182a21745a98cd710120a0c83f800301fa3ee6129823c99c3338488781f30a0e14142808fb91346261450189f713e21b7c1498aa120d624b44958c15156a35d483a4fb98a0a141c38a8fb9210e42ce4d9898d149e3f8436f5087a10e286414991189f731404282850703e642cc4d9898d149e2834522829315423ee4496892b182a2ad483a820f221b01b410150b3a21a1404282850708f61c54859907194320a4c550825320e142ce0f986df12562ad41418e73a0fe00440098215130d338638a90b3128214048898a51148a1c8c1f885011ce6291212ec1f304ba3382889c08f222a444c88cc1f31f25445e3008ecea22b018c02f805d0a8a035440088d8a2271414843897b13320a540f99095170544460c8856ea16742cc7e38a02a1671c548598940a21f1c544a050b38e2a141c2828501216626cc4c68a4f148a3f847dc50b38e2a044c141876921664436031805f13961514611cc230dbd42ce7f186110a0213d438a81f310be42cc12e910d047a)) (q (ReplayFast.packedGroup 6 0x331a90eca8b0d9228740f886c514ee1abc90e522184d207fa90fc5fb0bb53d6e27f8f5aa42b1b2450e81f10d8a29dc357921515164876503818704d207fc4218ab5041a09ec13e8a312437091c90cc24f242f04b413c52158d9228740f886c514ee1bbc37586af0d52281c0c392151462156c90b875b13aa2d048328607178629fc5368f83150a294c2a383db1146162c30988e70ad5485e0c381f104a207fc4218ab51d1d485635486ef0ab6275490a82731565485635486eb0d5e27543ad8ab3242704bc12652118d5e093a907c2591f21483635d8424a41707040d2520983d2165433d484f851207c44278f42a40f1a8c0ff52058e560a8c1235201802a4802901c45f08a1480656091f6a3ff097c26191fd84022e041fe51fb8d9a148c32a8796a3f3057c05f51f7873e47d60a98a98a3e7083c0e382109e373c9c34f8f1aa3e302040fa820097af107c210813b17ad2afe53f8a770e0b151c55f47038e061aa438251ef8a1e315a8f6c137012d47ae31c857aa3d30f8c3d651e788ae47961da830ca3c70b546cb51e185ce365a8efc06300ba0ca44d750f585aa43d28eec3db0919476e04791d98dbe2bce57982009c2b18841788e14a3af2d7c21951d59bca255a8e9c3f118a9473e38a885f12ae473a863c00b0012202c5a490c712c9474640388c2a39f08ec2de8768a30f0f640449186a39b21844a751cb81f203d404951c9970a20d28e3c1e1057547161ec89f6a3871b145a351c19ac231ac8ce51bf811e304a8dec06300c219ea8ddc6230ed146e616d8320a08b1c8482251b78d521ab422851b5802a004421a51b38fb646c63e3801ca35f151c45151ad817608828d5c825033946a605d8868a34f1b4c2c151a58e2a0a0c8898ff90ed530a605d8c28a347165436e51a18b4615ea8cfc3af0619467617a919b8ad21a8421751998d8a15ea8cbd18f04c6335c26885f10e75098e26982630e7d465616f887d0fa5464e0f2867ca3232364762901119ad463e130918d8be61cf2670c6c519c1462e2d68c38a3131b4c5c85187816210ca8c2c4b71a4945f60fd8816a2c305ec16050e588ca41ca858c1871ec5423e36a8b3c82270a0c3de40238006008c86b8a89045a24a458f88491086212c4268c15192a3194606894f10da2f3c79384b7099a294c7ab83ef0d72275484789ef08da044c20d809517ad423e25b84cd14a63d5c1f7914b1486134412f8a0713a626744bf8019211e2f548808cef04fe0a040f190b0a11f12dc2668a531eae0fbc8a58a430d72044c03f902182f6304a7e4cdb70a892e868728bce822712dc7ab83ef083d008e001811315163f248be84f5140e1e7c54281e904a6274c4ce897f03e6336c4248843109630547228ab518ca2e1443688d119de0b0c81082bb143a27bc0b68179028e14d413f86c921d6249452191610b2e341c7b28a6109fe43a43ef87f70046294c857908f1a5a02c416d843515820c5c5d040238e4613d4116802308da1374655809501de460e0af810aa3030bd4190508f87ae0f641ed8a6114da1b1c23389bd08aa287404e8cfe804713d450381e90d6e45dc84784dd1eca1b1c22f8e1f00461084175886f05aa0b942088a430792165c190517f8f961f4a8beca070f3e2a140f4825322fa294c66d8849108630547228c6510da234467782c3204228744f7816d0d9243ac4928a430792165c33d861122c229841ec842f05d60bd47e78a76804727544688cef0586408450e89ef02da1b2407890eb004545f6503879f150a07a412986b719b6210c60a8c6510da234467782c3204228744f7816d0d9211b48758701124a290c2d080ef14ee027405d8a6105ea10da8bdc2c322f31f0c4704feb9fd60c82847c1e90846107c172846d148627bc677859710de104484751758a76051c2a25171878e0dcc33a516b8a961ec28abcee905293f260018fc8a22b0bb48b750f982f2048c29f50f785ca43ca87ac07f084543ce1f6845d0835432e03680b2a11f0b54172915714854136230841e9fbb06f40cd4c2b95ca108256dc6bf07de137420f425d87de137457d41c5908e0802016c3c913e9000e12e800315b60a0c38a908f04be07cc8798c2b09ea141c28285011fba13345e7894912862ed44298b750ed2071401689bb133e26dc87b9174838b004400989911306263c10a89bd130d00b60f9894310b608ec0e28949108e45ac02587d5153220cc407909500593f768798c2b0a0213d438a908f148e432c82690f89857097c38a81f30ed6255c4aa895b108e2ed442e8d5922d62f3c793823d052e3f7426884cd0fa61fbc61550f38e2a097c0f991710ed643cc2668cb3152a2f3a879d1150e2a07cc87a908f12de263487951759376267c4d389bd136d432e8658a46a2cf2a541005115936613340479114a1d711bc0154fdd936613348b34adb84ba097c001871503e60fd487584fb0a0e0a0c8bb9175209a2b6c4a48943108e216c1008fdd047945d627d871522ea2b6a8bbc3ed07de3d928bac94f0f8644026bbc62f05e635dc62b50eb87ea1c54141908f21d545ce1728420a2e342744ab516f87c610ba8b6c6c918a945ae0058204a2d331ac21c516780c6017c2a05165897a458e5e78db70a75452625e8bcea27b44f45334f5d80c63d7281cc4371fd731944454d198d8a1b245094bf58e5a361a5ccc45f0b42) (q (ReplayFast.packedGroup 6 0x1340288adb1f360314389850b083e1d9c3588cf29173019c03283d907fe01fc0478e5081df031c07746e3a6d60cb44e085010dc610cc34e86df125622e45ba8efd0ed51b8e72f89b1107624d4371536b9cbe26c419689c10b0a167c4e4855526da26d4360936b083614041eb8d3708654db62c286db12563194766536b896e14046c24e5f865a270403580650b4639241a189b505d62d7c1ec8501085d0cb6213898100d6019402d896326d614049b6892d126624ac5bd8aeb16ea31946fb89b11cbe26d41ec9057085e0bac17c82fb159a0d0c16a85ad07fe26944e490dd0c361d9c3b7869b029e0cb26fbcc6516ea260402d896305ea330421b919b0d3a1a841f283e30c5e1dac2b6814f1bed397e2ae84271cbe16b417289c9159a186c8cd536d884e1b6c9b5c55d00d6019402885850b1a39744d85369829e1f7a9b3c3cb0a854d960e58abea6271b2c393931292131a944844cfb8d3633ea9b1ca0914623f0451448d184fa07dc4689361a17e08ea9afc72f0bc14d763dc890ca6b7194c2ed51bb837a46ea921cb1d18ca466c21784370c5e1a841f183e52485466e58e8c6523354d6641e895aa6af0fb435d845f0835400e1c59002a0570f9c8154f8b892612240a581191f154d56392875b0eae09cc3055353a02214ec29f83bf023a2b0a9a8c9a900b14d3e668873f269b14d4950534b8ed223d496a81bf15314d265178e8f14354d1e5da9345996a4d0e1348eb8a4770fbc91d8caaa683024499d8beb1a4522761a9889d101d4cfe4d08058a67b0f1c265931aa67705e4267853ea6731ac499bc21b043e05940604b51868a2d441a0533594b6444c51150b194ae42c4511495180662542999c1e7158545be162916ea663013c026805107ae0fbc21784f71f350c6649683190dc14cbe09d812f04954cb6389850b0ecd4cae2358096a6530dec1ad5327825a042a992c12f02194c8e0f88acaa3eb0e548fa53218d96160a98fc6d10b054c7628a828d0edd4c6e280853aa63310d41cf8432a0f3061483c856aa62f029c06753158e5e193c2ed53138c961e3a988c79b0f1d4c3e0f18ceea61b057c060530b82be0432984c50b1a514c1e35f86b4a60b0f84981c4f7085d4c0605e92ff8a3a1152432c86505394bc600c92f0a5fb02f411052fb8a26315a97bc3e125ed4be61dd833ea5ef142c21952f58c223b3a979c69d0e6e38da978c2ef06494bbe0d8819ca5db133440292eb8d4a331a974c2a31a194b9e1468ac2a5cb1c4c285876aa5c71c7c3cd8790a5c30f8427b8432a5bf133469652dd87b210d296dc5490f614b6625583b90bb14b5e328851f0f2d4b560a281470ed54b4e3cb86850f214b463e188b6a59f07a41348edaa59b2ed443652cb8e161cfa964c1c703760aea963cd5508694b160fc83df11454b0e0368abaa5830b5c55d52bf85ea0f2a338c67105854af638591aea577130c386873ea5730f6c26183fca56f0f2433d52b584ca07fa3ecc0890fb14ace133817925414ac62668bcea55f18ec3d352ad899a495a955c70d196945fe8bf801aa553333443652a783a60ac28eac26903e24752952c26905754a8e0f88287015e083a827c267209d4a8636f929f97e20af294ec51305e210ba94dc7250eb94a660b680e899bb09f466e52978c2a39f2402c269011e1334100884b108e2e144a4880507f94a5627f90d896ff023c5bf8cc8a527089437f5291830e0bd4786528fa2ce1cf2946c3f906414a2e31587da85370a6c10781510ed54a2603780faa31b09bc8c652879a7e10d2942c3ef08454a0e27d87130ed6123413d80f304914a0626a873aa4ff0b1c1a8527d90b2084293dc6c30f1d47fe1ed91fea4f31ac4359878ca4ef140c85e5275815e10ca939c109049d47fe04791fea4e320544954bd9830e2f648d1526f8c262e762a38b9ca4db09ec27a8796a0ab0a0482a4c3d8c4230f2935c2c1023a0aea1b6c36b06da34b208dd26b057a047c08d8d22a4d704940908d22a4d3119422a52678bca3492932c9351ab224cc722867b056e1512931c1e11e4219da70ac5131c29498627b8d70a4bf097c797525d85323c843b4525b8512083292cc7151c35425e31c9096a4af1c2465a5255968a21ca929c187032d49460f488d0a49f0bd46d64d2b87b2023c6958d3aa49b05640be524b87b23ffc660524986823f7c1a2524797d614fa922cd7111b2235c6358bb5085e1a7439d52438ada02947ca5241902a250a56fc3d91a762b7c663523f82da14fa91ec5471cc548ee1d884b2a473180c01c5237830e152410880ad0f6148d621a92319cc215b2917cb8b064d48760c380a705ea164400c8ebf117e230c5e5880710b2066c06982b7042548562d8834496a30ea41874abf85f20bec54d46eb8d8a29dc3648a1d0d8e298437786eb0d5e1aa44ea81f1242a48745038187245e294c1ec923114860b8c5a88a7f0a8e48cc5598607150a162c55f88e711461c5c53690650e3209cc51852338eb21d5c801c13b00712d465a89002a463294c16a831105ea1644918856d0ade151c3088a7f1e620ba2918c3d911ce23b45bd8b45107634b41908533085d48be53b8a1d140e061c0f889d5208629b41f08ff505ca29fc52185470e2e0bd42c888a3245b239c2b6522984e648a2915c8590d4d48a65e1803907121d5a913c27b049148961ed92238972) (ReplayFast.packedGroup 6 0x275436593f90e765066385870d0e1e27147cd89ad282f0fbc6df53f9998a275436586c1009e013402884bd27c631f47cd4cc58a9a27344d486dd12562dd44968bb51302016c4b1870918063c7c39e84d109a633144e493f9275e46ae54c826b15813316026804f00a212f47cd93e3096e27344d486dd12562dd43848f1f125a2ed462089c52356310438489a900a200d43b38aa109ea26b43988cc4a357260402d896321eb18b43e8454d934a46ac87a89c10b421b1459689a5235643d44e0845f0a9a27246c989d51372504c3088d1112aa50565da8f42a82716848cc454d934a46ac87a89c10d8a168474e89b10a9a268400c83c9064e1044489940b972219d287ac45f13723a744d8854d1342006417a90f513920f24447940aa1eb117c87a89b8a4fb49f447750f58b563a744d882f50a9a2684250806b00d243d44ea879d0d321a5c2fd86111bc227142b4870b2796239a87ac17b05ea0064360898100b6258c280924311aa1ff4445853f01aa0c949f190f4a8170f244898892a7a316843628700a35726942a689a11d3a26c49e885ab235627229eac187003220940cc51ab879200648d553d19d3a26c44d2854d134200643e289c9079246ae0f488932356244a3e2c6c11d5a27544d0817b1d3a26c44d2801909421b047a182691292253c40087c301aa044c15e807f135a09ec9ea841e8a9b1284360846d0f8a27242d58ead13aa3d0c1348949108e153411189a927a2502a2a6c54d0e011f162368e9d136212841e486c104d2224c4898911108e2ed454f8de30d3e4f8c3e2841ea8231adc3ab540f88ce031a768ced10035502e0338065009a107ca0580e8a81b11ac20f4b6d87e22db2a05c3ed018d342e13e8d0aa7c7013c0268051099a12f49f189b4a8130af416181bd03d5501e187833ca80b0144187540383e20842a00c2511685364e3ce8d92a7ff0fb499889b8a7fb4d7431b53fb84f60a8c6cc89ac993f1b2c3208c9ea7f30f043108e2aa6d314046328b751302016c4b1869f0d4a07d461d876717ca10cc3d881cb26d130466088198a7ef37143b453f5899a300a9f9c50107b213342178f0b18054afe4c0805b0fbe1ee43fb88a9257e43829f8c1b103660b0a9f7c37506de151286cc50521b14fb656087c900394fae0368200a7d3027405d8e6b13414f9e27d8f9aa7ab1acc9ea53e5809e013402887070e261ad49f1c3ef1f354f863928d9ea7bf12e429f53dd809e013402887070e2639dc7cd53db99323d0272bc61b13921e7c72b46ed8dda106a64dc4fb19354f662fe875697bf01fc5ef53d7823e0af29eac3ef1a7a093a9e9c72b0d694f460f887c4a79f09a40f88200a79b094412353cb976a2a7a9e4c5e7153d4f1e308921ea78b0f842858cc0a7870bd449753c18c82160a9dfc76b029e10ca9dec3d91c6d135e13684d70e7d4eee26a82db07f5153636386c90a99350e03380650066350a9dcc98100b6258c9dbc1e126654ed62f981e70ced36c613d8db09d0f0f6403380650b2a07a436d8b8f126624ac03f8e4518ca03a4743809d086a0bac99053b3925631944968b7b00ce01945668d23086a01fc9d8c09d01d1364e03580690c82364a725c6111c954ebe31182991e814eb613585f31e5d36c615d82a31b614eae0528515086542ae1d190aa97cb31945ba8be4a753165c630c01918c14e9e1628434a74b1cbc2ec53a392ae25547498bb507f64e8639d939f85aa32329cec48125714e6e39887671a5218446c15399811e2e3a490c70f12410e561ca83a30ce94e5e30a9258a72b0a2457153938b261b6a9c8c62315314e3e0f482c2a71b16242a38feca7170c2c2c1538996ee39f29c3c08f040d4e162ca8d2e8ce319c42a1538382e214fa9c0c66b057d4dfe0d882baa6fb0a244ea537b8bca19ac3ae82510575031626e80c4a6f301ac03282e5067d3b7676e8c5ca6ef14e41614f2d982a2ed413882071d723cb274bc5e71d2d4dd657589591a214dce1ec8feca6e305ec221536f899a355a9b6ceab099a4dae4888bb51aad3a1e308864b0cee397e2f389c48dc7109c0338065009a0f642668b8f00fe031c074454d80ce019402680ee865b397c4d888b90b0a1b9449a883b065a140488a432d8dc626044b1832d00da1ec445c85850dc61b94495832d0a0201b4743432d91721614372892b0a0222e42c286e3013a0cb44e086e5125a30542cf89c91302019c032804f009a00cc4b1805116ea34a44e2936b0f6215341f280770142205410089a10e261c2412880e91f36274404d84dd05294dae72f89b1065a270445c859f13923bf45ba86e31d0e260402d80ab0fbe188c145876e9d0f26044b187ad0fea397c4d8832d138222e42cf89c91dfa2dd49b589a50b0a1b8c4c0805b0dca24cc49b8bcb0f863a1c05280190fbe188c0ef876f038e066a743c0b1029e050c743536b865a270445c859f139216143718e5f1362260402d8963015e02b4372892b16ea319428091151dfa2a6c14c86230edd3bf66328b75253a1884728c69d0ecd22e672f832d13821b7c4958b751172274438485010ece18442138051061615f245cc6df12562dd445c86010c0e27144e48cf38a0234a245cc6bd1cbe0cb44e086e3013a1b7c4958b75125a30545bd842700a2156c16a88b9136a0c2c679807f082e080c10381f304a24a6c4d64cf3809e)))) (q (q (ReplayFast.packedGroup 6 0x1e1c1eb86b307e23e6c71284b9138a42bc65e83fd07f6151c38b89a101220b6c16b881501761ec40fe82210fa609ec0f182ba8f0f1b5435a87071b4602ec110845b04f613d43c3876b13a9368e4da8311134211e404780191b454f56213840500661b041f6841b0846118404b4db5939216ac4e685850dc224b460a8427080a07c46da89b50d820fb488d50218bca181c69e4db5939216ac4e685850b3e2704370892b156a26940c381f1041a09ec4998aeb125a496c13e89d5135a1b343958de11a1a1a1c6da4de18c2237842b54db58d9a0fd44e4806b00d21a543cb879b0a3627447889346971316141e48b89139a16844d289c11b6a244c0f488930cf6179430886130c36271469a89d4979b00645e68d749b6b109c2028b89139a4d5c2d08585192f214c40089b513822694213806700ca00cc64b81f1030e4f5410889a1013a119c6a34c97934a36d404790209713161464b8b889a7b07e44e84b898db20f243328427080a25245c485e51cbe34f44ea87a527ce27442f385f10be62714a0786c1255a26d29f3c6bd0ead34f61e48b891cbe179421384050b0a00cc36693e70d7a1d741288af907e234f413a9323049e25444d453e787922e2472f891311b21b643328427080a27443d385f127ce35c42a184cd27c605ec4da89a10d823fba9f3c6cd0b0a013c026805109ea3864308867b27ce3e6c1f885530d694f9e25e84f909fa15140bc93b89cbf4f9c4ea871f0e4e397c4e853e792ae013c02680511a3627442f385f10be627149c8872d27cd503e332804f009a01443b0939109f63e6c1f885db0d6a1b44330539192ae1c249f688d91302016c4b18ec50a861d9c56092d527214fb62828be29713244c1e48585171219f26edc92d16f642bc4958c65122607e44e88cc91a5a268416a8ddb139250844ea871f281e1ac49f68601138a26942ca81e91a0e19dc4d886110c2646844e053ed83f2274435e855b0b0a26940f48d070cee4fb44d8542191b226044b1931b267a14041e4941da2de3e02a07c1f913a224b45bd8cc91342376c4e48d2d05aa244c7de89ad03f2274438f86bd134a16540f48d070cee26c49f68601138a184c2a689c0a7db18442ad85a31382176c7344ddb925a2dec69682d507b2109c1fa86d90d7a181c2ad859f0b5a270423893b295b324cc5e5892d16f6016c4b1859503d2224c683819d06da4fb20fcc1f9136a133456c8ddb27e71ae46fc89cca6cb4e8c68850278b2e409a8a2c70918a12b6656c81f9136a13347498dda95b307e44da84cd15b2376e4a48de295b345144d68ddb139a07e44da84cd1302258c4238c6b26ca26e41ec8cc91a46268403f940f15b21ad436486c50d8626a44e089d503e21c2428093f3102e2d642b08d1095b326e44da806700ca1ac4a0e8ad901ce027476689d5283f0a8c10d541d84464cc44d4541987e61ad2a07c1f9136a13344dc8d2d07b226044b187070e561cc44ea8f6718064fcc8b78943129a4da440a8d591f1e4c6a9b2d145135a376c4e68051009e01340fc89b5099a1b1c9b2808f198e4ae41eb93f998b23e6a9b2c427108e376c4e68db5266307c4910514583f226d4266870f04be427c3a14ddb83f226d426686df1ba724b46c9cbb51bc53316387825f251d310612c925095b300cc04d806700ca01346a1940f01cd2a36027804d00a21ca439587271f3626b44e283e109ee07cc484c54711b91f162828c568a9b1b2c9e941f98d82013c0268051006a26940fc85850a9a27043e289cd0b3216544d889c905ca4de41838c4105d626e44e2835d0e161b7c496892b176a319439d9331096e12f42118f9b121212ac56c8dda9213013402880350e521cc42978a8d09591f164d281f90a9a27042c286c11d3a26c42cb89c9121226a466293d104461f12662c45f0d8a3a745c8c0511d1924264d281f90a9a270474e89b10b2e27246c989d51882271438585850412331436289090af618443b3895d0f86064c14492a4921307e42c289a50a9a270474e89b10b2e27246c989d5041233143628b911211331625084f50a0226e4699845f1dca374c6054909934a07e42a689c11d3a26c42cb89c91b26275462089c50e161d9c4ab8853134a07e42a689c11d3a26c42cb89c91b262fb44ea454d8b1e16444e68e9d136107e64d2898100b6258c2a689cd198a27048a289a9030e1b74496893312562ed45e58aeb156a4fe40fc8cfb0ada15bc39e873b0d46242426884d30422083456087d3029e48dc9b289b90d9a27520fcd14513521b744958c65156a2dd44998aeb179624b45da81871302016c4b181f913721b344ea870918063c7c39e84d109a6242456093650ece3d0414c91f6a6cb260402d86310c5e2a62484c1af032d07e6175898100d6019402d896312120bd44d882e5067a11ac4d08d3b014e140c10882130d4607e49b2856aa7f315349fc89cca28b45149fcd3f9283e50628a2c6c10daa1b3c4dc89d50a021b6c499892b15d62dd46fb8d111362186c31282e5139245144e254198d824fe4a0c4cc58a9a27343608cc50da64fe4a0e941fa7c6506aa0ec6d3139a506635a9419135a50743948022a83b013c02680511f3612f4a0dccb90e755066027804d00a21cac39889d51f3612f465c8c02a7f31b04027804d00a25062662c54d139a1b04027804d00a21b744968bb5198a) (ReplayFast.packedGroup 6 0x101406293bd13690cb624a8e29139a250436e892b156a1b8c35e8573062200d4196859f134a27045c489b9081e367c4d48b578512061c5e3440f87da0ba2196c4951c5227344a086e3204201ac034804f009a014434986111cca3e6c19689b907e22d5a196c4951c5227344a086dd125631944968c150dc640842b98311084e1404196911526d211c4207915303fd2d5e35e89b9080a367c3ae89a904a24c8a4a0c4951c5232ec4e646e3892a38a44e6804f009a0144383871f0e461c944ea8f9b135a13ec7118940892b0c44027804d00a2272424a89d51c4e1b8c35986af172227345ab89c1061a162430d8ceb13a21c8c68d8f9b0a5a255c27d8c6b1ac2467490189b899d712544ea89c90dc61c1c027804d00a237dc4e2872d0e5e3e6c87789ac97231b8c24a89d513920f242c98b9113a207e472f8bf927252e4664c8d1a96af1b8c3578495009e01442d08b570f461c846bf4b579c4e1b042d086e30d5e0c448128b908dc7389c36084951c760c4437180c527ce1e945ab86c50b421ad41f68b9096af389c24a89d513920f242b982d51382162430d8b5707da33ac4dc4b57939212544ea89c10c3616242b98e3b0dc6389c06293e70f4a1b041e482d516ae33ae28082f50642466c4454b579b0e26e2371c9c913a237dc4e28e3b1aa212544ea8e27139227446fb89c50f4638ec1e48ceb139a1b8c384876712b635642a1817b13423eac8ea89a88dc71b044ea85010dc62d5c4dc4ceb939207e42f985f1092a27541e4857305aa016c4b1859327264f6c4998bf90516499464a939109a648041904b678eba1d6425087a4892b15cc188803505d238ec24a89c50e4e33ac5b389cd0d861ae424a89c50e4e1ad27fec7270ea52d9e4e4859316ce38962b982d50d7a1b0436d89d1136a24b40fc84cd25e633325b3c573062200d41748e3b092a271469a89c11392164c39383c90ae60b545b34ceb87de38925b3c75313720bd45b386de98bb192c2ed44959c7627241e4857305aa37dc4e886bd0e3e3a1c4e68ceb0eba101424a8c5d138133ae4e48e3b1bee274474389cd0b2633ac2f485eb079209444d2898100b6258c0f486e5126624dc72287c324120b0c30c861719db05cc6764c5d8b263172743c71f09421e649f34ceb939237844d24c5d98ba0bd46754e3b8aae15ca713c573062200d41744df78bce07e26e7c06b00d2389a6e5c73f0a7e06cc96a93529b6b13ec25e853a892b101406289b507b2125425b857305aa399c71d89c89b4707fc10381f5012535b64e28c978e5e176a2b9c5730d72273465d85730d7a274436089b5099a1ae44e68a8d8dca1e1e9a3892c8dc7013c02886610bb515ce37189b9151a270436885730ab640844e48787139a164c1e485e5272624cc722940a951b15cc2ad902113921e1c4e68593079234f44e285e51173184c71547878ae6156c81089c9006a34f430789c50bca1b8c20289b9009e01449ab8787138219742c489a5117227548138c97122522e6363871f0f32330c37d843b0d691e1e37189b90ae61b1c01a855b204234f4307804f00a215fc2bd865f0e3e1e6435a843d0df51b8e1888573084e1e1c4e086e30d8a2e42371c5730dc6156c81089c9079234f44e285e50f0e27042138311139a164c45c89d50c2a373c67948b98d962e42371c7871382109c2b9831100d601a435e86b90d8227444e6847103f222e42f289d50dc6164c4e486410d251b8e35e89d10d8226d426683d90d72273401986ab0dca32f449689a1176a2f3c37189ad054609e41234787884e0c443c386b9139a16346d186da8f0f15cc2ad85e5204234f44e489c50df30f242c486131b96493a2b9c573139a1e1c4dc85850b5627244d285a1138236d44ea86c305ea1ae44c0805b12c6154454686f9163a3194927842f086a271427f8503013a1c9c2ed86110ad215bc2a481871f2a26a40508d6d043d1be635c85a113820bd42c285ab139226946da89d50d860144027804d151a15441e4806700ca00cc4458327003226846fb88ed107610bc21a84f7013a3e6c39486b507de026c07386f901d137de17a83c911160c9c4878db513aa493c4e287270bb61844888867a951b1a741eb8a8d0d6936d617a83c90a02186c4a8d19b1ff915ce3c389b90b0a0c4436c89510b3e26944e48db50aa237dc4e28d3513aa140419684710dbe000c49589ad16ea1cbc2ed8e250ae64f949cd4d358c9634d26fbc9a5079226e418880510dbe24cc495830b1c8a2dd467989d50d96160c30892089bc30f2436f89331c8a224a6dac9b90db20c4435e86c113a226d423884cd07b20cb465e89d51d0e26824a8c6d9062225442d94d3d8bca180469e4d838d9e507a4a8c7871372270417a858512a226a45c489d5134a061c81089b90dc224cc5758cfb0ada378454685471b0525468108787137227042c283111712275436786e1125a2ed460a8da31b6a27443cd871f1a2a345c24a89510f2136d63678b1f135a1cac90286b504a24f8c75c873e9b4724b45bd86d913721af436089d1136a11c426683d919924ecc4d04b898a021b94499892b15d637da3c3cb89139240842d589cd0b3e1614370892d1b6a26a49ea89b50f0e1af44e884cd268d1e1e9ea89b50daa27344e086e1126e1f0c49a8c0d12562dd44968b7b134a0c444c0805b009e01344b18051061a)) (q (ReplayFast.packedGroup 6 0x273474e89b507b2109c028804f00b635b44d0808f0322274471484a100d60194456884307fe35d410382d503e6094419f89ad052a0c3c902865f200d14c60c889d100d2273401a89b11d3a26d402d86c916ea31942b983190f321bdc4ea8c811d990c660c889d100d2273471489c9006a26c474e89b500b635b44d0808f09421d6c12889a5040e07a460a853080d3016c0c889d1006a26c403489b526f2198c64982eb1372408469e86df139227144958b7518ca15cc67993ff13aa031636786b480d3016c104803506321a7c35281f303ea1b7c4968933125624d449b8bf916f630545e58b7518ca30343e180691392258c103807f011e26844c089b9134a16540f4819d032e0b0c15d801d259205cc06287c707f6218ca10829c95b3027406e8ecd1b0627524c0c0351362019c03293e908ca03a2034c05b032227440358069009e013402890210d321a4c3cd861113aa1d9c28084fb137207e47cd43198322274403580690632272481086990ab61e6c16a89d50dbe24b44958b7b182a2dd468d8cd9096e34b4202431992c607fc60a831892c7199436c805b03222744019825104a626b439289810d6a258c0648ebd045607e499c49818322274412989ad0e4a094436c805b0d9e1b7c3d28b670eb617945c4496380b6094c4d6819113a21c94128803312c63af40fc89b892c71b7c4998e4500b6094c4d6819113a21c94132826704a219944d2920515b217945b3453190da33ba0fcc6d51cdd03161fb8089041226044b181730a6a10bc8c382eb0fea3b043d682f91381016e0c889d1006a26c44d481f103f2273429886df125a24ac5bd8c1516ea15cc06289b5170611944dc805b05aa34b425b8cd98aae34940ff405b935207e44e685310dbe24ac55a8035136203144da8b8308ca26e495183d903e224b460a904f126e1f0c6328bf9130201ac032805b12c6156c19f85e520420bac0ff8ddb139210bc13284cb207a13fc29a93b915320a1416040c5935207e44e686df125631944968c1503e206444e8803513620b949bc80c505d64ffc88d4b8383f226844d489cd0dbe24b460a8cd48a6307e401a89b11c9201ac032834505aa27344da86df125a089c5ee8d430a6107e60fc89a8889f201c45b41f983222744028804f009a00d44d88e9d136a07c45c1844f09723e6c0fc89a1011e05ec6ba884b181a033c0538d5a98d31b1c73741f99706255c2b989131c52272401a89b108de26940fc89c11afa470c4dc879913aa0a242808cf30ede271469e8e4a970700d44d88e9d136a12840f8806700ca211c4298da9040635d4128825300fe26844d6846f0e4a03a43ad809d0f324df4107444f806a26c474e89b503e223644898c691342023c0bd844f170614fc3ff83d707b213d406789b9013a1b1c8494c69806a26c474e89b503222744035806508de0d141a182d505d626940fc89c11afa470c4dc879907b234b463489d483f338a44e481e903e2162c0c3832d032e3a1c41089d5156a496a0c8c1f904d21794649855b136a0b542668191135236a44258847170a252439f869d07f506460fc85e5192626d466c89a11ada06444e64d6d806a26c468fc6c919d7088c8754cd984d2023c1038b8125d932ee34d8766889f30545bd92eb1ae906460fc85e5192626d42668051009e013401a89b100d6019c03280330ab60b5404d90a1135a1b7c4968b7b17ba06441fd808f13720f5c1ed89a11f361194398834301d2113c35a4c93806a30e44d84b8997f212dc6ed8404964b07e46fb85e51ad9250601a89b10b5a272467989c51a7a176a371c035136201ac03280510d820b94331846b280d198e2138405006a43dc4d845738e3e346c4ea419183f2179401a89b10ab6064417289b4892b16142ad432d8bca34f47348676832307e426685e51cfe34b201ac035065a27441348191139a15cc4d486c9092a40846e7879d13aa1ae4027804d00a2255c4aa8847176a1eac92b89ad097a4f8c9fc4573865a27448ea8034881f211c9984035865a27440c889cd092a40846e7879d13aa1c24034806b0b561a4c30886b90ae60c44027804d00a200d492c8d110ece1da44d689b909f60a242078f9b13521cc46cf4191865a1254810806b00d21b640c885850dc61e8434c4191832226e4372892d176a198c4a086cd006a0c442b9840f1c4a1ad24a0c32d13a2013c02680510e521cac7cd91491359198e0c889b9065a2744372892b16ea00d41888573081e1b640fc8495204201ac034804f009a01444ea87a10e121a5466c8e250c22198c73287691f360a243968da083230cb44e886d9092a40840358069032227543d086950d3218442c28c991a21064624a902100d601a437186dd12662bac4a086930b3e270417a8191171215b20c8c6e3065a274436e893315d624ac63289370f861254034902100d6250434989a50b3e270464a857305aa0bd41908b25064a00641df81f906de19940e48187032226a43678db117223b1c95f8173029e0b025c8c04f009a014427a84f70f2e1ca47cd4b89892a01a4810806b0d26167c4e085471b392c961df832d13a207e41b782f5092a19944c0805b278646742b4856f02a214dc2a3818527e217d44558a989283347c24a46e3892a408403580690b0a16346498692865b1254810857305aa1af471489cd065a275468a8b25096e) (q (ReplayFast.packedGroup 6 0x1c4c3598f6518e62e6c3b38a0f04f61844123824f19b209cc52c810d0c4a057c4348a56a6ab1e6c91c53218dba16141f692bf14ae1ac42bf857b076e0c2c99086b300ce091c12789f9025a468c6238a5aa64309ec1f69321141e1b7495f8a570b0a0fbc52a86b30d6215ec2bf861116120a9c0b08a610e261da44ab8847049a09446d4532187da1b7495f8a570b0a1ac4760857b1d761b741f692bf14ae0fbc359886925e7091c975c24f25af04b498552bf87da163c4fc527182be093a937c6b30d6219543cb925f876a160a657c76911ea32ba801c1b326fd2dae23d891f16d500ce0199002a47300cc9aa5229806648a2559c033156548ce0199238a08b00cc8225203806648ca5ebc03317ad3b2e0198ecaa0cb00cc83250438066410a7fac0331fe93d560198f549ea700cc7a94bc380662f0a623c033188d3aee0198eba8bff00cc2ff48e9806623a2305c0330c152c3e0198b0e961300cc5844039806600e2556c03315592a9e0198aa695a300cc56851ff849a058499251f78d7a1ae454351f587b249c436f4ab98b1e061c55c86dc8d571aac12345a78b4e190c182857ca3df29ac9728a8a89b700cc26d51e187c213dc66051c387da1184210519783e6463e9388a90a30f1cb42ec4add80662b728a9c4f509ee32c43c84059806614942918058a29300cc5e1860ea2730a24542512f8d46084288dc6b118b538a671486dca2231af43908f309b8700cc3c7878d0dd605a46e150f78dbe43be13e8e28a15b114422d8465017d2bf6019872504e6090c01c8afd06ae12c25c1c0330da6087c2bf8b830af5424e154804ea1070aa4110502595221b94811c59513f9408676b86749fd70ecc7edc3f1096a2db42558fcd825e460a594cf291652150a7cac2f3077e0c9a7c7cfeb08693dde144876e9c271a7c34e85011c253da677d8a8b0e1a29b277dc7090e2629aa76eca830e122a12769c27d1c193af601986071daa48ca62dc03305ca2bec2ad890118b53946575895911da20ec30d85011ca2330274ec1870b2215b274bc3af06b53a1e32b87969cbf05a472f4e7f8986300a734c6ab0bb5397e0b08b9e9caf1aac72ac1070499392e0198afc9c930f0433a4e3f8a8e172271dc26b1c67079c15d4e29926e1f0c4958ab5125a21745da870f04b207dc5e7892113023d8c11e823b06ea04642f38cd7259244e2713c491091205349444e258c8e1e32711c3d903ee49c2010c033004137063848dc09bef1c246018b4b18e5376e0b98f5c9b9f49646d8cb4b1241368645189550ee13676354857a955300cc1ab8aa89b0f2d2c8874d7f96ea21dc3b587670912072c1ce8cae9afb0df41ae4d7589ee14ea6b6d2410e75356e25a84ab025e042a6a3c27d2201350e5248d3da5da2792695c50313710de61d3837907a5349605c84549a371c5c689d0ad1b5933de0bd9247198d33660198ed2992704dc13c4c3587b2237435382fb05f221647064bd985522f625eec5230ca21e325ecc6530f1d2e460e9865c971307c4053808f02f62b8c67b80ce970705945844b6780660aac6e14b25900a2782591c0331c7d2b66788873a95a71a847c74acd8b1649ba55fc70f232d26860f88d2a8cb71b044d04659806604ac01c44ed8cb2015c32d44e989d200dc27649d5811e461a4e8c70b1d2d2736387925e9393163c5ec49c5802a2afa14bc70f052d000e3b0800293831c447ed49b980263e524dac613271926c62c68edc935b07cc8ff49a992ea408a4d2c22d1ed1098e3878262934318248f049818e1e463a4b1c71b225d25061668f7692771c5c7e648df8a8e344a375c6cd18691b8e2c4924e8cc7189473e45738e5a4b5a298c72f15a5128603191f489371c4c8f74405802a47da196c6c511bd0c6635c908283231c5449d406b8e563952034c64b2641019e3608e3280cb1ae48e1405b8d861baa028cb23009f00cc02c404d94361adc50c403594a22a2c7668a5e806700cc35e86b90d8227444e689b5099a4fcc4a49344806700d44d8804d0b0a16bc2d685a3139a26944e489c103d22a444998bcb0066494c4d44033809e275401a89b1009a16bc4e685850b5a27242d189c1134a07a454889331c8a0cb449b87c312562dd43678033134233bc9fd825104d2094c4e889ad0ae6126c3ae4033806a26c402685a300661b8c4da4033806a26c402685af139a00cc4dc804f13aa1b3c2d689c90b462704548892b18ca24b460a805119b626b41518ad90441014601989b907b20fd401a89b1009a16bc4e6804f13aa1b3c2d689c90b462704548892b18ca24cc722892d16f6269403380651a86014403f80e9013a085c82b843517222b3430882d5241214cc1fd405193720f6401a89b10b5e27342d689c90b462704548892d16f601ac03283ff05aa501419e4033806a26c403380650066198c05d84651a8d013e01a89b1009a16bc4e685850b5a27242d189c1134a07a4028804f152224cc722832d12562dd43b080230f4a19844d68b2513a215cc9f389410809013602d819113a20144027804d006a26c4035806500d2273474e8d6d136a2684047831913aa12844dc84631afa07e49ee834513823e6c16a8e5709f62f747ec44a18632275401a89b100d2273474e89b500d601941ec84a118ca14042988efb085d0c6603489cd032227443cc871f0631128601a89b100d2) (ReplayFast.packedGroup 6 0x29345e989e8a9bb1b3c45e54db87e238b2a61d4c314c1536651183d91441535e394851f0961535617a88dea9a71c243888a7ca1b7436c53d54d195122a2c13492a0928f24ac49b8b750f861dac3888946a99f29d45398a49056a295aa66ca8b0a02297aa65c50114ad5326542850114b526d64da8a60a98f3fe495f54c59ca21b8a91eca5b150a29c453c94bf0c4a48f2a61ca4314a629dc266924aa9832a1453893fb14f152fe53882f5147926d65218a8514fe26d453b54bd8e121c2c53f54b3950229eca598a4ea977140452e54b999321daaa5bc7a50ead52d65228a5b14b252ce26689d0a96307c455c4c338d9630caa57c96115f552b63688456a957041c09b824ca9532ba4106527182ca49c2a53c15f018d529653a84c314c5160635785a50b013d563978f54a9470a3c1488a9882e305c429f815101a552860c2949f8c5215aa689c5471a2552761f7923b1e7e12ca8ecc42300fe4762a4dc4dd07de1b0483293e70c022acc0968137247612cc79f8422a93318f431f804ea92f34b41fd83db14a9523e325948e9bc3164c6f0539f9c8a325433a939f064152567168455061202e4027517f82f205ec8bf54938f261e5c38f87a6a923219c14e548f8e4e1e5a6edcddb058152366a78d069f4f03d47d3548ba22627c2a44c64121cd521e2cf8578a90b07a4a125483a6d201a2a40c5e7259d51fe2ca8a3507921b945b79208a8fb088405d822aa8ef27b449c8a829b8751dc6e187810efa51ee110844b0b05370e6e194770a46195c5915477a8ee1e5ca3cd45b10d151de15482ab1e7551d612f8921239b473411e5473a5c60aa4a3554718212013aa37c267058551b67ae81c7032d51ae9718af728d30aac0275467901203eaa32c4bd28c709a46f953118e3e192498854618842240404b40d98846036420d545f8e3e4c1aa2ed11913c9516e05e9436a8b30aac97e54578612515614f82a1009d514e6ac8542827304e404b5451a892439aa27c347091151361dc81692137074c027417582ea426aa25c64f0c9a013aa24c6430c8a013aa23c1ed0d2d51166238692a88707a476d4f3b809e195479d544180da02d212bc2571eb93b863948ee097e316545f892bea0f72f3c11e84b720f54f6e12c910127b621b27bec6491ef950fe39386510f2d50f601c82e7083550ee5da8ef4981f00643728c0f01a12e5e00c8b96a8730ea418554378caa195c0274bf197e21b92a1ac92508e203b2a19c2a30e561e5a62dc6c118b530be6178540a51718b494551b986da46e2943c3d9250e1b6a22cc06b1efa1e3a15ac5010e121334668873f0dbe24ac49a8b751ab20ad461d445388a61162a18c4c3092150be6999357026e0e2401c542d812a00e2554caa9095d50ae1f78cab15532aa4255534b86ae00e2961c7090512158c2a492c29ce709a4384886f1292255c95282bd1e8632d40d8934b023e39caa14c853102e1524706542782f64a82a12cac70575508e1118020a8431b1c22f8e1ea83f1c6438b8a24a81f11a42d88eaca58709a40f8876912ae25544238853176a083c65a8a9f256a080409183752585502e35b94078e4a1ad2a02c6d327ff0aa410d53fb8c4a394c68153f98b42156a9edcbb516d54afe0f491609fa315ec7e8857ea3ff250c5ba9258846708cc2e5496187da258453091ff24bf000c5114f7d8c8e013a7b9c021067938a613e8e2892c33dcc1f693db14be47fc51182590db20fbc52a87a716d6258465c4f7387da4f6c52f91ff144609641f78a550d661ac41eb8b6b12922fe47b98a57257e1b727b9ca55144609645b5894310ee216c25e871b136e263c4b8855d24be1e443c6827b03a63dcc32a804f0556283c0fb934f1ef9497e5118a5527f214a432a925ea7f313d42ae871b136e263c4b8816702d21e3c4348f73141e32b40fb827d047525861f686b10b0a4afc4b08a56a7b70fb48ff8a230d5a2f0c9ed93f914b6345401153f987da47fc51189f90d662f0c35693db0eba09443d58c15125a468a9edc60727b54fce155886927d3086c9f2c0b704554f6e4fc8a5b0b2a406a8c7c547231d4ece2c193698af6168c18553218cae1e3a8cbc547232d47fe1f683ef14aa26dc4c789710d664c84496892b176a2dd48ff8a610e264ecc12893db04f61da447a876b26d218442888a5f0e7a1cfc2f283750992176c52c85ef0c5a2b0a9edd32112562dd48ff93b30d664f6c990892d182a24ac5ba83ed23fe4ecc12883ef0d661ac4127810d02be08849ee53e3848e09349eac16102194ece1f683ef14aa298438993b304f645dc3b553b38d66091a8ffc6b327aa091c1f693b30d660fbc9ea9321125a305435682a3141e47fc9aa8da904d2297a9eac3ed264224b460a825127aa0a8c9eecda9141d4f569d993d50d6600e49edc12d049d4f561f683ef0d661ac401b865b14ae4afc9ed82512646283c15182212616093a9d9c3ed264224b45da83ef27664f5452f53db848e0934153810ca7ab29549dcc70d18e94ece1f68a5b264224dc3e189331c8a24b460a83ef0d661ac435689f9178616540f493b30eba094413982bb19de36a413d89e1141e093c11080b702194ece2f286010aa219dc52c86110c2615ec52b539b8b4601429c9c27300714e463ad8757271b09cc559537f8d662b3a9bec34915854de674b8582a6d30fb453083ef14aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x571c507564194f24e3c4ff4b71950e2a2c53a8a5f14fa290436d854716e158fe2668a4aac7b1294127563b94e22924537961313a15746ae88a18ac733b3452b5637abd60302295c0570a555896b128a8aac6b35945e3548ba916285ab19ca3114ee2a145038f9114395496a928a52ab0b354c5178a751506281450d9585030e186c6b38aa0ac63545cab08023143e27cc5138a2b14120bd472881872c5f186c2b74b65a3aa2d926b1cd63151558b61f79595293a3cfcb15c05529ed58a650a8a6f1f2227fab13c72d0bc158965188a77150a281c9078a1cac47392c3ab56219476543c4fa561f8ca6013ab0ec27d14252df650f8a2f144e28845158b7d1445586e4598e93192a25245e78e34ac33584c5245617ab72297ab0ac4cd1505584e2668a74ac231f0c8894d879b0e2f3a8ffd1ff179d583e494873f04b2495c5184e9f830e3a7a71aca7514be2a0c71a8a40ac1b02dc027560b94a24ef452f56098d361c3c4f98a271456272450456079ff24962ac1c9b90ad9358ea9c8d632b05421e51489ff210e2852b02c21b01ae08825b8c62516e2313ab01c283143d580653e8a5925be292aaffc76b2bfb55fc31295f0abf7179c33b55f99452340c51355f7800628aaafac003145153b6a768a2d04b22a1a845d08b146134165448a7f14ee1b6c2a3893315d634125cac3f1172957ce51784cd144157c61418a26abd7059caf555ef992a411aaf6d4bb151157ae0af84aca11b423452955e9ab561d9aaf3c3eb0fbd557e92c955f145d4b66396835925b157962808a22abc701b417982ef15d1578652b8d3b13c9577e52c8d3b13cd577656689d6a32f1c648cb55db8cf606c433a55d993be3a444fb55d7a71e27f20d3c23f047a070c0d355d593f24e3c52d4b7d87920bd496f8b7d064156663879598aba7288cadc8bceaba3282c50b8a13142a26c450755c59416283c1e495c4ab9f179c4e655cd95d63a72ae5ca232b93283c13e90b0ab8f282c6608a12ab8b282c8c08a12ab872834a8789f6ab831ac411055bf949229146608a32ab7b34fc82b55bb945a280c5398a81241e2862adcc4cd148956de79f959f0a3e1e4aadac27d142d56ce13e8a0cab630624ad7c0ad13892bce57986dcab5b05ec33855abab56186c50b8191145556ae5138191142556a652f8a5117a627b2ad3c0530cc156965e78a2aa91f1b2ca4755a38d520882ad0c7970956567e1d98f3eab3b0a24504559b8d521e3aaccc25f047d565e0828038ab2b12acac584b2ab27297c53a8cc1148156463d49190ab1f2964abf8c3aab1b0a4c506558b82c653daac4c2f9085d363e5ba8d8eab0f1b5422b5585945e0a4c50d5583945e29d453e8a1b0c4a2a82ac0c283145d55fe1418a28956f28bc50d827d156d55f65178d9913d955eeabd861b0c2a29baabdca710c4a29e2a6fd4df14b555e63688450aaef140452c554382d2550aabac6dd125a24cc4958bb515d62dd4a9c87690ed623d439d873f04e255cc2839570aae729bc4ff94b1142955c633185ed0c5a26a2a7dca1d03e253eaab7c6632995536e28d94db16123862a6dc51b29b555a6ab48a86aadb0594027556b942a179c50b556994f6280c5398a812acf1c2c2f395658c264b3aab1c77b0d69558692f8a60aabf34445114497892e1e2c8c3555d979e28b2aadca5319ee27baaacca3514b2295c9b68a5aaa3f2f3ca8f873aaaaf29441ec8a5eaaab28840018a52aaa3292caa88a52aaa725244a18bf916ea1b6c3b48a88aaa3198c524554f9aae28a2aa6ca7d1482297c53a86e31505552e0e9878caa93280ca408a80aa8f094caa24ab7945e286c53a8a87156e2812aa2ca2f143629d45418f911409550e02a81611e7e12d2aa0c29504e600e41bd85e0aa7f1cc473b5505945a29ec5439505150154f636e8a88aa77198c51381f304be473c490551980465464517553994fa286c53a8fc1140954de39f84cd14963c4c526547583e651d2a91ca4f14f6548c5435363944e4d8c4f95535945a54ce0018a88aa63000c517552f86f60ba2a96ca2d14f62a040f985e728e954ae513861b145554a65178003151542c650790b113f1549e51681f30479549653f8a43150a298453b82f507b2151c3098e62aa4728fc539936d150154865448a7b147e2974539866305ea358c46f50d1a1a22592a8fca290bce28aaa8eca7f0bce2a127dcc1f31f71546e2a391f4aa33545c0018a211452287c513936d1455545e0118a30aa2b015c156551394fa189453a551196ea31943b5869d0e2228ec5378cc114b1543e0c38704aa1b543438a871114515436518871914fd542e7a88a2f0e3229f2a59ca4f150e29741ec94b2aa133a4c976529194e2280451e8a1713d24a4452d5507948229f453a8a5f13622a0aa82c5e71241540e15294d3854e013aa5ed4bd29a554064948715145d53fe3b587692992186ca6554fd83a6176aa7dca0714ee2a2455c8a1ca9a7534c54554f982d20584256c4ad0d6612c2a7bc12b021553d62c285ab0046287c5188a23144e28a451582f51ca2237a8a3d147284134165308a771a0a290aa79ca8b14fa4fec53a54f18dc6239475554ef93fa444c51354ed94e6280c5168a7b150e1c640f486130bce3b6aa75c5470ad553a65138d9913c9539e515911913d1539652683d914b5538e5258547149153862a389c8a9bf) (ReplayFast.packedGroup 6 0x2a2436d893315d6528449a8d59125a2ed4545899d12fe274c27a84cd0e7e1cec29f85ef02e64d4a3e8c7d107d613d4a5e85ad0b0a2ca45398a3f14f629743128b659ca636aa594c585297a13d45b886db165224b449589bf132625d45378bb516ea1d9cab8876a96531b6c499892b15d62dd463287670ed6315c31289c312ee28ec52c89ff222a0bd4763953d19811f461f584f5297a16b42aa85850a3214745b286c10fa229cc5018a7b27f6061ca9f8a188fa32d9436083f1165226fc4c9897514ea27f451c8a6f009e06dc3708e5b125a24ac5da8b750fa21dac26d814f0836108c230807f181e2792594cb650d820fd41f886db125a24cc495893517f22ed464a8b75181a35643b3876b18ae3e740e58625132a25dc53e8a3b13fe3b1480884db0836108c230807f13ce303c00c8c13029e2ca454c8539158209bc39f4b6596ca25ec4cc89cb14e6293c51f8a8714f61334312876712ae25544ad8e931ac22ed46ac90af2d524fd4793903305de17bc55d4b658db624b44958935176a2dd46ac87670ed63e740e58b650c4a264c4ba8a7514921f44b0990bc96cb1dac3b381cb1f3a26544bb8a7d1476292c2668dcb27e90fae2aa858516ca0fac5448a8b0db624b460a86c107de136c5ef84229c3f0bbc53b8a07143a061c4ce89d329f607c4a0192bd029e01e4af343eb96ca16b41f5858516e2387c5398a3f14f62974abac6252cde344270fc58516e252f436d892d12562ed45ba8e1f137e264c4ba8a6f299654443b395718c5a0a343e84e1f8db624ac6328b7512662bac1f784db09560d1c70f89c312ee28ec52c89ff1876140417a92fb1d8e330488a953d829e1a841f295829c3f1b6c49687dd0a8e18942e485ef0db624ac5ba893315d624b45da862511be340c33185ed1a221d9c0e389b712e23c9c90043eb8b5a2d94360953f084e0fd4a5e858508f6387c4cc89cb14e6280c51f8a7b1432151c0f881871f824fec47388ed11de141428388a3168a2164a01820d00f20a643ef87f707d602cc16492f09c3f16b45b286c12a7e52f42aa85850dba24b460a8e1f142607c426d8cab2a7a1b0457291c2aa7b1b041f78555299f42cc26d84229c3f1b04a9f86db07de387c36d892b156a1b044ff8a1503e2061c108809d2d0a118420d94cf08a9387e4998aeb0d820fbc46f82eb2aa654f4230841b299e387aaa9c4db195554f636090b323f2108c22d94cf896e533aa9cc6251cc5533e36a86dd125a24cc5da8aeb2a721cfc39d82510366091c13d957496cb16b42c28b6516e2533c5298a892a435a0436d54cfaa422dc4a5e94cf2a7a29ecaf686252ce154f6a6786dd12562dd4a9e8d110eca1894b3c553dac2e5a5a5b2c5ad0b0a0fc4aa984ab095e0d1c8cf8107297a08b4ab8845b08a211e405d8b6514a62a24545953d2d0313343c34b65ad0229cc5438a7b143218945b256818dba55cc4968933125659345bd87dd15d62dd4a9c96810eca054cb2c85472c96237c68185d30b92005417982ef2d36071c0d681a50fca20cc02596b30f69554e2c284b72aa62a245468a8aaaa712dca5e96b504f655cc5398a8714f61894aa98cb4aae71b744958bf916ea55cab5acf3d048d5ace96289a6ad6329cc5278a03147e28644f58bcd83e2061c5e656af809e0d5401c56ad93fe28540c39684aa4352f4a9086dd197224b4499892b17f22dec5e58c9515d62dd463295512ae6274c4bf899d14ee29fc5038a431516298484694d10a8e2ce4796907919822a7c17a91b9028e17bc5615573aae6198c4df899312ea39cc53a5573938626544bb8e7314f955c6a5e86d504f2091c13d94fb2d5655c4ab986dd125a24dc5da87c320062a7ab55ca75140a2a1ca588a1aaae353ecab8957394e629ec50c91d50cc555c6a7d86dd125a24ac49b8bb516ea1f0c3b4955111ea135c5fb9573153e4b54ab856a994e6237c53d56a794864adc54256a58d8e116ab51c28321151f0649287c0ad4327e452b8a59141e061ca75569f879228cab4eca7f211a5952b4dc9f7030e2832b4cd25714fd5a5e5468a5cad2b53ac2b782f514755a4e52f8a41189e29d2b40d6812ce55a4652d8a3513f235c41e481e91c8f391c46d567d943e28849258a26ac17287c4fa8a391d3e282ab00d4b32c1659f436d892d16f62ed46ab9600ad1f542ca9b568d8772197ab45c4cd14195a265268a5b142e26844f4568794fa279c751957f0f795a1651d89ff172e279a990c6cb264157feaff8766acbf597c9aa5677acee28eab41ca4b1cd6279ab40c6dd12562dd43888e5b0ed61894b26567f8ed659cc694964eacfb2934b2493bd14b559ee1448a18acf328ec69b9677949629bc52c967587b23302b39cc73142959c672d876714f628fc5398a5d2cdf255c2a38d61189d59b63618790acd7296c5269649142e2b7c4f456698d861e740355667942a29644d089e6a9e752f4a7956658d6e1d72554c7311551598e1ec89c0acc355ec3b3565f8d524c42b2ec731095612bc1bd965b820e00e2b2cc289142947a654c83e523d148a635f92289def34a430a8ef6acaf0ed41dc8582acab2a145038a1d2ca707c45664b8b9c6a2e2caa6516ba2d61f7ab28ca830c2a2a2a5e8cbd112dd593e89c8a16ac9b0a24509564b9472339450554b5a96a297ab24d6151499591e3ee85caac8b1c2c9e48a70ac87)) (q (ReplayFast.packedGroup 6 0x7a45448a7714fe184c2c28a911266391433b85e52a2154ee56582fd0c0e544612595169a570b5c6955017a4b20a0cb08895c95970bf480b8acb0c02392c3d293e6a9c327142b45017a02e5444a9a54cf9c961d72a21d2591441405e565951105fa1614abd950d202e1b74afb8e5b04a224cc49589371c8a2dd43e1925913e607a490492fb8a6e0b0a80bc6bd0f4a41927e0c8fb12b12b2e17e8607049616b42c28acb2a1a008c4b58989135628b451389f3143e28a436e86250a8e24b4499892b1cb6305457585070a0a237ca508a9905de1eb40fa901710292b2e3038fc116c90bf617e95111595429612f90a50db94bd612c944285fb0bf4a8880031459497e5008ab914e110162a48568873f289c51589f31452538450442fdaa22101497a952900061614a80855305f90cc622d833108a90bf6afb8a270c361b744958b7506220bf473b8d1124bd0bf6afb8d530dba24cc4958aeb16ea2ad400189891356289c4f98a090c3627240c393af05361d9c2a482110ade10b41cf82fca5eb10142d95187825e12d2707c2f51c1e4f0a7eed4cf2aa52ca6a809529000657d4afb8a271522461c4964405aa221014565ca8b146207cc12f8a890b0a2b2a202d5112a0254ec2fd8665080a2a1c51685b505062ca442392f5145a07cc12f89cb12f61da44aa8bb510ba0814aae82971e0a048c1ba90cc9653255c97a8768880b5444a9d85fb0b5a1614a8084051fba1b6c97a8b28a21b097c0f9823a96530a0c5944fdd92d626ac5178a1f144e27cc51192f50dba24ac5ba92fb18ca24cc57582f5189e4f0c72d856f0d4615240a889b900da3ca61348af2880b54a42028cb98046289a202c40500464bd44f986dd12562dd450f89ab131225aca808e5b0ed213d479489db201e57cc65c4f298a0a054c36e89351ab224cc64a8bcb125a2ed400c8e1b153221ec7a18cb5255a05ec9f785331e51386e0c28fdc880b540436e892b16ea386c2028a269c374bd470d44059aa61b744968c15169224ac55a893315d626244d589f31412061c55c821105324bd472d856b0ade10142a4910d0f5954ee2c295110b5a545cab19535210f1b74843950b004624ac5ba893315d624b45da8bf912d626ac50f8a2713e628a4afc86252a76237c72d8dab05d60e7c17784f502a6288c4dc83f10daa07d422d92bd013a02ec0398c0f13b5421e36e892d126624ac5fc8bb515d62dd49b190872a7a29ba843d53d210d558e53a8a87193328bc53e82831932198aa9ec2832a7532e665c960eaa23154412554fba9763b743848a751436186c7bb54bb8ed61d9cb27861b2c9951c6abd87688d1759ec54443cf879e2902253c2f5198215b41ec969a8487154c121444d9e1632d21e7c4cd1465090e22685ad049616141e7824304f2041ca55824f04f61dec3c082a3054e5aac35a8cab044e0f5c1f880c7286a5ac4a5d86db125a2dec6a192bd03e2283497689d88487129c15282432a0607b4a6b8647074e1a52253c4a7049d0f3e2aa83cf048e0934345877b020e1ad401c84a9071911362a9844c9c4b147c712444d849651c422654d194820bd452f54bbad5a29baa38cf3d049a091c24f9562889b092c79e83cf849a091c08382a52a0600e40f68647079e1a52125c24b089a392c913c29504e6486e01c91b786ae4d7a7e0c6851d9d2d9672593e6889b092c35e844d1c9652da4a3cfe913fd113612586bd0aaa16142268a891c964f9c3ae868b0d0a1a341288273264600e450e838d06aa51541d0444d84961af42d68585089a29cc53d8a03147e189438884a3143254fca5d8b6514b9128e0c38fc103e22bb492d444d8aaa092c35e85ad124a161472593e70eba1a2c342868d04a209cc01c838d06aa0e8413d8243236e05a427a84a30a5e2be40fc8441089a089c20d8c8b128e1b728dbcb9f07e21b844958cb796ea5444a6586632aed0e8612781d528e1092e12583a126be0d5c1ac8ecf0072198408394fd049d0e8612594bd07422a245458a7f150a32dc8c3cbb5279132de2c28cb696ab2d543b450bd896e1cea729ca7d1b5a2a0a70fc247094f041c13c43a18b0a092c90d956904f655ca125c3a104961f4431f804f0212093c13d82a129f5092e12583a10c7e1f442534df1aaae564a253c5e1094e013c6e5c169049d092e1d085ad0b0a092c3e8863f009e04242f083570072372c12794ab285649c4150815b0f825ac26e5c03902760932682c3d91be1092e1d0863f0fa216b42c2824b0db63b3c3088b2904f6315e939804e965324ac5ba893315d61da47a0869b2d2518fe31f8ece8497161436d892b16ea315c594824b14e9315e3e88ecf0c7e51c4aa94b298b0a1b6c4958ab516ea16b43e88b292a7e092c7678a05143618fc0c3932303e2013c10682510212489a594c3f10fa21aa4594804f021212d48cf91b708b602e423c4b29a9fa2ca2125c3f10fa23b3c308863f1e8209ec0278109095e3cf41254b71a33e116a594c63f19b11f461ac863d230d0fae859824e87431f442d68a43140e2a2453f8a7712fe274c1f584f5297a161459483a114c2341417a8ec70db624ac632919b222a330431383e51372050c0a794d087431b041fa8a770a8e2a2c5038a8908f6109c28c851d009e06dc36d892d126624ac5758ab52a7e28740c38e9d29d60e8470f4b2994ee1614503854714a6) (q (ReplayFast.packedGroup 6 0x3645168a8704960964342851714e61554a7b8a7b0a8e1c6436083ef14061ca42c286cd1dc209ec31f8331096e013c1548a1903ee3a7c4288855176a21745758741047616f46b945178496191c1c7805700aa03645438a730aaa53dc53d85470d8228b42d68a3f1406145c52e82f511a6333e50c8b659d3e2bb474e48d38d821ca43678de725a5145e5168a3f0e521d8423d84270d9a3b8413d863f055a12dc104900f13d605ec880801910de21cc4008d5901aa034c29f817100da145c05a87fb11a503661258ae501b1245e125851b15ca16b42aa872907de1b04a7b8243188e136c4809285012a11da071c60701c519fe121867f2a061e4a06cc24b01b21ca4a7b85510485086612587290d0e090a071c79b16c903661258ae50496245c2d6851b09ea15542c280d90db624ac6328df129ee1b6c4968bb52d922f4466740d98a36148428f84f529ee036453a8a5f14820bd453e8547009e2814372893315d63a7450d86cf0552086206cd4f72a16146c360851f0a4213d436d83ef01c6424c06c54f78e525c5268aca492c2659ba667c6dd125631944968bb52c225b24b6980112dda24cc64a9701126e1f0cb3c950b196a5b54b7185b72c3218a431391e8843329d453e8a051482297c2a382f50dca24cc4958aeb18ca3a7421b90cf1435038e4968bb5196a5b546a984b70e72476206cc6db125a2ed41f78cb5096e4a1420d847701b2038c10c49178496245c572c6bd0c0e345248bc5ad0aaa092c394858529ee4b4c35486cf0d9a333c3c9863b2a162b9448b87930c76184436686cf2df95c360ab812902155bf636d893315d65a844958ab52c165b8e36d893315d624b45da950b2dfa32d46d584cd14912b96a858ae5122f1b6c53a8a2f14fa281448b8a5e95cb1b6c4968c15176a354c5728cb4999f092c39494f725a6333c3678ab72dc65c42667d6e32a16092c39494f725a61b3c55b858504961b3c36d892d182a15543548ccf1aa62b9625b8ae525095b8e12587290d0e1a142ed54f784961ca42c2970d2dce5c54a8594f714ea28bc53e8a050db6297cb7189178a8e245c50d54f784965c34a7b971aae3b151c48b571b8b0a5b9c36d892b156a09ec39497152a165b3cae58d532e2e4294513571792562ad449697172e320f6495e571994425a6c7b18a0cae2f388c4ff8a150d462ae26bec4af1afa12d2b8ac63b243d5b8e39496e2ae1b161436d892d182a5c34b89ccdb145d5c3612586870d0a53dcb869711aa16161436d892d199e5c3e63c95f2ae1b1ca42ed510d8e1e4432a7bc24b0aaa1ca43608de789b618fa667cccf1bcd18fe655928502c253da2ffccab29ee4a12298c63f0bfe041c29851878e520d64b86918715495b663cd863b0bfa5b64727570d8bfe1f42b85ce9f14315b3e39486cf2d9d5c263668ee0ae0f2ed48628920ad6b1c64b5a4e239496296436d8a291c462852b82c1f71145245e4958ab512662bac496818703ee245ab81c6111ae55c064df9693135d116615186cf08b14c5e1519316adff07c48ec56fd94fa5be49a356fb95d215b2b7cd63f14f950ce3679432adef286c52f8b7113d95bd61f196f387ca2ba2b78caf70d9e5ba2b77ca33146a0f64b5a56ed944e288c50f94d919815bae34e8719144e288c6608a1eadd3015402b8647055a1e4ab73c72907e2146c36696cb1c4a4b4c3248331009d5b8e3678e252dc55b96154878eadc71b3c3c692d32dc31924a3451e983e641548f488a2a62f1b3c96943318a361ca40b28161066212d25b8c17b262d0cc6366833116e15b7e1528cd8adbb1b3c5ec56d5925a2ed44908a1f125631944968bb5144e288cb6a8a9eadb70fbc394878d095e1aa4a7b8422adb31aa468ace4b1a295b5e53a967514a15b5634e8cc0ada73b1c82b8a48ac2329041e79610ada31ca4367878f2d9f38945b356cd8e8a1cf438795f2ad971ca428d8e18ad93297cb0b8bcf14455b1eb088a40a2eb187c3349175153121d643a8662ad8b1a9482756c3954e138c3918ad11cae1d6a3e6c7cd11011aae39193930eba1aac35694fd1cbe4b6402756c186f20f4c1d685d89f1b1c547c656bf85163d72a06c3ef28195af62f884d118055aee4ed8bcf13d95ae60398092ad6f30546d456b583e620529ecc10b09612ebe39188e989ba1afc5d793d90eae182c474812d293a4a12b4bc3ef2d2d3bae3888eeaad6703cc7dc56b184a60aeab56c1f314455aa6031805f0a895a5e35f841aad27018c02e89b705ea0c9a67cc40307f6024467c56858e762484af956818fa257e2b3dc4d5219959c600d8328acdf2f3c5135611979e287aa15c72d285557e631f804eabcf48e408386ad173d43ce35f90f2a5cf1c244a48e7305164b9a690c031158222a469055838c5e0bec2b44d2195320f2c690542b89b650aaabbc01d033955ce02f8061058155c69c9872d048d55a645283caaac7027406753d7926e1f0c4968bb504da4f5c39f553b802a004c2b6551186ae0e32973c4d725cd0e8639883a0a10f05e42a24c99859a0d42594c26705792b2e942846b21650bf690585d284970bf4125872315162a2423d8ea50b0a429217ec24b0e6254d417e824b0e461cc43968b2885fb16b412587230e621cb42c29087193229d2125cacb151229dc17e953b150a5444300824b146254f67e28a90aa232b2ca9d8a85140e) (ReplayFast.packedGroup 6 0x92c8c390b71c961af43949609006e584cb0884aca16f092c39490b70d621e5c13d83ef01b208cc8c383f10b0a1b6c499892b126e39143e18e4b2b2e1794b8282911e2653bcb7386131a5d5c165138a2b1452184cb7e55978d7a1d74128959705223fa4789429194e253941488a78adfb28ac69789f2adcf444c53c4f1393fa27fc2a389f713f23c4c4ff56e393ee39ac4eb56d3944239ac4ed561387660d7285bc233049642dcb0956d194e259e650b8e9f140159be5378a151d3e27fab09c6bd0e522e7cb049611825a15443ae56098d7a2acc13a875cab871b3c57c559794563fa44f9554f82f6279aa8aca271456287c514924f144551d63948af8a7b313742ff531797221e42969d2c923d1497e5268e6b13d1494e52b861314b548b602a9514a30f08cc06c860104961ca42aa86bd0bc20d5c767865308ea16cc2c28379230e0fbc1f884a9093a0c3c14a87570dba0e7c128877f125a00e460a804f026605ac05b8d5303fd461e119860104961ca42f08357216e443614a8b9f217b04b401c50b79c9608ca711ca27145627cc0f48e22a16342dc8604feb84fa2b8a418c2bb057a06e40a088309ee7283466389d89e6f3a8cb144c2580aa014c32e4917944e28ac50f8a23136228a223ac7290ca23cda19bc105095908ce2a982328523151cb5a428f8e520edc7f54233851e0a4406c824b0b0a08cc5c88475122e1b6c4958f730e520cdc3588df0866f1b6c49687dd176a542c39483372a3d245e612824a866f12dcb2496192df212ac2f3833688eb0a4406c828f04661974029855504961ca448b423381b20a3c148824b0e52161402a83b707663f6c23a86db125a24ac1198f7394ea28bc5288a7d14be151c789c3d92d6908ce3ee8bb507660154a8586111ee60f5c46996492be65864b7c8f130a8e4af42f382329ee71ca46ad44758aaa0fbc2ff84b509be042a147c553051d0e7e23a8f72851f092c1cf828f0d9e2ada147c2910c220e7c53a8a050b0a1b6c4998aeb12562ad412586510ca6013c09f8a2f139e25f406c87291892297c8588a1b03ee061c55c82110ade0a3cad7439f873e0a44125861101b2161488686cf2c121b744968bb5217944361cf82910496194c328861101b2161436d892d176a013c8589609217b5c3c65a50b18e520aac6f8c7a70f210e7e148824b0ca6194430887290b0a0fbc360839f1be2297c4be899b139e29d4517804f140a04fc35a86cf143607dc0c386e5126624ac5758ab518ca35cc1088f630d4202b41478cce9be3092c2aa82911be2184406c87290b0a3b4c36786dd2c1224b45da86c107de32d425b8aca9da71ca43608c369c4727cc9298a08873f1ca43a9429181b2092c39494dd073e286c5418a75052229f42a386131392281219bc347127d0a462aa80d904961ca42d982910d820cda148c39f04961ca406c94dd1436281453a8187145e07dc4e7899b12fa161452886db217a2ae4499892b14be0a441478aeb156a31941ec8211015a333c4e2856c999f15243d689c521d210ba19bc4db066e17fa1cfc24b0e520364a6e85851da64434a85839f217a1b74496893312562ed45758ab5230e54dc13196010e7642c4130800d06e655ac1178ccf1aae29bc4e1899513fe296471192370fa5333e6678a70a30f5924b0c96f9099a570a858c92b156a42c41cf873b2ad607dcb8b925f1aae29ba1cfc39f144e28ac3098a28a21b092c39485510bb542f612587290f4e3862849c72906b2178a770c6cd0d693b4e12587291be21b041f7855509b62b2e57d8acb195524fe2a3893e999f296c53c8a172e3a280219bc3ef09b62bec6558337199d37c606c85b2999f041491995112b2d245e26d85fe91a72f3caa795a48d1b1b3c3c881d328d119fe17c8af08c7f07dc76945dfa9ca5c1450b4531945e294452f8a1b07b207dc40a45178e1e51d2121c03707164f6210cca511992297a06cc24b0e5216b406c8a73147e145c5728a87043213d428d8add122e29742988a4f2cea133453d824311761c2c2ef42198496145c5728729043218fca7b867e8c7f16b406c8a3f14e6092c28b82192dce297417a8ae50e524c5c50c8a871406191c93c918714f6090c2a3870b0bca311c74e810711ce12bc5da90bc8433092c57287290d0e1a142ed82188a2f16b406c8a3f14e6092c28b851b14ba0bd456e8649145a280c31f94f714f6151cb688cce8c7f1e043468add0c92075228bc0d9145a16b451f8a0314e6092c39485170f365b64b7396f114f62974469854705ea333a28bc0d90a2e293c51685ad147e280c539824b0e521614543863f2dce297417a83d91be2234c50c8a7316ca23a42a3885114f618ecb834df1945a1ca471286cf2e2a286453d81f7030e151c95e922c8c7f145c06c8a87149e28b4501824b0e5213345e7894910a623a431f88d291d35c2c539463f81b21a1c3e88a7b071e145c1258a87145a293c4e5899912f61ca436792d304f613345e7894f0f86250c42d8949108e3a4c88681f3215e413c82a92b503463e1228bc24b0e52145c3cd88e88a2f0364539824b29ee29ec2a38a2d0b5a28fc5018729150e145c4698a190c7e5b9c52e82f51d3a31e4473463f81b2092c394851711a6286453994f714f6151c51685ad147e280c31f8a5d1bcf0bd45b248d38d9e234ca3492d291a71b3c15492d28c7f)))) (q (q (ReplayFast.packedGroup 6 0x291450689df22025c965fe8feb83ee3faab91c2eb07760ceaaa2ca83145e094c9c789ed044655129c7c25303e605ec0478201182a21b49c78a04ae2f253c3e18d46ad4b289c52494f513c958c639483f108c6013c0b081652d4a12d2b06c8171ce5547e04781c5838a39ca7c6d10f1f1a2552a8cc9c5085d53d60f98804a9cf32d4a3bc48125d9424e65a8949102e0f645924233a99a564a0a3c1470466424c2d5947729af1c8c3cc96e70d6e4194b368cc3282218045599613172204b4a6b54779c96051a9b1ca23148a44644f052f593ee44644eb52d19456094c0f99734a4ab539c52650ed8ca22d9a849c1470e4608cc2d786b712a21b1c1f8971f0de6392c7654ee38f8657624a8c5ab0b5e1614b9f8cb92a2e186c0118a2313e6287c17a8501079225426b1d19b121e19ea695c46f1f592ef68e483fa828f08cc0a38d63118f1ca435d88c6828f051c5138a7504be58645de4d1389b6106a67fc9130cf5051e11986b9028e358c39488c78d8630da198cee32e55051eb928d132a8e5c9411985af1ac60cc46898d530b0a43b40a3972f12d626ac511898913e6282450f8b7d2be659f40c382d703d209a48448089108a0a143d690e8908b231c5e3414784be1c3c19887290466161423d972f099a2f3c4a4894d129e3a4c4238853082231ac6b08d590f861f94b0597011f4235c41e4854502da051c67f8cb3108a3a7c4ec4cff979e25244298e930e1e47144fc89f1102e0ff49dd974119fd211649285851a561bd437988449a571b0cb36878d04f61844a4597172669344eb9282330b5e358c19885851a5628bc5418a511482297c0f983d905ea424ca858d1314f9424e2c29725046616bc6b183310e5234ac5208a0514be0bd4517825322da1b0c84990b4a2db2a0c0f489ed28ee495467750b58f1a19443464d2bae4a08cc6b187290b5e42d46958a2113e6287c9b681e904d228a45ec909313b64bb49688cee9a575c9411985af1ac60cc485a858522da07cc12f870f29e234ac97a955904465be45bf89e6a2db08ccb9285af1ac60cc439486c30d722f6484986f526721ad2849c2330d86088c84986530efe1944b06821ca12708cc39486c30f2e424c5b34bd98d8659b43c68bd905565ca285aca2b2c92094c85a95a49ac708cc35c85af0aaa5c942c2916d07e253d422f93572e4612dc383872d28c226f46b195170006547c6eb9362a9eb45b41f882330d8e1ae42d7972518aa54628b6c2330d7216bcb9285852e8a0fbca7a916d2c615d16b9282330b5e545c011973f2ac257cc280967caa8f551c517433187e21ca411986c306615d0e13f8cceae831524acb573fabee2a12b9eca830c362a2aad3c0552b4d5cee5178a5115165ce64f69737ab024462b52d19f2d49086610c89ecae6b296c5268b7f13d15cce6128796ae6355ec3098a7ea9e3292ca788a32ae2f0bd41ec924b2e2e13fc2a48bdb086a2bc42b7572fae4e2882876ca2b1402592450b8e9f1d4743b44284d2baa1624946958ea325eb184c2f3972f143e4bd44fa572fa6da53c6a788a449d47542c51d8a4b14b23a8cb7c83d905ea54dc7cc8949129a3a4c6358d591a4610d42a2807f013a05b4073954e9a57542c5158a5b14f225e44e38a4d29ca280451e9649297e151ca8f89491d2631ac6b0881725be330459c856d03f634aa79bcf37145148be9178568a13735846358a450a024672198d71f0de659b47e68e1906622f7484d572da0421ceab95c70f25ea27dab94c651009d5c9e52689f7241e2832b92c5ab04655c8e363845f2e3d47168e289f8ae3f0fc4b8f8454ae4328845198a0d16ca27daac6d58d14415c7e228919f15e95c76530862514b15c6e525862514a5379e5178a41140a379c50d571790261a9c5758859189e582ab88ca33141a379c4fb570f87de137435f8eca9f9b1ca43668e191f9a1e42b73c60d09c24f9a9f2caf7009d3f361478b9095eb12ac7e684b4873f09646978ed70e8108ce11980d9073e2bd42c293e4a9db029c10853e5a9da2a0273bc5e919ad2bd61198a0315ea036412586bd073e28b453d8a810e5216140628e7695eb03641198a81049607a41cf8a2d14f61c64539854707ae2bd48c3932783e6444c3e186a69cef29cc50c88e915da543a57ac2331c960fbc52783f104961af453980d915020e7c53d8613145a1c642a387290b0a309473b83b309624c9c0f9875d20a6179457a4e77984a392c35e85510eba3ac49938ca4873f15541198a2d01b22a04539824b0e524f9435e860108ea094c2d98a031f223b3c2f08a190ca60d5c3678e77009e0c3c15586b507de5b041cf9611816e08829f2c0d90466092c54396e70d6258443288653009e56ec155821b27ca0882b73c24b0e5258443288653009e5b9cb85c4af09565c1e082934aadcf092c06c8233150e58443288653009e5b9c5278611145a09643878a8114e6272c4cc897b0b0a12dc39f89491296250c4238e45276a5c1c52e83d914064bd42f881f320a2080440a87d325b7022496d570781b2092c39486cd066237c2b73c7290d820314add561184662a1c06c824b0e525374add559780da0964387873f12923a4c66480910f621eb440687d30fea03f42f990b7016153be81e90aea39b09f488c518784f609f4a4986cf143142de0fb870f04b2248413e91cca0a7414c52e42338466) (ReplayFast.packedGroup 6 0x1924b184c7d80360fc436386b9028e118c37d8e8518fa1e8a8e9cf3f2d1e0d72742c01b0d8e118c35c81470df61e748e989bdaa52006c1f886c708aa027474289bd2d0f53d4001968714413a164949517004657cc7428a08a9eb53d4529574fae9e16442c48a00ae9f28f42c589f4ae671b1c35c91d2ad4b006c36386b9028e1bf477284671dce5cccb9787a317b253d4b439739145d5a1eb5294f5099a583c4a4894f1d261f0cb43862523fe4bb44ed54f5951628c4a7a89eeae971ae435a5747900a27a2b9ac30d16d95cce00d86c70d72051c37e8ee508ce3b9c5288a211492277c12c817b2e5e1e8c5298bd9050621d4525572f80361b1c35c972187e231f2b47c37f0ab534061f28d00842b159410a509b8c36162484d5333870e156a946cbcf09023322851ca290a0227027ebc2f9141d3a060478e809ef7211c6d44bd98e5a17ec675402b9796065a00dc01b14a2297c1ec8a75133625f4517847b03e600ac54594cd2a025604887895712aa2d64635881710ba133c01a85491f7201d47eb402b803628bc12981f314a2297c53a89cf133625f435c81470d8600ac54195450e022f64104970313da11bc52082f5079216247bd90a310de086c502827b2225428e4238411251a08127bdc58907925c0c0a3924b09fe140cb47869b1ef62364489854502f2428c16a82db0ab6179433a8d070c3e4cca7bdc58905ea0f647498c6b1ac242bc21a8c4f0162187c7bd568fa496140c27f858907925c0c394825303e65a3c42f886f11b2244c2a2972104f60adc3cb86110cf55c860bc825303e611ec7dc8b7da1120aec0448b7cae07094c0f983d902f6023c88c8cb321120a0413f8843109630546328d5910da3ad41618a9903ce40f25ecc6c30d72051c00d8a5114ea00acaa28701150628bc52f89cf133625f450d827d171227b42378a412c36297c52883d9145e07cc5208589143609f412989cf133625f45ec869b1b525094424884303ce07845758ab518ca40f459c92a31531586e2c4827d04a607cc844924b012213fc2818e0d10de0aec0f381e115322b0416d90a3ac3634b2706ce9310a634b416b8e0c97b3297c5178a4105ea16241e48a1b04fa094c6d4884910864e7c55a85310ac62f1a5bec0fd03c23dba015c729145e094c6438b070f3a542c53e86470d1a151c29888430f55006e00d96192142289a00dc01b0056008c447d5f3144628c4b078501129231acb76401b828e1ae4015801b2672223c851896b135657cc5118a1f14560bd41e4858916fa0b5416d855b0bca378c4a4894b129a10447228d59064e341c5ec8544ad1f0bd41ec884718d6205c1029675086a152404481511f49565e17a83d90e1e32d474a894905b60b5c7498c6b1a4653e6b3a843502a2565a851d0a3111d2f664498bd8a6733ab43ce8e5d98f611ca5ecc1e722fd006e01586b9028e354c00d95f329b2287c50482690e86321c515858916fa0b542ad85e51b522a54b664743aa1628a465a815b8a8e490200dc88f0d8600ac35c814702b603243a1872904b21c3c2668cb51292211c9ee84cd07b21c3c65a894918d646d442382591b52269c5058a170792006a3a1c2590e1e354c39486b9028e321c583879d0c92191cb3682ad02c235f41eb900b03da1a642f28609194a12dc3a1894910a6205c2a3966e82b7223c361802b0d725cbc239815b2525223e01586b9028e2f644478c7b0f3a2934a788a210e1e1ca484e8949153e1794675c55b2a5e178200dc58905ea1c3c65a91631292252c4a784ff0a0610449cf87c3064e184430f87970fb609ec3e391130035223e522802b14660bd451082592e5e277c526969f0b1227dcaec8019111e21ba5ecca4514660bd451086b9028e56cc5ec8c87149a5a7c2c481f304b21c3c58f94251092211c9cf89490cd62a7a5ecca4514660bd4a719720805700ac01184b192522884af98a231462583c28089431a8a2dd44ed8d1f1279090e5228a5313be0a0c89a8ff9187500ae0158a212be61b0c1218ceb13b64bb44028e930d3e3a62121c02b04d2288c51094d92be62624b9a8a2b135625ac39486c30d72051c50497471aa6201484489db011211bc25889f3002e162c0f4818703362114410827b050a0a1c58e8c650f2e333cb81402bae6a1ca436186b9028e5d2c12c802b19d61ad41eb82432672508c5ec86f716a20b8c2ab96c108ea3972121c729028e5a3c4a48e932e9e0b542ad860f06fe0e2c12194f92e655d3e96f94b480570964b9a8a4d131a26cc4b7974b0e1e1ca436186b903e65d3c015822313be576435a886f10da0f5c4238817176a47c42a487a9157d5d3eb9a974b0e521b0c35c846f0d6a0f5cba793390dee2f62ba7c2591496538cb4796b512855d2eb9a90a32e4d3a5674a8cb4ae8f1ca465483d3075a0602258c343061e0edc0c0d22d0f2d056e0ad97491aa620120adc70f04b231f41eb974b01325d1c6a982770e5208f4079815b0f2e15cc329804f1aa65d1c3878259047a03cc061814702d6060409a84b10bae156c16a93632e9b133474d92de82b71ca43bf85e31d9e1274919813d02b605faba5cd532d1e252442388170a8e32cc4f3574984fa2762ba3c70f10c2253cba2c4cd19695caead9972aae830c6411257358d72051c756846f2e5f1ca43ce966d160e191c5b3879d0d861ae40a38e88ae57)) (q (ReplayFast.packedGroup 6 0x5502baac725296d5d4e39588bc9dfb144c77e57518d724a4a854c2fb21511d7e38a875ea7931c2c9e4562d8d7e44828bfc00922fd51ee32b947a981f1664607548d8b265232a4ac6d12929453e875914e9d7b1af475e5341899e4d02978c59125e1480e35e92028eab1c9c3aa44598e561162af3c4e32bcd536e20b962ca9431ca4a6d54318a8e528279dc6cf1e752e6e3898b9a9fb71c34a184d75897235d2662c51b1fb51f660f98cc487bf0f7c3ec4bd78d822f5ab6fc6532dbd5cc62ae9730ae871b4c10d4e258e523892b2fc2a52cbd56660f99598a9571cc4a5557398d9a51628a4c38b22912f763938bdc9d0f1b2c743511b8d52446a914c72524515a8e11696a2ad2f1374b4b56e78e465b9ab90c72f049d526e391949aa81f1aeca0753d18d724f4293fc36524fd419635e9064aa031d84a804447888e249ab78c1f3099a1c3c9208bceadc3335c83687a90a065622b67d17105b95b0629b82c0a5a70a040b992a0a0f302442678d228283017c03082c281fb1b7c49b87c312662bac4968253131a26cc4b78a491496538c38c8dad0e0a0bec96940e38622038c0a087350036051c23d897b1332272c5398a4f14ba0f640f9825302b6580c83c869b0a9247dc300855b05aa07fc421884b182a216c6328b8510da0ffc82a80890f66203c07e97432a4d580e04884cf211154660b985372a31531628190b582e614fa83cca8104a607cc5278a5d07b229cc4e5897b0d7a18042ad82d503fe21244258c1517962bac5c2886d07fe41540448a031d9e162c83c861129c133ae30f92c90ad52fa630e8a9882b7006c5f48a4e8283006ca62801b08f6056c2da8fc702811d5636790b4828325ec4cc8a4f14ba2a1c13483d903e64ac4266870f1292250c4a68e951d26414c42d8d59059642bc1fe87b50f66001c0488833101e220416e802f06d6069c2a2814101f9056ea85815b19d6294412c8cd12a6d056e0ad8a4e81c7006c0a387550e46038cb6c85fd2c0625ac4d58a27145a288451194d914621b7c280892d12562dec60a8b7518ca10bcb5296c10d3e07d461d828d13895b0635e855b05aa07fc8c28d2cad4b0a2c318876eac071d5407196d900453e264bd899914e6293c52e8a892bda0f640f982530e2a0a0c887895712aa256c635881710ba356476685492a4e4cec5e2d0c121863e22071c7550e46006c5e28a27145a288c51486df12562dd4a6b80e31461546e314818929d5535e2808eea9bf31e6c36796f129ad2f166fc8bc4a9af393cb7092e29bf33f1c00d8be898d31e6c36796cf25c52fa65398a7b0a8e29741ec96b51086336a5e2c01b1f8e293a3aac01b298a1d54a2e8c690ec254041418bc5150e2fa452f4bc58ec21334b078d87129237e4af64755803653145e28754a98b28b451795f30f0f1e1c36f545d803651723e8c5fb0fa151767e394f715113e8e2fd8ece978b032400d8fa317894be69208cb49f47542c675c1f302b644fc53a8a5f2a3629f20adc1f314e629745438a7b07b2056c9584bc5949e2944524896f1366291452586df139a09640f9892d0bda17bc5da8c15257a098c10083e51f451d566348755178931a652790d714a11d560f98754978b27ac89f89ec8eab201412991db150d006e00d8e8b0ea92186b01911913b91d5600d88610d6e1c8c0a38755137b18046754755937a1d5400d886129ae1adc39181470c02156c17196c1048611bcb9f8ecf0bc218441d9830f0686005c68f8023144627cc504850103d23ddc5ba8cb90b1620840ce42438c021adc2ad82d516fa2f1438a92f90486186c141945c978b288451194d913b614040478bd319ee22dc25b884d178a0a525bed721145526f63aa951690c3006c35b8723028e31a443086c707e2119c22a84512e3e0c0c4de48618eaa32e463488610446006c35b81470d921c0423794d70eaa0324b528b7d0046288c51494c5143d1d7e14192590ebe3ee25beca2b03e62df2b52ca6114ee26744e98a7f150a290c30985470b120bd437183c92a4a48bc6b084ff0a06244cb5381e903c23b42430d4d70eaa11ec6a988612146535c23d875510c255ec97ccfe524b12df6a728a7929922702430cd532a1a29845298a77146225fc4ce89d314fe4234542908b143a151c1298c352d6a1a9c27f8503115a21ac430811b19ba08f429a8b7c98d3006c35b8c690eaa5434a6b81472d4a5ce45138a211446536451589db14521404679817b011e385c4ab895b143e3a4c4008c6b1ab22f4c06a842f0a860b5400b82eb25f15ce63aa8022ad4b1d54a6b96a4abc35784509572f948a277c7f58a0ca147289c51194d921454dc652289df149614049b88cf2ad4b294cb528a30ae430a0c92a56a594c225fc4ce89d313de5c0c54256318d8e119c38055458d323cd41e854d78036474e35b879f23a51d5600d87990e461adcaa290652dce535c3aa9202aa8b006c35b879923a71c8cb73860724053e4e5068f9313b13bc67788a4498fb2bb42b74c55979e4b3488449bda3a62bd237bc5911409006eb52801b0d8e31f44de94f518aa1bdc3d187292e3d53d6aa28a5098ab5cbc00d86b9028e1b1c37d846707e23154b434e858d8e5c824decc7d2d4a1ae40a38bd91d0a1bdc3ce89bc9d0b051c35c8c7d17b2006c36386fb08ce3a14a7a9687145e5ce45284e858d8e1ca470c966d1c4a) (q (ReplayFast.packedGroup 6 0x26043618b2529ea4ffc71a4b258d421a6c2668cb51d2a458c4a4800d1d2631ac569842e93031a8c027967d036e2c942a486a32e8e13349468ba122c6267c4c1896502e605e44c08f5c924f125c290851f0d4213d48e98927145e57ccacb49278f3a1ca43618547124e013c3248951039e16ac18c86978d2e26867508690924f1b0c0278951055226844938a5e93431b0c4a882a904b23984b33492793da286c12989a0892f148428f87290d861a8434d84f51442538c02786531cc229344938eed14a21e6424b4eed8e52013c73086531dda56fc45d8bb5218a2a7a493c72909ea53e44938a509cc31b0c6f389508e87038c3a18a5714920f6451384f51cc23e3453b4e6194ae148428f804f036e1ca43618a2714920f644df8975132613d4b788a751cc21e64538970313ca0c6451c89fd206629bc32984978c021e3c24b9410a0674d040f983d90e325ad446e932711aa210c1788281206640244d44e61a3a629d26d2ca5b2c2e5b244a68d591ae22d9668f8a3492a31e74324878e8e87038c27a87431b4a2d945118a2f29b228ac39186b72132398451895b10d92088c4a890eb137a287ca868e16ab63186c4d5896b1aa628241448f7712ae428e4298c6b2546083410795b1085d398651786b709ea1b0c28f85210f32013c8518a091a5631ecb3f96ed0b0a3984a8a50a394460c64b768a1f13e622fc17a95cca133288427a8a2314564d043a18a2f135625aca6c898913b633dc26590991462186c4f9858b03d2398c17c89510486428c51481f51dee1ec42f587d2a13328ac51094d909ea276c67b84b70d6e1c8c511851f0a421e64027909928221d6c50485e504a259fc4f9858b03d25c146ca8ceeab93094cba44b658046038c6d295c903e61d0c27a86c30e52147c290968916ca296c52f804f0f32094c18c8a3513f25d3c1e481e91f22283c154967f0f1e296430887192d2219ec4898847102e0fdc1004b658e521b0c5b2822327ff4ffc0274b6584a60f643618e350f320c64ba78b652c360bd473186110c261e3cb14860129fa0ab2b0dca0b1f2227d25b2ca17140228f4a5f8b649c6b094c1ec81f312fa273c54194f51336286c8758a412b261624b0d88bb117e305464a820107f238d2b44c0e30e86148428f87291b4a57240f984f52cfa1e6483296e704a25a244f0817b1966305443695d4ad130f643cc81f32d125d24bac8cb3218e210c4258c651ab246d47ce9702aeb30f640f9898312ca4cfc4eb975f268206dc2c581e90e32184cb5a9327121e210c140867b256a3d72ba4c1f313d24b4465984b7108650443008290ad1307ccb4490c72eb2267c4c1974913b230d438c96670c02480a84cc9a121322b7abafd33f2cfe279abacc2531342269c4c39702acfb25f44e78a5f1506266cb8189ecab9313d452695c914a60a0c887895d0f86574e88989f6ab931d0c5288723148a13d4361879929f20c64b4f8a3305ea16244fb81e91ac618443099117149553e63cc825313be05ec4fb95d90b1621c44398e451ab214fc25b94110bca180469790938c26292a6d2c0e30e8636948e98a2e9bcf17eca7e4da58046038c84987430d861ca428f85210f3a1ae42d591d31d5a1bf452f8da508de088c6f34da583e627b40278253183a19246d250938e86474c528488f8b6211bc756474389ea1cd44479093144653645158a212be63514b3e89db1a3e354c3a184b11c47288439a95f309ea09a4515967d1a8a276c68f86c306321df471190c52d99388e51589f30b1625244128e22a127008c447873509ea5d6484994f914b6585cae98949129a214c6ac8d71146a347cae457598e521b0c38781f3111e13d452289270d723bb451982f511ba0f5c35a572b870a0f4a493c51f0e521b0cb9586b9124e5c9e5b39711ab821ad2776cd1f2e4d223e39a8eed29b257ccacb84b1111d565e39a86c30e52147c290879d009e19243c782a91aa653dc3a150938e1e07cc39a96f107b2585c8494eed804613d4361879d0b561ae438781f30e6a3bb4a7c96172ba62524849885318f6572aa7cc3d92de13bb62d586b9148a3bb418c8c7b2e213bb612c89df02f63bb43d5545d87c60be446e4eed84b21c3c4258c15108e356443689490a860b0c54f83bb03ae3bb2409c8fb102538be3678e2e930326044a48c6b1d2600bc1ec83fd215e0fec3d4887905ba0bd4a7c50b999ae42e43d4415b85023ee2071c01b14e6056c2a38a7b0e5a28b44cc89cb12f62974527814708f6038c7c48a3f2eb21d84266945d2b2e2a02baec091099e0ff2badc09107f9056e00d8a5d149e0f6451696f1003628b4071847b1f121ca40a3815b2eb32a1c8fb89bc999f1a84667551f84d2547a1cfc70f073d383e2c68e0ea9ff1d84a7f53db845a4f6a6e1c6d11b8555063009540a2ff017c8bf547b855251ea5cbc599172d4fee38893fa9d7b16b475e550f8b16543ab98c657200d3f6e1ed8fda998b1ca466243df83ea0f7ab6ec6652e6150be019942eacff1c9cb6e4bdd8d9a2f729bcc64b2d961c9c98986eb0d9a1e34292804f0bc653f41bf9378a953083c05780ad295147a600991e89a433e74690551980be54626bfc7131afd4d4e7ce9352a0bb46f482e4fcb8e2e3f2aa96c7612cfd3d467a8952ca587004c9614d1b8a8e346a569c01515a55b3639a96ccaeaf1cbc12655418e5e) (ReplayFast.packedGroup 6 0x267c4eb82d50b5659a43ce91431c4a279c99f8547286204fca70474383e21d0c7f55377a3a6271c54294c9198210bc51e937185f60be468f9597142d08ce4e78a8b299a08cc2178d1f05f60be4acb8a1aa36752f465a894316ea34445218dab14fd426e26692ed258627ba6c9c521119f0a9c3c844a783e2205a0c9c6d901c629240c984a710de244c4a48957119e186c52996911b2629446f1975904d227dc0f493771125233e0c989f70b1607a4697867b2d3e233c68f8a0d1b26294c78dc5011eed364eb489726919f27dc0f4867b078e34bc23d89df2bb2364c132826704d2233c5294d9382f626344b786c32d222944b938de327924ed45fb86770cea134c525827b03c23d74b6f8573027e013a253c6d901c629240c98825108e214c6358d611b265d6436c80e31492186c52996912e4e294430e861f0e6227dc0f4826914921ae478d909b1466341c488891b094e2ed43e18de30a6a0b0a253ca33149256fc1eb86a11d4e129a84dc0c913ee26344d983111a3e2834b4d92a32366066a78dc9f703d209a44c6896f13be57644368871176a39146f1873d1e3619f434e869f0a6610cc95a80a51eb9364e36c80e31492064cbac8d928ce705ec2a1867305860b0413282671c8f0a34b5f4d938db2038c5248193108e364c529909b14665d1c39a85af0a02214c35c847b13ee07a49b897651a3e391abb2ca0d2d362fb2723c501136625bc4ef817b2eca09947238267119d391e1e38e4722395d968f882c310d62dd48cd931d2d4a27129b8c1e91a5e3bdc4878a4b16ea18043b7855b04f60b8cab848cf936625bc3eb80311206233c2fb84d90b6a4dc2ba3ca5314a209a4688895d0f8636a45068d1f2bb1364e0c9969114a25c9cba397591b255d8e7e48de2aec309a4161886d10e22ed47228de30a6619e26c9c26913ee07a46979761122214d46c957618cee5d7e6ca82c2ae8f5d1cbacc58b13ed5d261e384d10a7636dc6f15747ad225c9c52882691ac231ac8ce8a3313ee34bc967891b0d361f0c2b595d91a3e5a6ab93ca510bca179c52596df08ea5c16a8196eda18a013ab48c7992d134194b3ed6e72725599e2f883c709a219d4ac1ced71bc5064e52691d314a2588c52987090a02064c4ab8d1120665c6a0c9ca4d2c461cc40c98611243e5c6a0c9cd6118d6211c526962314a614048e98a510e1209a44c689b312de08b423d8d1112aa256c4ae8bb50fba35643e192571e863c9c26889f723aa2834ac185911466347c4ef817b23e233bc3de854327e207740c9828d1a42333c1c98570ab0735846358501136625bc8ce95831466078c68f8cef13bd560e3eb80311066240c44f85f50a8e4fec46f958324160be467356238e621b0cb0dd6690f3a3894a81804f0a4259b2ae6c1e90b164d041ec8e93108e31ac21782f92b9a25644ad895d1c8a35643e1867b0cee4cf4b06900327e24ad414581f52a3158363eb8cd712061ea42fb81f51381573617d931d2d4a1d9c4e28a990d3e42bc95a903c82ef05dc29f55b192ae244c46c95b10a8557260b98542ab631dbc15b867a843f1b24111821ea10f421c56051d19cd6474482b51b784f655c4302c605236d51be0bc946eab2f07c414494a8a9f3224c33a861313fd53d60f08676a7ff0054008801324694e863989622a587495c946cb4b1a21458e15390c582125c8284cc285199d40ce3b587671fe709ec3088cd89fd71c240f882892c193e363988109095e3cf41264f89815e56ba7bfc70f0e2a2a2a776c4cd16f62ed49d092de9d43162c5024e618a921a8434d8259099a1cfc4a4894d1d2631ac6ac92df17b6348cb3a91b520ae14ec036836d1f0138d6a1489569c47255c6358ecc9b4b2bc43824bc59a7635547f54b259b6e35c2121c6c305522542071c24314e62f142a38a7b145a293c52e80e309ea11ec7c48add0ca6445c5168b25150d2f161218a4f14ba0f6451680e308f63e24b788add150e2f1438c8a7b1b1b194c88b4bc58486293c52e83d9145a5bc48fb80e314e611ec7c4851f0e5207cc27a88351076415c04e8bc50d9e5c9a5e2c1f31332272c4bd8a1904fa30d24c0c60114fd1d0e961925a8e071bec02d87028487038c27a847b0e861a6c35086a30486264c524897514ae289c4c082531b1a29dcaf8910f2682255c4aa8c6b10ba3b34217823d05a22f126c6ca2704a61c8c4df89751492264c35184f50d86147c290879923a6013c5389703268227946d2831914de27f451c854b03d2165c1e48d8d096e132ca0885e50cfa244c42392b52171363612990891ae2022446c88e10f5a31ac3e187f520ae494482a80b09303090c52b8a4909ea29d45928a26924f1a8434d8a8b1fe62a0a258c2dd01423dfa24bcd551c0d090e24b85470d461a8434d84f52aaa249c4c48a2312d628c451484b11456186cad88e170ece287c5ac85af1a3e090caf944b18d72474c2d58bd9096228ba493c023092f148428f87290d86151c27a8497124e26043cc8e351b1a388c5144e3594b2388e6d2804e9b1b388c3cc86c30a8e013c12983191b4a28ec7cc89ff2e9e29e417a81e92c52358c1548d8c9c471e6436195c9009e151c6d289e7132a25dc4e197029b4b180432994fd0f1d260649384970a42147c2a384f51302288c5148e23145d260623d89811c6a5b2412989491b4a211c9ee4e3588f6))))) (q (q (q (ReplayFast.packedGroup 6 0x15bcb01869b11ce4dcc5bd8b8109fe4eec2d587cc8963344437b84b089531ae45458a1d04d213346f186c92596179453f8dbf26be0d6425494552e4119ce18891d3157a5d3c1e484b10cf607a45034151832601f44ab89490d7219cc8db81511e3613346f18a430bca4a362d78b80a36f255c4a491b7251a4c7654589ef04d21334402869f0e7d4a362808d110ede286c4f6827b23a2027459751b7843e3444165509b84d23a42339c07d12ae064c36c80e3157a19cc78d8a070b16255c78d8a071486244c69785e50b5e1ae4398855b05c64e4ca6746718bca236443784b70a721d7412886708ce72364437909b0b16281c4978967130a275c2808672a1371cd44ab891311b221bc35c87310db2426c8db928d0a02281c4f792bf03d233bc13d93cca51b244c8de88d910de1cc49a0928d02f647446a28543223a004440580a5096e0f049db867724ce0b0a946c9571226275c4f78d2f29ae1dbcad885e513ce09ec1dd95711c960b8ca8851b792da262c4fa8a4313ba34bc0f48501263a5a940bd867b26824fc47ae509ba37a0f64064892f043e34bc0f4850129ae4c743b396a5267a19ec34d869f07824ffc02587db120617dc562d2b5158a46ca6c8c28503c20b025c0c2690ab60b5496f8b811b512af68e98a852992535c3b791b714f108ce1e482328f9b274c4ce897f150a4edcb5344b18a0232ec9b942cb9436347c5204233a76e19ea0a8ca8b299a3dda03ec23300fa16242c5819302a231ac42988011d260f645ed8a071346140421782fb05f2565c4978d91011e05ec6648bd301aa132c3e6421f9486347c50e407d9ac210140c9823302a231ac2088e930db2038c116847b17b6426c6c8807d05ea59d49e196930ade13fc280809d15e2087c50e407da13636441ec8c6b236a3a4c5ed975d1ac21014208882500fa24bc258893903d2132c16591b3157a0ffa202c2f9080946ce3e395768597358442382cb05ba3e0444081f5256a00c249cd7011a3e269a258cd61125e07a41ec8c6b236a3a4c5ed882507f642bc1658f8109621ea43d9802902e61f1c3fc801d0162066c98c89b880fb0f6463591b51d262f6cbae885303e24a8c8d984cb00fa0ffc04489392e4e061c92d89d2927307c450389a3127146ce1ec8c6b236a3a4c5ed8d6107f642bc1658f8100520f1c8b897271232281c6ac931aa1370f6463591b51d262f6c6b08801011e05ec6648e6b17a6132c05082cb1f0259d46098501140d3646749909b07b231ac8da8bdb13de267c4eb85012b9924e62808289214501f66b083d905960fe416e8f8110f202b403e880901fd1f3600f87cd05b923ce17a893889631ea443c8f812d9e0f1c6c8891882a31b6407196910466064c0a88ea1139e25f44298a05096223cc50d9727030e4266056940291e71b0c6b08c6b0546088c68f821d148202749e144b19ac2266c4be88011d2627b410c95a9011e05ec73584cb0596304c2584151846605440c9487f85aa0c920a8c2690cca211c74992ed02a2162cba789d71a3e36a44f841519d26133485783d918d646d496f92ed0fca5d7436c80e31ac21044b3382cb11e63e0418882f52d26054443f8fa58446360a497c9f51a3e27c2479cd610596211c4cf87a91f02335c62786a325690b2e17c82cb0ad121fe1ec8c6b236a3584ae38a0b0a064f0c2cec2d71f4908ce84c892f03261b64071887f032616742c88c6b10a63a4c1ec8bdb11e608cc8e989c7150a5324ba79371085d23ce1ec8c6b236a3a4c5ed88012366474c4f494df24be53244798cc8a3670f6463591b51d262f6c01a94cd13da0864ad488f3814253ca43fc2690e6a161474983d90d72133496f909b05aa21fcba38edd150a53249d1903290ff1cd4a5e873f12862dd46888a0714fe16442a38a43102e347c0f88a1c8b3b31ac4298e9307b22f6c9468c6b1d260f6436c887f23a627a4a6f94c90b3a332243fcc6b1d260f64a6682192b521676660916f0996167416e887f11e5426649781930d721b64071969121321a3636185850e622a0c50296690f3a164471286fd1482013c4478521044a1a3458350999d26211c13492ed25be0b5470690992e9e347c6d48a16a1331b0c2c286b929c13fae51d859113fd3836361873113d259a43ce8e251b264cfa0a8cc6b07b210bc27f843502a23a4c85791b517b635840f88ae91c1a42642b8492f832624bc63588531d260f645ed8feb23664a369bb823398d6214c11951b39d262f6c39a8269099a4b7c85782d523665d1c76e8a85251a1cfaba3c6b90b56450a8d9c2690e6a3584a5e91b30e7e347c4a1894f16ea1f0c0a08d11140e5c9c50e4feb83260f6463591b51d262f6c497880121363fac8e989e929be497ca648cc901423304a79d16f09963e027f5cc6b1d261ae44e78a83006a53344f695a9140a16ac05280a1085e45bc16a82fb1372450ca79492f8db2038cb488d6103263facba38e930fca24baba3c6b9150616ac4478bd914825bde6d58a7c925f1b0c6b08c6b1d26133496f90af05aa5bdc4e38a012e4e285c1518d1f04460874a5f809d125d5c9e6b08853030e4a8c2b78bc7050a2712b7bc6c30d7216aca70c79d1c4a1cc42ad8c472a06041c1274feb8db2038c749819317b65a444008feb13da023c73596f7013a0a8c5974feb8d86358474986b9099a4bb496f90af13d2) (ReplayFast.packedGroup 6 0x29bc9658949108e0bdc24ecda914250bde332969114ea09a4b0c86c3137e264c4ba83d9054615cc537963b27921c2c2f38949129625346878e931c8a35640488d3d1a3e28e4a628d7107920b6c27f93b70cf107261ec86d901c629dc0e482f714ea58643848cb512862dd45f28c3b03963a8217bc6110e62474c56241c994ee072453a96192585072653b86b90e62474c53882f71a32072427686011b7e4d7c24e83570d550bde2809341137e264c4ba83d91e360a240f8895712b2256c4ae8e93108e214c6358e451ab21f0c951820f085e4cf495a80ad0fa60bdc0f087b113aa0b1469642f7937e25d43e9842f132626a417b87b0839314049a089bf132625d41ec8a13039229bc679895712b2256c4ae8e9318d639146ac87c31d9a10bc99e868d12724edc254828b157a34b48578d7128392af635c873113ab12dc15d82c104a214e463b875c927305cc052854313ca0f2468f8a388d1b0bc475a8a3902f6347c4f244a987b210bc9a089bf132625d44d493b70fbe17ac3fb88870cf227541e483ff22de0bfa0e4c731159d01f61ec81f12546205410092db0fbd00ae36c80e300fa1f34308819307b21cc42548761005613343468269127207c40e48abd09ea13fc2818b07138e265c3dc890d0c6a151c3859241259507260df81cb0392211255ec269099a3dec3b0861111b22524a6292cb157a20da49cc269099a0f64398893909ea147c290804f1a8a59a4b6f8e0d142e29e468f92cb297e2cce6b78948957b26547d1899692732c1ca198a16906f3e7429d839726ba18d2346c6c30db2038c398868d0c3a187c266861107b209a40f896032112002c3338e9310a631ac41b806300be05048bc8544906f0f648da92a325be07c413484cd2112022400596030fbe21f441b84f50f2e09ec7c285f31c764b346f14837899a492c8b782dd06e65d22333c2690c3e21bc46c89490282378c65a866b0cd2199c2f985f10d360aec29d8ac127fe43a2346c6d901c613341ec868d1d2610445ed92ed215e20dc031805f133e5d8c3338938906f1a3463591b50c3a187c41b8433086a140c4e2483784d222d40b994c5029e235c4708bb50f864e046f1468d8c3a187c30888d9129253146f18cb50cd2199c2f985f10d36151429d93ff00be05e427a8a99286625a4560402b8d861844398802b150659a43ce8b071c4a1484027402b9336273c4be87610c220f64116847b0c26187c30e8a7d0b82286c0f8802b10a631ac95187b9106e50a440b8561199e02b421a402b8e621b0c35c8a7d0b82286c5bf96df1336273c4be886f11b2244c015868d140a07a455e84f50f2e09ec15382c1009e14dc5998474957b531492593410a762af45ecc2651eb900ae43781f11336273c4be86b90d1a28140f4818719c62a6481e92b5005621225bfc0a7171249b48e845c185463362254c1930db2038c03e87cd0d722dfc5ec8feb150a09a42d584a90b8246de7bd89488953274c4ce84cd07b212a44a4894d1d2631ac6ac92df25da42bc85594c505aa27bcba3821f14fe0bd431488b508693fae31786311d431c2428084cd07b2495c6a28949128625347498c6b16ea356485791b51d9a31cca628f9d11692f6636c80e300fa1f3430887312e7a2a2c90f951296ff199430f861d0c365cf41348b7f1d26211c6d492ed13de133485792df13a626744bf821f24960b5c2818a9a96ff133413489d3133a25fc46c8949298a12a46f18a9903e217cc2f8960315811f36308873123a65a443e68a85158b2b3cabd47cdad22184439886130c365b744c085da8ce715cca8186510b3b0d647a34573adbe07362b996ec82a3099c560407d8db2038c0a8969100fa252448988d903261ae40e683110b3a19cc2c2868d2e9e09a42668bd925963faa339c1f10ce609a4266873f0d361f34627467385ea5a4436183d90d72281490e81871c9a27b42b78a8311da23bc2d58ead2cd21e7441d88591c4a1bf4b3a820d009e037407284f504f63b7a2cec3110d7216742c285912e9e4ce44f8459d85ea0f643398269099a1cfca62869b0d3e4ffc627880511ce23b45bd883b17b64b7c857859d086919ce18886b9140a286c72691b71505073636c80e302a25a4403e894903261ae433981cd0b0a1a342e0c4cd1bc617945c041cd9292073413484cd1bc61cfc2f2869b0b8235cc3e6d6b711cd170635c928d13e9073610486c30d7225f450289cf133629042d781cd15061e744478e88839b07c4489886f07b234bc0f48ce30cf61f340e68b7f157907361e381e9030e07c413282670fae3d7448182850bee07342e08acc957b0f040f48ce303e2580c15d82850fb62b147ae47cd899e14e49f88d911eb919ce36c80e302a25a4403e8949122621bc0c986b90ce61a3413484cd0e7e1a7c4028abd0b164cfa346cea10d1919ce36c80e30d7219cc13484cd0e7e1a6c34f8805157a1f3499fce0d267e347c4478a16a67f1ae45058a3d236f16ac99c47cd899a09a4b3393b50f992af649789d68f9b46f41ec93ff03d2580c844867b0586002c044853719ae398c37bc2f90f5119ceb488731140a286c16582a313da19cc541879d2cda148422c467383d233bc258c251240905460c9807d12ae252448988d907b21ae436c80e302a20c4417a867309622a2c50384a904d213346f18591030e07c439f94c50bca)) (q (ReplayFast.packedGroup 6 0x39b6736801b0b4a1b14a78801b0b4a1cc43628ca718ad48e635b9238aae328d451e8cf31475547e2d094f0aa231cc400d86b91619538698a804ea6ef18545254f1b8512343a636c50118da3c6a736c73100361b1435c8c490036168436294f10d72006c2d086c51cda1e8c37e94e1063208942d086b926ee401c02990c50cbd39b600d85a10d8a53c473654f387660ebc2bc54f18af60edc2bf538d848e4e342ad4e6d8036168435c94e11cda168435c8e4b0e62537c0838ab30ab653c43ae4e6d8e62359c30094f30ea239b42f054f38c020a542ad94f185c64e4aa70c01b0b421b1474654df895a32941bd968ea99f151c2e554bf8b1634baa14ca77150a2874503826903d2061c4224b5794ea2a2c5418a1b16ae2814b9e81f110aa162c0c38aeb0ad61a6c687541d8b164b3a7bcc1f11ef14ffeb228a6ea7ef061c30d8d0ea7bb1c243b58b4b1e094f3638493f6a787041c1ae84b2a703111cae053778d921cc435a80c12b814dce4218da8a6e3156c1bf8038a6bb595453f533f8e122d5299cd2d505794b6e0f88cde9d0b297c53a8a4113da281490e8a1a95cf1cc4127401b8d72006a015cae7054e4314612401b80563a1400d52c387e236fa8e9d71b14913bde4bb899513862b0a68ac38b0c1d2df668a8a7480373bdc00d84f516fa4b0c8e995292a2e008c4948a0923aa24f2961c02b1dee006c28e8b7d23a64b0ca9492db1a3e5a1a96dcef72a5200ac492968708ce412a961c5fb2d012d5e53a8a0516ae286a95bc6990d1e07440f652398f3e4e8491c928d89c6182a936c4cd244d499e5da825aa44f51dc92b48a991520f2a7f5cfeb2c9a1daa8e4c08f01a9459e0f8951e9fd73bacb394fa3988e156a745ccb514352df677b95171d162df40158ef7003613d47f5895712b2214c7228fa287030d0c1a0838107a53e8eb9f91c9044a3e8c773974f0c36459a8e8d6d114553a2e745802b0d8e1ae418c8e6f0f453a2e77b951716fa3bdc00d84f51fd6255c429960b12b63564015973f239235c474584cd2b094726524958d2e3143fe144820e9fd756ac4d2959d0edd21864308a1e982f45fc2a14b7d80561b1c7f587a316fa118c35c8c1696fb3bdc00d84f5005643fc2338b7d2e6600aa87fc9251dee006c27a802b0d8e0fc482590ff16fb3cc45be8a7714a62a1450389ef14865b7400c817b011e393448d880701a92df65be957b1e625434b3089591c8a459e0119089943e39344f9504b8176088c6454feb9d1600aa7d1d5f113ca44645134f31ae9e29c44fe859714713bde01586c70d721cc46244edfaa9e3e642a14e3b8e9e091a712c5190a3a013a706c75d071a4e4a346c68d2c9a1a3477596589bab2394a874d939c8a21526bbd1f9096935be1f88451233e12aa6b3d6c3274134f635c8dbe9a1f359c3b44cdfa2ce1cfa667d1c9198d319e0f88b5896ff5a6c9fd4ac58e121334280876b15aa348a55ec4b5020e13ca49cc7cd009d20be6ea820c8f9b1cc46c946abaa9e5902346d57b0edd19ce1ec8c668ae75b7cb8244ed8c123b5217bc0370c1d07265248a4d29e229420c9c3d9099a37aa015c6d901c61cc40158a4503261b0cb48961714be09a40e48a0f0ce6296496589491ac2586c52c8a5714b6543c4fc41c9ad22297c36182a30ae6588c52c8a5b2ab24f2468f89492a1227820c9c02b148a295c35c86d901c61cc453081932c2e297c92b826912923a4c42392ed13c20724308971d0c36296c2d597471e620ba468f93dc8393297c522961724ae252474992ed13c2250c5ba8709131e26dc4b886b90e621d9c3b485070a0a0a241458a99141e347c8578a351d4e0f5c1fd82d70f59064e0158a61148a295c4c789b712e21b64071822d0f9a064c14481f1039229642a387110cc6255c4aa884710a641643ee92c5209e2f1c95a81890f6220bc3e981a52095064e01591d314b61b640718a570f9a298450781930392296417b81e10516198c4ac895d1c8a1f0c2548a351a3e45844f044a98b124ada17bca4523a6296c50782f70a0a141c4c789b712e22a643ef87f709523a4c4008d61215e02d473589e11a3e28d42c488df05de1eb2254c50723a6296c4c7897110de244c4fc858b03d219dc33d85eb0a6e3d7413395d485ef3bac4ad8d591ae214fc51a817b1a3e27820e4ce4b01c9064e8e98a5b14c2295c522898f136e25c435c86d901c61cc423d84b70996133c0728a590326141c28285330a6a4edc0e48a990516198c4ac895d1c8a1f0c33c9267057d072629a8533136e25c481e82650bd65d7c33c419392e226dc4c78a45099e132c50786b91dd6072417b895912ba4edc0c98e450f860a2c4ea42f7851a05cc775895d0f86256c6ac8543079228d468f89e1257e27e20c9ceeb12aa1f740c98d610e22151c26784cb15321f7c9db8899207a20742f58ef7127e162c1a882cd031615c20e4ceeb12b635641e081c9146a347c66f89e083931c442a385891aed064e26784cb1226255c77586630a0e1414299828b15324edc81e85eb0cf10396300922680571b64071819300560724361969114ea5864134867314de4b2c4a4894d1d26211c6ac8d3d01ca29c417b8611093a347ca198a3909ea35c2072c6c30d7216ac75696690f3a1bf471280dd01ca013c29082a71dbd0bde01586d901c6064c0e4969114ea586413486c30ce6) (q (ReplayFast.packedGroup 6 0x1fc63d38fcc80571b3446383ef0e521e9cba9802b0f220a8c5c88b0929420ecc22d84611aed104ea858cd32a1629d44be89cf14be290453e8a2f0a8e163436f82f5125a24cc49b8aeb0f8636ac2b6862923010d564e6976707de1ca425584af233e0d543f886cd1ade116c230815f23f23df4a198e1f08261ad23f8c8c71da61ca488194db07de273425586c1083e11dc0648f3f071e0d545d79767095e03cc1fa87f12b4203149164cdd9f72289a3f8d50b0d9e1b7c496893312562bac55a90710fe2354c60a8b49163e26ac50f858d1446287c5148a0925460bd42a392bd2dea15b23f8c6df125a2ed4a858cb5126e1f0c5378a2714261fc429a8cdca0e3286c517827d20e25da28f4d77b145d382e1f7965c86ab382cbb3872907de2734255919f095e231c1aa86cd1ade116c230815f009e47e41d98af929b90d56705872907de273425588c706aa1e9c76991032b3e56dcaa194dd0559440ebb389cd1da6051c463872923d13b4e705872907de273425584af020e0424b574355918e0fbc39489cd095e12acbb386bf06aa051c8f494db15b63b4c35a50df8b0e5e0a769c47706f61b3ca53803902521f021aac9cd2e1e382c1f78729095e12ac08483550ef6517a1aac24727260d540274e1f8d8217fa705ce0b0c925d9c46380d9175e1ca41f789cd0956015c8818f3f00a612bc0798e1f2a1617fc354879704f6073c34986df0bca5dac4964e1f8e520a9470f4e0b80ae2734bb388c70e52382c3d38ed30d9a4c5c70c4ed3918e382c3d3872907de273425580571e7e014cbb386c10bfe0a943c886cf2a9a5742705c0570e520fbc4e684ab1e7e12bcbb388c70d7e5d940958ab31c152e2e0b993b6939b136c5c59767118e0364769851b07de1ca436091e905ce148428f804f0a3e0f442ab86490e522c1434747f192ea26fc52b8a272f0a07cc36f89cd125a24ac5fc85ef0bda30546328ec50f6e08043f890deab23542c53a897d139e297c5208a7d145e0bd42c6854727871b7c4968933125624dc575919b0f8646042b651e98d820fbc942841b2b2a11dc04a9370a303189c8f44fa38d820fbc942841b08ee02547d14ed397165d9c46380d91da61e243bc86a91716147c1f7900b0d1e18248c08c46a0d35704394851f20d1460628f8729278541a6a8182469717136c463851b2ece13d4394965b2936542cbc0977d05aa52740798ed30d9e245cae881f7171629c44e3899712f2296c51e8a79150641a42c68ec70a8e1b6c0d080ad28ba2fe4ac84b8b83ee5e1cae78b8b0b0e2a44309893314b228ec7cc8c9523015e264ba89bf21ee29d25c5d5cf0b0e2a445c5892d126624ac5da885d15d6319478a823d14b2383c51d55cf94de573c53a506994e228f4541858d0db641a4acc5787af0a161c12f8b8aaf0b097c53a577d918e5d9c28d949b2efa5e02bc1c59314715dfe04a9608acb7146cbb388c70e52526cbc0977f05ce596ca4e578194f62a0454385e72ef15dfe463949b2ece146cbbec3ef1da61b3cae886c12a9b1b7c4998aeb2a9a07c413491d8a9371b041f78729160a526abbdc1f304a64762914c6bf24521d6abbcca3f14ba29ec54086f914e55dde6cc8a2e8d0f1a1c7674f8d8a361b2c3948f8d0301173634d85ccaeeb53cc79f855b05ee4dc2bb9ca831a5e28125d7c79b175d5dc66ca9250aedf282c92889f4aedb2a0c6c28a40aed72ed442e8a9f2ed33ee451753558d7e4d52b1dc5212c75305e60b8326aecf1b2c769576587de137435f8422aebf29ec51d91839bc227fa57acaf506ba35f401b9182aeb305e415e572584fa5c9495f41818caa06027d7c6c30f3a3ebaba4c641160d5d0615493209f1b3e346ad5733a61a0882b93c2a90f2d3f761f78fdcae3b0f24b7652db84d24b6ab8dc5af18b55bb65388f31112627f2ab2c70b2ac95b4603f84b7083d5b0e0be8131026a107ab53c70b0c263b62777c27b1ddd41061f7955309b64102b49c46918b5351eb928d4697fb47445fe8d46ad2337b42a1568f85ea0f246b156878d761bec37e846d0449344e2aa8d1291cb239472656578b563ab2880cae317fa4402b2ac5ab1d11591635d8c3696771aec2d78b3aa4fb3a7417a86a11d7d23ce2c588f29d3b0bd40c380a724fa3a72a40ca2b13e628a4a408a2eac33287c515859713e549ce39884a52c320a9c939561980361684b0c563b809e0c2c32b8582ac331294b0c851f00361b14b11c04f0cae15eab0cc4a50e62006cb0d85a12c31586e1528e86ac33006c36294f1009d45b6502916d1481580e6199502aa23214c674538b994e013a6e2c7091b8a1d9a91cc2891435372e1da83b90af1129691c8afd0e62006ca8883f1094a372c362804f049e56340e985a927154dde0e8857aa4732bf400d86c52cad47ae9bb8a4c9cdb28f430a8a3a95fb006c57e85a50d8a53c47368afd2472006c36285a52b1a04248f58731049a329679e8ca52b8300dc13c51eb95fa006c2d286c523d5547e8ea876895fb006c362951f15f956a672584ac9f1b0ecc1d791a695fb006c2d08e6d15fa006c362958d2b523e32ad5cfe9140d56a6a2a87a300361ab41f895a89d17286cb458e8aab531b1437e97411d1956362bf8b090af52bf600d85a11cda1adc00d8afd233255de0e9865e9f831c442e48fc11cf92bf63988afd1c961d741268107154d) (ReplayFast.packedGroup 6 0x27949d890569e9728e42a396ee99eb5a7c52647898a3e146c365963a8393146c27a802b054a3d2c3be87890cae33d40e4978120e2541c11095590dbe0274ade4cf5acfa33d27a5c7290a3613d40158f4b0d521b2c3bc86cf20e2392c9c8507183925e04ae881f12a0e1b7caac892d12560f645da8c6527fe4af4b3b4fcd939a3e8e51c859314e13d2e1528d0d0e5258f4a3a87a68b9f29145268a33249e2922015c02b29ee173a794cac104fe43a272bc0530d965634a474d67945a2a1c4f5955d259a366263fce5709692c26623918a87d71b3c841402b80560b941f54acb99de276a1f5c4db07d5231e02a83591ab50fae015872907d61b0456543eb89b61b0428d97670e520fac1f792852b2a3d2c1bc8b090056231c63f86cf250a01fc1f7841b08d6008419f85851ace56ec55b4d679aa63ca48f44b098b9e1ca426e97651612582409b829496131afc5848d669da329f4541893f14e9173e01582e50b9e00ac39486c109b62b2a72bc3af1af92e1e61281610f2d2b2e1f78aca95631ca45584add8b0a2e1c36e45ff8bce252c47d893e87d7136c1f58adc8b9f136c360872907de00ac172928515f611ac85984b30a3e00ac2ff835c87d71b0401582e50e520a941f545cd8b9a173a1f5c3ef08364a1423583ea86e30dc41b5853a9a6329f4b5a8a2e98971b2ca2f4b9580420cfa2ffc03705c217fa552ce57007117fe1f7841b26564a122b9cc4b13b100ae01594f70ae600ac1f787290bfe136cb8545ff80560fbc2ff84db154917fe4638b95147e2a041e4976714e616240278ed114ba0bd426d85731f461ca401586c1118e2e54027865320e22a1c5168a3f0bfe3b3c16a85e5064234c44904f5b8d9e5c9a5cacb9529ee00aa769c2fb1eb538be1f784af21664a125d7c6c10ea52e7e2c99322972b3e8c5cf857300565d9c46387290f4e42fc3288fcd175e1b343c88165061a2e525d7c7292ece15cc5d78fa3173e231c3d3802b217e194471789cd0dc224b460a8ed319b6287a769c8c72ece1ca42b98baf1f462e7c3d3802b217e194471789cd0dc224cc64a9701125a2ed47e6813f0c220fbc8818ed30e1e32d425b970a9da71b844998aeb1c8a24b45da896b1312288c5158ed3189e599c27f869b1e4e08ca881d7670ae63e8c5cf88c70f4e00ac3aa8ab69f9b2ebc0159729217d38be0278e2f1f9942fe7d18b9f118e1e9c5d785732ece0fbc39494dd0f2638646a9827b055a1b7c0b0892d12662fe42578bb5182a2bac25b8b492d8e3f344e68ab7196a569434d869d0e1e288c62792b30ccd3f365388a272f12284a5cfc57300560fbc39484dd0d7e2e7c255970720e13e8e2b9942b00552ebe5d78ed18ae600acb6f865300a6231c39496cb1f4641c43d34abf8fb62afa5d7c8c72ece3f344e686e112663254b808e45125a30545da857300565b7c329805300ae1ca47d190710f4e537476887931aa609eca7e8b490bca2ebc55b89211312288c51592b30a0613fc17a83c91a0e378c9db837106412ebe01587290ae6194c46380532dbe5d9c7d190710f4e1e4ca7e85e500ae3b44a6e8fcd139a1b845d782d52db65b5425b976ca0e30fbc26e93d905ce44327e6d767147229c42c986e1125a305401596df19b6289a7d1c6a90d7e22f27bec54928b93b4e37089351ab224ac632892d176a25ac4c48a2314564044660911522661a741f2918d157515ce01594f70ae5387e2f296808ae7231c28d976709ea00ac394857312f626644e58a3f15ba29cc52e8a81036e5b7c17a858907923b4c19082d51c3e1e9c543967f2b753b4e1e4858905ea222c64a8b1d18ca466c46d8cc1222a10dc30e85430d420f940a1817b0ada2bc445a4e1f89ba0fbcbb296972b2a11dc1ab942c8ae7231ca4d87a72ece148428f84f5005615cc7058ed10b1a1b844968bb51da6387c25b976d1b0a5692769c8c72936146cbb3802b0a3e14843d385731c163b4427a82d5175e59fc0274e1f918e146c1f78e1f08ee1b0420d4ed192da28f452089af143e013c87b967f1415387e015851f0a421ca4b0f86c1250a02545564e0b94e2289c02797892cfe284a2b9c51f0ae535de56d82951adf04dc01c4baf8b1a1b844998c952e0224dc3e1892b156a24b460a8d5316922ebc6b78a5b1446342c1e4905504fa094c1908bc72bc62bca6b7c58d0dc224ac632893315d6325417a8ec7222a3304190919b00f202bc35083972df52ebeae28a1696131de435f8c7e939b161c2c68a3c8fe31aa43cb4355850e2ba2085c2691e5d00ae08588c706aa29ec5848a870e162734bb3802b145a1fc412c84db118e1ca4bb386cd2e3e11844f583ef095612bc8cf80f308b6057c7be970904f6549c85f87bc8057042c5849767139a00ac26d86cd2ece0fbc39484ab095e35bc8cf810908c2116c8fc8f7d2865042e26d88c706aa2ebc58497672f0203644e683ef0e5212ac2578fa31e7e015408588c72ece0d545848baf07de1ca44e684af0d825e0406c8fa329b6107c23b8129018a529c3e04baf89b60d54463976716125e0406c89cd1c163e8a584c355139a5d9c46383ef0e521374b8786bf0f362e7c7708a3f14e62a042c48a7b0c260f242a389cb13322974bbc82f50dc617ac2f4922f11da35845a28d5912260c842548e4d05aa07848bf97650a864a54859850301923b421aac4db06a9)))) (q (q (ReplayFast.packedGroup 6 0x8ec11e90c3106130d60db87a72cfe382c9b3900d0b0e271c4cb897914b628ac50b95b5150639840fb870f18694036370892d125624d495e8b7b176a2ad46ac80152d920bec17c8bdb1f3a40349ecc63f2787286c9d8d68b179d40365ed8a2b145e57cc99d92df298a14ec1b88f5d201a17ccb665367948a293454791ab14414b4e6c681c8a56324ac6329057013a0faa7c4cf8920ad46ae4c689b312de2834ad981f70dca24ac55a8c65041e02b405789c5233610bc30e83e30c7d41a617580689e2716544fb4ca78392194c28d86cb0a3e520a3c4ca7b150e1c2c5278a5d150252cc2f3936f26da25244a58c6b11f63f4c49f82fb162519fe2c78a008bbf1b6c4968933125624d45758c651ab2415c7e98f9d082702745bd8bdb176a0f649b78a750a8e2f2453a867f14350cbe51587190bbd072628f802b0e520724324841300361b0c4a8879d0b4a073c6ce8c1f0afa1a5c1978ca08827072428d802b194e104c07187891e26407e66896c89e2700ac5118a570c921ca43cd8aaf141e354c36f827d12562ae4789500d899a4ceca6291aa8def24b44958bf9176a319476289210bde17b466b8d01114610bc0fd86f68f1300ac8348ca70a36104c07184f50f120f6436f8d31925a24ac5da8b7d1a6228a49588a7c9a63542c2a397451a612abe36796e4954b1b7c49a8d59201a181c35e83bb203e1d5a209c4130622146c65381c9005619940db84f525a62abc53d8a73149e2a1c2a3870b099a29cc52e89cb133225ec65a8949129a31ac8298d59154a3f4a557c02b03924b4c28d8aaf268f2964b0b8a5f262f1c2c6694aaf8dbe00ac27a81c90cca329c969878907b2104c18881b7125a24ac49a8b7b18ca35647e99057236a3e7498b84cd25be14ec29f837107260f2c0a18aaea62f329c0e492d3005613d43c4892d16f62f6c4958c651fa624d46ac8f9d20ae027455a81b714ea0fac66e8a1a954b0be417d81f5138a1ea4a628173114a132c9b3478992de26cc4c68a4b29c6292452882690dbe1c2c797892b17f217bc2f68c651d8a335c6808815085e07d437b44138a36329c01581b709ea1e240718aa520d256442668412a0d32b940e44aa592de26cc5228a4b29c629245108a330e32163417a93c28f13329c0e4851b09ea00ac152878925a62a9453d8a5d14e628fc54382692cea133478592ca954b00ac0e492d30a362a948348b8c954b1b7c0e4802b25a613d428d8ca7054a1e2406c892d125631945529676a0d3585c9a38a5e954b2ed428d84f507b2564c38584cd1dda1cfc834825115494b4e725965e8f13293c4b789b3148a292ca718a491466163476382f50dbe0274499892b15d62ad4632919b0ada330488a862706aa1e22653c1c90d96167c65352bd925a24ac5da8c651fa65b228f4c531125507268f481c8a49f275c5e289f0a3d300ac00d86570d863572631cc6b18c63f4a8edcf5d11254606b0b8d5714bd19fe59c867f0e090d561f286a506aa52a2886d19b12562a426d2ca2714122ce46d24b8ba2f20b02582c3c905e2341c5c585428ccf287c6f089f2839300ac28d81c90cce29ec0718b0514e62a04881c58b14052c1639482a52c7a2a04539802b149e13d428d8a5d20e22ed49e48a8723ee2c12838c61307b2151c73182f905f6272c4bd88bb11ce415c382809d15e22f2450c46678a36072401584f50e52199c52694e514b629e453886df0a8e24b4495893518ca5ad46ac8fd314560a94b1e907112f2271c0158a4d036e1ca40fa81f1138a285ca6286cf15f25852838c729054a58f428d802b29ca4af48388a8299bb4a8cad746678a3607243338cdd217f295ca9e8a2299bb00ac28d81c90cce245c1ec8cdd0b0e29bc51382530dbe07cc38c892d1146420e60a920699bb199c0e4802b0a36245c1ec84f50dc224b4499892b126a2dec42e8aeb18ca35645ed8fd3236a3e7427a8c6520ae2ad40db907919ba29bc514825305f60be40f9970325a62bcc31f80891169337627a8c6520ae02741ec847b19ba151c38282fb05f25ad457883eb141133761ec8a2704a64b4c0f996b50e325c0c57982d101121eb43d887f5101a02c4860827d19b9245e52280fd951e03f451046678392199c3bcc5872045199e01584f50a361b8449a8d59126639144968b7b17f207240db89171496296453790790ef2292c1ec899512ee5be453e853b298a199c9da8f5c8ef31ca41528778922f146c370892d176a1ca4152963d122e4f248388a5e922f072448b86e1125a2dec4958c6509ea415c04e8fd317b624d46ac8f9d12662bac5da82a50e524f24841870505f60be457891030ef35a243bc90bea2072f2450d50bfac7a2be2841c6e1125a2ed49e48729054a58f453a90718d7a2c1658296889e9707c41108a12922f00ac27a86e1126a35647ce892b18ca24cc57582a50a3611ec4b7898d148a292430987051b5a0bec20283f9086602745788789979228321fcc6e112662bac3098405126a3564722892d0fba1a941fc826721f22bca1fcc69d0c260fe433b8e2b127e079c1e387ce87f317a42f58d0119ad0ca630b92088393072436585210a3e168cb1141c98056146c27a847103921e240718fcd122e1b84499892b126a32545758c6505223564b3b96eb04a607cc2e78f4b15e6476c6c283c900fe0fe41fb85430652465c0b6801714ae) (q (ReplayFast.packedGroup 6 0x109c4b789b3131a29245288a210e1e18d43248f5b2b661b7c12c934f052e151c37b4635936625bc52681af0ca63d6c87b8a0c8827242c31a43f98a4200ac03e805703921ca4b6f82a507f2192406c87970d521ac42098ae70ab63cfc1c38abc95cf311c08392108827015c57384ab020e3cfc9b843f98a420fe403e802b0a425b7c6d286e1125a2ed473083d9125631948da8b7b17b62ad44998aeb1c8a1ca40e482a5036e1e9c3c887930d9e18441238251080a104c4e196f914fa29e450a873f0d362ce4627856b0ad24ac480644138dc224cc575892d176a3984202892b18ca0f642a38dab167215a42098a832c2a4b2a209c3d90dc224ac63291b5125a2dec5ed893315d639148de92b1082610ca730ca7114ea4dbc5374da58e5201f40e496df0a4200ac23d8a4914a206bc3248f5b1c1636363e78a0c994f140c93a47cf84d24c8a0d7ca4b0e1629244d9896f149a2a3c54885e70c2624b44998bb50fba39145758d572a6e24fc33b8675080a134426981af07221f3a03ec1c90a4203f403e4867a562415a07ec7290c9203643cd8e610f1a49e4653407d884e1484015807d01c6363407e8a711456219c5fdc67f0dc1219e0158291125503f601584270a4201f40718329152224b460a8cdb01f9206e1ec919681fb00ac213852101fa0f640718a91125631948da892d16f62f6c4998aeb1c8a161c0db89ab2a2a28a418885470c262ce420292b1086602741f58da48653289c811901a847324ac55a89331c8a24b438c827d03ee3a3c10788a3015a02bc2a587ad10362a640c683c1065107be5ed8239153101f607e852100fa29cc540968903de1ddc8818a732dbe29ec30989cb133208b40db876117f6140c27f804b0fb6219c50181e920e221b447389112a1e19ec14e96c0a0e3280c0f48613133225ec11683d90ec22dec60a975d20e2286414e8d83240a08ac12880c9057621bc4128d611b5646ca838c1e90c2607c4a8792b51ac23d7467f4bfb854a5b7c53d85470c26272c4cc897b045a0f640db87611cc641c49a082fb182a280c0f4928d00962a6443392bd14320a74902822104a202745fd82baa57b07c4a8792b511da3d7481e9004a51b07a40b9928d143248141108251013a0b0c5fdcbfb20ad4a369518aed2a1d01f6290807d07f30fe44a3c5870cfd0fe68118a7080fb07bc30880fd2dbe08b41ec8521036e11ec370892d126624ac49b8b7b1c8a2bac6328bdb236a0fe4946840500fa271c53c850309fe151ca7590790faa15a4407842d01fe0f7c4dc8a0080fb0f64370892b18ca46d44968b7b17b624dc3e189331c8a3054b6f822d0e6a06dc3b0847b237a4af428184ff20f2012c433807d0412481414e8251128d01f654c807d04ca41b295ec6e1126639148de8aeb080a0f644958c65236a24b45bd8bdb036e151c6d58b392563140c3dc8a9911025b3c9de85332bb640f2946c1b714de29c4281907913fa44366978ecba41217ac7ae4cdda26208ca1fcc52101fa0f64370892b18ca46d44968b7b17b624d46ac8ab512662bac15281ef2d121ddc30886bd2dbe06dc3948433085e3e7404e971107f23374a758ecb201a285a66eccdd14293b2e07e86e1126a356429083d9054a24b44998aeb16f62f6c4958c65086610bc7ce933b03de1844b448777236a027439486bd2e220fe455a8e4517f206dca75900d13e252fc90485eb0ce253147ae43f98dc224ac55a8a7114263d2c95186e1126a356499d892d16f62f6c4998e45182a06dc4fe83a1a56a3d7490441ef854a015c0f783a080fb2ad450a871d00f903f629081c907f2051c07e86490f36398493c8e4f194f073c3548691251a3b2a07ec02b07f214840e48a4f151e03f40158a210e52194c7ad8a0d04a64c8a07ec02b149a03f45274aa58dca24cc4958aeb156a101431f43f9836e00ac4c689b307f213fc281804b10ce14845248a4f03925b7c15294e31cc22a3c01596df14960a947308a4d0c2608b40db87610dc224cc49b8aeb0f8615ac4fb969b2a1e481414e8ca687f30fe4290802b1492293c21381b703921ca45528a4d26ce3d6c3298916954b07240a387290c921e6c55243f98a4200ac5248a4f03920a947308a8f149a5b7c5258613221a11ec17d82a51cc229344c689b312de293c370893312562bac55a8c650e0a403450686cf044202741fc8432a01b0be417d835515e210ca730c6490f361e4a11cc11b1cc106a612a82bb035208e27c4c6df125a2dec01784cb1f093986ab993b71582095415d4521884e147e32b86cb0b06015c9b441c98a3e14840e4804e9c3f16842bf4ca784a23fa228dc011116907260e4851b0056006c36186531ab930d654189cf14ea25f450d8a91106324ac6328f891fa5146e015851b194e4b4c0e496df01c6407c015851b194e0724b6f80e30dbe00ac27a851b03925b7c65380e325a6147c2908c3508f620c4958802b0a360724b6f80e30a4229245288a211c161b844968bb51c3e2482705c58f13ed20c62da8297203e19940db883111522df400a82fb05f21b7c496892b126a2dec5da8ab51ab22f6c7ce93d896fb4af436f48a999a22df2418c9891356289c51795f30dbe24b449a92bd16f6356417d82f525be531429d87b906e222a214bca4514a2288450682590e1e56cc36f81f727ae24b44958937176a217463287c3052e) (ReplayFast.packedGroup 6 0x47144b383f8917b574c5104833802a004496e898e8fe35ad4100854b01121ec43d687df0fea02c498c43f98e3255cc0f9825320aa3ee4b5896b515e601bc0f0916a83df03bc0e48e67005611ec0f78a4d132e25e452d8a81145629e4ada8a170e3207dc36f91f5125a24ac49b854b16f6217455a87c3041e046c05687b1101a43047dc41ef83de03bc50c8a2d04fa07dc129948514050e862f581e50ced0aa673b905c845f1f6c3d480ad2631084e0f4859504f609fc1178797058618440bc910c83df3f1c0778d5300fa1ca407781c90d9606040278a09144600aca6c81ef0dbe0aa436f892b156a08344968b7b126e1f0c08d813f135626244b58c65182a4ad44f98183042642ac83642a98d961ca413d82850f2e1844109c13f131225ac4998e45125a30545bd9079074227ca0f7c02b01de3f1c510417d89fe3f4a098c1f704fa0f6479090ab03dd03f600a8011250e263a077c1c900fa1ca407794330546195462b40ef8392399c365807d005603f413d82a72d121dfc027939b071e089c07781310552293452d8a17171227a2098c213149d03be492847101de05f409880c728690aa631a8471044e1b7c4968933125624dc5bd8c151c8a2ad43e182a92ae60fe44bb899514b228544ff975f02364a8c5e39003030641b231ac5930b2a27d21fcc6df126e1f0c4998e45124a0fe430c81e10cf60b040b680ef085b0f240bd89dc87f31b7c49b87c32ae624d4606892b156a24cc64a892d182a2dec4928fa107f207a45f88fe9058249ac132816d02e603bc54c90d113ba2b042f48de087f355cc4fc89f113ea259c08d92a303e22a6495a903d15820b6c9de42a992de26cc4c68a4514962834b4f8a3313ee482495981f12546378430c92b50bd22b0a109ca5d14322e244f540fd8d961ca40e487970caa315c03ec1c9005601f400d80fd0b42395a07ec07d039203f41f8802b00361ca4029865724e61b0c743878d00ae2bd422a86f32b1903f602b802b00fa006c32b86c3276501f6109807d01fa32c40e4872907f20aa407e802b0426293c54384cd0e52072403e8cb107f20a945168bcf1286216c12c870f03a622f452e827b143207dc11e80f31bce1ca41f880571af90fe63c883f90f2d084e07e807d19621ca473d8a5c83f3543c50140fd80fa00ac39481f901fa084c329842d203e379cb8442fd80561ca45288a21141a1c3c36f81f7125a2ed442e82fc885b1ca40e482130ca600ac07e81f900fa22f4366901e84271b7c0fc80fd00561ca40e4807d203e10b43248f5b2e1209ec31a847b0f1222a40a381cf036e24b45da8213156e4ec421681f9039218d40a386490e5200ac03e80fd203e5c240e7847b1eb609ec3c481b71152084c4968bb5156e21741f8950b03ee0bf612c907a842724d46ac892b156a24b43ee8bb52a1625ac4c489ab145e57cc5148a0909ae1cec2a392c50bca17b42f786930f6e1f5c66b83bb0ff220cc2a2853b02e605ec3ed80b30c4e0e6c17e82128f13542c4b789b314a228845258a0d04b21b7c0fb892d12564f5c797885d156a17b42f7823d2162083a31ac02b00fa07e407e901f085a192436690e6885b00ac07e81c900ae07e4394807d203e014c36688bd07e2356c6be891d2c2503f60e4842d1cce03f22efccdb1451148655c89fe885b10b428fc6cd07e251d2216c1f900fa296c511851f2a7a295a0fcc07d00565b7c15281f9085a1924b849346885b10b40fc82a52dbe01f40e4802b0e5214843668df08a43296452d8a91176e4602216c729054a07240fc961b00fa295c36697090f220fe632487a683f30a940e487292c365b7c03e80fd085a0fe436794330f22184455882510e961b7c49989371c8a1f0c0fc81b712e2263c52c8a5b2baa27e40bc81731d9652fa1fcc72907f2072403e87292c3603f421686df12662bacb6f8a5914b6494c2c396a0885b0724394961b00fa295c1fcc6cd1cf501f60db81c900561ca423d842700fa14841fc8a7301c6293c54396df054a10b432480d91eb61e5c50c86a915ce2e02216ca8714f61c2c52789cb1332109c540878929664dbc2f384ff0a06252c3dc88fb113e49fc49f43f98a4200ac03e81c90e5211ec1fc81470c6a10b43248f5b1152177c26690fd0c921b7c4968b7b25be0b544858a290bf6450ca7e87f09217133498b45df87b2109c0db89cf12fa266c5178a1b03ee09f436f892d125624dc5bd885d156a31943e1820f194e046c05689c516fa13fc3ed87d51f12203c66b81a9a18206a2216c47b0e5200ac0e4807d0a420fe431a81471216177c3298f5b117a10b46d2913f145536963548a91125a2dec5da84cd25be0b542ad8d058bca378a61acab913e510b61ec8427036e2a0c4e7897d133628bc50d8587152224cc4958e4515d62ad46328ca7186a13fc54c8abd0a6210b42028c4f256110b650d81f71a0a10b467d8a049a0b4a1c2b38210957b13fc2c385490f5a02b468292870ac24ac22efc7290056072403e852107f2051c23d863512160f640db8057157a18445c885df1b4a28ac53c85472de13696548892d176a3694b7c8bcf145136965da936e8bbf29f454189cf12fa266c4d88587152224cc2ef8e4515d613fc20292b0957b542c48584271eb622f43548abd1dda24b45fdca9117f52af6a858a7d1506151c8f48a909217289c89f8a748c6b))) (q (ReplayFast.packedGroup 6 0x19940e49433065e18442c38a91126639148de892d16f619741c783ad07661ca42e78a4b12ee265483c81eb1562179435e86b52b52127c3ae8e0d27260d8417182331475173e01580ef015601f436782a30cca0724a198c25065e18442c3865d071e0eb41db822d08f6360c110809d17a2173c0f580ff8b0e2a444998aeb0a8e54ec7228779080a46f44968b7b126e41e455885e91576335c40480fe8b9f00ac548893315d6161c33285cf018214ce06d80dd067b0d0c2aa833c865f199403e81c9286619741c78611041200ac3948a4914de07ac81186df125a2dec83c892b18ca24cc7228bf907b2264c4df89750ef22ac466e85e915821f4c9db86bd0fea21f433d81f920d633249de80b1274e5b3a0fcc5330ce107ae36f892b18ca0a8c36781318a06433c82b40ab81de01f40e4802b0156038c09881eb150104c60e4807d01de02ac01580e30cca22f45398a1914f604c447381f8826329cc8818b7b071e29cc3098a5d0056293c4e5899912f604c445f88c31c8a2bac42c87791b5a546c95189c529de2a62098ca5d0056293c5bd838f14e6266450181872a1e2bb41ec975d0c261c145e38d6112262b9a055c0ab02622b9453c4131815604c45728a5a826302ac07781310482151c01586df125a2b94197424195ca29c2098c0ab00fa07240988a170f36579c30593a10d521f3457b93508263072403e80ef0156090409886df12563194419882f0b1e2b94500482f8dbe24cc575951b0dbe24ac632817d125a2dec5ed89370f862ad44998aeb0a8e20bc2028d7314021e6caf3860b27421aa4971827b2ae607c4a5440ffa0f203fc1ef482f8e521844417879b2bce1e3430586a9274120be4e3881b8dbe24ac632817d07b2329c4968b7b17b630540f89079256a41b2120ca7103d71e6caf3860b27421aa43e693e482630724015896f131a2924a718a4d141a1b7c0f8892d125624dc60a8ab50f8604c4510827d1ec63a7cb5a92b52d6206240f58d01107d04c63cd95e70c164e8435492e315ee540a055c0ef005602ac5258977132a270c52c8a1514de0f6436f8587125a24ac49b8b7b156a31943e18ca702fa090451481f704fa2a9431f8f21023604c40028f8882fb0bec0be4241845a00ac52586df12562ad44998aeb14de161c39a876108f6206c202824103120a14417424187b224ac6328ca7126639144968a6f138626544bb8a990e3a1eb412092c4903708b40158a4b07b21b7c4958c65194e29bc4e1899512ee1cd43b0847b0c3e2a6438e86df125631944998e4503e247d4120cabd106102ae077802b08f602ac85f886707b2206c2c38975137e264c5138a132c3a1c640fb91f50dbe152c496892b126e08e45bd885d156a1f0c02281a323e6046c12080ad2175206e07e890b0cce206c50446678dc224cc7228613237a0f642a3892b18ca2bac59c84050e0a26c44968b7b17b6199a485c6e1125a2dec5ed892b156a03f41ec89bf144e284c11c961d1ec6060c4fe48678cca25bc4d9898d149228845068a8f0c262a9402484ff235502ae33280ef0156283c9298a570a8e27244fc477983ce17ac33b466783122bc443340ab81de1de407781c90dbe24cc575892b0cce3194419892d16f61af4722822d00fa1d84485838f123a2d4c36f892d16f624dc3e1811b126639148de838f17b624ac6328aeb182a1ca45be8a13080a02ac55885e90bd62e069db8abb13aa41aa055c6df125a2dec49b87c302360e3c5ed83d9126a35644958c65008a140c0b99057223a0b0405581e72dc12df608d91bd17b60f6465381f119ba2ac495a85e9276e00c433d82c113aa220429b8cf922de5b3a5a9cbdb07b22d4cbae8ae696a746f450989b1080a1c140e392b120ae053c4324ae7a37a2f6c1ec8ca7050a2a6455885e91f752ac68de8bdb0cee19d41b693b6923b03bc36f892d16f624cc7228aeb12562ad4632866710662f6c60a86130c32284c0f892a320f224744fe92b523b524762dc85b723e9242e33288bd8cba013c0f7c72903dd1fc60f891f48ccf00ac5248a0d2a1e27da0f7c109054e48443cb40ef8392399c07781ef1502084e7e38a2a83df07bc07781c91cce1b2c03e821314f628b438c81f304a6280c333804f0caa461c9cd9113147e21b443883c90b2e2174722823b112616f472646678d964fca2efc25303e61c6413f81a326c2444a1fcc6191f650aa649a8d591256319428190570286150a109c0ef0dbe24b460a85df005607bc10480ef0392399c365807d0e520fe409f82ab0f2e184410986670dbe24dc3e1957312563194419813f126639144968b7b04121fc42ca81e9266a48241d082c124d62f6c29b853902f60aa482b906b21c51fc636f892d10ba27cc38c82531f724bd495080f3016e05b40b546678dbe24ac6328833126639144968c150cce165490483a10fe22d4c828827f1eb91fc649981e9179624b45bd94d912d65d74a36466798ca20cc4f989f9238a259c4d181f304a65c0c13f87f084271b7c49b87c3126a35644998e45125a30544b7898d144227dc45e821304a616540f49009241209fc57982c31eba14dc87c43f98dbe24dc3e186cb009e0e3c32a9493273609ec45e86df125631944198635126e1f0cab989331c8a24b442e8b7b07f207a499a91131fd20b049358bdb04ca05cc33390890bd2186456143f993e6) (q (ReplayFast.packedGroup 6 0x5c22156ca391c9a27f2154cce91419026e02486cd00fa013ca2c809a852f161c5b9856f0d42152400983fb001a45c411cd0af1f0104c636683f1017204c4b9a409b813608e40e4807d00920fc4366804f03f2458c39481a904f605940b08b6d095e0c3425b813105fa1b7c496893716f62ed43e196bb2eee32d434e8cc684831b34015872908f25c7a11cc09b03d707240f541f98a3e0122098c0b924d1026e03e8049009e5ce423d802b0392012403e804f0482026c11c80e30262542c36f892d03f22ada11cc1c9009201f4027824101361ca411c424187e21ca40b2816118fe2db204dc1c900fa0124366970925c61974a3c807d00925c240e486cd25c6197439480e307e2013c0158af51afa2db422a970d020a0c1c23c809b0f8107be027811b821235f2071c1c900fa012402781090e520fc46be4049809207bc0e4802b0236038c0f5c7290c961b2c3c681eb0f4e0aa42bd41eb8c960ab20d7c729118d046e024811b06b2194439485e282370724024811b0d9e07ac3948b670351046e024802b03d607bc2da847b203e0a5c12088a9035e046c5174241848201220d4c797255e1e4208dc3d90dbe24b4495893716f62ed442e8ab518ca1f0c5ed93c3106605f465381f704fa3a3cab9811b041e062454c80ad17e606a4848429794a20a5c51095b30e1e09649a742a98c961a1a0f5c04903d6180423a41eb83d607bc7e38a2284831b2c32593b283d701240e496d903de00ac03e872904820aa40a381eb0d7a18044de855b05c6480c3bf8531128e00acb6c82a90d7a051c24f87290c0226f42ad82e305aa1b3c9de84b7052a00e4027810502664fa40b545319f8e289a24fca21149a54f452441eb83921b3c39481ea855351a4a47424180920724b6c81ef0056090432581470d7a18042ad8d5305aa1b7c4968b7b182a0aa469684b722ad0cf60c3819a865314dc33d42ad8e522b3a154ca4914422a3c506827d0dca24ac55a9718839b1b3c15181cc852301f402741ef83de0122120d117009107be03e81ef0ca25c120f7c1c900fa07bc2ce804e845f29f4541858729d503be5758d7281b7022410140ab8fa6335c3d8822f015a47ca024c0ab00fa072401587290092036c071824114321b3ca1982a30f221e9c323804f0212329407742418056036c0248a4f015629cc53d8547150e1c2c2668cb503e2414c4a440db815600ac0248a4f150e133453d870b196a252442380db163e28b211cc6cb0f2e1e4432087a683f313346664049805602ac0fc950b04720124b0b8cd280931b7c12083d903f20124055802b1a6108e636f80ab005609040248a5f03f20f646984049815608e40244241815607e4a858049005625bc4d9898d148a29445258a2104722924a718cd309a2134c12c86df1e5e1bdc2f78f29269d08e6367807d03921ca411c94890f4d08e63678c3328d21e420fcc0490d9e02ac03e81c90e5250cc15187910f4e191c62b4131944256cc3c44049805602ac024934681df1ca408482a70491012601580ab0092286c50a968b262d0126055804901de04c40d7c4cd0f0d04c653e8a750262163c50241318dbe24ac63289cf106624cc575951b103503be0158a491c1600ac6c68a508093012401580ab0d9652245268a791506585498b40db81b6037632086cb21cd012601580ab009203743328587151e334473040dd805602ac370892d176a03748c08a5881bb00ac05586e1125a2ed4024866508f603bc73080fd01ba29f401596f9268903be0d78a5081bb1b844968bb526de199c50d4049815619943d3802b00fa0724394847b0aba1b2c3c687910c2209ec06d8789055a04fc024859501ba25dc4e18a7d142a43dc51440dd88f600ac13d87890dbe24b45da936f1409012633286e1125a2ed402496f911a629f2024d01f0dc224b45bd8bdb126639148de89370f8624ac55a8bb501fa0f64a85866526de28bc50d8531047207dc2a5804903c2364408d926323e619ec29c8cdd0bd202b47c0960081b71ca405587a703921b2c619807d127102ae07781c90156036c5398c691502440c06d802b00fa02ac36780ef01c60724a198c69054622f41d683b31502293c52e83d914e61ca435e86b52b52041c24f8ab31c1a1d7416a939305c628fc11082f5079202747c740db81561b3c03e81c901b604c406e946b14b504c6367947314f1037607780ab01b600ac0e486cf01ba2bdc0988a2b05222d72098c0db01561b3c0e480ef01ba2bdc12094330c220edc1d686df126624d45758c0d0cfe0a8c367802b1b5628f46c18221013a14cc92f40dd839201f436780dd28d24b8a06ec6cf16ce1974a4940db81de036c06e90be81ff49ac6ed40dd81de02ac06d83290e52072403e80dd067a03fca9e8a2881ff0e3c548893315d6161c30984051c8a1de48de892d16f62f6c49b87c301fa0f643678729232e41e435e80ff04f604c455885e9170104c649a8d59126639145fc8665298a0aa40fc96fc81ff0f648cb8a910c2624b45bd8bdb125631941c7847b0262088404e80fe867b00ac07780db0cca245a197cfe90315037633280dc83d72d9c3cb40dd8d9e197402782ab0f2d036e33280ab0d9e03bc03e81c9005650cc15186110cba0edc1d681eb148a295c5488935181a360c110809d1cd6278406d80dd13f20cf4a3f41eb805603bc055807d0d9e) (ReplayFast.packedGroup 6 0x34c67ab8a8a99f3297c25e8a54999b32f48a24cc9951653347098cbd18e5331640380d2997b255c4298c6b1e024e52658c411208d32964f68a1b151629ac0bd84fb0886326a650c50118762cdc7e94c93a11a00ac5f84c7f849a091c0b092a698d309ec1238c568c870c2ca1c80570c852fc65f887951489315e84596a32b3931261448a108c87190ca234bf18f2a37d25e8cd4113c12ede9bb8ca0972b05ec4ef4b8180ae07b25bec6c51c3d1d0612c8740889f113c06a4b6d93620c3402a80be96a73da4545973d0ecd2ce66498248960731cc144951112ad2bde27d8a1095eb21ac5ba886f10a624f481690fe95e34964ace876895cf1554b4b4ae58e221c4c5324abd943e35c45154ab795b6137439191249363117c1f686c713612a9602a816713930c34a1049c387da1aeca3049b1a3ce302a4a3c0a725c103b623680f101da483409a924c9273222c63291e0923b181c8c5491785ca11a435d842500fe081a485c847270e294a463cc1303c6022c56042ef85de0bcc54d4177897e05da45ecf1114d612e452848a9897233da2fac54b0be9071613481c490fb53cc1ae486782ce14a241fc7b911120f6482b842f116a001417f4831925a25543b786df151120be35e803915663b5240dca5114be29ac25c8c888a5314a4015852e8f9b0e2c275424b8056092a3c4c7950f120ff23cac3db07b229523c4cf11097229aa394c1dd04fe4582347c5a30ab50cd62d784692235074634c855b00ae074419a868e8d33156c79a8699066b0cd480546f7830e2c0c6b9468794c23d94925467187b629b2333ca5314c22f5436393570c17155438045ff884e29b47b284bd1bd5173e36285a129e24eca2cec93d1696583a2acc26903d24aa415d453384d20a246f28e728a6309a45b5960f0a3f00ac51244f385124e5424fc8531ce511e63ec8a2c88eb1df43bf816a87bf137427d8a2487bb0a249c486dc839b073451f4331828a050c10742fd8e22396a147c2512dfd04c60988a4c83f31b2c69c41ef830e27ca0f5c5ed0bde1f4a0e4c6cf05461e420d7c5f1250106062f884d51bc501f64a48bf9204901263248aae805700ac024801b00fa0366361864b1ab901f639480490d861ae4624802b0092006c36180d90d72168439481c92e925dd4939950b00fa07ac0c08d1f03de06bc15583d710d257ac25b8d1525a2156c16a94b503f232d44a4894f1d261f0c69682692bb107e65288a2f271e27b20c0c02b0092006c2d086b924e6036439481c92e92060414784b72df2537c07996492be607e4b4585e7216d0a3e01580490036036439481c92e9249cc147950b03f255ac14bccb50523103c4a4428f8056012400d80d90e520724ba492732a1607e439d8949108e354c91041f9945e2a0c50d8a0503ee09f40f48253284907be2d086c300a22c3c70f41eb809207ac015801b0b421b0ca7841eb8056012400d85a10d863a320d7c02b0092006c36180d90d721684bba81c90e5212ac25a8d15020a4ccc01c41818d8600ac939801b0e520602098c33114a103660158049003607243948799198659b4619864b01b2058435b85a120ca5b9ca6f803324050366015804900360724394879918660a4204dca451442283477892c72e5d01260e4804901b207bc04d83f1035d026e0f5809b0056293c0fc8a87099a0364516870f009201f40e4804f04be07cc09889eb011e337a0f5c1eb03df026c0158a4f03f22a1c26680d9009207240f7828f2e1209ec14b8b6d05fa02ec6b343a78bfe4dba14bc04901b20f740f7c09b009201f402781ef2e7228620f7c04900fa026c027802b149e07e454384cd01b228b40f78b6d017227acb8b8bce83df026c06c8a2d03ee01240e4802b149e07e454384cd0e1e0fc43948bcf04b209f44a1885b047a03cc63f41cd8b2e280a071c85d1f71036602486cd00fa072439480d9054650cc3c881ef0a6201f406c81cd01c507be394943307e207bc1d98e4b095507beb9c804e81b30124366807d039207e406c851f2e09036604d802b149e07e454384cd1432012403e81c90e5229ec385829701c6191cb84827b04d232d44a787c30576075c06c8b6d013a3a0a06cc3f103de0ebc1d480d9096a1a4c0838c46852f07e404d80490d9a0fc40e4802b2ea6038c02a8655076e42b4a91424191ca35ca0f7c3f1061207ba04dc0490d9a0fc40e4872901360a5c1ef8475028e0f745b68cc501760e9c35a82410ab22e521eec1c907e2015439483dc87bf0724024809b052e0bf21eec3af1ab50a5e01581f90136012436683f100fa0724394849f039a0a8ca1991fb0c8e0ecc1db84ab096a2db422884b701e6041c04e80bb09e611e41b083110a660a5c4cb897913d2023c36f8b8f125a41ac1ee8b7b0b390a5e0e494330c2201f40e69025005614cc4968933126e2dec5da8e4515d6398414b8587002a182c3f2936f07be279c65e808f0b9d182e4be89ed197a023c1ef85cf87ba16767c084028a6729445258a8f0f2a293224fc1f90136012436681c9093e147e32887d12ea5127e02481c90d9a127c5b6809d03f2026c394851f2e121e44298c6470f4d147e015827b0dbe24b44958bb5156a33a450d8a150e163a2a24fc1f90136012436683f100fa072439483b7075e0c241d49753096a03640838c4703da1a4a23ac05507e23e3217ec28f245a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c0c20a89810bf61e8a20ac6bb0ab60b9c20a8a8b0e424d1c26e8d76882b28c412f89290d763e0c0f981ff2142211c25b8949083e1cf435d84150ab53e0e51883ef1f061acc0f986b926422a2c12f93470bca374439e8a8aa68f156c2f09329266b0ecc2ed53218d6618042ad85e126520ecc9bf405b80b616d435c8dbf07de410498b898115154c5e35c805b1b7e0fbc8208a6d0e1a3b4a820c55b25ea4ca49af4ed384d217942fd9233150a2a7c4a787c32b563aa613d87379e8a17fe09697208b631c0437f85b10f4510662ff8a6c882b1ce439b84b70e6a34c420a87312a2d10562f2840d0832105403f932125b24c5c0958137012a410475489ef03e608044218c15156a319449686df15121ad427a89d312fe1b1436386c914ee29842978a1d027e029c69d94031da63df4b795321a93a0b9c32c5317881a106420a943c9d5328c47549757293948ae2d7882e856301541584f6383ee48ac7b1530d87c20f6c52f902914a14bd635992dd8bb60ecc2f052d387e24b2e2ed85e306fe0d6a7bccf7918e54b1e3c6878f00d605a40274923885e10d427b8922a5831cbc14f824ea57b025409d841ea5671b1c1848dcb28414ac620f80952879199e35c84b70ccd4abe53b8a430b22239630988e52a1d4aa64898e4ca543015402b82aea51b006c343c687250312e4536527fac4e49f61bd80389fff3ffc8f0527992f2265c5339269150949d630d932c913b531429d80fb07222272934c1f10e262d6464d525392ae326a923c3db19ed100e047817b248e100a926c85111765624a54522187e62c32901ccf713c547fe375950316471bacb369321164547be48a853aa3d3380454251e789f637028edc12f00712afe2838abea38b52f4b304b5396a629d28d8cc6b1d262fc43c495bea35f294c5238cf51b69020e1ed92b907f64eec0468083258146ae7678e970bb93efe2a48fbe82b34c3406081590279193e5438a8923fe28b20eac04f0c9e0752225d4ad089655e28cbc9ef0c2a279a886c37f1d2e44328c9c73b1515461e48a8678a30313ec5215163923e1cf28b0ccf50a75455e2bd94f10cbd449625c8a10a237185454051179ed224b44958bb516ea1cec8f78a5ea21b175c2bc5103883a108c1f68476a203293c2618a68883b10743568424a1ff130466b50fd950e371454450fb94be295467c89e113f21c3487bccb5259a426a6ddca6714b627a454184f702f612f43868dba83232d840c84d258d5e1acc69250e398be1abc35989a108a9433e8589352a1831acc2c28c5aa12b1eb484a82c507fd42fe43b8942a17716fc24450b78022004ca018986a1631d9c0e5876aa15b0f2425e972ca127142ca9c508d943a4cb4507508b8c021c849f3855b20f70e1c90150798e4e1e3a838c66b058541968498a4ca0bb48b43c783b90f214146087817f02790e261c4841a8563015c158501f8ede407c3b5502d93ce299450a83e11bd5407e389861b14cd34764f28a711a3a28e280dc4dd094937666ec8a56953b117c18385a9153a3d7e7af8380978b287c51a89dd178a282a805c4fb221d40162f7826f1e093fa62f68c029f8f0dc41fd4fbb8c2652fa70dc717235d20de30f88369c1f24ac55a818712662bac2c7856b0d460844106814f0a9215bc6328bcb1c1e029c05689c50f5246c470d4fb9954e1d727d9c7691ff24a920aac7270f19038e38d80f702de0a0428680a501c605527c7c3e10e26142c70b44f383e213ca666c5011999357e1ed8d5f19353e3636285a5104d35560c381f1014e49f46aa94029f130a240f881c49f0f0cd43d74837926a356429d853f125a228441b8a99078e2fcc44c8f8706a6122a7abc3e30a96228a5eccce31b222f641614e059c0a3294252973a994b22f46524e059c0a3d6c2d28f569eb71e8c0324e059992117c36386bb14362a2c14482251c0a2d5a210c421070e34ca7abc6bb19921b1c22f82250e0133266648a5e9e6b56f436f4f29860e114a780ca53099a2a2a74dd349145e07dc50d4bb783da1a5a4d0c0b927150f3e1fa89dd10c200ac3cc8a3714820f3c912870d1d3519165db93770c8a2682225c6d1089615fa430ca4307ea277443084a5146e0f6c778c4b91dab13ec67b4ecb8bd6464a747c08d07f93a3627d8d709d1700841a24e838c36396672c8a908db71eec36d4e7b9a62159a73bc34d0c4e17225dccbb90db939864dd802b13a517d65da8b7b0e1a0f6c95d873b07f606cc090837319ae00c448281fd1cc217d44514e6196f642bc3d44e578e1a00140378fdb23ba0e6c1a94e1d8e1a387270fc50109ee387650e802b142138360bc8117058537d650e8de709f637c6802895a8247282c2c4855d13b20f244f881230ace411c25b84b905aa4d5c506412393b2282c00c8a130b120f244d38969130e225464a8411100e20ac3e188db122607a40bd8d4922c2393433e85670ae64fc40c290fb0c3a4fbc0918ac29bcf284c50e861b09f61c4c3b34de5927223ca2b3c1e90b120f2400c817b0a8a236446d8825082239146a483270ace12a26edc7090c3616246d285010d42385a6d2d375189d356e50e8a3103ee356a6c6c1a3047535f654584fb14d5359e74b85d8907f49dc2138fd325be20cc80e8289107d332666489ec8bff0f842ff4cc99992286a6adcc57143a2a2c53089ef220228c269cd4f31c39) (ReplayFast.packedGroup 6 0x10eca41402da97e00b4a7c443b9b32444c4eb412387da11141f883ff0f3e52841eb86b301320c5c375827b0876540c2918bdd1c3218448fd81230d46151c7088a14a3f70fc41ff879f0d5a0f5c35983ed0132111418b86eb0876540c5ee91cd29424e4425b90aca39b299c38b8a78a15b42b438b89e3146e159c4fd50ad93fe279c2b38a3a824711141ff83ed07e21e7ca5083d70d66026418b86eb0876540c5ee85231c3218448568f3129de048c50b50ad8f3e0fb41f883d7148e283452581f10e2e536a21dc3ff062e48b43cf83d70d660fc41f68099088a0c5c37586c71b125d445c8843b1c310ffe35683d70d660fc41f68099088a0c5c37586c707fe34145b396549a0b148c3238e1887ff0fc41f688bd07ae1acc04c8445062e1bac36394a11a0a2d9c1518ccb0a464ffc70c974f0c2242b442383fea15b23644a48aad0a4934161f683f1117a0f5c8e690ad11b225245ee85252a062ab2375c7990f3a1dfc45e86eb11b2252429290ad1a0a176a556c91f19691bae3cc84e90efe1bac8e682a3055609dc087817f027a2ab28fccdb72575473674988bd1ee6211c74988bd266227b46638a508dd73a4c3ce94a10f3222f4a4785470dd63dcc0f884a7102e32ce38b8a6a8dd71e7413d82a32e9e3a4ca47879d24aa184c9ff88470f320ffea408253026207cc65989dd24be27b218bc44507da0fc435983d70d5a1b1c375831700aa148c05f966d0f2e50fc3cc879d076e22f422986f3215a3a4c1ff8f72a15b22f446c89490a4a3d2465a4525950627b47008a4087ff5284749948f0a8e129c4f683ff14a1129e7a484a6862f1bac22283ed07e21acc1eb86ad0d8e0c34292966d0f2e1e643ce88bd062e114c04e80bf23f23094b9090ad123e32d44a48e931002214c7b98d0b2da542b64f68a1b14a247345174bcd8e1a42b218bc6110f3a1e643798f31117a0c5c5e6870d04d232d44a48e93108e36a47b945258dd61acc35686c708761494027895125260fb422283f1294213d41eb87990efa22f48fd94f31e924e045268a331496291c83285890bce42b2a79c9ed19ee29429c0c3cf19ee497e4f4936d13cd47ee35992d28dd74e0422283ed07e21acc35686c72cda1e5c3cc879d0c2222f4110821b2e72027437a8f31062e1bac743c6512c3d0c5e54189ed14a2290404783168dd73cc4a508f49196a2524400968324be559cb7144458d661b1c3758b2323f61114743804f2e721b1c11285a127a210f42bf4445888a1df42c146eb8dd61dfca79950796ce0c248d354f38dd61dfca7994f7844a4f42a79c6c70de610f42bc46eb8d661bac5b386ad0d8e08947014bcd93c6298c5238a3714222f344fd54ef83e253baa47d48f1495384679894db29de151c4ff89e714ca48947088ae0a9df228c40a88e7115a35cc4eb922513f54a069408a52a9bb279caee89e4a9b729344fb8a4b14922b3450654b393be52cc4f3486190c228caa6ac1e9270e244c4128f58a96727a44f189ef09721c5c9d04d898d8e1adc3cf87210c0252d42d094b300364d243cc86f31262114481a92f50bb60d6c330803706fa014c0e9810d2e425822498c721233e3622228c45108ae059c498852d07621762a59c6c70d6e52caa5ac6c70d6e52b4a59c3ed1c1152b635b89bc862f05ec1e48e01184e236446d8801273e0c5c06a43ff82f648940478a67146e0ffc30983c90b120b542ad85e50cea244c4008d6101aa0c5c6d654a193ca298c5388a4928ea28e491184b929414f7e27d817b27bd52865f58e00a93713ec77553918e4a4e42a47c9e7244a2992911c9e52446298aa44c7250f3247faa42c4f91f09520e5128a21244a276a5ddc6cb17754df61a6937ca8ff0ed48d3523185ea48c46604f719ee212229b3c7591d6240027b1c27d1ec51a66506869926cd51e627d8a46a8eb298c1ed8a48a8e728dc1ed8a32a8db27ec1ed89f6a8d71a9435083e1146e27ec4f18a111d3a298aa30ca0f07c22842a2eca6107c229b2a2cc8c71531357e25c8d5ea87348944f0543585062892a16c9ff13ea53544fc4f939aa63e4c5044e4f8f1e05a4727541f83e628c29ffd41f14521c6c53246718ce2294a9f9ca570a16298a3cfc6070b561e7c35b855b20f61abc9f986faa0f741ec9f353f38d6e16ac303879f03a14fa623185a9060e112a276c5ad09d94f9600189f284af09fc140825504ad3ee63908fb889e313c470053d989ee37aa9ebd26126c324549c348fd907a23f23e6c75b0f9a1d626f8cdf1221d332e5ee967f1996013a711ce2319e54d269a49360a7871b149dec5a11fa14ec6361879906314e9e27b924a9af720949d443ad88c616bc6bd830718620eb41c053538b2e4d4a091c12314214e8627d8f6ca73712e44fd5359a6b212229cac1690a514e3e7b29524937b1c844de5001a82240043ac525395da53aa34cc85324a507b60f486f683a31a640e881eca71328cc9c3c5971c994dd66798dcd204d4dc679188d496ff27dc2c586c30d8e1b245298f6516fd4da638f8799077359b43c78c25077214a29b3ca0d2d36496a23fce0102f611fc2a153618e4218045a09411027600e299ad3610e4249cc99a835aa6c31c842f053539c9a373492c53518e4216844de53498e424c8657f8d88996332c446c4f83876a059c0274d77951629b46988ef51b6e498220ac5b50d76)) (q (ReplayFast.packedGroup 6 0x4a5cac7409b8a5e00ac252872301362acc01c8eb12cc9026e297801b0b421b14a78852f00361b1435b8e6f005614bc69c801b0b421b142bf82eb094a1c8c35b96370b9e12aca6f83d7020a56344348c570136008c9b18f931712276a2e7c79f0a5e006c015852b2d1a173a69cc52f00361b1401584a50e4634e4b328dd51d6221f26eac52f0b42006a69cc52f00361b141bf85a110f914be39186b70f3e00ac4da83f507de137429790431baa5a5c9ab976508da1bcc23486e92b2a0d1c717875d0bca3f7427a852b2d1a34e471f8a7f150a2f5452186f914ed38feabd966112aa256c3ee8d591dbe38fc68e4e2f9baa14bc81797649bab14bc26e87230d6e52746ea812d04e9375626e87230aae1d72577c6e90d6914be39184dd07de1adc0158aef08be11b46ea97651c5e42cc91d852f1cbe47b41224dd58e4613748e64aef8e46137496949b58d3a1c1c577802b297a54343cf86b724e6406c1f7931d08be11b42348dd527021c444da84f52cba38ba9c0ca7914fe29645378a3b1f3255ec2808589238256c298ecaef005652f4a86901b0e0e49cc969c3ef0d6e106c8e6d49d020e0b9c55993932cc93756577802b2a1a49cc1f794bd0d6e1c1c5864aef8e0e4ffc5728cb31baa2bba856c3b51f9d3d26b01966c9bab522435b87990d864a64a0c4cb39e9232cc53e4aef95ca1ae436193ff0e0e1a743cf8799239a489c5778a6f14ca28549698a4b272212dc85693b11baa28ec23393a714b142b657286c3044a1bf42d790aca5a74ffc5728f1b8f324a62577cf1b27fe1c5c3838ae50d861e7c3cc9227142247345318b3b15dd3c6e9ff8ae50e2e1c1c361879f0f32489c5088a63239a3c6c52352af84a2091294ccbc32721489e151878f184a4814127827302193c6e38b89fb0e1629ac35b869d2a1e239c9c88b7b096e2bbc6638df58632278a572cae514fe1c5c5364dd58f3e1574798892500364ffc57291cd0e0e1a7c34d82090d6e37d45258a3b13fe29fc0f481870f321bfc1129391096e0f241208d6b1baa53e26fac55d00362bba6cdc79f14ce280453c81f11c36061c251854710a2239c5428ae10ad61c7c3cc8d9a9bab18442f2878f0eb209ec12888449ad7244c72288531e0e489a577c7170c2628dc4fd8dd5270d260651d938713fd1a6635686651b6e0fb41f886b307ae1b1c3cc8f3915de26045298a47149228340f8869895df28dc52189f5230228e450587131ad5260633286c70d5a0f5c35983f107da36dc3cc8f391e62260494084b914c627ec5088aef1e3526061f886ad0f321b1c1eb86b307da36dc3328f3907923cc44c0869b15de1c4c6fa8717140e29dc53f81e926fe184437b4aef8d3e1a6c5368a6313f62844624861b15dd26061f886ad0f321b1c1eb86b307da36dc3328f39130229b453189fb14223c6e0f881871e3526061e487991b6e1b1c35683d70d660fc41f6843d08ce199479c8df5253213d427d8a0714ee545c957935d130240d449892f506b6114c9bf803701724a9c0869720a5330f246fa866507ae35c446b88d511422dd42448c9b068e29dc81a935ca44f22cc46d83fd0a8a412e03f92989e731e8c2d094ad1aba53c42bf86110cbe0bac0db8f39150a4a045038a1d14a629b4521897f133a274c0f8859703d20f249cf88b3109221c446d975d215e4ad467194851ae13ce62d08d5d0c22489ca568ae529e255dc79c8a67142e357cb9f82d527193ce66ae861120964b4c4fd8c491e724e1a825c9f5141607c40f48289284a008c128904b143d4b4e27d84b91ae2236c46a8e4516ea4e1c64d89f0a44f29345198a4713ee28349c38dcd1935485e01195172e7e287c9d08a24a3f7154497a4db7887a24946db41ef9e36000c0f74f1b8c363c6a8f7d721242e3d128cbc1f11ed208242ae828916ae343c134969b030e4f3426189faa2c3168453b4c7f856231fc969504b98fe3572778c4c3052d38465928a849b6f119c1f6904a964b07c4299486183e20a24a12443d87ae0fc41f681231c22218421e88bd164a47ec5294b25917a3da46db8b2509f635f491389e2964b53cc67b8cb5164a27a26dbc8bd28f229448b08c619b6e32d221ecd8907da048c708886107e21acc1eb86ad0d8e31842c28f310afe3574a78843d089255dc3808869044931867788a5314da27bc5428c6124493bc68cb8a6713d23bc45265197a32e277c8f594d513ed465e1e4931d011e278c4eb9197097213ec8f79386a63b4c7445688b716ea21dc426820704a2094c63089e313b612e49414c6196f6235c4598bcb079237ec630939aa63b0ff4a4784b90c2a278c949d4d513f5480e788939d1969384609183ed07e21acc1eb879f117a3da470889df14a651e46de8a509c231e7c45e91fb1c2227b46be8cf6a3f727bc98e8481198d384670884fb24da278a708c79f10c222f47b492031c22489485783fb2eba1f9465a898305ae250c4a687b110ee3564850880d091a14fc0b980fa9c231e7c45e8f69115a3a4c43b8949091a2ab439f80f304a2093256bca6713d226b451546eb8d6651c43b4861125a60ac466c4445898615621ffc86d22b105d60ba84c515ae1ffa18bc9ef0006276a091c6ad07ae1acc1f883ed0132111418b86eb04f61b1c1ff879f2942048c5b382a31996148c9b38e190bca18447989255005a244c48d8e930f86) (q (ReplayFast.packedGroup 6 0x1222381c6110c170bac8d3411d823a049429f44e58c1a0b9c272838c84b72a4c54240f18c16293445a8a3d01e2119c52d825b0036299c25c8a7105ea4c1445d8b7b1a5a0b6c16b84f718d6255c46c88a10ce61c0c542889d2e9e30aa645c6b9191530ae5008a4d14b6299c25c82f5260a22ec5bd8d2d05b60b5c27b86b918d6236445f8aeb0ce6271c4cb897925a614eca6283bf1856322e9a489b4985722841ed91dd091201bc3d889b911361f7c2b7862906a522763cc92d28e0713dc25c83db0e264774244933b1dd6443c037889c81e31c0c50b822319162a1412d860b0036299c27d8a4d097222d451e8a71124a30ac52d82f5278a19cc635807f11b248fc07847039916096c305801b14e20824b2787029917322c35b860b149a096c00d8a6707b629c436187990df63eb42c28a172692366a645c60b116a28f46458a5b04b629c400d8a67263a4782645cc8b142e182c526825b0036299c5418edd1de138460f88df29917182c45a8c2b8176088c645470383e22a1453384fb14024a7480f460b8c16285c12d8a710e06299c015964f150a271c4cb897918562a0c24f8187140130ae35d846d0e06299c1f792791856026c553927e8e0748343058a1703e211b435d88b5147a096c538870323c2296c4d896312052035c5008e111a66061c5418edd096e4d8c74c4703917631ac5da895719362a14381879915063b7463a536394e228f44298c6b2806478404e89b114b549e604a84df083d48362aa8c2a9c231e64542871309f64d8a615ce111506182c12d920d10a23054615520d942e280453881870d7647445e38f1b227130ae3058a1703e211b435d8c2b08da384454196970c16285c45a825b14e25d3c0f886bb07ae1ac46cd8bc3241a01fc04a820104a23ee2785c07f1f11384639a8edd0c16285c35d88b5147a096c5388e11005649e453392db196a01fc4a491c318d6478452d4e118c16285c4e3899712f2384276eca830e1a3b74549c02b14cd182e23688b504b6182c52d83ed20e64794549460b9e1622d412d860b08da1aec36482230e0216147d58a8514e2109c51e87a329925a5c53383e10e264784637923d18d60a0c4ab903314553c2e7d588b5147a096c538802b0f32299c541870d24f23c2a305c46d0d761b24111860a9e1732d478591e0a73b02ec4d85169a2d2255a9cdc72f1d4d479e25e91e6a63b4b4c45d5279805612f453348b59a3e285c45a927900564c745335381897a37ca93cca0104b629c468f8a17030e22d44e3899712f22a14b27849f893e2f1a7eec48d091204541638aba916b2a0c45a87992e7e49e40f88fdca4f32a0c45a8799150a096c93c8a6709f61c4c5008d1f26c72a145388a172c9e52ec94ecd6515c149e62378e3580365a5c56d82e1272522d645a8a5b0d8e0c6245aca830d6e096c5388427116a539400d8a671c6a28046958a17030e49e49d88a84a4f307c435b925b24f2214271ac25b116a006c533842729ca29c44e3899712f21e6454294c90e2642a468f8a172c9e52ec0f88e34a4f3386c9a48a78916b109c45a50458e4a1adc2738ad117865042273c75b09ce41127d2c7131ef122d6237825b14e2347c12e93b11402285cb278a852992061cb1a901e894b019c172874d15660254906425ba702096c7d294c926c62dec46b88ad10ee31945ba8e93150a296c06489c7132e2934a728ecd27362a0c93c8a3d221e4a7451584a514ce1c4c25c8c9b23ba42c4a6290c311694e6e4a492aca6c74d8c7d2825b27024e6c52d8a67149a168435c86c50f4612e469682d50ab61d1ca0c539b9f4a2a1425295f6a7033e94542825b08da4f441118a1714b616843628fd11aba15fc62d861105d60f5c6364adb88da1aec04d84dd15b602547dc527987ea3e94542825b14b61adc19694c9044657dc50b84a514ce12e493c5373902a4dca7d2cfa526c7096c8ffc6c50b420c647e84e038d8a1ae47014fa580561e648ff8fa5142e299c541931d897a4bfe3868296a5a729345338a83097a271c4cb897916f617d43c451ff8f322a0c515802b2279096e2d0825a9e731cac8ff425b84b61d842338f390f321adc3814f399d5e285c0f88a8304b600ac53386f18e1a519212dc46727a23abc79c846700ca2a14378825b14ce4734afb52a1a96a026a8e6c7311b15096e50b913903e22a14362871304b630548e68a16a3db32d47c484b721a9473654295f71b161c948e68da89e733abc50b84670d8a1ab41eb86b307e20fb453381f100ca47b45908f38a3db01945268799150658543869462a39b09a4541501b82d256327eecd1f142d3e4e3938cca9cdf16a47f84d1380361aec1f78d130e01397e0bc85429c7f3bac46f84f505d65082717d4490af9387e70f8a0e82371cc408d4dd187e2119c05c92fe97132dd4578452f953e09a46e8409b9c96026a185c9e72232292a082c0231a72545a04dc52f013604145c48dd504461e7c00d86c50056129410d92a1061655dc2c14dd58446119c05d8c8b924a322a5c4c02b013604143cf852f094a315c5c480231a7328a451589f3143e185494b8dcd270d2e26297802b094a545a082c79f0a5e006c01584a50e461adc4da832d0446315c6a98b892aaa008c4f9896b1312288ca8b95f72bea041430a895912ba07a42808b591c8a1f0c4ea4b898a5e173e590801a820b) (ReplayFast.packedGroup 6 0x35ac683413d9dea25244a588471c8a4cc44f88fc31415048e5288a4725fe2832087c7270d861ae409e810f08ce048c35a430f8d8609de02c88cf009d043e02a810e82b31c34778413d80aa118c087c1d50e4e1b0c076c6b9283102660ea86b90e4e015404c83f30189026602a81d52466180409e8db71a3e026415187368133026427482772e724142063c17b13d9015639386b90ea6031c0ea92330c0217ec2f2830f01da11b408786c303aa48cc30186010bf6179490e80550849043e90e810f084904f639386c32e9503b639386c30d721ad42fd86010d72031c18786c303aa48cc2f280ed0a9e1024206870104464874212810f0b8209dc0ac822105564142076c0c7061e2494919813d012a088c076413d818e0c3c2a8813c876f25244128d48821f1844329865116ce013c0bf82691e62043a0bfc1032e4104f62fd8f310e4e1b0c35c81d52466180c30085e50df6487421280550c22194c328877f009e08849388269021f458c4a4894b108e39143d596fc80ab1c9c2f1835b00aa0ec40bf8797286609ec13b810f076e12dc09e807f097a1f645124425950629d45358a05148237944f643b7876e235c4708bb50f86407cabe43b78a4a428451284f715790c3e68f81658b5e04a623482e500422d42063c7270d861ae40ea92330c0617ec06385af1f0e11a41729693044a0fb404a8425006604bcbab8f7f06763a5c18783b70bc5031e39386b90ea6075430085fb0bca455407880c714be295c4fc8cf9146a0f24ac18e50818f17ec300923303aa455404a89250bca04a4957809d294e031c13b9245027a252425b901f2a8d031ea5380c702ca5c82922cc6b10a64b844fd8a63144a3a7c50841298bf6180491981d522aa03c479885e502da04cc09497572a8e09a48b189491296253c4298c6b1c8a1f0cb0595d723c20f2444989faa2ab17948aa921da1f6296a8aad46b1d0a455470f946b1d0a4b4c27b89fb14c648744f15155a52251ac969928f117e31ac72288d91a3a0bd48aa9244a5a728dc4ee8a0b097a4f62957c09508da03a294ec3b10bc54a3eaf095c70866330405389dca4ff483452d523f84fa4f6a907ca83145627a4ada93db14cd48365078a5f14ae288c90789f8997f297c52a8a45197e3bd28e8d76f143d455625e83c91ca227ea833ca51148e28849ed89dea03f247c39d4f7f87a60eac916943e9dbb142c1448a0e9bef37dc30d876912aa25645da8e45297e3a6650289f71cfe27ea6fbca7514262924a5293f31bed39462c588929c871ae422f83ed2052153c4804e2589f6298a6d8c4fb13f532ae27d89e2990b3d94a614bf5a94a29225ebc73b16aa25244a788530f86474430d8a27142631044fe4b798c364fca28bca8b15065cf45bc8a9083ab00ac30080e703aa2f5ca9441d58a2e45540ea4bd78056145c0ea86c107de039c36d86010bf6110491981110bca545ca9a80232bee25ac4d5898913e628248d18f2f125a24ac1378bb516ea1cec78f93ed275e134456146db8e5a44820eac02b0c02039c22085e50db607545eb8a87145a293c4f5825f03e6023c9474bd78056180407395290bca180401580e703aa1ae428b84410e5a14bcaf98a2113b61cec4a48e93198e0f5c5864afd899a331a0eac6db0a2e18042fd80e703aa1eee01587bb0d722a863d190608f7700aca9a41d58db600ac07395350a2e18042fd80e70d8a16843dd94f12b1a013c9bb81d48f7703c435c802b1ba2545ca9495610882140401195552be6287c77690668db700ac30080e72a5200ac30080e70882179466896848a5f00ac0114517805618042fd80e70a2e5cfc65c952908821794134873d12922fe45484517805617ec073973f0056180407392330a2e14bc01586c107de136c04a9279281a11b42308a3f150e2a245398ddb14b9145e28b802b01ce14be00d95348a2f00ac30085fb01ce1cb42f284db0a2e54d42978e25228d14be0158cb90056545c1f7914b0056110436d852f0e891b6e30d94cd0f75145e07384db07de1b0401586010bf654d48a586db0a56145c493ca8b299a29d4b9e87bb94be29044938e511c85145e39683ef01ce136c655822701e600ac2f287bb144e29dc50982930a2d1eee39683ef01ce136c8a5802b0c0211042f287450a5e545a3a2ca31143e376c51146db87de2fd2297c61b1b620fbc3b38aa109ea451c1138e1e88833dfc4948a2e86730f6464286de844f1ae475340e781ce110493940e78056039c2f2822708820ce45448a4f27ea1c244a18b7509ea40ca19cc441044e00ac30085fb01ce13d491985e50a5e0ce49ee8a851e021b6c2ebc595140d0ce608383388a5f48cc083827b255e180401582270882179466884719e0a3c043a2444181ce48cc083872d0881089e30080e72466089c54344418d820fbc26d923b049e0934a558dbf02d22f5c2208528844f041c113833984a25d5a113c1070e5a5c84a2685e307621b7ca2a892d2d6e286a073d233020e1cb401586010bf61794aa98afd2e425d5c13d8251027604dc09984af095a1ac41f883590bae51543dd8a5114be2a1ca668f35013a089c073433383e214ba073c7bb199203ac073847106720ccc2bc8b568f773a6454486df1e021eea74cc70927ba3cbcaf64d9b87b22f92615c3d917472e8c36f4a938d4a0ff245ac42709ee2a4ca64489d9282)))) (q (q (ReplayFast.packedGroup 6 0x28b45408725150e1cbc53d85e70e562a2430a8707259e280a721c5e70c2a2f326fbd45510d1376622e90c09b7728b43988a690e5e29ec3958a890e4a2a1c54091011aae250c5ba84fb1a51369e18983fa9b031e6438f927a889f113c1fe4d4f87922a0a55dd53b157534ee0058fdc95eb082457a459d9252167265fcbf1197d0d561f1835482eb00ac913408d811a05d23c4c3f50f113336a85948099571d84a5d4c858d4648da63fc79f26d131a63b091c497af151c8494aab8b122aaa20ccccd08312e1e0b18b8697ab162cab247418a8e39da387c70f0e812ade1f78ab697130fc47e84b7987de49e2098ca49144241940984b5593be278c95d89ec88cb27ec26189f686070c0c232845296a720dc97a4abd9c3629e2480c9e913ae444c4ed483780aa18042fd85e515062a1c53a85870c7e1b744998e452ee65cf4393890104f620dcb554901ae7a1b3430887a70f1d20de2fd86010d9a1c9c3d38cca8eab12e485a473787b6130416d8e368c7f180452f8055150e18fc4f681d514d60f842fd8a8314ea161c4e7899b12fa48cc08885e5109e1e9c06386e51b0224cc4958937097639145ba8c650f861cdc59892e11a761c9c0528a1b276e1b3c6d386768c7f1d54104860100aa2a1c0ea884f0bf629ac52f83e1150629d42c389cf133625f491981110bca16d4372892b16ea2ad46328c9b260a2cc49709593194e0be4806863f1d3620dc04a846b05ca1074019812f2ead20de535892b18ca4c1417c8b31126639144968b7b07c2273c4cd8a51117a20dc55847558c02286c02a85fb0c021e9c2f281d5109e24043aa86cf0e4e2af4308878f05564a742944abd95062a1c53a85871a9e5dca480ca83150e29d47b48e831515233e28680af20ad213e53584f714bd1eae0788dba8bff17fc4f747379afa2d4a20ac4f7079249842a184bd018d016e02d8414881b000c512433b8ece443ca9540558bf61804919805501321b24204844503aa3da42f287a31f562cec721840d06763d9481993cb12a910367d58e430676008c65c87452bed1026222860103aa01547b492330bf617942048a8314ea2814b9e95290b165dcc4878b751d521da2204c445013201540ea85fb0bca102468f840d109e1cdc4f487ab14cd213e53189e50f5751dc73f47379a3e1ae40ea9233022218042f280030e6e1eac2c58e9928ee275a3d5c61b1a3e3da47a18269259e25244a18edb1db2268c4b3898513f6275c7498b750986023c200849b0ed20dac14693b68e6f0f5c1ed939b14491036222860103aa01547b485fb0bca293452489f70c365072204c4450c02075402a8f690bf617947988409149a292420689f6881317ec7988445013218040ea80550bca1022375c0f113d11496397941888133da445e873b1292252c7498e450a4a023c95c840914cd14967b488bd0e7625346ac85250bfd10262048a628bff277465590308a4b22f47b486b90a4a1e8c7d6452581e225346ac894316ea119ca7f8f650ece072c6ec906f1d41111604c860103aa01547b485fb0bca2a145458a7714da11142928a53098617fc39d89491d264ae404789ef08ce32122ffca6d1516130c5218a77150a3da439d8949129a3a4c6ac86871ae248946db84f520e627ba292c445148618042fd81d50d7248cc2f285250a9e17fc4808db714c217942fd860103aa35dc54245ff87ea17fc542452587ea111452186010bf62a1436486b903aa179429287010bff35dc5ea4525888a290c50386010bf62a140ea82231cf627ba222c1d514da18045458f690bca16bc2228f8708d24c5c20a44459a3e27bc5458a5309861cec134890b129110964fd93f714c510267da8a368677109452f40998c02075402a8f690bf6179404c8f310676102462b85c11da6180402a85e50bf6075404c8f31067610242e0964f1ed21492204cf6916ae50a42048979132e271c5388a01142e061c24f4409a85210244f88a13081b186c96744099e86213c1348943013a4f745ba84f50ed2302c5bc433b9ed20cec2068b5708122d5c7b485ff142227c42228a0c8bff17fc30d81f1132626fc4ba85328bff3da45aa919717e9103620685c1a4722a2a206cf69081a1496b26861b051213a6a0e89f0881b26744bf89d314ee29b45038a1d0ce2294c261858b03e24b6c14392cf050a35b4044861d1f6d10265368a07088a294a19dc979132e271c5418a8501e227a450b9139081902662f285fb0c02075402a9233021e02642048b57067625e44cb89c7150a03c44f48a17081b459c526433b8bf6180402a92330bca075408780990d7210245ab872f1ed20cec36386b5081a094463f8f44881b1cf44a1894f16ea1f0c37595aa88131cbc13d85ff18d10cee2f285fb0c02075404c8f6916ae37dc769409981325cfa087c3350f462cea04cd6252b0a09a462b8f692aaa1cf45eb94a51286186c5c4405583aa18042fd8055117a02640878d532a8e247ca31413d942627f49288a26821f154408741238b5e3e5c6f18ed72dd9043e0878055027a048a0bfca570b1627e209ec7270d861ae40ea92330bf6155ca0c813d0ca20c0c7a38379067504f6b6f804f2a0605fa091c7270d721b0c35a83d70bf602640878701044a03c430081d500aa22f42f28f31024604f45358a110522378a09ec925027a29d450d8a05148207c40c381e90792) (ReplayFast.packedGroup 6 0x16744ed817b088628c436181ef0b5e1ae46fe86fb0f3228bc74c8e9312922ab274cc30d00361674a41444389f6110c7694e7f8b1638b657086a31ae5239639393468b3b07bc68f89f30b3a28c49d88a2f1d52354ca31459d83de347c504840901de289a204c1ef061a006c5128a210d7228ac3cf8e7f145e130c2048d1f111e16745184409861a006c5128a210f3e28bc26186b903de39fc1ed8cf713b507be204830d0036289451088e5098607bc51748e591ca28ac2048a1f061a006c5128a21144e22c45118dd513b6159c4f948e5943e0c34510801b144a1e7c51784c31d5216ac20486b9144e32d49018949011e31ac4ed91e1044658c45114409861a288400d8a250972354c2048a2b0f3e1d165178ea928c510265048d53143e0c34510801b144a12e451383db0cca16241e48745116228c45118e2d2906119c4f9892511ca061c0f484090e4e35ac6a8867a9c5b289c1868a210036289450f87451462162425c88b316f63a4c72288d7129235c429884f5145e330c3089088999b12e46b888d911ae3a4c5da88a11d3122c625c93a68e8b12e47b593a08e0316bc61c430d9162249418689f30e0228ac0f4874507da33340158a251c5a28bc38f82269c5b09a45b5894f0f862b2c1618e0982da36ca666c9f30e0228ac0f48a271162287c2c8830d1462186c7049089145e1e8c48d82691f561f0c5654745945622c450f830d13e6289c5118ccd14621d147048a2e999b0bd40158a251bca4c144ed8c6b1f5623643cc9261097a28ba380c8b1143e27cc513879f145e09a4380846d08be276c511817b1dda333428f47018f3e28bc13485ab13e6289c4588a1f0b220c3436486b912d626ac4c48ead0e0228c411189db003205ec6668a23138626c416a809d01a61ffc4018801182a325473991f11f2a4bc4146828b153533360bd8a270b2225ac4d5898905ea14049218f511286235443584d309a24a5415e828d1efd22c61868d1f08d22cec17285af00420d141a083a9108a1a2461c4845ae5630e2186ca2713e63eb45158a09061a28c4077c61b0b1603ba186cd53005628941868799145e3aa4a32430d8d8627cc5048d53144e3eb4515858b030e2cec50f830d14460bd44228a290a8e184c4588ccd04f631fa422ca2b03d22cec50f802b144a1b0c3938ff5145e09a4422827b0f1e184425e93d6861b3ed42368b3b143e1d847d68a0907da2394393844517ba0c34716935b00b1239651389f31456162c4728a289f6b2cec50f86c313e6282451389db1aaa288c22f97509f5b28244f986b9144e16ac7d6879d281e3ab48148a1f08da288c6aa89da9f5b1e7c5178a2713e628240c38fac96770cd459d4fad946228244b589ab1312315c24f4ee588be3b927bfcf4317ee4fc41458ac29ea314fc46b8ef1976a495a776c4bd1bd313dc6f491e09c270b544e14cbd9c2631442808cbc9bfb11bc23189db1bfa288a76dceed11753b6635d846d0e013b5e50f91e114452aae3518565042107be00d879f14561adc5138ed70e3e1e644f993490b1628a42a3861326ce1794b7e89131d26520c0f78fa9143e2aac5114ed794623dac5108a2507b61e7c25c84fb19ee485c68f89da9c1321545128a27145627cc2c581e90c363b4c4ac8e450cf642241dd85af1a3e11a41728e8a90ab1b2435b809b07de3822077c1f10512061c5708d0f10aa1a6c07741ef9456289c00d93b114623dac68f8a091aa607ba769cf6b09f60cea761cbcb275227ca0edc1db27fd3aa651784410056247a466cf6b2a02137435f87612a1a1c1c36c81d5296d13663ed88cd09b1147e28f8a309d370e8c0df87da9d330f6c25c83fd0e1a1cfc1fd873b06e626ac0d98989091a01bc69d48a785ba229c1e54e7f89f613dc5188a230f3a300273dc6df125a2ed426a8c2b06e6300a73bc28d1d8536ee3118d8d85161da20e6c1cd0d7228b20e6c1cd0d8228821c2c50725aa14fa130c5072705073613081cc85032dec2fa92b884c31b7c4968bb5099a14c20edc02b2a19036e0fa80da839b1af451741b5903e06320a6c3ed0da24c1a043ca810b0a0a040438e770399021e5408e7b15121c7c543872714f6179c0158a691b761c1c880873b1296250c0438a7b149e0f6c383887709120d341a4834f091a03e407b89cb133225ec6568a81150e179c3d88fa70fbe09840ed81b4810f2a0473d8a890e3e2a1c3938a7b0bce1c1c01591010e76250c43b885b129625247498a4f1b76053447d8a89005629a4540871f150e1c9c53d85e712f626644e58707010e3f6c07c80f5070a06840d19484870b17342e886190c2e45aa043ca890e3e2a1c3938a7b005629a44bd899913961214acc834d069e06840d18a9926fa1eb404392b8829b39ec544871f150e1c9c6dd822d029a054c7a84281950239ec544871f150e1c9c53d83850e0e00ac8808a4f14d229746dd8a0303e6179c39d894310ee252442383e112f626644e585590bbe4ad4827828126fa13dc2444b3383ee1ec43d687df294636321c2ca5d150239ec544871f0e4e00ac53485851b7608b43598a030b2e28fc62d82e5187211ac3078021070a0cfc175950509ee0f845994e7b8ec254cc6dd4e778d66376622e8c5a9b772a046dd8a5d145a1cc4534872b15121cbc53d930912aa2ed43928a870bce3bd26ddcdbb1cee2a046ec81cc9cef)) (q (ReplayFast.packedGroup 6 0x3b0e3ce86c50e563d241d592c69cbb2d84688444d87c212f4226842e9c971abc97e4ced901e389a041ce93010533362dd848897070c2436880bd2715268618486d113412d6e28a93be965b25244a18bf916ea1b7c5ad876a937b1b1400d86c70d8629dc53a8bf52af64fcc6e0483f8a7614fc1b78cec8b3b1874334908722e914c65c1821a853707c414d451f851239ca288c511051a1daa1bcc269257507be35c81ee865b088c19641ef907e147c504853114420de468f89db137a07bc3cc8a310b3a28941ed8ed48b3b26f441f85311442392c2ce41ef937a20fc28f8a091a3e276c0f785a91642422c511809b165a28924dec83f0a3e28244de8a31005628947548a2f1a3e276c2988a2118e3023c90149bd8ec226f25c4c7a31f3d26f6517883f0a3e282468f89db0a6228841bc8c70907f07bc2d08a1f0e8a28ac1e48b891462147c0e68a0906f21b1441f8a2f1d5226f43a28a2b171228c450f8531144213ec6664c71aa122524b074b898056289450f851f14121d14515853114420de45c48a2f199a13dc5118eaf13b6380476188da9713147c0e68a090a6207bc3cc871f2e822e2402782ab1646168472e8064971307bc619865521592cb62988a2106f213dc6a249bd944a2e2436d8a290bce1854b0c972c907f1d145158a1f0d7207bc2d0853106f226f4514809b144a13ec9b88d708a3f07bc2d0851e87630ec49ca451f907e276c1bc8b2d0a3e288a596c1ef164214c441f89db0e8a28ac1bc8a1f1c0223647498b2d0056520a596c7451456276c1bc8a1f1c0223843e1820918ae4afc4f9483f965a07bc590883f145e07bc36286b708ce1bec3cc820918ae1d14a5a8104965b2cb42378c70965b14c451081ef0d8a20fc51794d914461adc1bc896b13121bec3cc8a310a0249a4512809b1c4218445968c6c98e314c45108a23107e28bc35b837903de25ac4c489bd23fe026c3cc8a251eca49a4518483f8e6a3aa40f8837928c51d160f7896b135626242d2879f145e20fc35c8ead0e8a28c44ed8b25107e07bc2d286c51412088c638483f8f3e3aa451781ef0b4a14c451083790aba26ac7a880c908ce288ca6c86b923fe3dac3ce8949128625349d18a311d2631ac6ac8c3b17ca1404145883e9ed71e7c7548a2f06f232d27a8c74513b53c2e3208d5c9da70b5435c855a8e8b1e7c7548a2f0a6228841bc94e68a630de44b589ab13121d144ed89f31da61e7c517826902f614c44a4894d129e20046ac87c315961ef40ee8f0b08d2151429f8a1f0786231c2504f0b93e61d144ed81ef1da61e7c517826906f214c44a787c3159607743de894d1ab22524400817b0042168435d896b135626247568a31051a3c2c50f8dfb21b20f0ca2c4f0b8d76307c17280670d124852769ca2b0e8a00844f981ef13b60de456d8a1f1c8f380469cc51311b52b6e2d0846905ca0d041a2830510891d160f7846d1efe0de46a9874503de2b6c252c4d908da129256dcd5306f21d140f7846d15b62adc5184adb8f3e282423681ef0d760a2469c87210b4218049a385e10ab62de493e451f997a147c221c3e127b10de67698a2106f228ac56d845f08852b6e56d8a0906f228ac3cf8a2f097a28940158a311da628841f786bb096e25ac4d589891e16107a221c1ef0b4a11a42214adb86f228ac3cf8a2f097a28940f785a51da6288425b86c515b63abc8a3851d1ad351242bd4adb83de0de451585a51da6288425b879f145e12f451286c507de452c7e843799da6288435d81ef0d8a2b6c5188e4706f2134451784bb1ad1391e7698a210d7607bc36284d3097e28bc6b4ca2507de39d256dced314421aec25b81ef0056289425e8a2f0e3e1e64a08875b0bca50bc51184f709b2287c56d846d13b60f240bd854311b639144f98b4f8b2e224a56dc1ef0056289425e8a2f156f1e6403244d98d7611a47cf43798ec219947698a210d7607bc3628f51143e16a423486fb0f4613644f989db02f61d84332846903de1b1435d85a90df61e8c4b5898903d2008454e8a230a0230f45a783bb06f2150c56d8ab711b218445128c6b07c23be42174b4f83de11a42d48b4e987b07a40bd8919123635643e1854319de4afc1328e4689b307bc7698a2111c61d8411189f31aa6282462b81e91f6e13641e08621187a25647228adb8cf2179403344d99da628844f981e90e6a25ac4d5898909b20b0415d853504a2099456d8ac11ed62a640c18d6889b321bc435885316ea496c64d818309b13ede0f78ce310de214c9518b2114453d467a881ef06221994b0c90891f6b1844a094fad90564ea27a8ced314423d441e48665096e25ac4d58989121e246448d8b751ab21f0c74c93b71f5a276c0bd854309ea13ec2808a25228e288a7d6c3111da628840f7846d1efe3b4c510846d0ec21aec25b8a0918ae326c69c82bb144a4a941288b791f7228ba7a8c3110cca1884b0c9089121e24646ac8f509eff088c9e84f518c4214145ba8f7714123bf486c8a2302f63abc4ed4ed3896e07bc1fa84b92be6289404d859d1bf93a6628395c89bfb1adc9a84be387e24fa22cec09b0f3e28ac14a8251005628c44f981e910c2282468f89db15963a04437451397964ea2221c1ef08131b147e8430d8a262f8a0f7c30d1442006c51284b9061a006c2ce81ef11b23a4ca4141ef861a006c51284090cca) (q (ReplayFast.packedGroup 6 0x4b42658cd8104f61e6438f80f120e640a492a4c11844a2eaa5fed13720152b5e73b8b372755270e146816f17ed20262cb81e50be6341a2ffcfb52af5020e04185a12af5020e09180830c2217fc6c086c30f321c7c7278cc3138614a491686b72532168456b80830bfe270c52b809b14c60f8453885af10112b5e2ff86110106270c0918d8104f6026c43c8613142a07c456b8ae113fd2b5e04186110bfe36040918cc31386026c13d88790c26296453283e109ea215c41d8cc10b5e28ea4e1c5a10246020c30885ff0f321c7c2c2907303de16bc43f89c313021bac5008a1700323a7c0c38c109303094c4c049c38b4216bc43f80830bfe18446c087990e3e41cc0f7812304f626d45388a6f1f2e284c4fe81e904a6444c46888710b7a39145a749818c2658a2459d0651491220e68e86131dbd21fe0468a3c90f31bac5338a5b142e125e24b8946824718442ff80830f321c7c66186b7155e01640918d2b01e23eac64985a11013020c3088cc309ea026c4da808d07921f645378a6314ae29246ba84b911ae236c4508e45091216ecb7647d98c26419453288b114b1048e04186111b020a8c0f78cc30f321c7c557805904f613d404d85af0b42048c3758a3d14e2299c52d84a7a3c2230c3e18d9882470234091861313fe299452c8de513cd048e1e489e5087605eca298872810716842d7957b0cd2020c223802b094e29bc53185e7097a048a253c9b50c26254c4ff81e9196a09a44a5894f1c8a1f0c161817902e62602223d6dd14ed023651c86131475020e2d78a010c2219a4abd8a8501061ae404685852af62a140158a67097a1bac51e8a7102f637a452d801903de29e431480f1138e25e44cb89b515ae569481887d91742252422f89c3010213f420882ef10fd023636180f1054650cc3958d0d0dea087422386b481071bac2d78a3d2af62a14334802b14ce12f453c8a710a8e1b0c4e38979132e26d450b817b1bd2296c5008019101208b43958c0520ca129c1ed808d0bda17bc2dd844f01061edc4648cec894f12f4832873b07b6129c4a44809942e1bac5fe81ee8cd329d4541861314f917fe54296dd22c10f9eb9e8a74862f1aec180c3ef273506be8cb81af14ce0c046ab921d14c90c0623181af146e29b453389fb1296391490e8a650bce409a0d7d19708be119c23181af060227bc4f489d70b2e1ae472189e71b6e4e6c18b430188be118c2339197035e1cd47b48301150a29341f38e93125d0f9e46c894912ae1cfc39d81b3219d0c0622f846308ce465c0d785ff0e6a3da4213830107ce23648f443e788be20245294301879213ec6da88d911ae23547498411176a22845ba873f0e7606cc2f8866907ce51b41ed87670b2e0b7c30d862110f2220c1804669801a12342448117058e48944d99194835f1cd47b48a3d148651cc51989dd035e19a440488d8835f28cca398a3d13a206ba334c66910133a4c9124669919225246ab91c4835f1cd47b485ff131628f48c0896d135e290ca398a3313ba0fec4568b7b1d262dd443b88d712923b148ee84890a76098439f873b035e0e4433481b319ae1dbc40488971f620d4c00280fa8bff17fc4ef8cf5149a27dc8d78597196117fe39a8f6907b60fec45688b316f63a4c5ba8c9511ae25242ff873f0e7606cc8678a0722562a12867c26109f635c44cb8979219d48768cb84630d7236dc9cd9215a14207ba8e7d1e91485471627d84891b6a35c41b882c707220b74588cb1106a5465e22f8f151e2145ae01181eea2cf09bc9035163939a34dc6604fb38e4a1f74450871706c20d249c985c906ea093407984909edf0774145862d1f65143e9be8491091203ec2878f6e967342cc59c513da27a07ba8aac1ef00062a123ecc1f304d21f6466f8201108e12f4533802b150a0a0c8e7515188be270a8a3c73122a249ca89cc7130c42143c72d51018ab61a046ae50c18d96160c110865528d1032e27b92e1019614fa1dec4f909760ef429d50b593e24e1c50550ad8c8a2eda849c72b1b151df63be80b9286e35723bec46700ca1b4422a877d1ab9422632d9087a55e00e2839c6cd1c321e3c15280589e2b008c93981ee9ce30bac7384aed95da2b82497ca67244a1baa232c2690e6a32cc8398bd51e2a27dc232892ea0e71cd46598665149641cc4ff855904d2299495d894f0f8659040a2858b177229ec4a58e451292211c749948f02f2260468f9331142926064ff858b03d228ec4c08d070c3a187c2f885f31ded24be4a48bf91522252c7228e930bce151c5ea946d14062bf475589d7125e07c46b6507388ca130c828ca6717aa2992818ca4d17aa292a80fd01f13e2284c50a956b26d63eea80fc2892af651c499f89570bce214c6b08a6f1cfe27fa806d2cd18812d5e2e08b569fbb03bc5374fdb83de000cb124bd58bce2f525f4c61f17d13f0e128825f048e07ba7dbc1d32ad90e7e2f3839e97eb29d4538873514de2fd46ab4f9f93c6023c5234f63830e3d8a6e6cd2f1b9a4cb27bfc64729a659b2286c3e10a1a0294219428189860a0278ec28d1e393dae14693389b1b18c46c64c2198421cfa11ac79d2cd21cac682830e823b13dc25e892d125624d45da8c651ab21cfc0d988a107c210cc08e853f2d52228c246814300ee335c11a94669ea317bc77586632402237a792c4c91e493b5635d846d183d) (ReplayFast.packedGroup 6 0x6c93987ba820b026c18a89b5020a28dc2d78d1f142231240f884250d8a15fc59082eb19422952082c3f50e6a0c5404189b507b613ec25c81051a3e37544c5896d135e55c451a895712aa2d64ae68c6b114207d444e8fd2820b1a1c25c831509f61adc39a8083136a1a3459a898b12da282c14481f1193604145ac8725146a1a646c5468d897213ec1ed868d12ae25544ac895d108e35844508e450f86123424489bf2a1e0d241a785470b1654eca5f89a712d207a41d08e0d2c1926fe4ba89bf1326284cb2681f11a1e07a40c18ce3256a413c9be4b358b5e0c541fa809b0d6e1b143a380031d8a07ba3a3c6c516691a1e1fa809b0d6e0c5404189b50d0e16142d78fe7131651cc51b949b0a8e13ec25c921712ae25549fd8e931ac222840c388df091a12245058fb3059a3ea43a38a348d0f0c5404d86b7136a31ec72684fb0d0e3c8c4564ee58632282a726ca37142241840f88c4908491a1e63d8315010626d41ed84fb09721a1c03286fb0d8e1d9c4ab895510a6358445090b7091a12241a4834f0e8e319e0bf96a08e8f388c6968bdb00ea3e02343c4b9062a13ec4da846f08ce2cacab8898b1416319c51a43158e8e026c3438a430b5e0c52343c687150a281c2cb894b1c8a020c72649bd86223f423a3ca7f150a2a2c2f386871296391404189bd14861d1c2cb8a06937b2a2c53f8a850bce1a1c4a48e93136a043c77286c90d8e5a744de4ee5821e294c54587a325da0c644f747479a122a1218ac3150e8d390e477885919073c1c4d84687936a020c54286870e8e2a2c53f85e7140e320c5218597259d320e3438747021e294a3a3ca530e8e320c5038a7f14ee151c04d8a850106162c7218a6128ba3d947728fed14853b9653f808306222a142c5854703d21bdc10f4e4394ee151c5428e431db340ec35d85af05ca3b9407091c29c8729dc2c58a4304824e7450e4c838e8e29dc52986bb150a020c4f78a071c8629841f68c831302294a721ca85013627bc0108a0714da379481d8a428e8f294c2d08746953b02940508a9a8e8f026c04186c5140e1d1c3ec89ef00422a7456d8fd0953b1aec54283ed153a320e52185971c9a254e43f89188e8f1b14b43874707da1b145d5845f0d7608949f4892519064acc4a980d71bd32f0c20f495385ce302c296815d210d1d1e3628fd111c61294112468794fe37a44a98e43062b1a1c18a83f5250219c476c8f650e8e347caad4ed9940e2a1436387471a3e27bc66388b7100e1f0c7358d1da57e02745b1474794ee26d49ae468794fe0c5453b854707ea2a140418a430d0e16245038d1d0482287218ac3f5250219c453f8a85010626d476c8a43062a1d1c5038e4713dd0c561e486b707ea4a043388a6d13a625fc4ce8a611eca498446c88d711b63a4c63588a11c8a525c6918489091a0b5416d834d022a4fe42f28d090cf20c549db814908611d1e52186b708ce281c03293870d32244c5868e930e8e0fec76fc2d527f13b663628b350d8a1adc1fa95171d8b1c94a0c4e43950a4dbc545495394fe2a149b789529bd316141fa89b50b4216bc53b801b0ce24e3c9ae8d1da502290c5038a851baa159ca594cfd8e5607ba43dc87b05b92abe19689ed109e294445e8d449303008481d49538056026c54548b39fa622ec5bd8d2c88cb1b1423248838bce3bca43fc0190b2e05ec1e48c0d168a356406a90471c0201fc67e47d984463b62337ca6129da2872253ca3b1c02279a24ec5e71a391196661901b1b01020e30884650d8a020c2bd44978d6e1e6437d4465894e17fc308844708ca19a438f87991986125c24e907300b207bc5578980893b129c24b861314b2129c24b8613093a279c2ff84470056299430884650cd2330c27a86b90d86020c3cc86fb0cde11a445984b91a8919be25385ff088e125c309849d005629944f3887f1bca27fa24ec4970bfe129c22384650d721b0c04186690f321bec015846708da11bc3ec887e892f17fc25384470c2211943348cc309ea1ae436180830f321bec01589b514de298c24b8c7b08da11bc50988b328ea21fc0f884b91ae2236481b88d6892f27942ff84a7088e00ac531861108ca19a46c0827b0f321c7c361849d02ea41cc509849714ad12762ff84a7088e184404184650cd21b0c35c879913ca1bec6c0827b198613d40f794e9223221cc5248d5908d2220a232c49d0cde129c30980830bfe111c6f484650d863b641118f368cdf129c30985ff088e00ac4a986c3010626d4395866f04d232d44f38949108e390c76c82231b522852721c5ff094e111c232c02b08c937a6253861313ce17fc223802b12a626d487b89fe893b29bc6f484a714de179c2ff84470056254c4da8269196a25244a588471c8a127468f971d10fd37a62ff84a7088e00ac3098953136a279487b89fc9a3b3104966870e92a7254c25e861314c532c665a93c912a519be65a894d129e35643e1861104d205ec5fb82c304f619bc3cb84f50a81129e2ff80830c2226d43758a850056299c2538a83097a32c468e8cb512923a4c9768a4d0d760fb489e872b1d4d34764da80830bfe2a1430884a7150600ac53384bd052e285a658c611094e00ac3d544a78d6e1b0c3cc86fb1b0209ec661871f1c9e00ac53386eb01e232c452d852910f20ed415181ef0afa29c46768469094e28f2676ca4d0972))))) (q (q (q (ReplayFast.packedGroup 6 0x26a04cc25f062a1e7c4da805b13de290c06f8a61014a0c042f28a8b140e00644e9899d02f609a454f8949129a253c4008d590f864a545fb8cef037a008c04c40a584be0c543cf8a8b14fe26d4503805b13de290c00c80df14c2274c4bf899d104620a45e58bb5181a3564438817b04d22a7c0698f27252a2fdc67785ed0bde02940de8ac28603097c18a85ab140e016c4f78a4301be0c044778895064a0c542d58a7f003229842c882f51b560c9c30883bb0d26075c7ac430184be0c543cf8a8b140e016c4f78a430032037c53089d3133a201c3e1817b04d20c045fb8cef037a4f0c53b85910046442c04c4325881229da180c88b163a097c18a85ab01be10243e18807062a1e7c5458a7f140e290c02d89ef0032037c53089d3133a29dc2c88dab2862008c313809884bf281c02d89ef14860c04545879f0c022a1412f8fad11290c0635d8a0700b627bc52180df14c211542f2825f111a222c60a8c6508a22a142cb93c314ee47843379517060229b212fc6bb00b627bc52180df14c2281c12f8a850b2e0f244798667208d097e5038a4300b627bc00c80df14c2097c2d5832488ab1cd435d8a071486016c4f7801901be298422a8b450e8a097c2d585fb064b5d1c16a82e7064a164453b86c50c7246ac4134745950a165c1e48d7711e6411c0ea86679dbe29da22ac73501be29845218a071232212c2288a850b2e35dc684872d03aa3542228c6bb140e016c4f780df148617ecba382e7163e1d1439785db1ace18e41f78a7727361644337425f85d60bd47c68a76813309a406987bd014a029c432405b88a2287422a80df01321e7c54581f108da1aec52185ab04d2016c4da825f143a07c453089d312fe26742f28c47153e04445bc8949129a29b47b2945d108e214c6358d59222a4ad495190130155097e545855b05ce37cc6988b790071016e22a809908a2287450380df0f3e545c545846d14c2290c397805b0bf629dc2c8818705ea2124998409988a228745038a43150a0c5412f8a770cce061c3978099140e07a42cb81970bb6209430892a884bf0c5412f84549093176c475884888ab037c5218455150a0c544948dfd14862a1449487a323fd115606f8a4308aa169436288549253358c52947478e8e24a2228c45114a6037c5218931150a2f7c6b1d28d14ed2f7e2288931062a088c5ef8dfd15152f7e39a8b998f46380a498c6c901be290c22a85a510ab037c7e844558f3e2a2c3328a5314c2274c4bf899d14ee006c53691e1050222ea228c6c90fb216ac36487d90b0a3eac52180df14c2281c54283150f460f240f487210e6a114453b863f05ea21547b28d511ac5114618a825f88da016a06fc4551d5e11544988a5308ce037c545879f150a0c5412f8667208a52d457384508ccf07bc129963284bf1e7c18a846700b5037e333892508aa24c45298a1d03e22f7c62b873507da119c5cc85a100ca1e8c22589a104be12dc69980df2111097e39a844104d2097c8258c2097bf199c39a8a1d124a11544988a5307da1aec23385a100ca016c3d192b3239a362c4da844b1a62438c4d092db0a5a2e0e03f815d01d1199e50e84551262294ca8b8a0714ee061c1f686c7084e2f7c5c184b70cce34cc641c0d713612f7e35d8dbf13692e0e0f88cb51292214c641493192620fd45c192731ed211546ea8a1d1e020a5c5454b8387ea24c47809215151524c622a86b707ea1e7c542831508ce4d24a5a85a100361146a5a85a10c021c843cf86c712621a64228425f83de110412f8cde88ab11544f78a0717be281c0bd8a53148600645c187ff23912f7e4f78a43150a0c546c48f011c8d2e0e3cf8a8b14a62dec9764455940e290c4f7801908be0fb474e84552b0e508404e84f502f6034c3ff8801182a23645c1879f151614fc25b8bdf1a652e0e5f08a8488ab281c52189ef00320bac8a882d508aa29dc4d88591013a0c9444a86db900e034e0bd80d288ab3a748a882d505d60fb422f86bb140e27bc36386db0b4a2e0c22a901b04411b6e5218019150a0c542cb86db22420c943908c951a62236c8e74e9d9d7e2db65b68e9c9d7f117ca7b4e9d87da117c36384572842059c05f4e4d8986428202dc5a100b64f42650c72f2736359c97a8ca08cdf2874530866f0d421a9474e4e0d844a380a337ca61143a029c17a81871d7e48d446186a310b219ba6b3c5db0bc20ecc1ad4ca1ab821eea5fac26909862c962858dc4937f18442ff8d670af1227600181ee8f775154123468d88de1ae42d78ead0f3e09a4346974705ca3c048508df30e8a1d1e9398f688d1b09a43cf89b5084a3c046f94425a8c612dc69883ef22950b2e21283f505961eec21283f505960c540418d1f0d1a55ac44e8a108d1b0c5407880831a3e26d43468746913b49cc6e781ee8f7729ac93995288e8f2854b2c951e8d1b0a249e48b4b1cf9109618a80f10106043c2128a51148e292c2f391e68a1f07c44e042cb862a03c434682cb0986355c4a18b752612143c68f80f1136a407a287c3150106347c2d78747211a26dc4b8898f16490b2e18a868d07ea0f6c041847b1a3e16bc18889b5059625f44cd89cf03e2170473e895712aa211c4299059176a228470d92b5209e33a45fa8b210d8a455c52f81b7254602b400187a921fe143a346c0831a3e29f426196590d0f09a49e644258db2) (ReplayFast.packedGroup 6 0x14046168d10905300ac4c842c9859241da3e6c2dd1c7a0bfa3aac59515091d1e015805b04951d162c78a068d1b07f45494689878213e429d467182ee028455d466f9b3e2872333c66f1871175e8918529095511c6370844796de19f21c0ca89150a111c1c08a430cce19c423882e51e02334452991930d3a175c71b4471951611c4544467195162a2416a84718dbe24b45da8ef514da09a46f18a9f08e212dc34f86c107de4762333c381088e2a145458a431512199c78085d7151919be2d1824a8ccf2a2c2f985f10bca2a244e9897f133a019c61c8a77140e16141258a9103d229b46988f69126624d45dc8e451796356413681970b3a061490483c11eba13f441f4381888e2a2c5448a850b26199c2f885f315121b844968c15176a0c4454589d312fe09a41c08b1f040e07fc6d48f2d268a28c403f81f5143a1f4c25b8f01099a1fbc36083ef0126107ca9f80c908ed199e5448447150a164c370892d176a2a2c1348eb9153d17fe2f2868e8a5713f43aa4447888e545a287cbc308a9111e2238a7f0f4a1c9435e8b4126424e4a223c7a50a1e2a2454286bd0e4a4a6452996890ce21b7c4968b7b07f60b541e684470b0a161c2c98a7714861a3c41785258066484a223c6bd2532294cb4486710dbe24b45bd83fb05aa24cc72288a1171e024483585b515ca29b41e6822d13a625fc4ce8525272600cc1b083ad0b6a079c3bc85eb1a0e111c3478a428a4b1af4b44872525320f3490987cc8a1f12dc1e644558e5e1d5c568875a879b1af49c843ad8f6e1f4c40787b1058e389a1c0cf691a621cfc54543438bda3d42195c72d0d82178438083ef1d4e0cac61b86c5233e1b1c1ab84db083e0d0c32c95528657117c195904308da07bc01580031ab50d0e39685e106b200ac2958ecf16fa1982195c72d0d820fbc57743018ece0c043b443259ed249cc22043158d8e35e2165c4fb14cd08665028a8314fa594c50d4099820a02643d1825e81330264082805b059626d42ff916b24e60c545358a8314be29f498489571d2622f410c4315864a0c545268bf514cd0c56134832b1496291c2f3831526110cae134832b1292250c5ba8e81265a278a195c26927924aec5324325948a29544f0826925763a044a442cb859604142d786b9064a006c0ea868f1d820cac5c4432580b6227416586b907e64e6a18ac95712aa2ed439e8b551d022942165c099020a16bc35c805b044a000c0f7927305961cbc06f8b9900a90b2e082809900420b2c02d43019dba3122165c5ff136a16bc3d188bd04be2fc47b283012a59054647b8a448133026408282cb16421ae4362916b24e6149204cc1050596347c2d786b900aa006c7ed855b0e5e0262082c5af0d72016c78a916b0e4a114418a81511a3e2c8408289fd1b6227c4a36850f13fd041659080f11a3e0c4419281051fba2852192ca0d01de2c8452441519dce118c35c85af0e4a11442ff89b5004208941d68325149a292c4fb8a4902a235841a14325864a36c44fd946d1152275a192c6b90b5e1c9422889b50bfe118c7738021075a08941928e931ac2523c497834328ea488a1a1c7250a8e162c2b482eb1ebe114c1a18381042e0f34212d393048d0c9646c8957064a1d9c27d8a6702a22992192c9e527be298a0a8c957122621bc2c587c529363bac8de83a1132225cc4f1850703d23eec6dd8e91153219ec1b78150862b016c35c85af1e2a45ac39284510bfe26d47b28325084a0c54392873508aa133c25c89bb132227ec52a897314ce29944f181e9187a33cc4ab895d1d2657343e18bd314c6275416a868f04f638ea22acbf1149a292c4b7898d13ee29144ef8a471a5207a40bd8ad7097e256c4ae8c3d1ab21f0c2a18e9113aa0994b5f44259e2a3d9402d86b90b5e45ac39284510bfe26d41888d1f01e254b44ac895d1c8a1f0c2128455141a27dc14481e913a9115607884b913f6041453244258d7216bc78a916b0e4a114402d85ff084911463009346884b347c078846f1e2a3d942d7805b136a54b44ab895512b62574749884710a631ac6b088a11ab21f0c2128445166a319a222cd2d05aa14ecb918fd2884b2fc450689b3149625bc4c689f7148a291c14481f1178e4a8c0f48489256a060c935937c864b3c547b2916b0b5e1ae4188805b21164e4464585ff096e0c5468f80f106324184a96895710a6358485b8c670472292c5bf8a488473256c6ac895718d63a4c6968bdb267a45bc11c43159eca2fc4010876706032b543b3895712b631ac6ac8bd10a7e14ec21783bb05d60cfc16a83fb1729097e2d786b91749037e2ad809985c6359a02dca0701be2a1402d85af0d720c5418081e90e42097c2ad82e3043e4cd40f7941f268e094ca12801b18ae0cb45f180988603016c2d786b901be0c5412f855b05c6087c5458f01214207bc939872f1acd097e02d80df062a087c52986b90bca111430081d515422a2c3388f6913de2b644a48e9315f9087e2d7810f0c0230e206fc79f1516016c188826901be3c043a38cb51292242c4f7821f03e21a3206fc79f151616bc35c82e5228626d406f8a1d03e2109206fcf8705ca2cec23485af28460d14344870081332a144f7809924e607bc129890b10de3a4204ccc931eca4a04aad405b940e290c02d89ef0032037c04c8a531926023c0bd844f25023c04052c01b1bfa)) (q (ReplayFast.packedGroup 6 0x22fc5758681132e1e7c4cd801317fe22ec4508bb512be227a125c31713220f842ae80130022257c00a853d1332092c4cd84f7087222ec45f8bb511422bac2b6856f0a8e18444ca8055112a267430d889f804a1c3425e8ef50e7e122424681b306d2045c86648958e1a1c9c2ec84bd289d092e29e8999062e26441f080130022005444a824b132a151c91a48958f3e265c18b899107c2109c00880150f3226747b2916924e9092e12588498d7a422a29ec31713220f8429e431780220054015899d062e26642808437107624d437083170dff266433ec58f13090c5e2ae801b005626741258013002a140433e88bf18d62bac4ab8bff132a1a044cb86ff130621244c3910f062e07ba424c013002a3c3237fc79f1336154c8a289868d03004c00a861b197615c233ec02b133a14040088015086d154e36487d88497092c4cc8585002600542d585af132e3e844458b1d18ca15b435091b48497157436c824b13220f842c2853d8dc234fc8da4231891a08c43b544578972291219bc91f0e3629aa191c72f054e091a12ec8a123b9087e533879f14d1050677d8761117a3d943b5895712b631ac6ac8fd317a1046e44f835281cb29ac50d89ed0886297a06bc059292900260128009001e2b0a012c025134501863208d9c80bb161c45c403f8ed61dbc34f8f2a807b2bfc9c9403b8e221daa014c5e72d4d009e2c786dc804b01744e5803b007a009c01f80250052046c4d4858f11ed017601d803d004e00fc0128029023626a40a089cf0f3e271c2c58061135e01744d9801b137612e445885672d5226dc4cf88d91baa209419189a680c713ec3b3405d80c226bc0a089cf0f3e271c01d803d004e00fc0128029023626a402e89bb1cc2026c26e861b26a603944d5405d80ba087a02fc3ed08da403c6d9815d2d85017603089af007600f4013803f004a00a408d89a90282273c3cf89c70b1601744db89392e0101762368061135e00ec01e8027007e0094014811b135205044e7879f138e162c35b805d00c61b1c1f6805f23be0c9c16a82eb2386115c5d380d7134e1bfc077879913a5017e02f8063112a325441588db0646150c4d384f5201d087e03089af007600f4013803f004a00a408d89a90282273c3cf89c70b16017402f899f1bca26dc22f83371362225404e8cc480c305044e7821f13a61e6438f802b1cc200ec01e8027007e0094014811b13521e7c4e3858b0d6e018402f806304ba18440418cc309ea14f44d984b9118217948008aff0bb914f60a089cf043e274c3cc8b3a84bb05044e7821f13a61e64730803b007a009c01f80250052046c4d4879f138e162c8de89191ab2018c59d825f136635d44db421f807600f4013803f004a00a408d89a90282273c3cf89c70b161d8430d91bd121e2dd404c846904ba087c4dd89b5067b13ecb304337a3be384cb804323807600f4013803f004a00a408d89a900c2017419e414184d205044368bb510de211c4128735007600f4013803f004a00a408d89a920fa07fc2c8869f135e32d40cac4b7122e006c45e411b921606544d783371396046c4e380830b2e41f40308063104a33fa08dc3371396046c0ca84470f3e273c2d086c5135e017c6ae8fd10afe0bac1918abb08be119c46c89b3133e20048df43238f3e273c2d086c500ba018c37d86810ab609a416a814110de104419144478d8a3c2a19bc195135e166447b4195832a2df44e584470d961b444e98337136d111e59381958236242c1838195138e111c29e8a93139514f64d989c7136e018402f80630132020c3b0802b1cc212e427b853d11b2236c7498e45292e0b5463b868e888f06544e38307136e242c030806300ce17948a484471396020c26c8ce122961acc1f786791376244c487884716ea245c99689d30f321dfc7e189ce888f019c2f28195138e0184031859520fa2094489867c832b0c1c4db81950d8a1b2c4e589d3066f14046118f9c832b0c1c4db85a30236242c0ca89cb136a1e7c4e7820b136615ec26683d90c2219049b289d284171364670868100cd06560ca8307136e082c64f89d2841724744e790e70c2221220cac90b060a046c276835d0b4626cc0ca89cf0c0e156c16a8039060e26dc18282eb2716327c4e98339185613d428584b7066e26ea0cac307136e0f64175806100ba1b7c499892b17962dd46328195086a02748738c9f0c22274c7a0827b041608844d3411b804e00fc014803d004a00ec4858ef70d521ae435e85530d82272c4e789b3088e1b7c4e3892d126624ac5e58c6520fa16644d7857f18f226ac35686a905d60c1418389b71fa613d408d8ad51375046e08d938a95ab2ed41bc444780c2018c2ca85e7088d2aee4e98f9d2d5214048cb89b691ef23dc36e49d599c2192c10f4447888e468a485c9d5139e242c030805f04d22a6c4e38a930586272c437886d0d8a211c63c93311356269c397857b29e215fc3dd8ebb24312a6e2fd8639104e39a48a148278c72176c76785dd0d5e0dec74b88269527165447b91a293ab242c49486bd2116180439084510056176c498c6390f4924a635e908b0e421b143cf879908a230dc04c8dfc9217168c4d785a10b0a272c6ee88f792662f2c83e466783aa199a479c2f5245d23aea4c85da9153167c80d488d933225ec54d486596ce086a42acae1030e31f2424c05f00c6) (q (ReplayFast.packedGroup 6 0x16c21b853d1422142c93a89571ac215bc50a86e314160cd411c8a0c8adf1b2419b8a1b086e1abc55385e08a7b026c5539626886f1b2419b8a1b0f3e285c68c86c300b61b1c1a384372696026a21bca0f14225184389850b26b249d219bc6c9086e14f450a86c500aa1abc19b85da8a7b1b243638a0f086e0cd45058d190d86016c2a386251b4a16444f844378d861b2421b8a0b01321b2436386c300b61b1400d8a0d1422130c5f887090a7a3bc44aa453d8d921b1c50786c300b628442858d190d8a1abc9968eeb0c222854ba3805505aa176469683471ee110de36486c7141e1b0c02d86c5003628442858a0d09862fc438489691a320bd4b3a8431116622ec63582db176a22844ab848d022a009428587091f1e1cfc39d8eeb0d0110c617a8672876f164462743378d9227c43638a0f1a321844361805b0d8a0cd450585911c3e34446d289570d4231acb214317940a286c53a8a4129a2164442a424b8e5e4d7c1be8d66833728b451183391441065619b8ea881fb16542c78a70808705a46924041830606244fe401593f2165452d40138e123872008c3db09722e3a007c00f216e01041db8998801f01044cc8043002a25844c78985001e004407e898301a6303449a80130dca262c2c28dd881fb01044cc8043002a25844c78985032a264c84080fc802b01044cc8b5f0029004e020899900262e5a07ec98b00822664009800f0b32310c6ee4043930a01044cc8b5d00822664021899d01fa16544cb8599131616144c6819513262dd46328833060e425c61889950c223b0438887690512261a07ec98d0082266407e819513261b4402089990336377459e898a8337004c0078c4281a30c1c3658b268087010c4c7898d008226640ca899301a242dc6e1871f0e56266c89f898881a32614020899910b224dc6ee898b0086263c0ca8b3f1325010e213898d008226645af883280830104632819b002a263a020c19b131e004c0088041130e07c41088857107600560088015086e4b8428083168083010c4c687fd0082262c0088e6b1a3e260a021c7fd032a264c020898b0b521b1400780110fb2034c4c140418336263c021899d00820c440088015130a165c28090391f41010e02083110336263c0088015005626441f084f7086222fc64a8fa10b2e2612020c0410336263c0ca8993001e004400a899700862674015879d13223b541f084f7130610c436d88c28087066c4c789970f3e266c00880150a021c2421b88bb176a1e7c4cd81950a7a264a020c0d1130626340cd898f032a264c021804123fe092c4cb879f0f3a266c750899c8497092c4c2431790522672125c3110026003c12540d18336263c4c683d9001e004404780d10ffa31948da419b862e066c0ca89931d5e260c4c285a11fe2262c007801101a61ffc4018bb50a26265c3cf879d13362674384853d996a31e425e81ef228e264218bc19b032a264c7578983130a16847f8898b002240a44c68e6b0ffe200c5bd851325da265c3cf899a833706544c98013001e066c4cd879f132e2614590898b0497165c7d08b4d0331066e0cd8991130e42dc4288bb5182a1c3465a8379279e12dc86a898c833706544c985a117c64a844cd90b710a231e48a381ee832b092c4c7819b032a0c5c12f898b0b22261218bc24b131e066c36381950aba004c00a853d0a8e265402a83170ade184433e899d0c36265c2d585dc8cfb1c9c3c78e1929fa01622eec25f0d7240a42ad952f0bb914f6a9d831791de21644768c0d062e263485b819b032a092c4c786b9001e00447d48983011e034218bc82b03360654125898f0026003c81485ab132e35244c2419b9332092c4c7819b133a1b340ca853d12662bac18b8987130a163ca9d85471f26265218bc67d0026004418b419b930a163c0ca8013001e0054370893317963254575819b112a2ffc2b781d7132e265430885fb0d221a542d6898b07760c9a340c1b321990c5e499892b15d62ad4897953a832b06544cc8317133a00ac4c886ff0b0e265c3cd899b097a1c3465a894917f21a0237fc317133a00ac4c8824b131e1b340ca89990026005436e892d12662ed4575953b0ade151c30889950e4e1bfc35a8753131a0de49bf899a8dff1af4360899b06f2263218bc19513320c5c57589330dfd0c5e0ca89990cfa22e460a8bb5032a266444a801500262ffc18b895f2a761af4360899b131a009434d84d724ae2a7c8b3967a917306544cc892d0dff1b740ca86fe912b004c00a85872c5d1a060ca89990a7b19f436e4317832a266418b90b7076f216486443178ec2065400a801313321e84125898f0dbe24cc5758bff132a2614011858f131215bc9f0861126fd0656009800f130a06544ce802b0f321e744c8899b132e1c3425e858b076e32d20cac53d13361c243b089850d72092c4c786c70aba004c00a8317132e16ac01181ef032a2ffc4ca805522861cbc2ed85e10c7a4b0c99441958496263c36386b9133609a42ae88e711de2ed460a8859196a42dc25e8195132236dc62c43178026003c00a83168a7b2614009800f002a1e7c4cb83178c36162c2b78b011a91092e18b899107c2004400a868109ee10e445d8b7b0a7a267412586b9130a162c2c889971316223ca078983244a2632340c6ff049514f612586ff062e26441f08011002a142c21c8c6b12ae) (ReplayFast.packedGroup 6 0xd9416f41bb8a8e1c4430d81bb12b24a5c8dd81c305c257ea0ddc61b1c8a2bac33b81bb1a05111604184448c3f25fc4ba862512ed17d62e08be71515111688d8a7a8873187ca7a437f8bae1daa19bc5ef0bda177219aca5d2bda13dc0158a6885c3591c48842158926123c42b84bf0ce5046e351892b156a267c41d8f210dd903ae36286c90d8e1b0c02d82e106fe3d9410a8f690872046c19b8a7514d6170462883e118de255c4ad8a411d2631ac6ac846f066a22f452880351036348c222809d02da01fc37780ea866b085419b86c514ea10e41bf8a6b07c21b0c02d8f690d9217046378335148110661448742866f10e4361821506fe3da4170805b228a25545da833718ea046c23686c3042a0dfc7b482e100b61ac43548973196a5b444cc433785c21b0c02d8439228a25545da821506fe3da40a0c8bd1969046e21c86c3042a0dfc7b486c71eca0b8402d86c919920cdc5f888bd0832278c4ef896505124514562814112aa046c2fa43378d921b0c3638215199210e41bf82e108321b0c10a843906fe3da4170805b0d8a278c4f283e1051231bc19a833688731b0c10a837f1ed21b1c7b282e100b633e46e48a5e8733015406f411b91422ed445e8d570e761cfc24684890be617c408b82cd073200c408d442b8f621bb210ac2e103e21e7c1bf86c300b608543898a670d8e29543628a630d3a3d9417086c90c3625cc6248f7718da255c17c82fb10a6263a10ac79f0d861b1c1bf82e10d921b1410a82d18db2016c7b28cab12ae31ac5f882d10866202c04c95bf074a12e42eb43a594c6330451b42d180b6295c52d80ef13f10856364879f0d861b1c1bf8f6500b61b14655895d0f86256472289551142255c42988470e6a0b841d28817042a25c452a8a5714b63efc30d828917da0cd42af92b5153228d4684898506d212ec24442158d86016c17082890d921b0c363837f1eca016c3628cab12ae0b841d2895d0f861b0c363837f1eca0b8402d86d9042a202c5814215902e31ac42988470d861b1c1bf8f6505c2016c362842b042a298c67480ad0f520b4478c421598d6214c2a487a9015a085421c442b9c0e0fd410780ad0fd62a64049820287c71ecc40743a5995625743e1895b1ab2255c429884712aa2a741f083e507c625cc5318c4914ce33a44c1861b08564ad454c83c10f52177498d836707492a764b88a5514ae296c7df83e9051233a430d92b50f521ecc3fc8a990bba0f1c25d8c2f1e9e05cc0594a9984ce5d62549cb1d156a38b23a1c8ed10a61d0a4e9c7a90bb9273e37485dc9397544c18b488d92ae40ca012c025111919c601290cc875b0094338400f801e00941d6451f801e009428f4239801e08e2140c00f004a0a024e3c00f004a2a721a1c02506851676012800f0b3920fe0078025107d2716007802517d126ee0078025166526e6012800f26f926de012800f1d3526ce00780251a75127e0078025093d26be007802523d926ae007909484af003c12b49a7804a49324d1c00f004a2afa177c00f004a0bba4cfc00f004a383a2fac025001e17d24cec025001e4ff24cdc00f17b1231e01288c69333003c0128f88838b003c01281c48a67003c012853289e7009400784f286ab00941aa40ab801e00940554997801e009484840ff801e03fa4cac025001e2c124c9c00f156107ae01281ea9323003c0128cdc931f0094a54451b804a146a4c6c00f1a01262e01290a29313003c01290b88467003c0128232930f003c7c04985804a003cb064983804a565a3a1c00f004a1d0a4afc00f004a4eda49cc00f004a45d248fc00f004a4b9a485c00f1a4123de012800f195d23be00780251f4d23b6012800f1ce523060078025251522e60128e2891670094877489d801e00946bf4895801e00947c54857801e40aa42ac025001e490a250c00f094120ee0078c84906700948c8482b804a2712414c02524011f7e012903c8fb7003c012906c8faf003c0128f848fab003c7ae47d3801e009483a47b9801e009487447b5801e1ed2003c00f000d1ece00787b28f5b003c3d647b7804a003c7e547b1801e1ec23d4c00f0f511bfe007802515311bb600780250fbd1ba6012800f0fb51b6e00780250f711a5600780250fa9012e007802500951a4601287b68d0300943eb4031804a00c2339c0250fa518160128ac08bbb009466b45d7801e2d622b7c0251371155e012800f21e914f600780251959136e0128ae8886f18443b7437f886e1b1400d86c300b61abc26d837f0a7a52741738039020e22721bfc557086e1b14354801b09b61abc3589285083611b485984b324760dfc1ae453d8d621aa4376855a886f1b1c362801b0d62075426d92d90d5e175c1ab80390d8645aca158107272a5c8219bccbd13b90b86361805b0d92346419b8a1b0f3e285c30d82e103de49644ae87c303de5a8c3cf948a85c31b2419b8a1b0f3e285c3638a0f1a321b0c02d82e1086e284493a895718d615bc36186c9066e286c3cf8335013110de13986af1ca90b86364833714361e7c50b86c7141e3464361805b0d621aa421b84b70a7a3ee422a93930dd21814508912524ea28344ab841b18d60b842b7d1e1141514f6364833714363464361805b0f3e285c30d86c7141e26d404d8a150602255c6b086e32456282a21bc00f0d920cdc50d879f142e1b1c5078d190d86)))) (q (q (ReplayFast.packedGroup 6 0x16849f0902903de50d4324430f835e29ac3cf8a11032630b435c8fa91b12020c02d86d9043e27ec0e8901703dd07464f18193035e29ac3cf8c2d146e1b6410f89fb079a12dc2b341af942227ec0c9805b0d7203ac0e88a67185a0c3c7d481af00ca298c21e8bd5081a34f4532430f8d7228440c981d1185a28dc02d89fb14ce1cd4206830f1e864f242f28ca114c90c3e4a488250b2e07a4508830f1f563d644f1430f8e1229544a18b751b763bf47508a4683a31ae42d58c7b13c61ae407585ab0df6064c02d86d912e649b45238a97205229547b2830f1e8617940e8430f8e1209a40bd8949128625344238c6b16ea35648f8911521623c7494a842a83270c3c4da819307621e7c2d58a6b0a46278c33e82590dc629548148a47117a51dc39f46e387621e7c53581930cfa096429189e302f61ae42d58ead061e299436c897313f607cc4028c79148e1ffc43688d7152e304c67790550e524a5404581e30dd2177419b84d107865d8a33ec76101d607bc75296691efe1e32291c3b10f3e29ac35c85ab1d5a0c3c4da8c7b08da284445e829687630ec437184298cfa01921d8c9e30762299c0e7c1cf13f50ec6187808314ce064cb36827b0a461b8c4f183b104be28dc4fd8b3d257d0ec629186e313c6064cb36830f14c609ec533808314aa0ec450889fb257e162c549886a8763148c53186e313c60c3c5328547032659b413d8a67136a25cc0e489fb03de4afc2c583b110de140c6b08dad286210a48be882a8dc70c3c5328a630a8e020c53386b901d60c644fd8f31146e4e1c5cc8913142235847d486e314a9148e03285230cfb119c8ff4523832659b46198b6714223d240f7806504f6299c4f1852314aa117c324d119148d148eb9289fa832719242918a11032601943b0871f1d4a1e0c5358fcf087e29548ff8d4713c5192629181931c0603ac2d0901b164647fc1124523832603ac2d08dcb20361ae463d89fb13c6111c53381cf16460ee64338868839f1d8438f8ea514d631e4436909a832713d418787610d721b644b98a63039e1c7c7528a6b04b2064c4fd83b90b563ab463d867c87734144535419394d60964508827d0326310c533419394d60c3c4da86b90b563ab40c9902908ce22f44f1817b1841073e53184f501d62cbc1dc85ab0326097c02c85230c9225440e7869683271e7c53586b90b563ab4508830f14ca151c0c98a3713f629540c38d550b2248c44f1846d17e10ee6508830f14ca298c2a380eb14ce020c60b83b904f627ec2c58a93048221ac51b92bf1be9305e187808314ce29942a3825f146e162412089fa965f298c27a830f14ca03ac4fd83b103de1164533817517aa29aa22cc2a308b2059c59743b193f61ae436c897307621e7c2d58ead14d631ec12c867d98f2278c0f988050ffe21b446b817b148e41543948cef223a150c54b88c7077e1bfa1d8c9fb061e1ae453380830762097c7d48a3713c60f249c3817b1e1d0ec64fd8a6703d2298c2c5830f010629942a389b514aa0ee4b47827b146e2cec5f89326861f1ae40758727187a298c02a830f199627ec52a82af09ea0ec4308863b14ce162c0f493472d1e16bc51b42af8e4e072464382ae861f30f402a8a630d724d24535872701d6284460b867d17ba194c31d830f18da299a61ec72701d6168461e81f8982f1ae49a48a6b0e4e03ac5318c17190e1e34b368a670ca22c041538c6d83de0964621cf9113f5305e02a8a6314aa1ae49a48a6b01d613d41d886110c76299c0c98a370b120bd41e4968f233607a40f388d51116404460b419394aa03ac59d8319148e064c4f143b18e4e1e3c1d885d8987b406c9894c2d96760262611cc8b14d10abeb3f80eb0f1a0abcb364bffad2233025fbcab913f5014e02b80530a512fd6a75969514b12a6e2cf8a9a97af0bd45eb4be982f6034ca2080d497cf068c0d089b897c711a4359971a962313dc4f1449d941e297c4fc8a5919f21272256c4f5095a3d9216fc2c706ca2c4416f4bdf96ae1cacaa34bd9806222025d2c913121e35845ba8e3e855f43b41574b5185ca2d42552caa513612c1e699807f2ac626c21d5c79d160e2edc1d59446973303c40418240877303ac1dc4b97a00603fa562cac506a5240e44b85dc855f569c15745f78d02240c2fb4aed95da543a5cacd091a5e27d24c2c2e51f0e16bc5a889850839272629689c897231e7c81d8ed900412e260758c7f0f321e7c5808b911c9d2e061f6822696ff42d450b4b7d82f205cc4c8447f879211fa5b7c18710752d7e1f6904c96b33aac48a8e0096ab02741758b4d87d643025a2ce45270d2cf66ca9386966b0a8cb998b42966719342f14b2784163f42278c1e909e122d645a8a5a963f2b0cb1647e996161fa2582d39305ce156a580c0eb0a52013caa5966c95fb56d443c4aefa30e150a574c1ef050644d44804ad79786107256ac4f509f62e4c6938a68958b226437f4ac38da62b061f68fd0957f4adcaa28b8107a12aee51a859714b52ac64ea859725a628d24eac9e914b6299c4ea8a16953b27945318a1313ab12f4221498f946a164452b498581c2008241dcc9b1aca496a40dcead1c091d0e07591008e7730e44ea91488ddf0baca4346c98e4e1782363c2e7012f025c21146c585ca43ca12bc50d02f6257c160825705851b0e0b9895e85c305ec94f86e485bf) (ReplayFast.packedGroup 6 0x1e2439587910f1a0a9c5808651135e050438680eb0e6a22d440284bd12e2295c2a386b90df627445228bf1197e26fc9b683a71ada01c41a4834f130d274659d90d316b228d24dfca4517e227424d7c80514b12546075895100561cb419585e1013254ba4a8c4f5135d051e2f2812301d613d445a85e7100a29640a386b90ab625444d7cf650e4e1e342f08651265125460f786b90e6a00ac396832b00b6178400d95b92a5e2a8462a89e0900b140427b805b005605020a3c0eb09ea296439781471eca1e443c682a70ca22c020a3c6b901d6505c939412382463d9427a81471eca1ca607587312c8a49ca091c5ab02451c3e00c872902ab1bcc5f44123900a07bc0158141097a13dc2c284f5116a16bc51a83c902aa0e7c2f38a59187a048a1cfd0210e1d05560758154824707bc3b085850e6a27e493f82af02460e7c52c48058056050427b80eb09ea1e243958a570f221e340e482a70c22283c58086470ca222d452c8547100a16bc51a48058b0a09044fc47958e561e443c682a70c8e2c023c4c72b1e91051e2d0814680a303ac2d4805085970b2c30d8e248f0711841f686bf1bd11cce56b807f0d66102c55182510e032ec436e46f38fee1bb2371c4fb09ea3d9c52389e3201e284233ec6d121cd09ae13593f11e5d19264e292088c1f1344301c4d3139d167631086fe8aa7099c3ea452381d6184483c808282ab18440aa8082894b0fb435c83b181d636fa1a0c55b068a0d04654860e8683156c1a283410c063f7a0d7d17b0a8905060a089b5035e03bc02d8799032a1c1c34d879d14ce27ec10f85850b4216bc5318055085628dc5088d510481087e35c80eb1b7e410402a910d1666192c96541cf8e4e03ac6024141828228440d780ef00b61e645358269236e050450881af01de016c3cc8a6b04d21e74533873f19622a7c45e85e50e0227ec51b81e9081e21bc4898c4105764e1c7f981ee828303bc02d81af0f3229ac0a08a551d5e278c0e78a47117a539a0e7c0ef00b63abc4f181af0f3a299c3cc8a6b0d720fb44fd8021213640ec439887f146d05060a08a4707620b9410f85a1039e154c4f141cf835e03bc02d879d14ce1ae42d08ac3039e3a9a1d8c141148e06bc077805b0f3a299c3cc8a6b0d72087c2d093f90aa617944f18a9f129e1f0c84d89fa843f05045238427035e03bc02d879d01d61b64531821f13c612941d88a37152e16bc3d7942316a10ec60d780ef00b61e7453385890761129630880830e4e103602a85da876306bc077805b0f3a4a4c533421f94c606bc077805b0f3a299c3cc8a6b1a3e27ec51b8bd514ca1c9c02a842b03de31e42ed89110c224e1a0a0c427035e03bc02d879914d61e7453380eb12e613343ca8cb51292252c4a68e931c8a356497687892eba53144f1807f1a3e088c51b83c9277635c42a284ff02da257c8a786f30282298c2c484a91a0e17cc2ce41419a3e1022077c1af0d7203ac3b080ef1ed229ac10f83b114ce16ac25281410e860b542068a110aa63abc523974d14a910368ea91270ed105061d88a670b56087c4fd80ef14d61ae45318523028258c4111840c8a470ec453385ab043e27ec0778a6b01d61f6420641418ec203bc7b48a6b043e0ec453385ab094a295461d8955176a0502252c6b901d609ec62482230aa658c4523821d14aa027476d8ecc876306bc07787610cca1e8a10fc0ef14d61d847b481af0f460ec4252820b043e13ce35c85ab04162b0c75380eb15361ccc7e892b31ad2515472544a58762278c07781af0ec2298c01181ef14d627ec206842b14ca1e8c2d584a50bca3d0c4a489431ac22dd4a6b8eeb14aa45dc71f8dd90b2228da252ca63035e05ec0778a6b04d227ec3b0802303de10342158a6510ea0a342a386251ed23dbc3d185ab0d7225cc8c5855b146e0b9c00c85911b4a295455289b11392027401c838f01a6044437487ff066e5052215c6b908530154650440d92e628446248187093d0ec607789e314d649b4523421f93c6284462480eb12e607c42798a55087a117c93389ae83a305ec6dc40ef835e1b6410f87610d7203ac07789fb03a20c3c51b8699270e246c3e19159280e07ba187c79f172202620e8c79f0db2087c35c80830c361c8453185a108a103be3cf80eb01de298c2d081d10c22020c88886010e4226fa0e8c0ef14c616843b08f650f3e1b6410f89fb125226d43b389591c8a4e1c51b80992076129401040ef8ec23d9452a879f0db2087c30d89fb03d203bc2c5968f142228dc04c8d1f130106be0c9805b035e0ec453181d1061e06bc0c9805b14d6103453385ab13c625cc279899914aa40a47cf440d8326016c7b483b114c606bc144861b0ed2255c4298d611cfe27ea1d8c30f13c606bc0c9805b076232f452a43b18b420c3c4f1819300b606bc14486d904be28dc1d8821f125227ec532851312b24a5a1d8c1930b4240a4523830f13c6016c9368a6a861f0c3c2148a62861f27ec0c9805b035e0a244b9818703a2127c53541d193f61b64077821e835f064c02d86d9142206bc535821f0f3e308c6168a37061e29540e88fab23fe3d945f88e1714c507460c9830f035e29ac3cf8c2d01d607449de8a6283a3064c02d89fb0db206bc535821f0f3e30b451b861b03a24d4c0f7430f8d7228447d489e3032606bc535879f185a016c21e830f14c6)) (q (ReplayFast.packedGroup 6 0x7c41928a511516297c4be8c51004604a42eb40df81be035c087424381be035c121810f8416043a121c0d71a3e08664f68a5f14a253346a28023025322f49398a2e81cb49ccb9b81ee81bf037c68f89ed01ae53340728469003629445f8872919ed039606b94cd01be347c4f68a5f0b5e1ae407585b128462d4400d8a510e52351206fca7501ae2a2c35c8a1b01be11bc5028b57030e07c441d8a6b00362de458440df9992035e01580d701ca16040948a1b0d72090c1d5879d17be551c10f82190c7e037a10fc02b0d5a087c8a48c388e5312dc45e86ad88d226122c0c24301ae118c2c0864387da316a2c0c0d704be1e7407281290d72090c0158bdf07320866015814114a20f6c09480e514ea26d410c44d9844a0c52094c6b90486035c015814101d6347c4f680c70b022a0c09483152846281481d8a51244a023c45b88070f863474067412981ae347c07282430252035c68f89ed14be00ac0a083e109b1160612186b901ae347c4f6802b02821e74a078c01261a136645e8a51109e33da072c0d701ca090c075857509b21e322bac64b0af5136606b84d90f3a1ca2072c0d71642035c01580e5117a238c11280d711c613643ce942315b503964f68a5f005615d426c879d01ae03944c08aae8aeb035c01586ad0d764fa445e8a51109e351452f44d981ae00ac26c8b21117a29444278a5f0aea35144f6457581ae03ac18c43ab8056090c06b80eb0d721bec231846908de213c52f88bd14a22b7c4f642438b5e035e06b85ab04861cac0f7872714fa1c1c3cb8a5f005605041f0884f01ae07cc1d58a7529a224221d5c79d0c861602121ca050aea29043cb8a5f005605041f0884f01ae22bc53a86b92b26164445d88bf192a2bac4658e8504860eac308863b2ded232e60a8b7b0f2e297c06b879d01d61bec5208a050b2253440158141109e25f463d846d143622f452881f119f64ad47df843123720752457c6412e92014c1d540d38032034a3cbc0d70d721e74520802b028203ac2ba9029261a1bec45e8a5108ce27b40638a050032023c22745758b56035a21fc79d0b4a19046ce8c1f17761e4c21f858081af035c3cb440d8cae40a402c85752841035e457861111961c9c06b840c915f035c53a8a41150600ac0a088af14a222c452f846707b622f46a78eaf12a228144928a1b0d464e1c0c38d6a92a3254452048cb81ae29d45208a83005605044578a511162297c2c48a7d0106151c46548af94822a0c06b8a750b1200ac0a088af14fa020c2a389af109e297ca6883e11cc526be06b8a75115e29f42a3808314822a0c4a8c58911973abc5028241143522be0e7872714822a0c06b8a750056050452f91e1117e391431f8a051aa24e1a06bc0d7140a2904528802b117a2a0c6a78141115e498452f8eaf143629046a78a83005622f452888af0a8a05e40a0852b0d12165c1ed897d01b229f404181f11322244c749884707fa0fec95a82db05ae0752457ca410b2e05041ed88d911b63a4c72283fb11260b5435c85e527f11e5e5418a05148200ac4f680c70f2e035c45e8e468f2f290454185971a9e00ac0a08a750ace379425b88bd14be2c1c9ab880305aa57ba06bc5a101d63f442d086b901d6117c1f6844b05d6424c0f782530f2e035c32b8d5c8f2f28145208a830b2e45b23c6c0eb06322c843c64795a56a02aa3c6c6b9005603ac8d083f30ee61ad2394c0eb00ce0b943d7903b08d200840708d1508391a5e63c89111729182635c80eb27a514be304933282ff1cc41f786bb1d4d0556402852f055e048c0aa8f650f3a22d40f481410e1a1cd467c86970c22192c0bf8269196a252c4a78e450f864bec33d46978e6a055467c852f1eca1c9c091879d116a0abc0a0870d01d613d43cb827b0ab114be09181551eca1e7445a8155028212f44d785e7055e07a409181551eca1e740418d571296391433c85370f19120e1728469068107e64af82c283ab022404889d282ab1ca429781ee828f03ac457412389ea051c09189af190e3d940aa81ef285649ca0aac123135e051c27a8c870045048e0a3812301d613d415781551c3e07547b281f90f2a07bcb7486b909061a5c2bd832a8d2f07bc12c81410e6a232c74f81d710a21a5c5da940f111e4aec83344839c3e07dc12c81411eca0abc38586410656151c74f885110ba08f42418f628f2b03ac3ca41f984f609f467e966c83ab055470f802b00b60a240a3812301d647540fc86630d76532c37e8ed5044905564a8815507de00ac35d80eb004631640f74155824613d47b283a703de050407589510d761bec7d58209055e31e43ff8469100a13f427c81d521a628d413f801902a92546091870b03f205047888cb512923a4c35c8c7b100a50e452243a78e5607220fcc02b1e29075640293db13c1051e157814703f20cac01581d50e6a2f543d5432b900a295a157c80513f1051e0ea85b501060e9c0f781471b9e016a0fcc3a7005647fc0a08735227a13dc87d41b58f6a06d20eac4f5135e0abc0ea8f650e4e07e20eac2af135e0e9c0ea42af935e0e9c1578f650656006a157c9af100a22d41d3873509ea0abc90641d58d7207544a893f88657075419543a7828e048c27a83a724e626fca1589ae937f0e9c015805b24e603ac35d86fb2992185440290d302f627e43c6c1e92ec10e9e07584f51eca) (q (ReplayFast.packedGroup 6 0x21dc244853b0722252474983fb058e0d94453812184d2201a03dc3250e5204841fa807b08e60c440aa802b02821c342668cb50e1a0f6c266894912863a4c43b87e507fa0fec244848d00de0d943cb412184d21ca403d846f024228d4064815504120c9401581410e1a0f6c26683f50e6a4aec6dc894912863a4c63591b110ee0fec82b90dd09120d941638143016221ec3fa41218e520554192802b0282048440d883b899a47e46b8412180f611bc3948155064a00ac0a0870d099a0fd439a883b01e235c446c88d71d2646c45da87e515b206cc090483b8cca206e35c80eb044603c43ce905a900f1c341ed84cd257625244a1894d1d2621dc6ac87e507fa0fec244848d06e235c40378797858e261a03dc2690f2e0c9439481550056050438683db099a4aec4a48943129a3a4c63588771ab212343e88d711036205403d8155064a00ac0a09225100e2f6c96f916f06e2261a40dc797064a1ca40158141257625346ac8155099a1f446b8894918d63a4c91287fd100f2d944f047fd9fa62f6c5698d748fa335043754797862e0c92394ceaf0e511e362f38bcc8e531ca435c83250056050438683db099a1cd43c680210f2e16bc231834105aa3a523cbc7290d720c9401581410e1a0fd407594a11b6e36fc638925f13b91e36192802b03de39340a04729864a00ac0a084590c7f39340f744598f3a11641d34325899a016c394814109f6361c1ed873507ea0c9431f474384d23712394c3f51e2918fe92b8269128637145ba887721621444244848d073a1bfc5f985b12405173e4ad8d591ae208e451a4231811e277208bc3f5022e3c540a041178d721cd41fa8325099a0f6c11881170b424e8a08bc4cd00b608c44aa8bb518061cd41fa832509f60f6c450848906d21cfc0d9848d022e256c6ac89571ac2173c31f800d058e00c444082dd1ae240746da8a71113e0c7446f463f8462255c74983db099a0fea2e7c23112ae3a4c4aa83db099a0fec2d584cd00b62ed460185e51da508c602d84fb07b61cd41fa8325099a08c42e783fb05aa18fcba38fea8c7f016c63490332bd1173e02d84fb0e6a0fd419280eb0b4240522d8c06f022a03ea118c05b09f60f6c39a83f5064a13344568e9310ee2524601873f0366123408b85e509120da41a3876b0ece42c4118814b0c2216ec1ce81ef274a3bda2c0cbf30dfd13ce2668dc6873300ac2d786b90e4e0e62278c3e301f510ae1119742880719046ce8eac87570fd49018140862f1ae4b2b412187b62dec5da88a127760fec39f8d5705ae048433985dd0f62225c72b43158e3608b425c820904fa0c5488c827d045a275c4ee86650ab2240406b88711b1239140419386862b07bc13e84b9062a278451a89f91c0245e495f431583de12e41ed80eb100a493c2218bc51ae222c49eb88d913ca1844631424393c228d44fc859709e1089e06b872503de1c7c02d879f17fa1baa10ccb0b025317242e5834f069206844e9410f8a2242c437f40ef87b634b44568b7518ca21dc28890b125ee123403a851a81cb3064374956881bf0ac496540d781ca297c06f8a410d72035c54580eb299a086407783ef021e29d40948dbf14fa544ca6b8957140a16448e0412981ca035c09489ed299a2a2c0f79581221e25743e1977681df035c0a08a8b01ca297c09489ed17fa28bc1f08cc901be29040778a05081229d4215859117ae29f210cc0d701ca0864094c0e501be03bc075812914361f647e880d7064a0394aab8a5114be037c52094cd151629d400d96d718de42a40a088bd117631ac141828d051610c445088d90dfe12345f990f9251104a650280ef01ca037c07581291fa229d2094c1f101ae2a2c144820901ca037c2ae8b6f062e272c53586110c7e3b3a087c0ef01ca037c20440ef81ca037c06b85ab0b42249c54140e581be03bc0878227087a27b407585ab0d7204a4072845f10364c046b440e581ae2a2c0728a508253035c11389ed028235f409480ef021e089c2d586b901ae117c279881a844f03bc08780df124a03ac2d586b901ae2a2c2338eaf183e286c3a181f105aa089c0a08f691afa326c5818957013a211c87394491abe29441018b831815089e2d58c5f01d637449c5410f940a03ac07785ab0d72037c52080d7151629d42c8810f2c62088c50d81f109462dbc53e8a6b0bf61f446e895f8821f27b453a80ef0b561ae406b8a8b018e043c113801b17021cb43988a7d03de56041298874844f03ac35c80df1482281453a859101ae2a2c0a0822707da26c404e8bfd01a628bc40187fd1b7e2bac5ba8e3f14f9089e06b8d7d028204a652888bd248d043e06b881b08be006c65240ef81be290454180ef021e035c1928a8b14ea006c45e8d7d1ed9043e06b810f08ce3d6a087ca8301de28144f680df1482035c54585131c8e21c445e92bf24e65602077c3ed08be2a0c06f8a410d72035c54580eb0f461bec032858514ea0f9c5029353270e28bc5d28dbf14f9037e2d780df08c6190c06b809901ae037c0778d1f13da043c528812905aa173c45e8d7d080504a606b810f064a037c2d786b901de347c063831528462a2c59f974720be006ca8983bb117a35f4617410f81be03bc1f68be3044d03be06f85af08c6286c32181f1140a035c54580df004628bc93980ef16de2c8453a40df81be090c06b94cd1436) (ReplayFast.packedGroup 6 0xa940278647223d01ae3668d0500d609da24fca4f07b6386a24ec189050a0832198c9370f8624ac55a828706620af20c5ca91126e1f0c4998aeb125a30542c39323240e33ac0c5856a890319ac4e281458576051416141bd837a0b0a21fc1f1125a305410089370f8624ac55a92b519d21ef4339806d228110c61448b61269a31ca092c539058604944cd413d8ca60162020ca710056298c4ba86b9027a2924a3a8051097229d43cc9349010610c44f293b113fa3cc451c81e9270e4f5c489891914ae3a4c4128d591d5e0ff41fd852b0d12284c04482d70f5a1bfc02081968863014401586b914ea1e649a4808314c612e4538843104be120451c44318056298c25c832b19ed04f6538813d13ca10c43cc8ff51676020c51c843f0903380446d8e45270e27f221fc799167628e41e486b90e3e4a645138ff502f600ac5318975096e12ec25f94110eb61794a17832b14ae2e2457780e3071e257a218c02b14c629d425e8430827b04f44fe86b914e24ec43cc92991fea3cc47d58a270106284c1299771055904f64fe86b914e200ac5318a750e1a12f465a894b129a39146ac813d14724e1c93080831ffa295a09ec02b14c629d425e870d196a253c3e1826914e216bc76c8be31a3e087c09e443194ea05ec5388051149210c429f85451c0205547cb8a3908be190a218c02b14c61c34630442b83e247ca20acab3012a2b5a137c7110dbe24b449a8f2f1cba2ed47968d5904de18b431586150756242a201c6c122e510061a484c109110e1649a8d5912562dd41c242c996f61a84a7183fb07fa0b2416d81d487ff1174a57417f8e121dac3b395fd1fd60ffc25e814102fe006a1ffd10f08020ffc0a044018e123fac200801b01d611b41118d1288031c243b38269080218940e889e488031c24134954f1b710ffe02d9257129e1f0c4a68d590e121d9c30882692cc2187c1ff83cf022205e42a082c30776075c2d5944487ff1f143158a6e879f495c4a188770e121dac14690b104d2043c3768bf310ae12342d88cdf03ea03ea1d8c3ed1bb10eae2688fe88723239c4aa8e3e828f0fbc0a343658d760ec2192cb371e3105be0b7828d10e90c5663c83fe85570a2424f4169811e279a0acc7b11135055e036820e82432fcc07d40ed801a002c20040b98b5e25b203dd23f13ad014605c8051064a01ec0ab80ec80f7048405c807b00a20c9401581410e1a0f6c266831502b203240788f3102d225a40768cb513e2282c0fa81f31292252c4a18e931c8a21dcbae83ab07f64eec404800e82d3109c38684cd196a07c438683db129220944238853102e2d242a481f10e1a133413492db01121eb43e48169107627d400e8d4a82b30144192802b02821c341ed84cd07ea05641554315824202e403d8051064a1334773828104490aae65a84811ee50a0601581410e1a03c41cc8083052e55ac27441698fea13e427e86ff016647ca0abc2351aa502e602883250056050438684cd01720a5c50740b981720486028807b142607c4076c3250056050438680e9899a518a05cc0e902aa0c940158141099a02e4218800b01d902e635c8051064a00ac0a0870d07b6133405c80f1111e282c4b681f1196a0a044a488bb11ae3a4c09040b981720c92076d1e111620a0445d40e981d20c940158141135a07bc395802b07ea03ac07640e993c201ec4f2805107ea0554192802b02821c34266873501d2151c4f3839908e6277418b924b2cd503a6015814107b627644f2896503e23df440b881511ba2ef446488ad05ea12248578365130d01ee35c807b07ea03a40aa8051064a00ac0a08735044a09a47d788072cd504863fe881681d30c9409080d901d10486192807b088e0fd401581410e1a31c44f440e9864a01ec5908447010603a40158141079e13341e4812126de179c4a68bcd1ab2165c6fd89d68243129c4f38d3913fd03a639a832500a201ec59084470056050426693791e72020c0f788d3241e252c722831516fd01ee03d8b2102aa0c9403d85a908de100c07880b9805604840a0407b80f60c9407580b901e21e7432085a5087e1e4c6e58053176d02e619280b901d21acc075877c81d30c9405c872b03de1c9c3328051005605041ed84cd01d61cd42d088d3093a25248ff8c6b0ee63be498140b98b42504c19286550cae013c05c815700f60c942668c07242902e619286570caa013c492816907ea102423380b901d23bfc23a416980f60c9459191fe80f71ae42d0832500f61dfc8cc407b864a0144830807b02d203c43c484cd01d610544a6894f1ab21f0c2d086fb04d2119c8e881551ae105a63c480eb0c82169491690ac80f70144192807b1e7247fa03dc169245a14a4233806480a30c9403d83910446014421587811c05014603d839104460c94028865516ce5d0a028c391044601ec7018325085650cc03d839104465014266879d082a25346ac8391064a1e74078807b1d5e05542668d71055609ec01581410e1a01442ac89f4885701ec215839180f60c9407583910c7e1e5ea3d80588c7f0c9403d83910056050439494330c7d1ca632a945b16ce21a220ac0d911a50e462668325072200ac0a092bb04a248145564391929a35641fa832500f605540158141099a1cd45e885a107220c4420a847308061f421c8c325099a25346ac81550056050438683db1286)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b944998935126e39146ac87c31bf62f8425f84bb09ea13e427e899112be019a0bbc4bd1b5d047600980a508ee276400b811d143600ac50884bd0026286450a871719a50476366801314321c7c3cd806b14121b7c49b87c31b3209ec3c8931100b1029600b8a1508c2387c0159461141e02944958c652c8627c4505802b142224d46ac90131256319497086cb141600ac508892b18ca4c1417882eb126a35644998e45023a4f0450b411d80262864505859912d242d41e4913317c218647658143139d033649688a1176a1c5c25e8ef521760472052ca0b002628646ee89f0802f005c4f840679dde0b02026c727175d005e3939715005628440098a19142e165400b85e50c02286c370943b1259005e0158a11142e005c50580131432165436083c900ce1b3423089d9003237744998c95208e0c9c16a82eb0ab601342d94067942e004c50c85951c3e34dc0159461141e284498290692c8501363258582802f004c50c859512d211ac22e89d9141e387c372892d126624ac49a8bb5179631946ac850d25c24c140bb80a1002e019c5098b3105f215bc0cb819903be079406687d50a85005e2f286011dea286a009c0a5009a284c4f8801713b225a40c98a1b0026287416f8a0b0b220c5450782f51c3e376c9488855111644a416a97472aea285218ac04d014a005c5b682df81d608943d74013814a013400b80210026282c2d7846905ca503c5a8905f24920e0c9ab40138326286c0158a11097a004c05283f5009a284c4f8801713b200642c883150b561e748148a0f28c2387c17a91e1117622fc4508c950912442c89482df0b220bd48f088bb176a151c73185bb1de90c564f8804d1426286c0158a11097a005c4ec8567142d064e052804d1426005c01089f113b21e7c50b83151416064c0158a111bca2db450743158f3e40ea0c9c79f142e01345098a1d0c3627c42c580a5002e2764505801907920c540c98b6d0d4223cc50743158f3e285c50583c9002e27644f88019009a284c50e861b0b161a6c4da922f1b120bd45074193802e282c3cf8a17143a02940268a1316da283c70f8e16814b283400b89d900a2286c3cf8a17009a006c8928a1107b6284c4f880eb0ace282c2d78105092e118c70f8318809b16840c98a1713e2005c4ec804d1416006405280eb044a2eac506808f0ae6144c4014193814a005c075879f0b4a286c0288c1114190136052804d002e16a426c40a59c3e064c33283150056518418c80a514190c6600b89d9224a33da18ac1930cca029470f8a0f141a005c4ec831524e644946a24315943a27c400b89d91412315ca6389a4832703ac50b879f0b4a286c0288b27141902962d080a5143624a40418a17002e008456d801713b205ec4f8804d141642d41e485131232236c43f854307da387a052c017142e00844f8804d13b203ac39a8051141a16842418a0b1c8e15ec25e8611028242d41f78952809b1b6435d804d00a2283200bc193002e1bd4052846d01d61ebc2d593d1142e284c18a8799143a186c85a890f16ea379c5738140862b285c50583c913e225a450d87a3002609a40158a11097a32d44a5894f1c8a1f0c5bf88091ca241c424085f102f2181200bc0170149064e0758ee5014a03ac23686bb0df6064c50d9043142216843cf8a170622284c7fa8083216a244c4878c6b16ea47846f38a0f0e3e2f0c9ab854f2821064e18880a508da03ac4f886bb0df60c6450985ab142e2f5450a81931bb60c5450784a503dd064e2d58a17002627c450e8747032612f465a8559129609ec722852316fd0c66052846d01d61aec5a340a5941a014450d879f142e1b6402680eb12d227c40f48653142244941ed80a50f320c649a48a0b0106195c2cb8b7f0b42244c48c8a131d2620946ac90af07f614ac34482d70ade065a052ca0d0ca6014450d879f143a2bdc05281051415005e07586bb08da1bec31f8a1b002e00ac3d1877d096e09a4009873f12862dd45da802b143a11b435d8b7907de27c4623918b141642840f7873106ca43c450a8a131fd616441c88154802f27c431f8a1b00260f3c50b81e9142209a435d80eb08da1bec3d184bd0e7e25244a58825108e39143a4903b122e005c39d8a130b1606723a4c9f1142e07a435d8a0b216a165c68380830bca239231fc6bb0c7e190e35d87728c7f03ac2368497143a0f3c50b89f10c7e17943008ab32292105450a809505ca34cc5059375141d18fe075846d092e287457b83cf142e1bec31f87490d323f443214749942203ac2368497143a1c4c57b83cf142e1bec36c92b10e92114422290b5121e2dd48788fea8efb11b41f78b7928791dce1f780eb1ce9029650e831107ea1dcc05291248ee70fd4188879f142e35c446d8e4516fe020c30d8dfd1425195e4f8879f142e1adc07586fb08da119c5068a0f0ca6284489293d71092020a329c02b24e628740018a088c87283c509879f142e03ac24b8a1d13e2186c8d281e90b165a3c0f78a0b0c8638d40a04643941e284c50b89f10b1607a450e861b2d1e282c6e685e50c7f30e404c439d8e2632d454a839c879f1e7c50d8051141a11b450886bb002625a47568a1d15ee12f465a89491286211c5ba8877073b09a46f990a1040e1a9424684891b8a04541ce83ce8a531c5c40b87b689d31afc5e18e30894f2f0c9aa4277854e) (ReplayFast.packedGroup 6 0x57e2ae85b507ea05045348a6d03f209ec1498a6b1ed21b7c495893716ea1f0c3b58f6522ee1b443608dbf144a057c88486e285271c8435f81f904f605045348a6d0dbe24ac5ba8c65052628441cd84ad14aa1b446df8483144912b60a08a6914da07e413d87210dbe24ac5ba85010ede1844567439b87ae1ac44b09177085e39c43b74293ac5a0f5c4b09177085e1c0c3b741f994da07e4508829314d605041cd8a250d7e064453486df1256120e0a08a6916ea30fc52a89611b150e6e35f8cd91262143a149c14114d215742da89730e121b7c0af892d125628945da8b7519b23d148198f1f0c2218e412885050ed2299c782873f053217c42f9860283f30644434809d052629ac0fc8a2507363362149c14114d258b41eb896122ee475a0fcc14121ae29a20c8c14114d21c843978a6b21ae28920afc1f705260504534897303222cb436f85070a0a24ac5ba8ab524ba268c47b405382be1b2c3cb805303f208840b38f83286e469a23cc79b1e6507e60af8b670f1651fa0afc1d30d96050453489730e56586c15181c928661954320804f14ce04fcb9c8a55044202740af80b71686278c12887a702f61d2c9c9912106c21b7c1eb892b126a24dc6328c0d0f864c6467881f8883b24b460a9330880f099c0488bb287a751f410d43cf8c361a7c35181f51b760bbc2b4439ba4e2512a1cac14f02a6415a1c8c14114d216142c9882f146d0e0e8d489e286cf3a9435a4345944a33645324341a5d61eea107c20f04410cfe1f288a2866707c492e43199e8a289218ac1c3060b172c2e6854b06ce0e6c17bc90306a10b7e66c8a2484df462c51b4257815a20aa114c2870dfd083e3928247049e09cc985420ba582091c96b822083bf47d452341d3828229a436f81999f8a28920bbc141203105ae15186cf0c8e219c110410b89aa30ac36f83731ba503864958c651266391485583951d6638aa066c0af041e054c79a40c394a2334c52740a783e23ada04bc5a3014e316c23584691bb21b041728c390bca0c4404b86070cb6311c2fd80cd018608a464f85a701c2042c357873102ee4e2c2938103048a04cc0b5410b82161494211410ba16635bc12640e18046545caf281de819b03342d180a718b611ac12b40978b46029c62d846b08d2025c62580e104560332070c5a3014e316c234809705ca1b045e184230f4a0f340cc40978b46029c62d846b00421b041728c3901c2452417b809681c3168c0538c5b08d20b9461c86c10cce03842bd857d0d5e0c1496540e18baa193435a972b0aee0cfa053c2e50b4630e435883ef23421844070820b014e2b5c20e9149071613bc32581d2814f082c08586b10d820b942d191a10afe0bac1f686b307ae11a4235826f05be029c50c42df8b461ac42bf810b08d60bac1f783d70629029e52e833513d610bc0f880a711862164571827b271a342c516426f88d211ac30882eb07de1ac41378575002e32cc16f831904d22a1a18cc3ef07ae258436f892b18ca10bc21a80a716210b7e1f783d705be0c564b086df1256319449142df950e3d84708426f87da0fbc1eb8f6922ee0e043b3895718d62fe421786df14b9082e08580e10d620b942d191a10c223b241f683ef0d6630e42f283110c0e18e4623820b193e4e2c65981d3083a11ac8bb802303be040c126824f04a209ec66489451061077e5168a31145e28a451189db12d609ba0e9c6b30bca12dc019812f22ee008c1268a311b8228ba085c0e10d620b942d191a11d920fbc3598c390bca03340e986070c72082c64f8cb303be107401980230f7628b40858a2e83bf11ac11541d3819a03840e9802103be095e234822a83bf1b0417285a315ae0d020e9c0e10d620b942d191a10c223b243598c390fb211ac56b841d096e4524019864b0f7654a48bb87430701038635885a323423b2461c840703a603840ef80952c0a48cc5b3957683bf168c61c86b105ca468420381d31d920084422834483a70b946238683012a3a2a070c40705ca168c61c80e1082a183401092488333354c03f8bbf2a690386203807f0b461b0417283ef0d661ac461c85e50682008407090eb012a06649198cb303a6077c50c8a8114d229ec44181f1152a080a0efc6df1e5e24b41288bb5048e23120e9ca1b191e2a1a0ccc40700fe1b0417285a323423b241f78c390bca56340e98199068a008420a8095161248cc659865f054e077c5439085145d077e0858478833332a434183d282ef3b242d1958d02c246840e9827b0c2215fc1838f870d8230e42f286b518b61c1c2ea878508d6197c303865b188e21f40bb84ad10622ed454f8cc882ef1c1c25b84df222e33241998176819b168c033c6d30a61005e0098a19002e019c235845d16ba028670f8a15019a285c0159461141e284450a8717002628640508a1b19a2220a050ca1713b2004c50c802b1422319497080a10a1a4c145858311142a1c5c3b089690e3e1b7c0bd8d4d126a24dc25b84bf097635643e18eb50a86257c12b82c10586094455185e5032618640e194cf128217320c9c04b292103360668a1b0e3e1e6c75e40cd941e004c50c802b142221dc70f94610e2e25a425e84890692033436f417780261b7c50c411da156029630c86fe80cf282c00b8a15005628440098a1912d202944ec84770d9a047450b8593079205dc50d871f02f6)) (q (ReplayFast.packedGroup 6 0x3c7449b87c302ee289461d876911ea295430881571422098c4f181d3028229a44b981bf148d098e05d886928ae469a107c0bb0da2116ca2b8220837f2a640bd87bd058209940df87da83a71c9435f81911b15055e023814114d20a3c4958ab5126e1f0c4968c1503e24ad45ba83331876295447a8a991e3a05dc512872512e61f6c0a68a4680e301c40ab419987ae3b845f8415988ba100a03cc173072a0af2023ca6d00f2298c365804714d605045348177144a1af40ef8a67051e24cc722815906ce074c1f98199146e30c44fd8611270906660a0819914d107ae551825123b1056603c8a6314da05dc512804714d6077c533828f125a305435e8053142207c43658ea512e617940ac8c5d14ca17ac2f4836707ae06444518a470a96413c4e941598bca05dc51281df14ce056462e8a6483bf1b2c73388a908f105662f286bd00a628440f8814114d205dc51289730bd617a4147892d182a056452381910a990566002904f20d646144c44079808e29ac0a08a6902ee3a94536897303d6151c0ac81df14ce161c54886130bd617a4499892b1c8a2bac55a8dad041e463c1eb82cf2b862844a8d950f031601e40398ce915e60a1c13382b30faa19ea0c5c7a90f6a177440f82670315083e0bb8a2503e2284415186cf041d077e0bb8a250f36077c03581f114220a8c3678277074d05660a08a6902ee28944b9826303ea07c40ac8a1114ce0a8c367879b25c601ac13bc16b1a19098e2a3814114d205dc512897303be299c2c38a91231e184c02e8159125a24cc1e383c1000a01cc3ee8e4515e624fc3bc826705ed077e0a08a690f3601ac52a84a703bd05662c38a9100ba24b449983c707821f74575893f1b5a0b340ac835083d7011c535814114d205dc7528a2514da25cc53281eb02be299c2c38a91125a24cc4958937182a391455a87c30872098c13d82a5054e0a8c54c8f9b14220e3c0f88ce9178e4ad413b829d11460f5c1aa8a550d9a3f8214ec5490ac61ea433a83c70bb909de548892b0b0e01e405488150faa158c715426382ee28945328f4514da05045348177144a3a940238a6b14ca057c533858703d62a444998e450872094413186111d0e34bc33a813f07821bb440e818a84c705dc16f41eb94ca011c53581771d4a289453685e504c6299c31d879b03d609dc3c7939304e61aa457f8f5284c705045348177144a25cc2c38a91125624dc55a87c304c60a7413d82a5054e0a8c3de8a9905760af48018f9b142207840b9838f03e233a437f87db15e601b43f6429d84c605045348a91126e1f0c4998aeb0b0e29944b9829d0c223a1c09f8ac90d4607d40f88ceb0ad22844415973914a90a760bb834484df2aac21a426394ca098c12881770631098e0a08a6902ee289413d82a304c507ae31d879b1a2e09dcacd415f8c7609dc66c4047808e057c1d2409383ea1ec2023c28f14da0e6c53183a5028229a44968bb5153e4f242f28a67008e16341374047925a2ed465a84d112e63c9c54f85ef0d0221040f587ef066e218c1d2826914da0e6c53193c9126e1f0c49a8d59181a24cc5758c1507ea05dc20e81ff040e07d4049817b0f7a5024a18829d008e054c0a780d3121510761348141264629a21cdc053073628421d2c735028229a445e8cd2873705045348391883a1b7a18ac6d328a10c1618285050dfd0c16496892b176a2dd42ab876684c728440f88bf683f3187449c415f82be29920dec3091c5d06460af814114d206445358cb30dbe24b45da8a9f12e60504534815f14ca25841f6819114d632cc13181bd0dbe24ac63286b107ae17942f38a6723160e942cf8fd0837b1b7c4968bb509fe140c0fc81bc84c70504534819114d61b7c4968bb502be32cc65a41bd8dbe24dc3e1892d0fba134c268853504d6177441686e9037a1ce413182c1136e2c54182426383960c520dec1bd269d07e61318259179e24849a784d10bde09fc30287b883230504534896107ae057c532819114da45dc5ae8b7518ca535c01d843314c609ec8838c48832305045348177144a1acc5e1828f032207e4551827304a2299c358839126462844151820e83f3299c4998e4502be29942f281d314c63eec4fd41d3828229a404b8a37033337844fd4191851e129c0cc415f83220e6c0fc873503a6057c0bb8a2516a6540a1cdc1f903221afc0e98177144a36fc3bd850e832307e40e9815f14c6050453486df03220504534827b0d3e06541518bf714210646535892d176a07e40e98191214e2894a8186510bb6179454f41f983a609ec0c8815f14c605045348a6d03f229ac7b48c0914ce0a3c4958b75278e3d02147c1410dbe29a20fcc1f914da074c13d819102be298c0a08a690d7e143c1cd892b16ea2ad4632848314220a3c1eb896122ee00fc217428f828206440e981f90d7e143c241828e87371afc0fc850f03a606440af839b1b7e12b49f0828f94221afc0c8814114d218045e18aa32a820a3a256c1410dae120e15087a529322b3a1cdc6bf028229a437085850c0241020fcc0231449074e0fc81d2852731e43ba41f983f206440af8a63028229a466c8f451d0e18ec128927114ce161c9918bc9142107e6360819102be008c5128cd91e8a5c84096810d2466359cad382e722861a1494c827882bf057c325872703f2178c0af864b0e4e0ebc96541f980d2) (q (ReplayFast.packedGroup 6 0x45dc9af871306020d1c896895482c301548f740ff80aa336206cc38b0711015606c86bb0e5e03ac35a83ef27aa00dc6b381610182051c96580550561036635d872f01d603fc35a975701b2359c9af85db29fa4bd41bd95032b821e7c9fc866081b35d5c56885e504a21aec39780eb0d6a0fb413d817500ab036402a417581ae05549ee805a82cf1aec3cc850e82a31aec22f8420828f3a1c95340ff8d761cbc07f40c181821cc40a3815081ff03ac61b40c1818203fc3958459054605440758bc302ce05fc79e8b43170e4c920b3cb1b1e89030607f82a302ea47bc07f82a301d605fc11080ff02ea1cac22c82a302a2360c1118b3902ce34cc0604167984a059ca19417f81fe1cac15181510d7621a4586926f068105d615181510f32360419982c1081a19541dc40ff82fe035c392879f008e016c389815101d62f0c57c83d722ee0fb419286ad01fe2d4c0ba937e81ff035c3cf80830f3e016cb3089571ac225743e189591c8a03ac798923d037a0ab41a2942d04464e1c0f48185043628ec4b6867b04f60e8407f4345855a2e54a1685e5270e07a455189dd04a233ba192c0970b422c7a167d0332cc106f679894c117ea0ab2095c12b025e34ca0bfc1bd0e6a054435d842902fd082e4ab895b18d635649708bd082ff06f402d804709f612f43898dc702fd06f60a880eb012e16845618d3d04163f440758151012e168456186bb224206f47258d6884171cd402d80470f46020c81487ab097a082a0dec5a505420a7c0de804e84170c94105859715760b3c51d427984f20912105c3250416179c52c826916490c964ff89f9059f142c784420b8e264b3a0bac20b0cc1054635c817501ae054402d805112de49cc02388bd28f20cfa0a8c17501ae014493988bd08b22934192894f0f86054402882691d5e57620a8d27302a21cbc1674325a556011a0a8c17501ae01444fb8151068a0c9422c8a4c864b49cc028872b1496011c38685e71106252c7228fbb064a29221a2c051149627dc93980470e1a08d452680830bce220c4a58e45270e3eec5198e6f149105460ba927302a2016c06b8051008e22f4a3c805b00a20d1473791d30e850d16028870d1baa36f44ef4151a4e605d406b805100b605444b78047117a0cfe92b894316ea21dc1ce43338f320e9a192d2732441082e14f820a8633192c2324305864a4b9217bc92f14990b7eb1c8a4882eb05d43929273059f03aca0c41758e4a49cc0ba84510b5e36220bac2cf291205d2167c30f1b6e4f82166c9f7149a28cc2b389de85970f6c27d8f6d19ee2772160c6b70f3211540ba42bd8936043a159c173051a0af214ec00b040d05d6392879f01d61e640ba428f92be0b0c6c88265139d08660f78a2c83f31c5c33c8219121d074e02d8a8882830d3c1a489d2808f074c535804700a62b9430086bd051e24b460a81410e0e1a7c2f085db07664ca42ad81ff04a22d0434287a483d71afc28741778d7e07aa0afc61929e902d6133820080a71d840bb8a2503a629ac023870700a616d40af860110721c7453380b518ba298a05ac1d314d6180435e89fb03a629ac14789370f8624d46ac893315d639144968c15028229a40bb8a25008e1c1c34f869b12e64ad40f480b50eba12dc14e82670bba0f1c72881f924110a760f4858719d60b0c0a281790faa192205ac25127260b0c1b081790bb9014e0e98a6b0d7a0a3c4968c15008e1a7c532805314c602d414e89fb0566299c7748dfe85670504534828f12662bac2c79431125a3054023869f256a1d8449b87c31c8a05dc51289732a1e184c0f48a11241203fc36782a30782064c110814526165002152cb7d0a890a760e98a6b051e24cc5758e45028229a40bb8a25008e1c1c34e897304e6345c3ae8a67096e2f0c2c38dad0c26291c3bc8e37171e0b148b881d4816b074c535828f12662bac722892d0fba0504534817712e6179455986070222299c2c38dad0c2602d402e87050ef20f1c2ee882d112e482c64c85cc80a729940bb8a2503a629ac0ef805314ce28444fd828f126e1f0c4998e45125a30540a08a69008e1a7c4b992b50b2a07a4671829d0b721864449946f0fa90a760f4814114d216540e98a6b0d7a0a3c49b87c3126639144968b7b008e1a744b992091a5e4e1c09285e5146e025c3478a4705aa0fea13bc3c900b9074e0238141268629a205ac5870c3a3922023c04703a62992023c0b514d60504534804712e6098e1348cd30dbe3cbc26984d112562fe42f78b7511da181478e828b0609074e05a8a6b074a1b040c88269028229a40bb8a25008e1cbc0e98e5d14aa367c5088c4908624f320e9c177144a1cbc05a8a6b074a1b040c8804712e6184490f8a670c36298c147912117f2312447641bf905607d419f415790aa438205ac141008e0a3c4958b750ec2055c7b280b50ed209ec62486d507a502d60238157016a298c0bb8a250e4a184431282cb223e29920abc0b514c60a3c4958b7502ee28940238eeb2066299205ac177144a1c940238157189202d435e912103220fca05ac04702ae312413d8383084e011c0ab828905160504534828f12562dd478e89351ab230344968c1512e605ec60d86ff0dda1fdc0e98e6b037e41ac05a41d3808e055c6248177144a1c9452386bf0322367a0dfce6b0fbe02d413291f082af011c147892b16ea) (ReplayFast.packedGroup 6 0x59e49298a7881331e7c041803703de082404c966f1476364c9c340998f3e3cc40c3803703de07dc72194ea80ab015404c845f006e07bc12c8f91062e1baa04cc0c904122db202ac03703de082463c88512b9500de01b809901821b6405a81d3005602fc02a8a5700820c5c3cf846d153a035a02ac0550db202d40e980bf062e11b435d879d01d616ac08186fc80ab02fc36c80b503a600ac029803701320154060808301b2035c06f8a5914b6179ca1d88e718cd037e36c80b503a600ac02980bf01b2035c01b81550132030400984bd08861bac7ff80df01da05940de410588d216bc5a840ed81821b6405a81d30056014c05f80d901ae12f404c805517aa0a0451d40df8e5600dc04c89f50b5e087a06cc6bb1e3502fe36c80b503a6026405f80df01b201448fb805101ae030401b802b00aa02640758c7f04f621e43958b89071e1e640418bf100a626d4009810501da16bc9d88e88820b030401b8055136a004c15789f913fe259c0f885471146269a06cc0df01321b6405a81d3017e00dc02a80c1002603ac5258a4d01b231fc13d81f115da27da06cc02b00aa292c02989b50182004c06b80d913ed037e04c86d9016a074c05f803700562fc402980550182004c3cf879d01ae22f409180510d722914a7196570886277c23789f72d3628cc2c89230817f292402880df008102d604c80c1006e01544da80130ec202fc06b879f013602d416880c103e2004a05ac037013201544da80bf0182004c14480d70f3e53fc4ab8d61013621e40418c670182004c05f80d7006e026402a89b505121e7ca7f89591c8a026c43c87611eca011c11686d907c202d425b810500aa020c01b80990d5a3cc41564105817e035c02a809b008e0f8401b8099136a030400982890f3e53fc4ab88530ec23d9436c81f119d2202c4c540bf8182004c8ea8099018200dc02a89b502aa3faa01bc105006e02fc939809900aa03040a3879f046a035c02d811728f2292c52489f714665a6c2c893fa828f49cc023809900aa26d4060801301063cc4a5081f1028e293453c8a0107b62e720a3c1f11e6205741ed94dd0972333c076854713fd04ae06b88bd00a20b3452441059dce00dc081c0c1044903664418dd72a1d00de06c803701d61ae409580d70f3e1c9408180f10c1a0e1ca0886990d69036605f809900aa030400986d9020a035c028896f149629244fb81f10a662f540e98235149900de05f927301b200dc0a3810388ce02fc0a8810501321e7c79880f100aa020c9398047136a0304009822d0db203b452482ad09720104489805b10a613ec08141058f3e4ec408240ed8b1603b41ed815c81db162c0ae84b901da4e1c0f88acd147503b62c5891312223a4c4238d6101da35ccb1086a3256a0b220a8c79f01e20154041872501d649cc02386b9013226d406080130db227fc4fe946d0a8e07c440a88a3121e255464d81d30f32125c9d890010b0a179401640d9817e49cc35c809900aa26d4060801302a21e7c3928ab301b20f5c2ad858527c609440b189ff13fa151c0f8937282c703c402a80830132030400981e902c60104430805a82c7061c37b81972106208a0aeca4929c627dc1208a3282a302fc9398147828e035a095c051018202fc04c8a492d3627dc519809900a229242c8805529c6292c93980c100262e6411a805b28f24fea06cc0eb281502fe05f80eb07da1ae435a8731008e502c04c80c10c12016c22f8055002600e4173815101b201fc2ad85ab03e213ec1018bad18d102fe07583ed0d721ad43988099018218245f1812b08be26c455280bf257a27241588244825704ac1f686b901d61ad4398930b021a058c605409981d6026435d815d0bca059c04b85a127f20b9c7e883ed08be090c122865923b6107a121c0eb163256320b3c15d0bca026435d80eb012e16849fc82e71ade4e4c7e88f3d1a65057602a89b502ce1cac02d872501ae451c0ae80830486011a0b3c5a10132025c0758ac121e105760b3879f0132025c49285a10d760304075829707da117c6c592b329ee112c4d090e3203614b40ae8163255e09e214bc0990497168404b8408848713eca1d8fd8837b12f402a80830182004c0aa89d5037a179c8168a58837b275425e943b048622ec48883e103222ac45ca419193ae251c4fc417f91ae058629d842d0a7d02660bf80990182004c02d9273008e0f6c11686d9097213ec05a4099a4e6011c02a80c10026058406b879f02fe016c64d89591c8a293404189f701324e220bfc16101ae0304a44879902eb47fc70641678b4a19043ce96691d86511a0b0c2690182004c0f8873500aa49cc4da88bd1be5037e3cf80d680ab037c06b805524e6051e023870d117a030414b80128207011c05a8bed07b65a6ca3a40b58e2607c46398b031f4a255c4aa880b108e2284246848900ea052416987b1101a16c405a80fa81ff1e649a440df8d6e0154939872f018203fc5688aa71e8a5d5c097810308aa1e640a380de81ff0154939872f008e092ca08879900b613ec02a9273008e092c39794110f32016c389935f068e1adc07586b525ea176c1f983d70f3e40cc4ab89551d26228417b849301e65c84a7e944d1f6e198407f843d08c63ca207fc46708a60c1c34c40558182015407f8611094a0d941eb83ef03223d14b90812d01e605840b38aa700b6)))) (q (q (ReplayFast.packedGroup 6 0x14406b86b7008e12e45f881f30182008c4fc87990e3e07a49a48117035e47f40418a590bca05e4044854703f103e65b280de81c7014406b86b70172026c00d80470972030406f80f1006e07bc5f881f30db22014458825301c6074c3cc8d2b269225b401b81ef01d631fc51d827b0a8e14a2071c8b1097208e488740df817200dc0f7809b0036011c38d81f30db2037c02d8f6502ca443c25c895b0416356440585d717a1037e05c809b01be014406b8799006e07bc00d8bf1008e1ae40608ced01d601049a48c7f04f607cc21d830b1c3621b206fc01b008e00dc0608ced17e207bc0f98a451492277c4fb82531d223794437886d14663a4c70d8399291d026e05c80c1006e07bc36c809b01c6293406f847302ca074c07c806481bf02e40718a45100a026c0608cf50206037c8ff40e381c6040c02880d70f3247fa071c09b017211cc02880d7156e040a04dc6b9017200dc0f785a9065a038c023802b00b6059402880d71252026a0b2ca4513be094c08240e388f616a401b81ef03e602e406086d9065a059425b84b9117a115c25f8a4d12de3dd44ef825302f6038c08281d30f321c7c18c875713ee57640418a4b0bca07a44378aef0bbe211c0bfd2b50fa9059605c832d08f6030401b81ef02ca29347ba89df04a605ec29f8ee311c1059619680b908f62fc401b81ef0b5205940f989e1011e094c8fe4165806e0304676816501ae11ec5f88805006e07bc0f986d9218e1c6c060825319ee4d044eb81e91fc621bc46488d915d210ec82a848d1aea074c13f823706321f544f385eb0fcd041638a82831ff503e601b81ef0056014c3cc80d702aa12f463c817e81bf00dc0f7802b00a61e648b280d681730304075824b01be11b43ec8fab020600ac02987990082035c25e8155006e09a40f7871b018203c411180eb179e253c3e180b92d5a27e40f482c319be05b403f914e817312f401b81ef179e250c43b894b1c8a252438d858507c23ffc4b1848d017203dc07c81f3102e15243d887ad138a599c9da867281db23bc0a840df81da2014010824b0d76037c060803703de016c8878ff915d103b6010824b0d76030401b81ef0db2295c4fc8a5b01da074c06fc10501bd05c604b93bc8183030422381028183040c060940f062e117c23686bb01bd03063cf80d7006e07bc36c801b117a011c0b881d3062e1e7c06b801b117a00dc0f786d9008e05c40e981bd02ca118c06041bd806e07bc3cf80d718f222ec00d8051062e119c2378bf11eea56fa0b8c4fb1b0d059e015805282cb014401b81ef179e25346ac89df02f6055429f416388ea3a1a0b0c1790d85054610a84bb091d051e2e58be70b9101ee06b84bd002600dc0f7920f00f640345e7412b8e424482091c79904bd02d63cc80b4820700dc8b540eda2b2186cb0340b5a69202d206fc02b00a600dc0f780df065627940bd80ed14e21e7c06b84bd174103b6332804081bf00ac01b81ef01be27e451a89e1131e094c0bd80ed14b643ec0f485671d221c7c3cc84b710e21efc3ab40ed805600dc0f7879f0f3a035c67c81231741037e01b81ef0056014c38d84f701be03b417a81030dd61e7c22680d6820700ac02991e1117e2bac64a82f502f63bb406b879f0f323cc45008019064e4d247cc80831b5503b627b803703de1c6c51e89dd0f3e094c0bd80d7097a36e206fc02b00a613dc01b81ef0e36037c06b8259097a3ffc0e889dc81bf1994798802b00a600dc0f7871f0f32037c4fa896d13ba4d240418a3b0a8e05ec27b82531d2221bc438887318d635847228d59080a1de4970911d0759037e33284f707c247841e48fff117e2ffc25b8e4502f61d5c2f28f4c81a726c404e842701b2015400980c100be00ac029803703de28043758a3d01a61ffc63c82271701017e49280df0d76017c07687990205037e01580d901823cc40758dd502561ae438f87991996020c08b85e5005a365406f4117806e4d9a081c03703de035c12c80c11e6231e443681cf006e07bc04186970bce1aaa076c6bb124a017c4d8803703de03047988ba91702085c393871f0a46035c12c86970bce31e443686aa81bf00ac06080eb1baa04ac38f87991996020c0158053006e07bc36c81f304a610ecaec827b07b612e48fe9153011e08c40b0936113ad0366060892514e2036406f89fd006e07bc1298e912bae38244f240df818229c4798803703de21b44388e45055a020c63c8d8901ad036606086d901b201040e940d993fa004c01b81ef018229c48ac803703de1c540fb886b15ea2dd400d8c9b008d030601b81ef0f3e035c02880c1149225d422f831700b657c406c801303ee14ca06cc03703de3abca748c7910d903063cf80d7017e00dc0f7845f062e008a05fc051084e00dc0f789f7003628cc7888591179e25244a6894f1002214c2088d590f863a7c0098dd513be00647ca81710e1d015602a80bf039e27e205fc055018227d410480bf0f322ea45e1845f07da1aec20f8c8316d902fe06c802b00a6035c25e80d7010600dc0f789ff1e6228041e480be81b3117c18b40c180aa27e205fc5e7073d02d601b80eb0e3e02d202ac2090d7600dc0f780550e4e02640e78a5b1f224834128879909cd0266393971480ab082401b80eb00aa035c38f8099016b31fc9168b8881331e7c7988083030e082401b81ef0132) (ReplayFast.packedGroup 6 0xa62c485e70cca1cd43098021079219d448887dd0f1a059c10f81bb121e2dd43b385070f8a244c208824d299e00a40d5860f2e590c9639a80211e4d0c6639a8021196903be28580ee862f12e43fe400f8016003a187c7191375051e38b8146861713dc22643078a2e03fa131c70b04c5043e389810e86030c448b1405780ae191217bc1db2bfd0af638982bc85a31afc9584257815e095a061c021018508be11780fe8353008476841998e4e06a2015c02b03310b361b588a685970f6c20042c98d9615d20eac00b03a9000600089c685831c4c288400d801a261a158c42707fd0abe35e9298855b1c5c3a042a78e4a48a20acc3ed02b10a5e35e8dfe80d71cac03542819922057213cc6bd1c61005600a80e684db1cac839425f8d961e5a126cbc102b9092e54780de848b12d402342438b1a37bc17a892b18ca466c870862f0c621bca0e4c79b0e3e07246fc4241822e034c25480f0846f161c2b5423580422a0c07f8e8314e9004e009907e8463004c86d422b8026127a061c0130185089e0098334844b004c56a42238026440a10fc0130701009600980248337004c0cd40878026021a10bc01321f906a600981a8842b004c829420b80261f02101c0132d5507e6009868a83ef004ca9341ef802654120e8c0132a69073e0099492837b004cbaa419580262fba0bac013172505c6009822a82cb004c501415d802625ea0aac0130f4904c60098a7a8247004c50c411780262a02081c0130f4103fe0098a8681f3004c3d340f1802628fa075c01308ed039e0098a5c81bf004c52740d9802627aa06bc0130b65034e0098a7281831af48a140bf80262a1c52784cd0132074c01080c109f6011c05f86112932193c862827b0d0d02fe009802101322a1c05f80c103a613ec02384f501a6004c51680990045034e1f8872d0bb63d54083824d00662aa2060c013149e133404c81d31b0e0864819801309e6293a05fc013150e293c04c81d30042297419a8269016902e678e90b10dd102d61ec84cd0e7e36e44a4894302f605cc7498c6b16ea2f941fe843321ba31cc04dd0b10a35020e136807b82f236e2034c013145a280c75188e880a72ed4015805304d22daa02fc01300562a1c5168f6100be42fc5e7406596ce088202fc0130056014c52e83e1066a00845438f610911016e05b943680ab0a8c367822105461cac01592f2805b004caa48a7a80430084659802b297900860098021032a011c3868f69005a3a1c1538a871e8a094475c405180261e9c68640418d9e4ba201bc6db121900b601080470e1a06547b48f470e0e4b2c1d785db00d220da010c0210056110408380e72435008601584410e0e093412880130056008475c8a8680431c2475c81d280372a2c35f872507da19bc54589ef03a61c940f886df125a30543c1807f229a1afc03f809515662a8c20b8add0ab5004e081802d002603ac0b880410182004c01b81ef004200ac57e80530aba006c06b920d04d2055425e8c791ffe21b403d82812edd006e2ae801a805b040c01680d70036040c01680d70f32004c0108174805b040c015805100a5006e35c8013004202d2009c03703de008c35c805500be157400d804700b600dc0108d53002603040f78f31017e035c3cc871f2692045c04185e5005a2934500892f2b6a2a4c456402d8aba05741ed802d04a658a470d891080bf016c06c805501d6017c23381030056014c2d0849700a2035a02fc02100aa00dc00980c103de09f4129925508763dec4374055806e07bc010801300be016c213855d00aa008a02fc05b01b20fb422f86bb004203ac03285a100be011c04d80d718222f0c958409b806e07bc38d802104a6354c9c0405f80b6030401592a10f45016e12f80210206016c015805301821e6476c807a80b7040c015805300a2048c06b40518042004c01b81ef04fa1c6c0608051097a29342ac89f68043026c010805101ae016c187805b0042014406b81230135016e01083f500b6006c02384b9006e07bc38d809b0db203646ea80b90596017c0e940b980420fd402d801b008e12e41ed80c1006e02e40f7405b81363abc0108e6f00a2035c060803703de1684950804707b612e402d80b98dd6094c04781f323f9016e060805101ae0fd46fe808309720f6c01b81ef03e6094c7f191fd1226023c118938713ad008604d803703de02e406980211492094c7578e6f13be57644fb8a331af621ba010c09b01d6008402d87970e52508460595070f260c2405e8f3b10ca1bd4b98405b804202e4020c0c10081008605c809b00b63abc06080212076036202dc09b08be03047ad809b01823abc32180df0106016c02384fb00b6030401b81ef15d2038e7fc876c81bf0fb435d812a81a702e4060803714e2455404d80c1006e03ac01587970e52330c89e80d6817300dc0f7802301720c442ae809b0182017c0698a4c8173157405c80c1013600dc0f78eaf004240ec06980228173157404d80c1006e03ac5268a3308c655544fb858b017216bc24b40b9818200dc1cc81308137030401b81ef017207cc04d801b17e2037c07880e3148a3dd407c8d1f146503e6524803703de006c023871b0db20bd42c48fff1a3622f470b8a4b0d6e03fc0e940e38136030401b81ef01c6010401140e38172026c00d80c101be03c407180f9079200dc0f7825312e2)) (q (ReplayFast.packedGroup 6 0x17c06c806502f604c406f8023011e026c004836f06ea0dcc613409b836619b49f84009813619940e9926d03ea1a940ae842d099e002204dc1d324da47dc07f821903ea1a942f28117037a17ac2f484b700130024080408386ca1072032c40903e6019203dc171266d019602a821880bf1a7c098815d0bca026c06f84090106059c0328227076a03fc02a85ef097a086402f81fb04b201ec0a043b588060cfe36781670d820a8c5e1929b0442301c13980b7021901963678ba7201e02ec1da806481071024104809b01be1b04064815d03a60654210808307da1b540f986b5043206ec39280ff097a0cfa210c09b01be17948c5835302aa03fc15781d08107039c06484090412026c06f81d3032a1a9409880f101060b8c0698403082f1b04157872502aa167c1f7cac322410b8ea6b8b371981020e07380c90812082404d80df03a6065436086a50d3e04c40ae80ff0bde17b404185dd0872250c0f981f524ae105c10c84bd18d60cb40dd895707dd026e098815d0bca026c21081d3085203fc8fb82e3096e0dd425c84cf06560ccc9f38d8b02aa034c332842d087a367c0fc42e3885247dc07f842103a6026c34f813108760b8c2198441115a2dd4331876b01a605d427d84438666362a220c5eb022e1a942f283fb05aa365c069843d8cc625743e1900288771a94098836106de0dcc1fd88ad16f62dd446b853b02ea13ec1998d8b01a608c4331925904f6109410c42e3886604068fb80ff03a61a9434f815d0bca07cc0fa82e30cca040421689571d265d72171c2190e4a074c08b8155037a4a5c3ac895712aa4e4c74988a105c60d5a219c27b185207e2214c42103a61a9434f813102ba17bc2f684cd080608b40fa83191292250c4a68e9316ea3564bae8f1d020241bc14587d68843026c36681f303e2086409183cb854646b2171d75d02d70ff400783fa8137032421091f701fe089c07386a50d3e04c40ae85e503e607c49a08219024605ac45288ff0362045c02081d3039217e404d82e312ae25747498c6b0f8610bc1c983cb1b4e14e49f842e3822e3c743b390b104620394369859f1379026e0f881f503e60864091804103a6026c392822701ce1a7c29d8e99096e1d749c982e318d6255c3b382310da6167c2768fd085c707d40f886a502ba10bc21980b10fea1eb488a82f901e2034c171868e8137039c352869f11b223546358b7517ca2d6c04d41c986de0dd41b9931b17d634b20d8c5eb0bd217720b5c1f1024607cc10c822701ce4d040fa80ff0d4a1a7c098815d0f5210a413281b10bd6045c21d81d300831e6c0e4816b008110ee21c886b08760a340b982be88771fcc05888c11fee3b3221ccb7517ca02e2214c1f3043207d48fb80ff044e039c0ae85e50852059c0e98239085a0dbc1ba906317d64c6a216c031120a17e2214c6a50d3e12e40a0848911923a4c635916f07f508e6332822701ce074c0de8d29096e08e2210c22701ce1a7c0f9821903e209a409180b500aa074a04dc6a50d3e039c113809b086508e62e783110471105e073813102ba17941a9832523160cdc07891150f5110260f8812284e308c46e240eb865a1b048598423083e0b946cf80ea84c304c407f85ef01b21a9434f815d03e607d410c80550376074c25e84fb04e2050424488a1107a235c4aa894d0ece09842ab427181fe1a9434f8f2504e2250c10b88771999100e0f9821882031c440ae8e7d1e3a23d43b58403082e18b41e984fb0bba2fcc3ef84090122099c080812710d9105e3888e7d0c5a105a20ec3570071105e78e88f50dfd0026146828b19ee002427d85050b020402004c08f02f60a341458cf7198e113c28288b70012099c3f1441189f60f6c4e0440d8176568a204c71102ba1da447a84030c5a0f4c59485dc88071c4478e88c10ed10d061aa8341009d08fe2678e8e82a3228442e823f0b860542200c36b2b16011a1ffd03f1e7e58ac1b343f3865a0cac35f83f19b3e0fbe09880e729ae448406943d382f205cc4e743cf8e2e22841e7834f09110f3e45088ef23b90ee631a8a010b3228f21b1cb670caa541a1a9c1310bce045a17fc39307c20bfc442888911321fec05890c3091a122c38b836306a50e7e25d839e814b17ac2f4817916fa181405243b38b261b9449a8d5917c205cc6c284b70792397c0b39013126e1f0c4958c65126639143b0930505e22654119899d03964dea1d6c64b0d964dfc7f043a78e562eba024c79b0e3e07240248058874b151c964949e873b151c3138b68864f4bd4a818f4486030f8418042f38792482433a867b03c20c9c179839d09fa1bb43e583a102c205ec8b89670874315149f7839f897e257a193c3c90cf60784aed9209064e0c848b8917f17c2151427e84f9097e00221cec3c90a86404c0b0411b815e046a1cdc3db24824aea077c71301dd0c5e27b8316873316241e7430b8e1a0c2a183c021060d020e2698082872b076cac7438b8d9e2cd2165c71705950e263668f92870711ec296438188f613aa086c47b02190dee23d83f286b711ec1ad435f88f60d7a023c4b3008d0dae255804686cf12bc023436589c6011a083c107008d0426084804686b31374023435789c2011a1aac51d008d0d161ac804686831464023433586ae011a199c3f1008d0cb61f7804686571c8c02341bb8e62011a0d5c72d008d) (q (ReplayFast.packedGroup 6 0x177433980c910321fbc0c78197104630540a891cb040d052e2aa871f20f61b2c76080670af62c3c0b8877f2c2104ce091804303a60d4c07f871f02ce17940a580970b461a3c06f82d507b612e41fd88b7109a36a412882530eba04cc10c414b82ca048c02181d306a603fc38f81170d9604c40b387170bca03c40b5814b04322f0c551939305ce06b432a8583075e0ea41c641ad87aa0d7c272416b82ca045c0b380df09720f242f485eb0e2e05740f4814b02d60a1c14281ad0c2e4d8434441ad8bd217ac1e986e9035e099c0d8416b83d212e42cb83c902d64e1c1fc861707a62e2c2a2416b89720f6c38b891312223a4c450975d215e05aa0a5c1e904fa094c88988d110e216f45a240e99ae203c2071cb3f01e1010e071804301be04c43b085e5000608640748353022e111407f91f70bd606f40a582390e4a110a0a5c4b702ca037c388815d07b613ec09985850b4603c41e48d7111b2235c46d88d51d2622847228b752eba477424483f90ede052c4dc41338e4a156c83d83870ea2484c1c040e981c6167c09880090086000c10c813318be1b4406f80e907ae0f6c0dd938b02120d540bac24506ce0df443e40e982661b4406f871102ea13ec0dd833301d21ad20bac13301be1c440d688ad11aa208442181c912ae41640ba8375099e06ca0bac59f02ca037c59f80f102ea0fec1fe853b063e075418e92ee83931b442cf8711202904ce33280df0e220574073822707b207240d688ad11aa210cbae81b31a5a04cc2eb853b24ee1d9c85880e5062616dc46e41b38cca057426692b5085906b63888b75102a16dc3b341758bca0d842f682e923ee156a0b7cd8b1d821124434413382ba039c113837e81c708c4069804301be04c438880090006086407680e301d2104409940e981d247da099c333023306ec6cf40e382ca1d8409181f9030e038a080c1bb079a1d641ab939281db039c113966281c7343c091409b9b3e048a02fc7a90361010e098800900be03fc07180d90086034c118809b12ae31ac07686b306562f0c080910501e104068f0810101cd03b604d895b1ab2255442e89571ac2214c2a380d901fe1b043b085e501da08240ca811904320abc0aa918b01e22f0c94d939305ce04cc073814d876e0592099c3ed1fdd046607f8bc3050603fc36087110ec205742f28aa30eae09440aa823d047619948c581a3035a03c4099836f077e10b408c883e8267397c6f88375085903b63b081f902462b840b2404381c6036402f80ff0d821d8400481310bca010c15781550cb64e4c5e1929a80872f0c04b86c10e221d842f280430eae2a8c0aa8eb10b3e35bc01c8b5f0266089c58f81231606027410540438432094c141809701e21c443b0815d02ea0cac0a6804301ce4b94182895512b60bb442e88a11ab208ec80985c3035a03b2021c461174e403c05d830910d2010c1c1414d865605d4359821904a60a0c04b8711134a255c4aa895b12ba31ac42e8d590f8607dc80180eb0203118416840eb81e205740739115202623ba071c0e302f6017c07f813102ba03ac0b782190e4a05349f881b30f7a09ec080895d040a10b404587e301e6093a102c72506c210920d9c05f01fe05bc10c86c10bca2f0c1a5414d82de0864098805f01fe038c075817b02ba21ac4398b751ab204040a693ef081104063b0813103f20404069949b07e50536392817b0e223fec43a80e7029a034a0b7c13100be03fc07180eb022e05ec3888009226a0a0c129810510da21ac43a80e710ba2dd406983ed0476196c2cf85bd18be1dbc1ae822481d705ec3b0866502aa0abc10c91350506094c43988751ab2034c700809701e1038e02f80ff0d821d842f284b701d6055422281bd27ce08640ba80e3226903ae004805f06ea05ec07f815d0bca199420480eb085a2b1c9f840eb896e032436081310e22044408c84bf065a0cac55180eb0d8e4e4a075c219226a0a0c436885d03ed017e004813102ba17941a985ef0bda017c25b8739097a134c33985dd0fde03ac19686c102de01fc21182e501e207fc0bd884b182a356443690d913861ef414586e882df05744cc82010246210c60a8b7510da442410c81bb07e103ae1fa81310e2203ac06985470136255c42388172d720812075d18b0ec21cd4081865b0b3e2afa02fc131001209a402f409b8cc63bac144819480bf1c446f9400980121b0403281d300be03640bd86a50d461a7c098815d0bca008c0f881f50432048c04d81b3096e0984069834b02de13d427d9177037603ac1b3434b84a209a494d80fe84c306cc0f8812300ca008c10c80090d82017c08080ff04c212f40d2c32d224105be3128eeb10ea05bc4ab895512ba0a2c42387dd0f864fc4103808b0ce617743d8882d0dd206941a585d2836704c434f86a500be03640bd806503a600240118219013607c409181f502ca05740d983b501fe0abc080815501a61994201840984ca099c216440382f621d40b7828b08062354435853f27e2128445585f888072dd458e80e50b220bbc46f43b582f605742f382691ede0c6461089491286253c146880116ea1f0c60c80e50586231c37f41b38046086406c817b036603fc7e4831883671b040e98101046230bc113917727c1040604b8416813717941b0836f06ea0da42f680ff0e4a4e4c551835909f615048ad84888013) (ReplayFast.packedGroup 6 0xfb435f808b27c22872045c4fd0a8e1c5c0bd8357182a07c424e8fbf1c361ba41f4847d09b637ec2b683c30636035404585dd04ca36a21dfc3bd0dbe24ac5ba871309f640cc1df42d197860b421dfc3bf077a13ec389825906060fb435f949b27c259ca1dfc3bd09f6096418183ed0d7e1b7c4958b7527c20efa181c3030dbe24ac5ba8c6507a60fac1ea83de87d70f4c36f892b16ea0c0c53b83d58e2640ca1e9c6df125631945ba830307a60f54a4d83df9486478453043d594b228ec1f08cc087a71b7c49a8d59125631945ba892d182a0c0c53b897514de28e452b87131e3a018c31590130286445485889a90dda09941e7c09303fd0efe53b964d19390ef600186070d7e0d64196830fa53609449c982e7026f108c03f8bb28007096410f81551fea0abcabd80032bee57d4513858705fa399427a83df026d096604b8259025a00e4011859f14621c4c27d86df12562dd43b39189127904b6303865b061d00e62cf86070d7e365c32d832b06b22a8c01c882702590c3e392939317862a8a12cc21f02aa3fd4157830f05063f9412c430f83b628a45158a1f0c2a164c7328e5b06b213d409b414782ba00140988613028d056e06c817b02ba03c41ab817b1c020e7c16140f78e3603dc0ad42a584fe471a036c2530dbe24b4495893506620a9460a885d12762ad46ac83bd040233a4036830e876f059c9828b5525c10ed6365871f0f362eec733905d2729095e5388a1725c2095c0f8849c876713dc17843af87a615142a184bf0c0a0a9a180c53f0a761a241e383d285e3059c36e89351ab2050c4958c6525c24c144998e45060202920a1c179097e3222052c71f02ce404c5f083b305e226540a180a48753579438a84f52bca0d9c14196b283d70d6439286bf03d605542fe929b27260cd40238107820e0424a4c43a198e6283a1c6c6a511290e0e85e836686ff34bc0b241378d7e0cb4127412d865a04dc096831108450dbe141835fabca0bda1aed56f05ed0d5e1df84f90a850cfe542828314550c7eada8a2a860b1afc1968305083d0c4e4f38b7114b10c46023903f06cd096612c821e860b1afc195832d08020ffc20d430389ee13ec53042ed9476460c53c42e989f60bda162d397144509862a189151125044e10c8251088a044c4358b750eda13ec13042bf8ab6161438042a789fa1bfa114c28504510a9649b87c3153210fa14cc1170262001406980d901e2184c684891112321f746ac847f127d04a638b85b5000a057409441b385061c443b881b312aa06843ee94ce8527526c0e9426186b20cb43b086bf09ea0554127425997360d64195832d0ec21afc0aa875b04a2093c27a876b0d3e233415391d8849f0cac3ad836b06ce2bfc85e423d868a0daa083c1071ea908e6395935a831306242a487b0831315ac2b4818905dd08ae311859c844b1934112408582ba1ba401280850bb908961a285d8844717c4302421b8b16161c0b2421594f20a4c51442078432288c51583e1231d07b650d8055145d075601080ff14ea396454141cf8daa004e8d48012829b255c6b0814c839349c411041c1843606f605d817083670f6c38882830ee2255445082cb079d02de110821b016e05c20d7c13b0b3e14bc01c40698a960752030c2990dd1010e0c381648063103c47640058262179402181d300c2034c2a3806906a6045c07f91f70c26001401880f1018a048c0c7c2e5022e034c24a81ed02c9031636782e50e3e03140c7846b15ae025419f945f081658220c7c6cf00f503161f680c4806301a41a980ff0086074c002871f0262018406981170c26151c0b383110062244c4888919123631ac3ee8d590f864784073818f02d60f242f485eb0e2e05742f280d902f637ec23f8543096e12fc2e984fd09f22a8c2ee83a104a21ba40e182be831f018406980690262045c01889131ac216243098547024635cc0b240318262034c08b8613035d0016098806101a601a408b861306a647dc02181d302ce057406f83db09720014078858900622dec1fd82d5031d06be9c38164831f179408ac0d70ab500c61e488d712221a2415240098d9a02ec18183eb0cba2d9c0e740058086074c0048167026201840698069022e17ac2f480df0456239c09880d3022e0c4438b854707b6205c47c8835107a205445684b90c2605745de83fd026613f427c8031000a0d3c16284910ba615c408a81c10fad00c60ae82dd11020244018413387b61c5c24491dd069e0b7408a8bd880d304c403080d30a8e010c0e981670e2e00240a584e901fe12f403480e707c24be2034c04303a6052c098800900c204cc0b384e901fe12f40c780690e561d4a0c7c16709d204c438b805501fe12f410c82591be505ae5d391e5201d052e332813100c2034c2a3804303a6059c38b8009029603fc3cd8279052e04ec1c0815100d63ac20a8c0df09720f6c06980e7044e08545de8f7d11b223746ba82f505f60b320a5c0090086074c0b380df097204c438b94628267034c2a381670e2e1b048fb80df04d20e6a030c04303a604cc8fb83530b3e0182099c04303a6037402181d3001204c42f28353022e03fc099814b0e3e1b2c0b386b51b860dec38f8dc3044e1b2c2f2855b0b0a1a3c0b282090aba059c5e18aa302a20cfc03d415184a207a41fa85e90bd61c5c0ae821904ea40bc2ef81110446))))) (q (q (q (ReplayFast.packedGroup 6 0xf2438f80471b8600e409140478d96086412980f10792089c6258fd10b0a05944498261123605ec3e180d92226494413d812310d249bc02d93b280730594bb88b4e8037005c0b3800302621c5c00280f109d2045c00d80d30b121be414c80e707da1184168401b8006005c274801b1786045c07883c9000a1afc38f86cb02ca2d3c48d87c303d2059c94d834b27260aec13d86b524de06b200dc01700060014274811701e20f2435f8ab30a9a0fb4073822702ca165c5a78261122605b40bd8c6b01b202540b392e11e2e02741758b4d0415005e00181d1002e0abc48e8154802f000c0e880171fea055400181d30d7e04b4069801b00720fb49f0812303e22dbc0b240398006074c00b801b09f61c4c7fa8155025a034c07880e723c231ac446401b865a07aa00bc00303a600140988711002e08640f982830036034c11892590a8e1d7c7e08957102e03cc1a383d7090e0cac1ac80468037000c00b821903a6006c01c84fb0506094c02e805f0cb6167c62f83d100db0a0c12981f303fe509442181d716ea10dc349405f888a3f543b7405d89f60a0c12981f30d7e181c5e18117088a1dbc4ab895512b62574423885d1ab21f0c10080f700fe2d7c0ad40398006074c35f832b06b20c1401c846102aa0364089875a8037000c0e9801704320a0c12981f302621c4435f80e7044e30ec082895712aa256c06c8c6b10ba35640fb823b01e60684075832b06b20cb4188977f0845005e00181d301e20abc0aa812d0006034c118801707da1c9409886bf02ca1644251809a802f04c42a380e7029a535a001c0030e3e1d8435f801700360b9404b84e900ba180424a85db0dba1844743892d126624dc09f8c151c8a2f2c3e18c4519b6289c51589f303d252fc9048197078206140c38193172d017600d805d17860ac202ec00302ce005c00d84e900ba025c36f892d126624d460a8e4515d635646228cdb03b6289c5148a2313e6081c309858702863eec0fa840500bd017604b8a79145629c450081f304a62fec2c78af3125a01fc70d81590115006e00b80030e3e017400d8baf21be1b744968c15125631940b38cdb1dae289a00dc003075a006a02ec01b0006026400b82128037005c00181670036017486f86dd125a24cc49a8c151c8a32546ac8c4519b6437c5138a1f1452184c179405d8006005c00d84e914e228ac51e8fc51bdd006e00b800307ea01ec1f689610dbe24ac63283b71aa601b436f892d182a311433281670d7e0fd404f801b00b9027e66d8a2280db1b7c4968c15188a059c1da831f142e28ac0368a7880f7312c001405d943e28ec505804b84fa01b200dc5930766059a00bc0030e3e1afc157801b05ca012c300805d092a1ddc743877f039201ec3998323002e0944053407b855e01743bb8fe08097006c17280030d7e012c04f86b107da12545e186df0e664a6c495846b04a201ec99180a0813f012c00d8bc305ca1afc94d8afb084609cc995404b8006129c00d8097055e059c35f874d0e9e0ac436f892d126624ac49a8aeb156a3194606804b07ae1ac44b084f725c24c1404e88910dce095c04680a12bc20644a8795de811b0b9423584148097319404b82e502ce2bec211846b00fe0e2c05081f103220c4c025950f1c36022e1f08a5a8097295c5b889e480370abc001871f02ce006c300805d1d0e1dfc02583d712c20c8c2f097210dbe13dc128834701e624b475c912c80bb180464b401b8006129c35f808b00362f0c94d80d71609006e253822d02ce1afc55981110036028c36f8961126624ac49a8e4518ca356404f401b8bca25b451c8a3d14762734548808d0e2e151c02e892d12660f1c3ee8e4515d61de400d870481472acc08885e5094e1c7c35f86df126624ac49a8e4518ca356404f8ee10145027e0b391e11f46027a051ca5714b609dc52c409f82ce13dc8f092e1260a25d40528a708117000c25386bf0d96022c62583ed12c23f441dc8bc30dbe155494d892b0e6609446329323076e005a045c003094e1afc2f28ab3022215341eb89610dbe0ee4176892d126624ac60a8e45156a31941db8281011628f44fa8a0b02be224c0f892a302fd022e14086df126a35644958c65156a24b460a816709ee0bc48099115142e07c4951879480972f0c30086bf061d006e2f28ab30b960444905882d0bb9000e00186072316006c12c804b2a2e2d7427d871316ea319480582e9127a289c50f91e112c2288c36a8fe08097006c36f951704b2006c1958359065a000c3038aa304a2012c4958b75011613d41aa88eb05ed022e758832d0705012e36f892d126624ac49b8c1510ba2bac5ba8ab518ca1f0c62283a90566443c5138a1f14465a942c68ec71982467488a83e50c5e260c000851a8037000c303918b077a1c94001866504b21afc39a830307da1b7c499892b126a2bac55a8c0d1ab20efc4bf8a4314ee006c2c6817b06ae022c6cf8a1d03e21274040804b050e028c674404b8dda012c20981888103020404f80ce8117096400183bd06061b7c49a8d59077e290c39a801b02f60d5c53b858d126e1f0c4998aeb125a228460a83ed0e4a08b430386bf0e2e022c6a68543096e0eec94d825127260e948f882e105ce13940bb83470719022e12c83bf14ee0ef418186df126a35645218735003616344bf8c0d12562ad44998aeb125a) (ReplayFast.packedGroup 6 0x66c30886ee8227336caf2410d8b3e1b4c7609007062a3aec0e440eb816e03ac36f892d16f6305408680b914ee287436f892b156a07c424e893315d624b460a897f140e163c55c92b51ae60a1c31387da821b287436f892d182a004c30386bd0006365c16a8da919b60944518929b096e30ac5308b3f194503ae07587110dbe24ac5ba8feb0a0e141449b87c312662bac5e5892d182a2dec14080b7021a284c05c8d8d0dda1f2c4f8858f11be1f6c088c265256a078c0fa819d19de0bbc00e410d8dbe24dc3e1892b16ea24b460a8b7b0e220a2496287690c5a07c454c92b5132d0406388810116c23faa080ce1f29961b7c5bb8ce481d702dc00986070d7a365c16a86df125a24ac5ba8ab518ca016c60a8b7b0e223c740758c730ece42c41d0862b1d9a2f4c06d851a81d73c7460a85010a0a387c14492c503e233543e98768816f03ac0018a530d7a040452480b70dbe24ac5ba94d7148a041619993e08203000c529832b0d7a004c2cf86df12563194890805b07ae291476085011c8103ae0018a530e22283414486df12562dd4aa88c5100b62912074c2f910561ec40d186291136339a072c4890a760b1c1a6831d0599038e45083fd0b62477206bcf1d1146039403b854302f6146a058cecd23ea01dc05840d58daa0ccc5b982eb0382116a009c15500261c8435e8601168203540e881550026388430888490b0a1c8430086bd0eae2d0409d821f1cca03ac13a40d5a7262bfc9af40b9ad8a5d72050c4cb078e4992031c6230c4202e4374876302e639e474c404797b625c2009c155043e004c08b80050262111402380d30142018a041d33b0bba132c89d4063852649640758218808f004c10f8445008e25647228063022e05949c380e280c7011c4ad8d5912b239144ab8c6b108e25542ae821f002604c43888445000a000c06f811702ba039c11383d91c464cf499d842f05d60dfc2c2806301063b0409140838fba1c440ae80ad12821724351854b0f624ad4339406392b635644ac8e450792385433c81610a85011e10f8013088a04c408b815519e600cc0738165008e4e1c84780f0808f246448d8d590f86456410c83cd01d612dc27d908f01d100ce0fc8e7c80271b7c49a8c0d12562dd44998aeb043e004cabd815500064964023806301d6076c19d8af1006628a451384f50daa0ccc2c38dad05d6116c04e80bb2da5018e389833c808f1af453c8a711456526c06b40138dbe011c041821f12562dd40098d2909f6016a009c01303b6055410f957f00c5020e00981db02aa087c19f804716c2018e35e8b9b0ed60ccc27a8083049d011e0098b610067087c1ca803319e60b12019c8b5221e28aa009c155043e000c116872500c61b4435e83cd096e00cc08087590e2609449c98361070e1a3c1dc86b50dbe011c89c83d7125a24ac5bd8c1511422dd415f81ff053a07d40098e37018a003c1608dbb01aa1bfc2f587ad05ae28ea06ac92b16ea24cc72282c112be523473686768027004c525403382aa0f3425b8725043e000c559803306ca035436f892d12562dd445083db2506087a06aca4d23d63c4c7324063845a055410f80d5020a1c4c1ed83cd096e1b7c5c7892d125624d44508b751ab2018c5cd876520d60244146906f021e04848ee410582aa03ae35e80d7879a04041b28ab281ab087c0018a4b149a29145b08cf2819f0f6c098854705061c44002815d036636843b884c503f625543ee8128818b0f6c262975a816f28848e98fe5288502be31c85da814f09cc0869720814b593c50b8a01296229c2051c3331b3d02864ac8e45297e059204fc1f10fe23efc3d880ad04dd025604a834d0a124c6424980ad09e1025614280950451006e36f892d182a07c4827892b18ca233c55a89331c8a1f744508b7b19d2006c95a80ad0bd20d2416584c106da173428487d7037219e204dc6192156047404ac6ed0f5a221c056915f086902360b8974281170dcc1ba8d2c810b1fcc3748285016101ee36a83331fc1017e28a80af1e6901763088c96806f00dc319405b8d7a0cac22140138c2a1c444b78a3307ba283436e82fd125a24cc4958aeb16ea4a5c00981531492538c1cc88a307ae367a023ca85149a0f6c51e86df12562dd4160893315d624b460a8a790e2225e439b8047002629c470d88df1b1a07d417740138e221b446cf805b263e18443b4827b0025016e18484491bed011e542871112f2593c50b876903e2230495a904f0bb900e625b929a80371b7c4958c65156a24b460a81f1119e24ec3ca401784021bfc04487ac80071afc00180170e3e13a400d80390c023fd42ed86110eee3a1c3bf813f008e02dc0914047822e05940f4809705ca1254069815d03e2063c0c38197104620844128c15156a244c90392b5093a154c33d4039812e034c08b816702ba1afc00281310e2e151c309816504363eec4898911123631ac6b087dd0f86543c2e58123018a02345e180d90d8a4afc07381c30a1a06fc6d6401b802e1c7c5d78003002e13a408b801b075a034c30080f102ce1afc073822707c2330445f8c951c720b5408a401b800603c400b84e9022e059c00281310e2e006c10c82530072034c2c485470c263424488885d0fba03dc156893f299e051c1a78349034606840bc84bf01ea021409340398006006c10c8253002e0014274811701e2)) (q (ReplayFast.packedGroup 6 0x1b7c25c892d16f630541fd82d5018236a47108251007500de0008033002616d433280030dbe24ac5ba803f05820f6c27d84b9113a402c05b40338002004c02380230432000c00980010066011c03d86df126e1f0c49a8d59125631945ba892d182a2dec35e85fd0e4228c451095e51446016c03c8a272d4a00da01dc685168100de51080b9144e25aca6c8a23033600e40be82f90dfe1bb404992b50c0900ce01981d10066008c6a98c57000216d40098665000628c45048a210dbe24ac5ba8ab518ca00dc511803b186a289a01dc6390cf900ce00980010bfa00ec0008013020e00ca02dc0470c72008c0e6812b06665794305819a808f17f4083803300770cd49af4033a7265d5a000c0010262000c06f81d302ba00cc27d84b907b600ec06982312936033c4e0895512b603a46ac852a8077000400180df006612e41ed81d309f6004c0a586bd0c0e00ec67b820902621c442cf8d9705aa0fec4568b7b10ee235c244853b069a0eec07780e718be01b410c872528aa05ba01dc3db0972074c27d81310e2205740fc81230076357c4ab895512b60b5474988a10fba35646cb83fd23ba0b2c244852b01a608c403789b3069a0d3c2a385cb0f5a067c37f4033800200cc0e8403989963f1a019c033000204c40e987110026000c0a580df02ba03ac069823100ee151c073822701da535c1ec895712aa0b8c8548e9318d61f7421785c905f22c4c0498d2d1136132c1a840338002074400980010262048c0e9803312ae214c4238e9312aa1c4400180df17da07c40b2818701a600e445183d9008d00ce00081230262074c388803318a208c4023c05b01cd000600080130c0e1af400180470146294c53f86df09720f6c4968b7b07f60b546cb8a77283e386a051c0470002004c30386bd0006017c25c86df07b624b44958b7b16ea0fec8f182e880bf28845b0900a808f1b7c02f80a314ee00040018a5309720f6c53f897f008e08b44968933126a24dc5bd8c151c362bac6ac87c30a561a3407484f9041202e407281930e8a0e92072c0e5057503a6450871707b61224071834f01262032072c97f09f2281c0f181dd0fb5028e000800300be294c25c83db0026181c35e8d9705aa2e8a02fc22d0002004c33280a300be03945378b61016f12e427d8713057a0b0405b40e387b62dec07140e5897213ec1ed871301d2255c4aa895b1d262fe44508d5907f6039437040e9897213ec3898767216218ac16086ff016f1b7c0088bf3125a16c412e40a38002000c02f91d31492382c732405f800213ec38980470026167c36f892b16ea46243b3404780021b7c4958b75008e29fc64d8a14808f1b7c4968b7b0002000c02f8a53143a0f6c0238a7703e2386a02fc0010e2e1b7c4958b75125a2dec001803f008e13ec7f5404787b6004c30386bd1b2e0b5425c83fa807f326c5064001800200fc0118a28807f00fc03b803f0002000c5258a7f12ee0cac00986070d7a2964075850114de1b7c19c9341125a24ac49a893705f60be460a8b7518ca35643e196a500f21bb40498112807f0004009866514fe000c5259659142a1b7c4958b75156a319401b8a5900b629bc0f88520806f0f642808c3b00be1dbc19c869f21563c8401f80368003011c2a380010146016c65c40a38002011c2a380b7014629dc5138fe50229028e350832b0026181c35e8d9705aa1b7c4968b7b182a03a41fd400181461af408280a3008e151c00980eb14ee011c2a38013014603ac4ba8a570412152c351869b016e532c36f8f35268224b44958c1516ea366c73b90b100021f6c28d826527d503ae195810c8147011c2a380a301d6016c53b40eb816e011c36f89370f8624ac55a8b75125a305414080a30a8e1a8c34d805b1fd6284cb268f1d0a0a497454c81128147011c2a380b70656004c30386bd014629dc53086df1b2e24b416a8c15185603a625b875d04a2481a051c047016e0cac00986070d7a04046cb82d501461b7c62b86a30d421a6c00986070d7a24b44958b7b10ba2dd41fd8af1127a12dc2e395e50eba094411d40a380261b7c4968b7b182a00e635086070d7a365c16a920707f6094401c404781d601dc02380eb041202dc0018c9314c2028c53b811103b628c44bf832b0026181c35e8a070dbe47d42c7892d126624ac49a893703f62dec3ee8aeb18ca35643e1943101d201e4415833881d3140c27f80e9086a146c11f899704aa4c3a088c047016e03ac0518a7714c225fc104832b0026181c35e86df125a24cc4958935126e2dec60a8aeb18ca35643e180b902fa044419c82f9140e163ca1880790dfe1bb404992b50fbe18141b88c2a80f353148c2807882231b7c4958c6502fa24b460a8b7b017224cc575822d12fe140c503858f2862064c088869f02274ad43ed4111a3ea07d40df87db250e0994a13851a814729841958013021a076ca0f91f4808f03ac02380778d7a0cac051404781d6082405b800302261b7c4958b75022a1b7c4968b7b008e24ac6328b750e2204448588eeb0ece3c7452b82df0c5647d419c80770a361bfc04789aa82231b7c4968b7b008e24dc3e1892b16ea24cc5758bcb182a1c44a6586631b1a09ec0a982050a0227e428280b90b1e1bfc376860511be1f2c088411586de0d72089c7110656004c00186d30dbe24b44958c1516ea04340898767221e) (q (ReplayFast.packedGroup 6 0x1b7c4968c1516f6059c01b800d169200fc0ff826504a2336c3008011011224d46ac852b017224ac55a8a1714e228ac24e8239132e0e3c191804e807f1b7c4968b7b07b612e41fd8011011224d46ac852b244a305405c892b18ca2ad44998e4500ea1a2401f85871c36001c50a88a3093a1ba403580830faa3bdc27b854522e20dcc3e982b708e100fe537803f142501d650b803f14f100de36f892d182a00ec006803700ea07fc000800304a2094c510809585463d1203ac0031492305400081670ec2292c70d83d7192601d466d8a2080eb1af49f0403780061b7c4968c15007628340ff800304a62884001800102ce003436f892d1266391457589351ab200ec60a8b4912562ad4524849d006e292c3008a4d0d7a1c7c1288265052a12dc18084f7148a1b3419386b4806f092c5268a490b6a386c49d86132a1e0fa401b87790976062a01dc0010dbe24dc3e189351ab224ac632893315d624b460a8b7b001a059c3b086a30d4a07c40f9803b0172004491284b9165614ac0fe807501361b3c04e8689012a078496482bb04f6072c11b89e5007a02ec7a5409d80021b3c0b38003145629e44f482a31fc2088405d837a813714ac25c8a1714261a2404a858719d501d60008167001a1b7c49689331c8a2bac4958c65126a356401d801103fa14ac5bd8b2b0972489460a80b903ea07cc0f886a3126e1f0c3b085b501d213d427b84f900ea026c04a81e10c324b2416182370a6e279452b867b001300247e6409b89ea16d45388a2b13d222d4a1980090c223f3451e8b73074a0bba03ac6df1256319401d81f10136285a01dc00103e2000c50681f314420a8c36781671b06088404e92e1037a2912015c1f30d462cc40df86ed032615b440e832e801b1af4000800d00ea0a5a006c00d008a000438f8dc30412059c36f892d16f600ac59580c507b624dc3e189351ab224ac632893317963914450855d0ec2004425c852b0076022452d8a590d1200544fc80a312761ec43d481b10025028e0f481f30d1a0254964819681031fd437f80b30855003600081670dbe24b45bd802b165603141ed89351ab224cc72286bd0ec2004425c852b01120fec0228081142e2854344809b12761eb43d486ff0362078430c948d0cf20f1c006409b8002059c38b86df126a356425c8689125a2dec1ed83fb002202242958b2b018a24dc3e189331c8a22843b08d5303e61a34074809503c2186416182bb0a6e09ec33c82050bd6003a04ac7db032638ca040c01101121b7c4968b7b018a24d46ac892b18ca2ad40f8803f0dbe24b45bd83db09720fec49a8d590a562cac4958ab5126639142ae8a790d120174040859513fd020616a917112be08cc33b85ff147500fe0f8852b09722dec9128b2b07b61c5c49d88a30f5a1ec418b87f5101a02cc68591f3007e038a03dc6df12562ad44998e45125a2dec070805d132501e604592b50bed006e1ed86df125a07c449d88a316f62cac062892b18ca228403c85930136006c13e809480f307c436f892d12762dec59580c507b624ac6328ab51266391403d87a900f206c4070407b83e20f6c044906b15e6130413280aa8057000c00086df1256319438f802b1b860edc522402b8006000436f892d182a1af438f8a0d03e20114525802b04ce07fa022c3ad000100ae5268167005628340f886df125a24ec4b789370f8624ac55a855d00f601141438ce3055208340f480a9036901ee0f8896f00963c4c36f892d03e224d46ac89331c8a305403d84f90782185c2a1867b057207fa03dc6df125a1c5c0f888a3126a35644998e45114201ec04084890a7e0d242e285bf02c219da040c6df126e1f0c4998e45073e049423885b70cf501ee0f886df126e1f0c4958ab5126639144968c1500f6028c95a808081473c0c6c88f210651020638b86df126a356449688a10dfe1ba43ea89b917e606c42a284711c4e0ae4579407b897614d414740798f621ea437681b124c501de0bd80811b221ec43d686ed007e0f042a14075835e09e2037c09104ce47f2036c4b907b60fec27b8cc122de00e400640078a921eb400389c5110245c411982dc80d7099475c405f89721a241fd84f7260a49848b780390f990176790899c80b73a4c3f040478f3601aa01fc4f9054d00f649a8d591256319449688a116f6295c295803b89720fec1fe84f7260a4b846ba80cb22de369c17f40379492292c4b78a4d0496419434487050ef2136c27e830080671b7c49b87c3126a35644958c65125a22845fc871712de324c52284f7194e4c149708143189a14ec24480ad07260d3c0a087ad0f661bfc1149003033e203c0ec87e704aa03ea009c15f0a561bb2000c00300260004019803701be12e40e9871309f600f438984fb201600ec10c403d87b62554450915d091100ee2fe805d0ecd00de01b8033002600042fe872100061b7c4968b7b0076294c1ed84b907f60b5435e855b2a2e40d471092dd0d0a00f43dd403b80061b7c4958b750066004c00085fd0b6a199438984fb0ece184464b805f097213ec1ed8713125a24ac49a838516f622845ba889d1ab200e41fd84892162126c1638ac4806f00cc001803702ba074c06f812309f612e464d871307b607c467b8b031ef225542eb88a109124774169807502921ecc3fc80b2806f00040198013000600dc5298a1d07b6) (ReplayFast.packedGroup 6 0x54646ba400d82ce037c10c80330e3616d425c811707b6057401285f7078e0dcc1b493ef1aea0fec0b6817b01ce22b406c8389017621dc24880f30019009606f82190066034c08b802504a6057415287d51ca20592019c253097205e4062809101ea016a017c0070012003c0098fbd0431004e000860100260a8c3678fe102ce000c053973906f5004e1918e87192d003e00081670006001c06f84b9022e0f6c0ae80050262003c10c81f304a6009400981a1005e21b446b868923fa0a9437f80890f5a059c0988717000a152c1a780410ba100be0d081e704a62042012c52b01ee216c46a40138002001c007821904a604c400281670006037c00481170e3e004c43688d7007612e4344825303e60f6c0ae91fd054a02244dc87d5132e009401783ae802707cc0b3871709720f6c0ae8b7b11421f7406290af007a09fc4dc893f0912034c6e18226801f00040b3800702621c5c002800301be002425c8209022e0f6c38f8761045a12c4007886d11ae14ac344803b0026079c15d81930396067c01f91fd011200ca020c8f9108e4ad2019c22d02ce04c438b800507b6057402085470a96034c3d98dc3101e03ec01940419026172a01fc6a30fd2172a01bcfbb02c9004e001800102ce001c06f8117001208b438f800f1222235c29584b90d1212c401d803f07b6004c04491fc802704c4009854b006d00fe35181f5006d00ee0b381310e2e001425c8179018a024499d88ad116e089c58587e31b86121449f80d2806f04c400284b907b6057401b402f85b200ea007c0df0962059c00781e7007e00bc0a291790a5500be116813102ce12e40ae80e909f200ba01fcc15256900be0b38b7b215e1f7411681310e2e00140ae86a301d2204427a819f28660094308834f0b91003e0b384b916f60314116800f0261002600381170002059c00180df07b6057409181f10972002410c825304fa47f4b5b8c1d10a221b446b8d0b20aa0a9415d86890dda1ba40f387f7010613dc8654009801200040b38003000e037c1ed812303e212e4037811702ba00fc8fe808f01125adc428886d1176235c488852b0d12010401781e7051e0aec14286ed0fee012421380450166034c02194028093059c25c83db02ba039c9308d7501e20124a8c80d28093168c1644041800e00040b3800301be12e4344852b0b6a0f6c0f8806f02ba1cd40208427010218141b09393000e00040b3800301be12e430085b507b607c403786bd0e6a026c020c4b90d1214ac1ed815d01ce089c6f592e124c235d40418301010a0f1c7818f21093a083430285f70cee060c478859a807f1af400380090c020d2c30080010e3e059c001903525ba0df4a81932f0701002600081670006001c06f83db024607c425c806f022e057409880090432094c13e91fd011200f4436925102c900f6129871709720f6c5bd885d114203dc11d81a1034614f427c89968013001c00081670006037c0918117045a002201bc141002600dc1e382d920c600ee7498376806f1c5c30286910dfe203c30c80fb0b9223f42484013826200140ae87b1004a19cc0f08619078e19e2007c15d07b62dec1fe83fb215e228438b803b20c6003a004c1310e2e0f6c0f884b902ba00248fe808f0112004c2a587b10f5a2034b5b885111ae14ac34485b10102109c019c4b902ba039c1138c4d0066232445d88d71d260c5a009c1f107b604c4004871726e5002638b83db03e212e4037815d04ca004c2a58037084e00ec3ff885110da235c295868900ee002485788b7109a036a01dc71707b62dec45090af07fa1ec40a0880d1c4d00de1ed81f1097201bc0ae80e7044e00dc2958ded194d00de25c81f107b600cc42888bb11ae02ac1e38d7480672dec07190af07c5004e38b83db03e212e4037815d102e20d43538bbd199e232446c8b8510b214ac34490af07fa004c213808117e618141a48e26802712e41ed83fd02ba039c1139261007204ca003c0070022000414b8279027612dc128809902ce1d8400183810dbe0a04758892d126a08b40238c151ab2004c29581ff03e2285470f80e88027292c0198a0c8023000414b82790276059c00180490702010475840098f5a0202003c00300021b7c49a8d59125631944968c1516f61c7c0b3803b006e00449128089007e001c3008cdb03fe09445a08295001201b404a8a230d92276c05d837d070204bc09a800d82c6176a004c03b00021b7c4968c1502ce00dc1ed800703fe094466d8601007e082400686bd007a289c19393e0800f000401f86cf0dbe24b45bd8167006e0f6c25c83fb0022022449a8d590a56305405c803b169224ac63289331c8a003402f86890012161c70d800700da05a44518a590796076a004c0010dbe24d46ac8167006e12e4006892d00760f6c02f8689007e082400880890a562dec9128c1501722d244998e4514de279401e893b0f621ea437681b1036e004c02c800880bf2af4538403f80021b7c4968b7b02ce00dc1ed84b907f60b540088089126a35642958c15017200ec5a4892b18ca2ad400686bd0ec200fc2da8601092a336c0ff825104ca01ac02f807500da2824507809b8d9a0c9c6df407589721a24132852b093a1f6a02fc6df126a356425c8689125a2dec1ed83fb00220224912892b18ca2ad44998e451426017c02e808122e21812035c0010076)))) (q (q (ReplayFast.packedGroup 6 0x3942f280af0f0e1334b1f896f04c500d6199859f00720c541aa80348023008c00286c1012e0cb40088059140e3a945218599224209a49918a1c80230cb43608023008e06ec00891210226063a02cc0050d822a6c19686df17f201640dd91210502098c0cc4059804625ac1318a28801b016c089800d0da6063a027cbb50632133403040358da606ec0848174802306ec6c540058022008c01a808303a6034c06f8219099a09a405f831902620014118894b0a8e4cfc8f38dc511f609ec0dd84f5044e01641998347048e033c1b54035802200d4022c06b02961e1a01ac6650022030401186df125a24ac49a8b7518ca356406180f900da012405b817f0b1e00d402280390136043c2a386631dd609ec27a80d48073041c01c404582be048201cc33303764b04022804e806b06145bd805b0226053401a80a91fa659d405180390ac2035a027c1bb2582000c02780cf05420922061c6df125a2ed495640c18dbe24dc3e1892b16ea24b460a8bb500ea25bc52480c301ca0c940c2826904c605fc0c184d10dd219c43f5819102f6368a030c07518f22882008c011010605740e980d302ca008c10c82690182048c06580e700c2039c04185fb0e5e462c90f80f10c7a0bd4a2a830b020e5c82065c0830d820fb436a81191b7e13ec25e82708183061c15540618262001406594d6804f020c63c828312aa030403040118046004453b806b12fe281ca8b8269004e163c0a8892d126624ac25b84d3097a13445da8c1515d631941968ea501ca03fc530812514fe50c419b812d14860e743748503131a3302096c6c105ca04da092c06b01ca17944bf86650b6a487c338918b0c22459c6278a4281ff01ac4968c1502324cc450e4011804603fc00886df125a24ac5da8b75024a06540c18197035206140bf858f0d2a1fe40968cb7051204d463289771476296417a850102ad04b636082e50b5a04b20cbc97504c629ba09ad4d712e2098a096cc8d01c9049609a91770249004601180ff0dbe0fb44958b75026a069c008806d01363394a4d8119010900464958b75125a2ed45fc8197023204b414081992c9600444968bb5075624ac5ba893315d6151c31286630b1a15a4a758325200a071c4144199acb223b20cbc92b16ea24b45da84fb097a028cb4c861f0332155a09ac6c10e5e487c30880a3013a13ec13d8107242236fa07fc6c1008e09a44b58a2713e6163c0138151125a24cc495819709a612f45da804315d62dd4504832d01fe05fc36a8343026a28a20d4c9ff29ae27e2008c32514de284c80283ab0022177208cc3ed0d8204620d3c5ad076103fe13480ff06be2dac30881ab243d065603681131dd6026a09ec6c112d6098c3c38a29097a04d60d586b481972d2c07240718d9a2f741369503027a04d2030c183010605740f98c7924b20a0c887885110da0e8c6cc81c5032a01c43e940118196155c051809d0a0a0182006c011001900ae008802a8037004400d40d78022035a058c0110161027e008809e800300040ea41a380223c920d0c0110735067e0008234817f000405f402d802200b2028c00100a1066e00882ce833300441c24197802210c20c9c0110619030e00080c283230044135418f800200442fa418b802230220c4c0110535061600887c48307004478e417f802236320bec0012ca105e600083e682ef00043344173802237ca0b7c0111ced05b60088dba82d300446cd416380220cea0b0c001060d031e00080c682bf00042e0415b80223efa0aac001042d05460088bb8829f0044741414d8002555a0a5c0011e0105260088f56828f00047294143800208ba09dc001035104d600081988267004466f412f80025702096c0111fd504ae00097728253004496d4127800254c2092c011206504860008202822b0004a7d411380025332088c0012c91043e0009512821b0044a9b4105800207ba081c0111cb5040600881a681ff0004aaf40fb8002560207cc0012a5103d600893ec806b000401a40f38022135a077c011275903b600892ce81d700448c640e9802220ca072c011153d038e008881481b7004445140cf80023cf2065c0111e3d03060088c3a816b004463940ad80223062054c01118a1029e000897c814700443b3409d80221da204dc00114f902460008102810b000450d4083800203fa040c00101f101de00089ec80eb0004528406f80022a0a036c00114e901ae0008a8a80bf0004520405b8002297a02cc0110b9101260008a04808f0004517404586820d14122404380222512020c011000229f4496892b11465ad40f881ec807f0004b894033837600ca01ec0110be2131ca0d403b8022142c496892b176a2dd4792918d0e7a0c34111810e80670894a70402f80223daa012c0010022074c07f8227016a039a010c0110a2a52e40a78ec68027004c28f8a0e8027004473d8d9b123d00460008020801f12e4746400d8a020ce436f82eb1256363c2bc400982b203c2003c33321c9000e1998341047a0d9c084804e800300040b38003000e00243328099052e09e400881310276048c38b81f107023ac40ef804701a6151c0a84009800e045c39a800300021c7c004800f0c020114009802f10da22ec46b8911001a059c06f821901a61b3c0f384b904a607cc1ed91fd054a0aec161808f011209ec06c815d004a46b4073402587b6) (q (ReplayFast.packedGroup 6 0x2406f837912963914069811701020e241a980370261002600b80d3000a045c04182690002059c0408389097a04c40328133005201fc00440178002059c0028039004e01b403780750b0e2a441ed8063002e09441298095008d005e002802700de00040368a91125a2dec0b3803900ea01f4062805b12563194598858707b6018c2da89370f8624cc5758e45182a029c36782090ec2005c02382a300a21844743813f132601e43518ceb0055005e0008a91126e1f0c496885d182a059c0f980f7054a056c00b407d80020014013806f00da161c5488167007201d41ed806301020e22031c93315d601b4000800502ee051c0a185650081015e002800102ce01341348587152200f40a8892d126624dc26184c9176a305457587c3148a25bc075806301c9013602b8a4c804f000401c8167004e0134524807d06f10136013800104d200e40b38a91125a015402540398002059c002805500720134036806f008e016c548825303e60f84496908301b5013601c800100aa009c026800104d2059c2c38a91007a05444968933126e13245da8c1518f2010c57587c301d60a745118063800e19cc20283ce8073000402a8005007201b403780470b0e094c0f98af300fe056402f806d000200140378a91126a35644998c951c8a161c053816701020e240bb82f28073000402a8027007201365138c79125a409201cc027000201540028a91125a2ed49e4804d0429009e06080008043001405b401f810600145da8c7901ca086406a8352800f41c4240811f0c090006002821f0002020c0ae8269022e034c30d8007024607e420c8999013a4f341eb807f07ee2c5c25b80df01b21b04826801e800f001410f8001022e034c30d808304d2008406f802524da133406c831902aa252c27a84fb1c8a001c12081e902c90086069808304d2009c10c80cb003f001408b861b010609a407382271bb634446e280f112aa256c4ae811b176a35643e180d92b5a0392000c005043e000400f800502be026200fc005043e00040529025125a24ac5da8c1516ea03ac0058115064a141c0b680f28003001410f800100721b7c4958b75024a0014280819b02c500060008005043e1b5401086df125a24cc4958935126e2dec60a8e4516ea30343e190d1003e018c063806f02f201d40c1816d24124e1405c93f10fa9018e36f892d16f6350c0b886df125a2ed409a8ddf0315007e00286df126a3034868892b16ea24cc722892d182a2dec10f806300da031c037817900ea01dc0c1816d030a05848e4858701721ba405087c70466007a031c6df125a2dec6a186df126a3034868892d176a04d40c5814f02a61b7c4968bb512562dd4011c16d01e90086002821f004201b403781790b0e062c732811901f500860008005043e008c00280630dbe3f341f686d5004204f408184fb0231018e158813902b1008649b87c3125a2ed4002957b01aa09a40728a2b0cd62b2a000c209000a087c0008039004204da01cc0050072087a010c0050dbe24dc3e189351ab224ac5ba8933192a24b45da8bf90192087c09280bb004204b40758d110a02093403180e881771b7c4968bb502360c62000c0c9000a087c0a580bb014e01b4037817900ea012436f858703160004496893301420a2c146850516f630547228bcb0dfe1ba405c9387021d02ee05d80fd000a3f3436e892b16ea24b45da86d502422d8c7a040fd800a055c07e86dd125a2ed40908e65020613d40034121800a04820abc00513fa28044fb85872a41052e002900f09ea05ac0a581790001052e15884b7076216145464137800a1b7c4958b75024a1e1c68884cd209104d600292ad14990496002812514b504b651c861b1a21049636f892d176a03ac4958b7512e20c940b6818301e500860028fcd14e222d451e802114b504869569048823712dc25e832d2209043e8d981e50c09041e0f881490f5a063484c40ff83761b040d24003a62a000a07ac0eb064a03ce07a86ff2d7a181206ed139007a273a06bc187125a24ac4cf80db156a187408d82108017002c629896881470f6c05140d58daa033e36083ed1b7d030e075818101e61812060c00500aa02de5388a2b1402163c852409980da062c03740398226067a010c02104850016002803900ca059c378808280972ed495d80608073001406e80050132012c36f803902ce016c04d806d07c2151c020404b800a02640b386cd016e029c04d806d0a8e1b7c02083d70d4a0f6c03a86c1017e021402593d3008d02fe36f892d182a02f602a803e816f001401cc03902cd02be36e892d176a4ee2051c4c32731019e0b880668123025c36083ee80b3294c02bc4c30f0d013e05e82a1043901164b7851f141900d60b4891e801b0a84b904005801a074c01a84fb010612f4002859f04d20c640aa89490c22211c9989007024500d60068083000a011406f84cd04d20c644a488472662048c0128023006a0862012c02501bd011600681d302ba020c00286c1065a009c10c81bb2242004609181f900610036006801100d600e625e878680230014006859f09f6004436f892b16ea326c05191890109004600684bd0dbe3bc4496400d8022011400280110dbe24ac5ba859f007201d40068023008e02442cf86d118be00d459f815f00ae02743088bb68073001400886df125a013c0dd892d176a) (ReplayFast.packedGroup 6 0x17a003c0030002049c02486d1001601d419981bb000e1ad402f800900ee05c40478c81181d002e002800300de029c000855d012e017c2c986dd125a24cc4958e4516ea2ad4632800b010a07c4006805b2546004c035816707c2005404d8149002e099413380ab0bd244c41e280e124c6047444986ed103a041a00bc0030002025c002806f00be164c005932301090056001800d00b6000404b800500de017c2c986dd12562dd455a800b002601ac0b383e1010a4a8c0f889331c8a15742da8d350bca038402e812a802702143b081130169003600986c1000600041f6800d0a9a01aa009c003000a01bc000809700be164c36e892d182a00fa006c3ed00021b44001800b010a0014037809700be164c36e892b16ea1b043b08289252e026c6df80f880170014001806f0002025c02f85930dba24ac5ba89331c8a24b460a800b00b6003405e806a801b00140378001024e03fc99692e52612184413d8cd90135002e000800b00d6097c1b1900f0119002e000809700be00140378761024e035404d804902fa4e1a001c005001a0054001800b0026165400b8b8d02ce2ed41bc89f6802f0e4450e4013800a0054001800b04d2000436e8151125a2ed407293c90bca00840028003043d002e026825a80072e340018015002e2ed40068c15001603ac36f892b17f2004c0224003800a00ac1dc802b004600a40008015001a09a436e8151125a2ed407293c90bca000c010c1670986012c0108a4a8007179425b8001000a294c013951d09861cbc001402380520034011802b967e000200ac001000a025c1dc8015015e059a00ac029002a000404b800d04d2290c5cf8a1c805300340028391142d00560008097001a0054011c0230b26282c4b681f10a65008e00a800d04d21b74496892b126e2ed460a8b750f86002c0178022804f2a144bf8a43143a28c42c988b8802b1d84006800512f2593c0188a16801b003401380150052015402c4029804e0034134804b17190056002800d0056009c02682690052165436f801512ce00ea019c12f06b500ae006826900020014013802b006600d42ca83b901a2281a01ac0010dba054449684c30096294c3958dc2806700ac0068001000a00a484783b88057009c0068005009900a613486dd02a224b4495893709922ed460a8b750f8603ac14e802f02da0372013c001012e00141dc80af001b00140b3800d004e1d5450340278052009c36f8bf91256003400b8595005627e44b3810b02d203bc48f402b801a009c0148f13002f0014015400d8052009c0b38001000a1b744968bb501ca179401a80172a3a00cc084800c802f059c01a86dd125a2ed401b93c901d609a40a880e506ea179460a829d126e1f0c4958b75126639145fc800111da00bc13d80170186247c1158169015a48244fc4017802e292a01ac6dd125a2ed401b80eb04d205440728375182a0a7463c8bf91256545c0308035144500de0028a850057293415a8a5a805300040028097065a00a2013c16700020ccc0158027006e165401c81bb1b3e281c4fb800924da275a01cd3e5140d00de015833302ce00040028a85149a00dc0dd8d9f001249b44f44037800a57da013c02b066600043698269000a1b744968bb518f203942f280372792009c0dd8d9f001205c402780330219009e1998001039a009c514403784d200140a8811100570ccc0008005012e00a61dc800101fe1b040b38269000a1b744968bf9182a31e4021829d145628c42f388ed2afe009e0d591208043192c64b401780660424b9040098666083c206829f0681001e84780018012001c09180830522001c00081672772020a003c0090002059c00280070042029c036806f00ea021454883db03e224b44958ab518ca127400b805b1662033404f86ec802f0004004802100da0014037858702ce001c03a83db1522018c042849904a6005c0234021800e0024000816704d200845248a13098607c40b94021800209a4003800902ce00842c38a9102a224b42618c1526622832010c00700ae109c00082690012059c0028979149a285c1bc84c3014607c44a481510252068442980890a92157c3d6820d28061fd414380b2800f00240008167000a001c053806d00de021454881f10042016c1f080d700910086002800700de00040368a91001202140f88167125a056c3ee8587014e0084129826504ce011c013809b00c60fa40a087a9036204ea010c009000e021403681f1000a01bc548892b156a12744998aeb0b0e029c579833100fe056402f8021028e018c03982ee8043001c0368001000a01bc548892d182a009c01f40078052001c8118009000e1f3c509400780520004134800902ce161c548803d02a224b4499893709922ed460a8aeb0f8603ac072800b0ce6001c01081ff0d4607c40498fd70ad1008601083a7000100a60028a710cfe001400487cf142d00860048021005225d45098a2711664092014c02100022a44029892c804f1b340674017800a02040384009802e034c0028117043600a40008167002e002407383e101a60014098806500aa04142a380268053000402a8017010608642da909f002e020c002811701a60024000816701ce07cc63c88e710da09a40ae80eb01ca0c640d185f1000e1774202882d11de040484e885e804f038c4a14009800a005c041800102ce))) (q (ReplayFast.packedGroup 4 0xb2003c00301062ed400f8319099a037a001c005000601bc0048003000e016c36f892b16ea003404280a90006002c03a8005000e016c36f892d182a003404281f1209e24ac55a92a316f6053403780a7000215740358167003601e403d400d8006003405f806a801b0824001800b00ea0014003805b0dbe24ac5ba8933179639144968b7b00de029c0b7819302da1bb437f87f7009207a40ce800d080e0064007860501160f14449400f8dbe24ac5ba816f18ca24b460a8265240e02c2006c0010006001c02d80050dbe24ac5ba806f02da05bc0c986ed0f96017c00e85a30192019a003c003000a01bc0048003001601d4006806b02ce0f6c003808503e21b7449689331256305406d8e45156a413c015805f0e6e003c95a801300d2314a009c0a70c0a241c002806f000215742fb92630256224c1cb8636801f000c024400d800a000c03780090006001c042828903e20004368800b00ea001403780a70dba24b4499892b182a32545ba8ab5209e4ad40c4809d0c2208ac61886050b06017c16d83c505d60c82003c003001601d4002806f014e000400486dd000e24b40358c1502ce370c06883db0e4e1cac02f809b0082011c20387370a961a8c1299009131100262ca8048800f001436e80070006002c03a806f000224d46ac908f001e) (q (ReplayFast.packedGroup 3 0x20c000829101c900060008003000e074c04180050bca34d41a940098006001c0e98167000a020c02a821900121614043800b01220002005ce4d01bd0026001808304320014004909f020900260008003010609a4002811718f221b41528911000e074c2ae85b51a6a17940b281e901da224c0a283971339001e001808304d2001c3b080050016002404380010b0a0244012400b80061d840ae8011010500263b080070006020c134800903a2009439780010da61b0407f80910d6a47ec2a887bb00661782003c761000605740418011000a000c08b808302ca07a4003886d254a09ec0e780008013000c0418005088a) (ReplayFast.packedGroup 0 0x180090246))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314365 : (runProg 6 (evenMask 217) (s2314365,get4 s2314365 0) p2314365).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h26 h28 h32 h44 h48 h58 h59 h64 h81 h82 h114
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u83 := (R u82 (R u81 (R u65 Z821 65) 81) 82)
  have u85 := (R u82 (R u81 (R u65 Z824 65) 81) 82)
  have u89 := (R u82 (R u81 (R u65 Z826 65) 81) 82)
  have u113 := (R u82 (R u81 (R u65 Z828 65) 81) 82)
  have u18 := (R u82 Z845 82)
  have u84 := (R u114 (R u82 (R u81 Z875 81) 82) 114)
  have u86 := (R u114 (R u82 (R u81 Z878 81) 82) 114)
  have u90 := (R u114 (R u82 (R u81 Z880 81) 82) 114)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314365 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3434,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R u26 Z1292 26) u28 28) u58 58),(R Z4044 u84 84),(R (R (R u26 Z1292 26) u28 28) u58 58),(R (R (R u26 Z1292 26) u28 28) u58 58)⟩,(R Z2142 u58 58),(R u114 Z2784 114)⟩,⟨⟨(R u26 Z424 26),Z3641,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u32 Z1537 32),Z4162,(R u32 Z1537 32),(R u32 Z1537 32)⟩,Z2285,Z2887⟩,⟨⟨(R Z606 u5 5),Z3811,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1772,(R u48 Z2388 48),Z3102⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3940,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u70 Z1944 70),(R Z2645 u83 83),Z3247⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),Z3508,(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,⟨(R (R Z1374 u83 83) u89 89),Z4079,(R (R Z1374 u83 83) u89 89),(R (R Z1374 u83 83) u89 89)⟩,Z2167,Z2814⟩,⟨⟨Z478,Z3674,Z478,Z478⟩,Z1572,Z2311,(R u57 Z2926 57)⟩,⟨⟨(R u6 Z650 6),Z3837,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1820 u44 44),Z2424,(R u121 Z3136 121)⟩,⟨⟨Z1013,Z3980,Z1013,Z1013⟩,(R u7 Z1977 7),(R u114 Z2675 114),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3550,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1454,Z4111,Z1454,Z1454⟩,Z2202,Z2837⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z3722,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2334,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R u7 Z688 7),Z3872,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1849,(R (R u48 Z2459 48) u64 64),(R Z3182 u64 64)⟩,⟨⟨(R u7 Z1122 7),Z4004,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u48 Z2019 48),Z2709,Z3337⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3596,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1490,Z4131,Z1490,Z1490⟩,Z2253,Z2857⟩,⟨⟨Z567,Z3764,Z567,Z567⟩,Z1730,Z2363,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u71 Z726 71),Z3899,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1905,Z2606,Z3211⟩,⟨⟨(R u32 Z1172 32),Z4022,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u57 Z2076 57),(R (R Z2751 u85 85) u113 113),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3441,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1322,Z4063,Z1322,Z1322⟩,Z2148,(R u114 Z2791 114)⟩,⟨⟨(R u26 Z431 26),Z3651,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨(R u32 Z1541 32),Z4166,(R u32 Z1541 32),(R u32 Z1541 32)⟩,Z2297,Z2899⟩,⟨⟨Z622,Z3823,Z622,Z622⟩,Z1789,Z2393,(R u57 Z3106 57)⟩,⟨⟨Z916,Z3951,Z916,Z916⟩,(R u70 Z1950 70),Z2653,Z3254⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3514,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z1425 u84 84) u90 90),Z4085,(R (R Z1425 u84 84) u90 90),(R (R Z1425 u84 84) u90 90)⟩,Z2181,Z2819⟩,⟨⟨Z486,Z3696,Z486,Z486⟩,Z1578,Z2320,(R u121 Z2930 121)⟩,⟨⟨(R u70 Z661 70),Z3854,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1825 u44 44),(R Z2430 u112 112),(R u121 Z3143 121)⟩,⟨⟨(R u6 Z1060 6),Z3986,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u71 Z1991 71),Z2681,Z3317⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3568,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1477 u89 89),Z4117,(R Z1477 u89 89),(R Z1477 u89 89)⟩,Z2211,Z2841⟩,⟨⟨Z527,Z3737,Z527,Z527⟩,(R u1 Z1649 1),Z2339,(R u121 Z3029 121)⟩,⟨⟨(R u7 Z697 7),Z3876,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1860,(R u57 Z2502 57),Z3187⟩,⟨⟨(R u7 Z1129 7),Z4008,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u48 Z2028 48),Z2721,Z3352⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3613,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u32 (R u26 Z1494 26) 32),Z4137,(R u32 (R u26 Z1494 26) 32),(R u32 (R u26 Z1494 26) 32)⟩,Z2263,Z2862⟩,⟨⟨Z575,Z3787,Z575,Z575⟩,(R (R Z1741 u66 66) u97 97),(R Z2376 u112 112),Z3084⟩,⟨⟨(R u71 Z732 71),Z3909,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u6 Z1915 6),(R Z2615 u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u32 Z1181 32),Z4028,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u57 Z2083 57),Z2756,Z3410⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3452,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1346 u28 28) u59 59),Z4068,(R (R Z1346 u28 28) u59 59),(R (R Z1346 u28 28) u59 59)⟩,Z2155,Z2806⟩,⟨⟨(R u26 Z440 26),Z3656,(R u26 Z440 26),(R u26 Z440 26)⟩,Z1546,Z2301,Z2907⟩,⟨⟨Z633,Z3827,Z633,Z633⟩,Z1799,Z2398,(R u57 Z3116 57)⟩,⟨⟨Z957,Z3961,Z957,Z957⟩,(R u7 Z1962 7),Z2657,Z3260⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3522,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1431,Z4089,Z1431,Z1431⟩,(R Z2192 u44 44),Z2824⟩,⟨⟨Z495,Z3710,Z495,Z495⟩,(R Z1585 u96 96),Z2326,(R u121 Z2937 121)⟩,⟨⟨(R u70 Z670 70),Z3861,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1833,Z2434,(R u121 Z3150 121)⟩,⟨⟨(R u6 Z1073 6),Z3992,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u71 Z1999 71),Z2690,Z3321⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3574,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1481,Z4121,Z1481,Z1481⟩,Z2217,Z2846⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3756,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u1 Z1656 1),(R u48 Z2343 48),(R u121 Z3039 121)⟩,⟨⟨(R u7 Z704 7),Z3880,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1874 u5 5),(R u114 (R u82 Z2580 82) 114),Z3200⟩,⟨⟨(R u71 Z1146 71),Z4012,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z2059 u112 112),Z2725,Z3373⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3617,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u26 Z1500 26),Z4154,(R u26 Z1500 26),(R u26 Z1500 26)⟩,(R Z2270 u112 112),Z2875⟩,⟨⟨Z579,Z3794,Z579,Z579⟩,Z1751,Z2380,Z3091⟩,⟨⟨(R u48 Z746 48),Z3919,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u6 Z1923 6),(R Z2620 u59 59),(R Z3237 u59 59)⟩,⟨⟨(R u57 (R u26 Z1220 26) 57),(R Z4033 u84 84),(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩,(R u121 Z2102 121),Z2767,Z3417⟩⟩⟩,⟨⟨⟨⟨Z161,Z3498,Z161,Z161⟩,⟨(R (R Z1369 u83 83) u89 89),Z4074,(R (R Z1369 u83 83) u89 89),(R (R Z1369 u83 83) u89 89)⟩,Z2163,Z2810⟩,⟨⟨(R (R (R Z471 u66 66) u73 73) u90 90),Z3663,(R (R (R Z471 u66 66) u73 73) u90 90),(R (R (R Z471 u66 66) u73 73) u90 90)⟩,Z1552,Z2305,Z2911⟩,⟨⟨(R u6 Z642 6),Z3831,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1805,Z2419,(R u57 Z3123 57)⟩,⟨⟨(R (R Z975 u18 18) u28 28),Z3973,(R (R Z975 u18 18) u28 28),(R (R Z975 u18 18) u28 28)⟩,(R u7 Z1971 7),Z2667,Z3291⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),Z3530,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86)⟩,⟨Z1449,Z4107,Z1449,Z1449⟩,(R Z2196 u59 59),Z2833⟩,⟨⟨Z507,Z3716,Z507,Z507⟩,(R u32 Z1601 32),(R u48 Z2330 48),(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R u70 Z677 70),Z3865,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1845,(R u48 Z2450 48),Z3178⟩,⟨⟨(R u7 Z1113 7),Z3996,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u71 Z2004 71),Z2702,Z3328⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3579,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨(R u32 Z1485 32),Z4127,(R u32 Z1485 32),(R u32 Z1485 32)⟩,Z2221,Z2853⟩,⟨⟨Z557,Z3760,Z557,Z557⟩,Z1698,Z2354,Z3052⟩,⟨⟨(R u71 Z717 71),Z3884,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1892,(R u114 (R u82 Z2587 82) 114),Z3206⟩,⟨⟨(R u32 Z1165 32),Z4017,(R u32 Z1165 32),(R u32 Z1165 32)⟩,(R u57 Z2067 57),(R Z2747 u113 113),Z3380⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3632,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R (R (R Z1533 u86 86) u90 90) u96 96),Z4158,(R (R (R Z1533 u86 86) u90 90) u96 96),(R (R (R Z1533 u86 86) u90 90) u96 96)⟩,(R Z2275 u112 112),(R Z2883 u64 64)⟩,⟨⟨Z599,Z3805,Z599,Z599⟩,Z1760,(R u48 Z2384 48),Z3098⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3931,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u70 Z1935 70),(R Z2641 u113 113),Z3243⟩,⟨⟨(R u57 Z1232 57),(R Z4038 u84 84),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z2135,(R Z2779 u50 50),Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3436,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R u26 (R Z1293 u18 18) 26) u28 28) u58 58),(R Z4045 u84 84),(R (R (R u26 (R Z1293 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1293 u18 18) 26) u28 28) u58 58)⟩,(R (R Z2143 u44 44) u58 58),(R u114 Z2785 114)⟩,⟨⟨Z425,Z3642,Z425,Z425⟩,⟨(R u32 Z1538 32),Z4163,(R u32 Z1538 32),(R u32 Z1538 32)⟩,Z2289,Z2888⟩,⟨⟨Z609,Z3816,Z609,Z609⟩,Z1777,(R u48 Z2389 48),Z3103⟩,⟨⟨Z903,Z3943,Z903,Z903⟩,(R u70 Z1946 70),(R (R Z2646 u83 83) u113 113),Z3251⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),Z3509,(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,⟨Z1411,Z4080,Z1411,Z1411⟩,Z2168,Z2815⟩,⟨⟨Z480,Z3686,Z480,Z480⟩,Z1573,Z2313,(R u57 Z2927 57)⟩,⟨⟨(R u6 Z651 6),Z3839,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1821 u44 44),Z2425,(R u121 Z3137 121)⟩,⟨⟨Z1019,(R Z3981 u84 84),Z1019,Z1019⟩,(R u7 Z1978 7),(R u114 Z2676 114),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3563,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1457,Z4112,Z1457,Z1457⟩,Z2206,Z2838⟩,⟨⟨(R (R Z524 u67 67) u73 73),Z3724,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2335,(R u121 Z3026 121)⟩,⟨⟨(R u7 Z691 7),Z3873,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1850,(R (R u48 (R Z2460 u44 44) 48) u64 64),(R Z3183 u58 58)⟩,⟨⟨(R u7 Z1124 7),Z4005,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u48 Z2022 48),Z2710,Z3339⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3606,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1491,Z4134,Z1491,Z1491⟩,Z2257,Z2858⟩,⟨⟨Z569,Z3769,Z569,Z569⟩,(R u114 Z1731 114),Z2365,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨(R u71 Z727 71),Z3900,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u6 Z1909 6),Z2607,Z3226⟩,⟨⟨(R u32 Z1174 32),Z4023,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u57 Z2078 57),(R (R Z2752 u85 85) u113 113),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3443,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1339,Z4065,Z1339,Z1339⟩,Z2150,Z2793⟩,⟨⟨(R u26 Z433 26),Z3652,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u32 Z1543 32),Z4167,(R u32 Z1543 32),(R u32 Z1543 32)⟩,Z2298,Z2902⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3824,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,(R (R Z1794 u67 67) u97 97),Z2394,(R u57 Z3110 57)⟩,⟨⟨(R Z919 u17 17),Z3955,(R Z919 u17 17),(R Z919 u17 17)⟩,(R u70 Z1951 70),Z2654,Z3257⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3515,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R (R (R Z1427 u84 84) u90 90) u96 96),Z4086,(R (R (R Z1427 u84 84) u90 90) u96 96),(R (R (R Z1427 u84 84) u90 90) u96 96)⟩,Z2185,Z2820⟩,⟨⟨Z487,Z3701,Z487,Z487⟩,Z1579,Z2323,(R u121 Z2931 121)⟩,⟨⟨(R u70 Z664 70),Z3858,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1827,(R Z2431 u112 112),(R u121 Z3144 121)⟩,⟨⟨(R u6 Z1065 6),Z3987,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u71 Z1993 71),(R u114 Z2684 114),Z3318⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3569,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1478 u85 85),Z4118,(R Z1478 u85 85),(R Z1478 u85 85)⟩,Z2214,Z2843⟩,⟨⟨Z528,Z3739,Z528,Z528⟩,(R u1 Z1650 1),(R u48 Z2340 48),(R u121 Z3036 121)⟩,⟨⟨(R u7 Z700 7),Z3877,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1864,(R u57 Z2505 57),Z3197⟩,⟨⟨(R u7 Z1130 7),Z4009,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z2034,Z2722,Z3353⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3614,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u32 Z1496 32),Z4138,(R u32 Z1496 32),(R u32 Z1496 32)⟩,Z2264,Z2863⟩,⟨⟨Z576,Z3789,Z576,Z576⟩,Z1746,(R Z2377 u112 112),Z3085⟩,⟨⟨Z735,Z3911,Z735,Z735⟩,(R u6 Z1918 6),(R Z2616 u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z1186,Z4029,Z1186,Z1186⟩,Z2086,Z2757,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3454,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1347 u28 28) u59 59),Z4071,(R (R Z1347 u28 28) u59 59),(R (R Z1347 u28 28) u59 59)⟩,Z2157,Z2807⟩,⟨⟨Z443,Z3658,Z443,Z443⟩,Z1547,Z2302,Z2908⟩,⟨⟨(R u6 Z635 6),Z3828,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1800,Z2399,(R u57 Z3117 57)⟩,⟨⟨Z958,Z3967,Z958,Z958⟩,(R u7 Z1965 7),Z2664,Z3261⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3524,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1433,Z4102,Z1433,Z1433⟩,(R (R Z2193 u44 44) u59 59),Z2829⟩,⟨⟨Z496,Z3712,Z496,Z496⟩,(R u32 Z1589 32),Z2327,(R u121 Z2940 121)⟩,⟨⟨(R u70 Z673 70),Z3862,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1834,(R u48 Z2437 48),Z3155⟩,⟨⟨(R u6 Z1077 6),Z3993,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u71 Z2000 71),(R Z2698 u84 84),Z3323⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3575,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u32 (R u26 Z1482 26) 32),Z4122,(R u32 (R u26 Z1482 26) 32),(R u32 (R u26 Z1482 26) 32)⟩,Z2218,Z2847⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3757,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u1 Z1659 1),(R u48 Z2345 48),(R u121 Z3040 121)⟩,⟨⟨(R u7 Z706 7),Z3881,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1875 u5 5),(R u114 (R u82 Z2582 82) 114),Z3203⟩,⟨⟨(R u71 Z1156 71),Z4013,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z2061 u112 112),Z2726,Z3375⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3618,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1517,Z4155,Z1517,Z1517⟩,(R Z2271 u112 112),Z2878⟩,⟨⟨Z580,Z3799,Z580,Z580⟩,Z1752,(R Z2381 u112 112),Z3095⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3921,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u6 Z1924 6),Z2625,Z3239⟩,⟨⟨(R u57 (R u26 Z1223 26) 57),(R Z4034 u84 84),(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,(R (R Z2112 u73 73) u97 97),Z2768,Z3422⟩⟩⟩,⟨⟨⟨⟨Z162,Z3500,Z162,Z162⟩,⟨(R (R Z1370 u83 83) u89 89),Z4075,(R (R Z1370 u83 83) u89 89),(R (R Z1370 u83 83) u89 89)⟩,Z2164,Z2811⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z3665,(R (R (R Z472 u66 66) u73 73) u90 90),(R (R (R Z472 u66 66) u73 73) u90 90)⟩,Z1553,Z2306,(R u57 Z2923 57)⟩,⟨⟨(R u6 Z644 6),Z3832,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1806,Z2420,(R u57 Z3124 57)⟩,⟨⟨(R Z976 u28 28),Z3975,(R Z976 u28 28),(R Z976 u28 28)⟩,(R u7 Z1973 7),(R Z2671 u50 50),Z3292⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3531,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1450,Z4108,Z1450,Z1450⟩,Z2197,Z2834⟩,⟨⟨Z510,Z3718,Z510,Z510⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u48 Z2331 48),(R u121 Z2975 121)⟩,⟨⟨(R u70 Z679 70),Z3866,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1846,(R (R u48 (R Z2456 u44 44) 48) u64 64),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u7 Z1116 7),Z3997,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z2011,Z2703,Z3331⟩⟩,⟨⟨⟨Z315,Z3589,Z315,Z315⟩,⟨(R u26 Z1486 26),Z4128,(R u26 Z1486 26),(R u26 Z1486 26)⟩,Z2222,Z2854⟩,⟨⟨Z561,Z3761,Z561,Z561⟩,Z1704,Z2360,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z720 71),Z3885,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1900 u69 69) u97 97),(R u114 (R Z2588 u113 113) 114),Z3207⟩,⟨⟨Z1167,Z4018,Z1167,Z1167⟩,(R u57 Z2070 57),(R (R Z2748 u85 85) u113 113),Z3382⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3633,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1534,Z4159,Z1534,Z1534⟩,Z2276,(R Z2884 u64 64)⟩,⟨⟨(R Z601 u5 5),Z3806,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1763,(R u48 Z2385 48),Z3099⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3933,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u70 Z1938 70),(R (R Z2642 u83 83) u113 113),Z3244⟩,⟨⟨(R u57 Z1235 57),(R Z4039 u84 84),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R (R Z2138 u44 44) u58 58),(R u114 Z2780 114),Z3430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3437,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u26 (R Z1294 u18 18) 26) u58 58),(R Z4046 u84 84),(R (R u26 (R Z1294 u18 18) 26) u58 58),(R (R u26 (R Z1294 u18 18) 26) u58 58)⟩,Z2144,Z2787⟩,⟨⟨(R u26 Z427 26),Z3644,(R u26 Z427 26),(R u26 Z427 26)⟩,⟨(R u32 Z1539 32),Z4164,(R u32 Z1539 32),(R u32 Z1539 32)⟩,Z2291,Z2890⟩,⟨⟨Z610,Z3817,Z610,Z610⟩,Z1778,(R u48 Z2390 48),Z3104⟩,⟨⟨Z905,(R Z3945 u84 84),Z905,Z905⟩,(R u70 Z1947 70),Z2647,Z3252⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3510,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R (R Z1422 u84 84) u90 90) u96 96),Z4081,(R (R (R Z1422 u84 84) u90 90) u96 96),(R (R (R Z1422 u84 84) u90 90) u96 96)⟩,Z2169,Z2817⟩,⟨⟨Z481,Z3689,Z481,Z481⟩,Z1575,Z2315,(R u57 Z2928 57)⟩,⟨⟨(R u6 Z653 6),Z3840,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1823 u44 44),Z2427,(R u121 Z3138 121)⟩,⟨⟨(R (R Z1025 u5 5) u17 17),(R Z3982 u84 84),(R (R Z1025 u5 5) u17 17),(R (R Z1025 u5 5) u17 17)⟩,Z1979,Z2678,(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3564,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z1475 u85 85) u89 89),Z4113,(R (R Z1475 u85 85) u89 89),(R (R Z1475 u85 85) u89 89)⟩,Z2207,Z2839⟩,⟨⟨(R Z525 u67 67),Z3733,(R Z525 u67 67),(R Z525 u67 67)⟩,(R u1 Z1644 1),Z2336,(R u121 Z3027 121)⟩,⟨⟨(R u7 Z694 7),Z3874,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1851,(R (R u48 (R Z2461 u44 44) 48) u64 64),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u7 Z1126 7),Z4006,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z2023,Z2712,Z3341⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3610,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u32 (R u26 Z1492 26) 32),Z4135,(R u32 (R u26 Z1492 26) 32),(R u32 (R u26 Z1492 26) 32)⟩,Z2258,Z2859⟩,⟨⟨Z572,Z3784,Z572,Z572⟩,(R u114 Z1733 114),Z2372,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z729 71),Z3903,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u6 Z1912 6),Z2610,Z3231⟩,⟨⟨Z1176,Z4026,Z1176,Z1176⟩,(R u57 Z2080 57),Z2753,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3445,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z1344 u28 28) u59 59),Z4066,(R (R Z1344 u28 28) u59 59),(R (R Z1344 u28 28) u59 59)⟩,Z2152,(R u114 Z2796 114)⟩,⟨⟨Z434,Z3653,Z434,Z434⟩,(R u32 Z1544 32),Z2299,Z2903⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3825,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,(R (R Z1795 u67 67) u97 97),Z2395,(R u57 Z3111 57)⟩,⟨⟨(R Z921 u17 17),Z3957,(R Z921 u17 17),(R Z921 u17 17)⟩,Z1952,Z2655,Z3258⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3517,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1428,Z4087,Z1428,Z1428⟩,Z2188,Z2821⟩,⟨⟨Z490,Z3707,Z490,Z490⟩,(R Z1581 u96 96),Z2324,(R u121 Z2933 121)⟩,⟨⟨(R u70 Z667 70),Z3859,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1828,(R Z2432 u112 112),(R u121 Z3148 121)⟩,⟨⟨(R u6 Z1067 6),Z3988,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u71 Z1994 71),(R u114 Z2685 114),Z3319⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3570,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R (R Z1479 u85 85) u89 89),Z4119,(R (R Z1479 u85 85) u89 89),(R (R Z1479 u85 85) u89 89)⟩,Z2215,Z2844⟩,⟨⟨Z532,Z3742,Z532,Z532⟩,(R u1 Z1653 1),(R u48 Z2341 48),(R u121 Z3037 121)⟩,⟨⟨(R u7 Z701 7),Z3878,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1866,(R (R Z2511 u17 17) u50 50),Z3198⟩,⟨⟨Z1132,Z4010,Z1132,Z1132⟩,Z2038,Z2723,Z3359⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3615,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u32 Z1497 32),Z4139,(R u32 Z1497 32),(R u32 Z1497 32)⟩,Z2265,Z2866⟩,⟨⟨Z577,Z3791,Z577,Z577⟩,Z1748,(R Z2378 u112 112),Z3086⟩,⟨⟨Z739,Z3915,Z739,Z739⟩,(R u6 Z1920 6),(R Z2618 u59 59),(R Z3235 u64 64)⟩,⟨⟨(R (R (R Z1210 u84 84) u86 86) u96 96),Z4030,(R (R (R Z1210 u84 84) u86 86) u96 96),(R (R (R Z1210 u84 84) u86 86) u96 96)⟩,(R u121 Z2093 121),Z2761,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3458,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1348 u59 59),Z4072,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2158,Z2808⟩,⟨⟨Z460,Z3660,Z460,Z460⟩,Z1549,Z2303,Z2909⟩,⟨⟨(R u6 Z638 6),Z3829,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1802,Z2401,(R u57 Z3118 57)⟩,⟨⟨(R (R Z972 u18 18) u28 28),Z3969,(R (R Z972 u18 18) u28 28),(R (R Z972 u18 18) u28 28)⟩,(R u7 Z1967 7),Z2665,Z3262⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3527,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1434,Z4103,Z1434,Z1434⟩,(R (R Z2194 u44 44) u59 59),Z2830⟩,⟨⟨Z500,Z3713,Z500,Z500⟩,(R u32 Z1590 32),Z2328,(R u121 (R (R Z2945 u89 89) u113 113) 121)⟩,⟨⟨(R u70 Z674 70),Z3863,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1836,(R u48 Z2439 48),Z3158⟩,⟨⟨(R Z1079 u18 18),Z3994,(R Z1079 u18 18),(R Z1079 u18 18)⟩,(R u71 Z2002 71),Z2700,Z3325⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3577,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u32 Z1483 32),Z4123,(R u32 Z1483 32),(R u32 Z1483 32)⟩,Z2219,Z2849⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3758,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1693,Z2346,(R u121 Z3041 121)⟩,⟨⟨Z709,Z3882,Z709,Z709⟩,Z1880,(R u114 (R u82 Z2583 82) 114),Z3204⟩,⟨⟨(R (R Z1158 u83 83) u85 85),Z4014,(R (R Z1158 u83 83) u85 85),(R (R Z1158 u83 83) u85 85)⟩,(R Z2062 u112 112),Z2728,Z3376⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3619,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R (R (R Z1528 u86 86) u90 90) u96 96),Z4156,(R (R (R Z1528 u86 86) u90 90) u96 96),(R (R (R Z1528 u86 86) u90 90) u96 96)⟩,(R Z2272 u112 112),(R Z2880 u64 64)⟩,⟨⟨Z590,Z3801,Z590,Z590⟩,Z1754,Z2382,Z3096⟩,⟨⟨(R u32 Z751 32),Z3927,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u6 Z1925 6),Z2626,Z3240⟩,⟨⟨(R u57 (R u26 Z1226 26) 57),(R Z4036 u84 84),(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,Z2117,(R Z2776 u50 50),Z3424⟩⟩⟩,⟨⟨⟨⟨Z163,Z3501,Z163,Z163⟩,⟨(R Z1371 u89 89),Z4076,(R Z1371 u89 89),(R Z1371 u89 89)⟩,Z2165,Z2812⟩,⟨⟨Z474,Z3666,Z474,Z474⟩,Z1560,Z2307,(R u57 Z2924 57)⟩,⟨⟨(R u6 Z647 6),Z3833,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1811,Z2421,Z3129⟩,⟨⟨(R (R Z977 u18 18) u28 28),Z3977,(R (R Z977 u18 18) u28 28),(R (R Z977 u18 18) u28 28)⟩,(R u7 Z1974 7),(R Z2673 u50 50),Z3295⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3539,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1451,Z4109,Z1451,Z1451⟩,Z2198,Z2835⟩,⟨⟨Z519,Z3719,Z519,Z519⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u48 Z2332 48),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z682,Z3867,Z682,Z682⟩,Z1847,(R u48 (R Z2457 u44 44) 48),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u7 Z1118 7),Z3998,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u48 Z2013 48),Z2704,Z3333⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3591,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u26 Z1487 26),Z4129,(R u26 Z1487 26),(R u26 Z1487 26)⟩,Z2251,Z2855⟩,⟨⟨Z563,Z3762,Z563,Z563⟩,(R Z1716 u50 50),Z2361,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z721 71),Z3886,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1901 u69 69) u97 97),Z2594,Z3209⟩,⟨⟨(R u32 Z1168 32),Z4020,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u57 Z2072 57),(R (R Z2749 u85 85) u113 113),Z3384⟩⟩,⟨⟨⟨Z391,Z3635,Z391,Z391⟩,⟨(R u32 Z1535 32),Z4160,(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2277,(R Z2885 u64 64)⟩,⟨⟨(R Z602 u5 5),Z3808,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1768,(R u48 Z2386 48),Z3100⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3935,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u70 Z1940 70),(R (R Z2643 u83 83) u113 113),Z3245⟩,⟨⟨(R u26 Z1275 26),(R Z4042 u84 84),(R u26 Z1275 26),(R u26 Z1275 26)⟩,(R (R Z2140 u44 44) u58 58),Z2781,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3439,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R (R (R u26 (R Z1295 u18 18) 26) u28 28) u58 58),(R Z4047 u84 84),(R (R (R u26 (R Z1295 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1295 u18 18) 26) u28 28) u58 58)⟩,Z2147,(R u114 Z2790 114)⟩,⟨⟨Z428,Z3645,Z428,Z428⟩,⟨(R u32 Z1540 32),Z4165,(R u32 Z1540 32),(R u32 Z1540 32)⟩,Z2294,Z2896⟩,⟨⟨Z616,Z3820,Z616,Z616⟩,Z1780,(R u48 Z2392 48),Z3105⟩,⟨⟨Z907,Z3949,Z907,Z907⟩,(R u70 Z1949 70),Z2652,Z3253⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3512,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R (R (R Z1423 u84 84) u90 90) u96 96),Z4084,(R (R (R Z1423 u84 84) u90 90) u96 96),(R (R (R Z1423 u84 84) u90 90) u96 96)⟩,Z2170,Z2818⟩,⟨⟨Z484,Z3690,Z484,Z484⟩,Z1576,Z2317,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z656,Z3841,Z656,Z656⟩,(R Z1824 u44 44),(R Z2429 u112 112),(R u121 Z3142 121)⟩,⟨⟨(R (R Z1027 u5 5) u17 17),Z3985,(R (R Z1027 u5 5) u17 17),(R (R Z1027 u5 5) u17 17)⟩,(R u71 Z1988 71),Z2679,(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3566,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R (R Z1476 u85 85) u89 89),Z4114,(R (R Z1476 u85 85) u89 89),(R (R Z1476 u85 85) u89 89)⟩,Z2209,Z2840⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z3735,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,(R u1 Z1647 1),Z2337,(R u121 Z3028 121)⟩,⟨⟨(R u7 Z695 7),Z3875,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1852,(R u57 Z2499 57),Z3186⟩,⟨⟨(R u7 Z1127 7),Z4007,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u48 Z2025 48),Z2713,Z3351⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3611,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u32 (R u26 Z1493 26) 32),Z4136,(R u32 (R u26 Z1493 26) 32),(R u32 (R u26 Z1493 26) 32)⟩,Z2259,Z2860⟩,⟨⟨Z574,Z3786,Z574,Z574⟩,(R u114 Z1736 114),Z2374,Z3083⟩,⟨⟨(R u71 Z730 71),(R Z3905 u84 84),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u6 Z1914 6),Z2613,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u32 Z1178 32),Z4027,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u57 Z2081 57),Z2755,Z3405⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3446,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1345 u28 28) u59 59),Z4067,(R (R Z1345 u28 28) u59 59),(R (R Z1345 u28 28) u59 59)⟩,Z2154,(R Z2803 u86 86)⟩,⟨⟨(R u26 Z437 26),Z3654,(R u26 Z437 26),(R u26 Z437 26)⟩,Z1545,Z2300,Z2906⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z3826,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,(R (R Z1798 u67 67) u97 97),Z2396,(R u57 Z3112 57)⟩,⟨⟨(R Z924 u17 17),Z3959,(R Z924 u17 17),(R Z924 u17 17)⟩,Z1958,Z2656,Z3259⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3521,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1429,Z4088,Z1429,Z1429⟩,(R (R Z2191 u44 44) u59 59),Z2823⟩,⟨⟨Z493,Z3708,Z493,Z493⟩,(R Z1584 u96 96),Z2325,(R u121 Z2935 121)⟩,⟨⟨(R u70 Z668 70),Z3860,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1830,(R Z2433 u112 112),(R u121 Z3149 121)⟩,⟨⟨(R u6 Z1071 6),Z3991,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u71 Z1997 71),(R u114 Z2687 114),Z3320⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3572,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R (R Z1480 u85 85) u89 89),Z4120,(R (R Z1480 u85 85) u89 89),(R (R Z1480 u85 85) u89 89)⟩,Z2216,Z2845⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3749,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u1 Z1655 1),(R u48 Z2342 48),(R u121 Z3038 121)⟩,⟨⟨(R u7 Z703 7),Z3879,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1869,(R u114 Z2579 114),Z3199⟩,⟨⟨(R u71 Z1144 71),Z4011,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z2040,Z2724,Z3372⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3616,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u26 Z1499 26),Z4153,(R u26 Z1499 26),(R u26 Z1499 26)⟩,Z2269,Z2869⟩,⟨⟨Z578,Z3792,Z578,Z578⟩,Z1749,(R Z2379 u112 112),Z3087⟩,⟨⟨(R u32 Z745 32),Z3917,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u6 Z1921 6),(R Z2619 u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R (R Z1215 u84 84) u86 86) u96 96),Z4031,(R (R (R Z1215 u84 84) u86 86) u96 96),(R (R (R Z1215 u84 84) u86 86) u96 96)⟩,(R u121 Z2096 121),Z2762,Z3415⟩⟩⟩,⟨⟨⟨⟨Z141,Z3462,Z141,Z141⟩,⟨Z1354,Z4073,Z1354,Z1354⟩,Z2161,Z2809⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),Z3661,(R (R (R Z468 u66 66) u73 73) u90 90),(R (R (R Z468 u66 66) u73 73) u90 90)⟩,Z1550,Z2304,Z2910⟩,⟨⟨(R u6 Z641 6),Z3830,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1803,Z2408,(R u57 Z3122 57)⟩,⟨⟨(R (R Z973 u18 18) u28 28),Z3971,(R (R Z973 u18 18) u28 28),(R (R Z973 u18 18) u28 28)⟩,(R u7 Z1968 7),Z2666,Z3263⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3528,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1442,Z4104,Z1442,Z1442⟩,(R (R Z2195 u44 44) u59 59),Z2832⟩,⟨⟨Z506,Z3715,Z506,Z506⟩,(R u32 Z1595 32),Z2329,(R u121 Z2973 121)⟩,⟨⟨(R u70 Z676 70),Z3864,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1842,(R u48 Z2444 48),Z3166⟩,⟨⟨Z1110,Z3995,Z1110,Z1110⟩,(R u71 Z2003 71),Z2701,Z3327⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3578,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u32 Z1484 32),Z4126,(R u32 Z1484 32),(R u32 Z1484 32)⟩,Z2220,Z2850⟩,⟨⟨Z556,Z3759,Z556,Z556⟩,Z1695,Z2348,Z3050⟩,⟨⟨(R u71 Z714 71),Z3883,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1886,(R u114 (R u82 Z2586 82) 114),Z3205⟩,⟨⟨Z1163,(R Z4015 u84 84),Z1163,Z1163⟩,Z2064,Z2729,Z3378⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3620,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R (R (R Z1529 u86 86) u90 90) u96 96),Z4157,(R (R (R Z1529 u86 86) u90 90) u96 96),(R (R (R Z1529 u86 86) u90 90) u96 96)⟩,(R Z2274 u112 112),(R Z2881 u64 64)⟩,⟨⟨Z596,Z3803,Z596,Z596⟩,Z1757,(R u48 Z2383 48),Z3097⟩,⟨⟨(R u48 Z752 48),Z3929,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1926,Z2637,Z3242⟩,⟨⟨(R u57 Z1229 57),(R Z4037 u84 84),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z2124,(R Z2778 u50 50),Z3425⟩⟩⟩,⟨⟨⟨⟨Z164,Z3505,Z164,Z164⟩,⟨(R (R Z1372 u83 83) u89 89),Z4078,(R (R Z1372 u83 83) u89 89),(R (R Z1372 u83 83) u89 89)⟩,Z2166,Z2813⟩,⟨⟨Z477,Z3670,Z477,Z477⟩,Z1571,Z2309,(R u57 Z2925 57)⟩,⟨⟨(R u6 Z648 6),Z3835,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1812,Z2422,(R u121 Z3132 121)⟩,⟨⟨Z1008,Z3979,Z1008,Z1008⟩,(R u7 Z1976 7),(R u114 Z2674 114),Z3301⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3545,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1453,Z4110,Z1453,Z1453⟩,Z2201,Z2836⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3721,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,(R (R u32 Z1611 32) u64 64),(R u48 Z2333 48),(R u121 Z2978 121)⟩,⟨⟨Z686,Z3868,Z686,Z686⟩,Z1848,(R (R u48 (R Z2458 u44 44) 48) u64 64),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u7 Z1120 7),Z4003,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u48 Z2016 48),Z2706,Z3335⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3593,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u26 Z1488 26),Z4130,(R u26 Z1488 26),(R u26 Z1488 26)⟩,Z2252,Z2856⟩,⟨⟨Z565,Z3763,Z565,Z565⟩,(R Z1718 u50 50),Z2362,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z723 71),Z3895,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1904 u69 69) u97 97),Z2598,Z3210⟩,⟨⟨Z1170,Z4021,Z1170,Z1170⟩,(R u57 Z2074 57),(R Z2750 u85 85),Z3385⟩⟩,⟨⟨⟨Z421,Z3639,Z421,Z421⟩,⟨(R u32 Z1536 32),Z4161,(R u32 Z1536 32),(R u32 Z1536 32)⟩,Z2278,Z2886⟩,⟨⟨(R Z604 u5 5),Z3810,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1769,(R u48 Z2387 48),Z3101⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3937,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u70 Z1941 70),(R (R Z2644 u83 83) u113 113),Z3246⟩,⟨⟨(R (R (R u26 (R Z1291 u18 18) 26) u28 28) u58 58),(R Z4043 u84 84),(R (R (R u26 (R Z1291 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1291 u18 18) 26) u28 28) u58 58)⟩,(R (R Z2141 u44 44) u58 58),Z2782,Z3433⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314365 ok2314365)
