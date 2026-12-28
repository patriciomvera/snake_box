import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2300350 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3391851) (lf 286727) (lf 286727)) (lf 129205167038635) (lf 16040845519) (lf 69826438324303)) (node (node (lf 1433759) (lf 16644087928) (lf 1433759) (lf 1433759)) (lf 1387141674337337364) (lf 999917328870719638) (lf 1153058410180837560)) (node (node (lf 18143619768329) (lf 139648178307096) (lf 18143619768329) (lf 18143619768329)) (lf 12819341473) (lf 53332690034719) (lf 3162371)) (node (lf 12819095707) (lf 12101532526851584983048) (lf 134156257886372) (lf 3375413))) (node (node (node (lf 73733) (lf 3252619) (lf 73733) (lf 73733)) (lf 7315365933) (lf 132505178579145) (lf 140203773485231)) (node (node (lf 5570207763) (lf 14630469639) (lf 5570207763) (lf 5570207763)) (lf 34638710399003) (lf 136903762026649) (lf 141304224719037)) (node (node (lf 50031738724379) (lf 131954818023496) (lf 50031738724379) (lf 50031738724379)) (lf 4765294659) (lf 123710025195727) (lf 3178765)) (node (lf 10805813401) (lf 58829979639883) (lf 58830516477995) (lf 3195197))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (lf 4228243499) (lf 14430150867) (lf 132507191877809)) (node (node (lf 1946361877) (lf 12482723857) (lf 1946361877) (lf 1946361877)) (lf 8389107771) (lf 12765570287405265141786) (lf 141304358985967)) (node (node (lf 837756402579759250) (lf 136353804124246) (lf 837756402579759250) (lf 837756402579759250)) (lf 46734412161093) (lf 8265145767599913156766) (lf 3227925)) (node (lf 1351717) (lf 1053962173398212802) (lf 1941613) (lf 3457353))) (node (node (node (lf 1679517) (lf 12483338298) (lf 1679517) (lf 1679517)) (lf 8781505959783715651750) (lf 1098995421161226388) (lf 16712114389)) (node (node (lf 47830836387863) (lf 16643981329) (lf 47830836387863) (lf 47830836387863)) (lf 8523341883) (lf 6107602973) (lf 141304358969585)) (node (node (lf 846764701413228692) (lf 138554169589866) (lf 846764701413228692) (lf 846764701413228692)) (lf 12027664488512300269574) (lf 1153045214564909264) (lf 3178789)) (node (lf 12416589989) (lf 5436465223) (lf 139104127639757) (lf 3539287)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167022243) (lf 62128917192783) (lf 16175194347)) (node (node (lf 1187857) (lf 17046741118) (lf 1187857) (lf 1187857)) (lf 170428060712982) (lf 119311441764505) (lf 16980598971)) (node (node (lf 10330428896601853558792) (lf 119859250413626) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12685090993) (lf 69825498701903) (lf 3227907)) (node (lf 14966841503) (lf 119310502125765) (lf 15973531814) (lf 3522869))) (node (node (node (lf 1122437) (lf 3449251) (lf 1122437) (lf 1122437)) (lf 15906218155) (lf 8855378520966094717072) (lf 1974385)) (node (node (lf 10109185061857406386195) (lf 15704342535) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 1414164371814563866) (lf 136903761928345) (lf 1153060609606975676)) (node (node (lf 10404368998033204142098) (lf 117661971955796) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 6644359235) (lf 140202833862871) (lf 3293453)) (node (lf 8264866511433774596240) (lf 120410416455883) (lf 13355929156955920744490) (lf 3277119))) (node (node (node (lf 7379382255801213173892) (lf 3441023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449600047) (lf 14698602707) (lf 1085498367919390896)) (node (node (lf 86321931657363) (lf 14227767313) (lf 86321931657363) (lf 86321931657363)) (lf 11658900734477227884572) (lf 1126021967331868874) (lf 140204578824415)) (node (node (lf 4093878299) (lf 128657491050586) (lf 4093878299) (lf 4093878299)) (lf 13758931139) (lf 9371950412022486253726) (lf 3375385)) (node (lf 1417381) (lf 663629) (lf 68726792478797) (lf 3178833))) (node (node (node (lf 385041) (lf 14228168788) (lf 385041) (lf 385041)) (lf 1369155862660481040) (lf 52232641372183) (lf 2039929)) (node (node (lf 84023517438318590189256710) (lf 17046683665) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8523341855) (lf 8389402709) (lf 17249067249)) (node (node (lf 6375612447) (lf 139654083887216) (lf 6375612447) (lf 6375612447)) (lf 14430052551) (lf 9445746397715736690848) (lf 3211559)) (node (lf 101166211170440) (lf 6375989319) (lf 16175177901) (lf 3342685)))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (lf 3020251173) (lf 101553310987325458780586000) (lf 16175194319)) (node (node (lf 663569) (lf 10201653272) (lf 663569) (lf 663569)) (lf 991289) (lf 136903762043081) (lf 16846250203)) (node (node (lf 101715094462613) (lf 136351925076026) (lf 101715094462613) (lf 101715094462613)) (lf 17248526497) (lf 52232909938719) (lf 3416479)) (node (lf 53328528777241) (lf 119310502125705) (lf 66528037642313) (lf 3473719))) (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (lf 15906218149) (lf 6107603027) (lf 13577312605488510992432)) (node (node (lf 10403111059) (lf 16643981319) (lf 10403111059) (lf 10403111059)) (lf 1126004373065261226) (lf 9150593986187843141784) (lf 2089087)) (node (node (lf 120407194837147) (lf 131955623329876) (lf 120407194837147) (lf 120407194837147)) (lf 13624713411) (lf 122610245099727) (lf 3244303)) (node (lf 6644080675) (lf 129207314784459) (lf 131407546245291) (lf 3424579))) (node (node (node (lf 9887797121271134814212) (lf 1089543) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819243183) (lf 14698569875) (lf 811091)) (node (node (lf 702645114753925252) (lf 14630469649) (lf 702645114753925252) (lf 702645114753925252)) (lf 139100906021037) (lf 1126020317460381850) (lf 1153061709118554302)) (node (node (lf 237589) (lf 139652607492186) (lf 237589) (lf 237589)) (lf 14295867589) (lf 123710025179345) (lf 3195163)) (node (lf 1433767) (lf 14027432139) (lf 13429734148749316948012) (lf 3391829))) (node (node (node (lf 647215) (lf 14630821978) (lf 647215) (lf 647215)) (lf 1450157) (lf 1540282755446259734) (lf 206716307046456)) (node (node (lf 118208171532435) (lf 116558433779736) (lf 118208171532435) (lf 118208171532435)) (lf 17114325179) (lf 8389304397) (lf 141304224686305)) (node (lf 4228112407) (lf 7896134315035445444742) (lf 1594332548849745954) (lf 3195179)) (node (lf 32438747504683) (lf 14027448519) (lf 16980484269) (lf 3342687)))) (node (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (lf 4094042157) (lf 123709085573321) (lf 17114718443)) (node (node (lf 1712273) (lf 14227767303) (lf 1712273) (lf 1712273)) (lf 2039993) (lf 136904298930389) (lf 2072701)) (node (node (lf 7969822190145161576596) (lf 117661166649416) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1153025970829459616) (lf 69825364418591) (lf 3383707)) (node (lf 123705863954589) (lf 972891882211819656) (lf 61030211084387) (lf 3391803))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (lf 3288719399) (lf 5839151171) (lf 13577312604388730732592)) (node (node (lf 1220629) (lf 17046683655) (lf 1220629) (lf 1220629)) (lf 1126004372998013082) (lf 6376087627) (lf 210015244501054)) (node (node (lf 102815008776339) (lf 119861129461846) (lf 102815008776339) (lf 102815008776339)) (lf 14161633475) (lf 140202699612319) (lf 3391763)) (node (lf 11208532131) (lf 129207314768067) (lf 1126030764565946538) (lf 3162439))) (node (node (node (lf 1286277) (lf 1187973) (lf 1286277) (lf 1286277)) (lf 16040452267) (lf 119311307415701) (lf 2056403)) (node (node (lf 1237015) (lf 15704342545) (lf 1237015) (lf 1237015)) (lf 1135011022429847708) (lf 8389402715) (lf 141304359002361)) (node (node (lf 12684861595) (lf 138553498501216) (lf 12684861595) (lf 12684861595)) (lf 47833655337027) (lf 141302345441489) (lf 3211553)) (node (lf 11208532105) (lf 15906513101) (lf 132507057873069) (lf 3359063))) (node (node (node (lf 1695889) (lf 15704563818) (lf 1695889) (lf 1695889)) (lf 169328817668132) (lf 999917878962176198) (lf 140754200461528)) (node (node (lf 963857191810515078) (lf 128653061865496) (lf 963857191810515078) (lf 963857191810515078)) (lf 140200551866527) (lf 1826911) (lf 17249018097)) (node (lf 10805829783) (lf 57729796874311) (lf 16376496292) (lf 3457327)) (node (lf 10994520702001000833058) (lf 14966972619) (lf 62129856929871) (lf 3490145))))) (node (node (node (node (node (lf 286739) (lf 3457387) (lf 286739) (lf 286739)) (lf 102816082649251) (lf 8781650092566125297862) (lf 69826438324271)) (node (node (lf 1695903) (lf 16912449541) (lf 1695903) (lf 1695903)) (lf 4228325399) (lf 123709622509781) (lf 17114833147)) (node (node (lf 18143619751945) (lf 109963645616186) (lf 18143619751945) (lf 18143619751945)) (lf 12819308721) (lf 53332690001999) (lf 3187075)) (node (lf 14966579355) (lf 12101532530700077023240) (lf 16040648871) (lf 3391797))) (node (node (node (lf 172037) (lf 3375481) (lf 172037) (lf 172037)) (lf 11879686315) (lf 132506252353741) (lf 17114718415)) (node (node (lf 1812127763) (lf 14630838362) (lf 1812127763) (lf 1812127763)) (lf 1414164371881812010) (lf 136904298930377) (lf 141304224653501)) (node (node (lf 50031738740763) (lf 136352864600136) (lf 50031738740763) (lf 50031738740763)) (lf 5570601027) (lf 140202833862875) (lf 3195149)) (node (lf 123705863938201) (lf 58829979607107) (lf 13355938164705535475786) (lf 3277117))) (node (node (node (lf 9739988966106397196292) (lf 3359103) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7449468971) (lf 14698586323) (lf 141303419347153)) (node (node (lf 5704458261) (lf 12483436602) (lf 5704458261) (lf 5704458261)) (lf 68723570860077) (lf 122610245066955) (lf 141304358985951)) (node (node (lf 981871590655615122) (lf 138552827412566) (lf 981871590655615122) (lf 981871590655615122)) (lf 11953832472922519257092) (lf 9371954918371161194654) (lf 3277077)) (node (lf 1315075282931302404) (lf 1679437) (lf 68727060930667) (lf 3162443))) (node (node (node (lf 1679533) (lf 13422362629) (lf 1679533) (lf 1679533)) (lf 1450033) (lf 1098997070629994644) (lf 2072821)) (node (node (lf 5838675991) (lf 16644186232) (lf 5838675991) (lf 5838675991)) (lf 69823216705583) (lf 8389353549) (lf 141304358969569)) (node (node (lf 1302559) (lf 139653681234026) (lf 1302559) (lf 1302559)) (lf 13490512067) (lf 1013431976446263456) (lf 3227941)) (node (lf 828759099600830600) (lf 6376005711) (lf 139104127639725) (lf 3391835)))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 1204357) (lf 1204357)) (lf 837765199746654370) (lf 62127843418185) (lf 140203907735787)) (node (node (lf 139273) (lf 1187847) (lf 139273) (lf 139273)) (lf 170428463366166) (lf 123709622509769) (lf 17114816747)) (node (node (lf 10330428900450345598984) (lf 123157785346106) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12685090977) (lf 69825498701855) (lf 3293443)) (node (lf 8191210140627843104918) (lf 110514274869385) (lf 1622182) (lf 3359031))) (node (node (node (lf 1220741) (lf 3473785) (lf 1220741) (lf 1220741)) (lf 11879686309) (lf 8855446076609906966672) (lf 62129856946281)) (node (node (lf 10134659219) (lf 15704580202) (lf 10134659219) (lf 10134659219)) (lf 103916399583387) (lf 9150593986187843240136) (lf 1153060609606910140)) (node (node (lf 10404369013426501156891) (lf 119860995244116) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 6644392003) (lf 123710025162911) (lf 3326221)) (node (lf 1335331) (lf 129206509478091) (lf 13355938164155175485482) (lf 3309887))) (node (node (node (lf 237585) (lf 3473791) (lf 237585) (lf 237585)) (lf 91277957943850287122169894) (lf 14430134467) (lf 9445818464107209818288)) (node (node (lf 117108257235091) (lf 14228267092) (lf 117108257235091) (lf 117108257235091)) (lf 12685107373) (lf 999919527894007962) (lf 140204578824383)) (node (node (lf 237595) (lf 131956025983066) (lf 237595) (lf 237595)) (lf 14295802051) (lf 1843297) (lf 3424537)) (node (lf 1368103) (lf 7315529805) (lf 68726792478765) (lf 3211601))) (node (node (node (lf 647185) (lf 14362001413) (lf 647185) (lf 647185)) (lf 11879702701) (lf 1540282755446358086) (lf 25233924200)) (node (node (lf 87421443301523) (lf 17046839422) (lf 87421443301523) (lf 87421443301523)) (lf 11732696719070832476190) (lf 6510256157) (lf 17249067233)) (node (node (lf 2080595991) (lf 138555109113976) (lf 2080595991) (lf 2080595991)) (lf 13893165251) (lf 1153045214162190496) (lf 3227943)) (node (lf 101166882275464) (lf 7449731143) (lf 139104396091597) (lf 3211615)))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (lf 4094009387) (lf 101553901283135817486237712) (lf 16175194287)) (node (node (lf 1187977) (lf 12482723847) (lf 1187977) (lf 1187977)) (lf 8120639513) (lf 119311441666201) (lf 16846250171)) (node (node (lf 119309428007063) (lf 138550948364346) (lf 119309428007063) (lf 119309428007063)) (lf 17248428193) (lf 69825364451407) (lf 3449251)) (node (lf 10625473221738958618640) (lf 972891882211819716) (lf 197919610052680) (lf 3506487))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (lf 15906349229) (lf 5704933443) (lf 111225344864161882050265136)) (node (node (lf 14161207443) (lf 16644104312) (lf 14161207443) (lf 14161207443)) (lf 1126004373065261210) (lf 9150593986187708924056) (lf 69826438225983)) (node (node (lf 102814874558611) (lf 136353669906516) (lf 102814874558611) (lf 102814874558611)) (lf 14161584323) (lf 140202699612375) (lf 3260687)) (node (lf 2886000675) (lf 120410416439491) (lf 138004616011947) (lf 3195205))) (node (node (node (lf 1286289) (lf 1106053) (lf 1286289) (lf 1286289)) (lf 16040468655) (lf 1744981) (lf 24831082578)) (node (node (lf 954846693886673028) (lf 14630920282) (lf 954846693886673028) (lf 954846693886673028)) (lf 139100906021021) (lf 9224371956382669815962) (lf 1153061709118423230)) (node (node (lf 499741) (lf 128657893703776) (lf 499741) (lf 499741)) (lf 7822338331541218279556) (lf 141302345490649) (lf 3244315)) (node (lf 11745419427) (lf 13758980293) (lf 13429788193594314162220) (lf 3424597))) (node (node (node (lf 9961593105864873607174) (lf 15033171973) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16174686381) (lf 122610110881991) (lf 206716307046456)) (node (node (lf 711652314142883974) (lf 117657945423896) (lf 711652314142883974) (lf 711652314142883974)) (lf 17114325167) (lf 8389304349) (lf 17249050865)) (node (lf 6375596055) (lf 1646665) (lf 16443613349) (lf 3244331)) (node (lf 58827831877675) (lf 14966989007) (lf 9298240007368015970476) (lf 3375457)))) (node (node (node (node (lf 1597603) (lf 3424627) (lf 1597603) (lf 1597603)) (lf 7315267629) (lf 132505178595529) (lf 16040943823)) (node (node (lf 1204243) (lf 14228185172) (lf 1204243) (lf 1204243)) (lf 16711622809) (lf 123709622493337) (lf 8389500989)) (node (node (lf 7969822190145161576584) (lf 119860189937736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1153025970829394080) (lf 105784551419033653416149022) (lf 3178761)) (node (lf 10805829785) (lf 972891882211803272) (lf 61030211084331) (lf 3440955))) (node (node (node (lf 1237127) (lf 3441021) (lf 1237127) (lf 1237127)) (lf 4228259887) (lf 5839151123) (lf 141303419363565)) (node (node (lf 1677893651) (lf 17046757502) (lf 1677893651) (lf 1677893651)) (lf 1548349) (lf 6376087579) (lf 1720444884026638398)) (node (node (lf 120407194820755) (lf 123159664394326) (lf 120407194820755) (lf 120407194820755)) (lf 945866985711370435) (lf 140202699579599) (lf 3490067)) (node (lf 11476967587) (lf 981897982156300482) (lf 1071986469458493610) (lf 3227975))) (node (node (node (lf 1417349) (lf 10200743941) (lf 1417349) (lf 1417349)) (lf 12819226791) (lf 1098997070630109380) (lf 16779215058)) (node (node (lf 1677910035) (lf 15704662122) (lf 1677910035) (lf 1677910035)) (lf 1564735) (lf 6510305309) (lf 141304359002353)) (node (node (lf 10805813397) (lf 139653010145376) (lf 10805813397) (lf 10805813397)) (lf 47834058006599) (lf 123709622460577) (lf 3244321)) (node (lf 12416589991) (lf 15906480325) (lf 16980484331) (lf 3408215))) (node (node (node (lf 1302663) (lf 16107044869) (lf 1302663) (lf 1302663)) (lf 169328817668116) (lf 999917878962176150) (lf 140754200461496)) (node (node (lf 1253401) (lf 131951596797976) (lf 1253401) (lf 1253401)) (lf 1144019321196232862) (lf 53332690034775) (lf 17249018081)) (node (lf 12819112095) (lf 57729259970569) (lf 15839297700) (lf 3178801)) (node (lf 10994736874783114616866) (lf 16040714443) (lf 62129856929839) (lf 3514795))))) (node (node (node (node (node (lf 548883) (lf 3342701) (lf 548883) (lf 548883)) (lf 129204361715875) (lf 1712209) (lf 13503521126143666798638)) (node (node (lf 1695919) (lf 16912523388) (lf 1695919) (lf 1695919)) (lf 170428463513638) (lf 119311441764553) (lf 16980599019)) (node (node (lf 31337759285257) (lf 116560715481146) (lf 31337759285257) (lf 31337759285257)) (lf 12819243169) (lf 69825498701911) (lf 3195139)) (node (lf 12819095703) (lf 12101532530700077006856) (lf 1949894) (lf 3424565))) (node (node (node (lf 303109) (lf 3408249) (lf 303109) (lf 303109)) (lf 11611234469) (lf 132506252353737) (lf 17114718383)) (node (node (lf 5570224147) (lf 15033171975) (lf 5570224147) (lf 5570224147)) (lf 1414164371881811994) (lf 123709622395033) (lf 1153060609606975724)) (node (node (lf 50031738707987) (lf 138551887888456) (lf 50031738707987) (lf 50031738707987)) (lf 6644342851) (lf 123710025195679) (lf 3244301)) (node (lf 15100813469) (lf 12175256455500821782594) (lf 13355938164705535475754) (lf 3309885))) (node (node (node (lf 9740205138888510980100) (lf 3383707) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4228243495) (lf 14295916739) (lf 1153054011731837136)) (node (node (lf 5704491029) (lf 13422362641) (lf 5704491029) (lf 5704491029)) (lf 8389107757) (lf 122610245066907) (lf 141304358887647)) (node (node (lf 981886983818403986) (lf 139652339056726) (lf 981886983818403986) (lf 981886983818403986)) (lf 11953868503918561476612) (lf 9371954918371161129118) (lf 3211543)) (node (lf 1351843) (lf 630859) (lf 62129722712141) (lf 3195211))) (node (node (node (lf 918828892453732484) (lf 13422862408) (lf 918828892453732484) (lf 918828892453732484)) (lf 62125695688749) (lf 1761367) (lf 16980549845)) (node (node (lf 5838659603) (lf 16912449553) (lf 5838659603) (lf 5838659603)) (lf 69823216705567) (lf 8389353501) (lf 17249067257)) (node (node (lf 2214846487) (lf 136355548954736) (lf 2214846487) (lf 2214846487)) (lf 118211393167559) (lf 1153045214564909216) (lf 3309861)) (node (lf 101166882275492) (lf 7449747535) (lf 16980517101) (lf 3195229)))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 1335429) (lf 1335429)) (lf 1053937981860438178) (lf 62128917192781) (lf 132507192090799)) (node (node (lf 270353) (lf 1187975) (lf 270353) (lf 270353)) (lf 1515577) (lf 136904298930391) (lf 17114816731)) (node (node (lf 10330428900450345582600) (lf 128655343566906) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 17248526521) (lf 52232909938767) (lf 3326211)) (node (lf 1318945) (lf 119311039013063) (lf 15973531814) (lf 3408183))) (node (node (node (lf 1351813) (lf 3506553) (lf 1351813) (lf 1351813)) (lf 12685025453) (lf 1728595) (lf 62129856946257)) (node (node (lf 10403094675) (lf 16107044871) (lf 10403094675) (lf 10403094675)) (lf 105015911211163) (lf 8265118743802991411352) (lf 1139548161054703804)) (node (node (lf 87421711769747) (lf 123159530176596) (lf 87421711769747) (lf 87421711769747)) (lf 97322144410151951708749891) (lf 140202833862863) (lf 3162383)) (node (lf 2617548835) (lf 120410282221763) (lf 138004750246123) (lf 3350935))) (node (node (node (lf 368657) (lf 3506559) (lf 368657) (lf 368657)) (lf 11879702699) (lf 14430134419) (lf 1153054011731607728)) (node (node (lf 117108525670547) (lf 14362001425) (lf 117108525670547) (lf 117108525670547)) (lf 12685107357) (lf 1126021967331868826) (lf 140204578693311)) (node (node (lf 270365) (lf 136354072559706) (lf 270365) (lf 270365)) (lf 13758963909) (lf 6510223393) (lf 3490073)) (node (lf 1324083581831888902) (lf 630853) (lf 68727060930637) (lf 3342673))) (node (node (node (lf 385055) (lf 14362386518) (lf 385055) (lf 385055)) (lf 1450159) (lf 1540282755446358038) (lf 206716307046456)) (node (node (lf 118207768879251) (lf 102264782405656) (lf 118207768879251) (lf 118207768879251)) (lf 12819325103) (lf 8389402701) (lf 141304224751857)) (node (node (lf 4228112411) (lf 139654620758136) (lf 4228112411) (lf 4228112411)) (lf 14430036163) (lf 7181459523) (lf 3309863)) (node (lf 101166882259080) (lf 7449862223) (lf 139104396091565) (lf 3277151)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (lf 7315234859) (lf 114912858317001) (lf 140203907735759)) (node (node (lf 1319057) (lf 12483354682) (lf 1319057) (lf 1319057)) (lf 8120639513) (lf 136903762043033) (lf 16846119099)) (node (node (lf 6789122479188201341064) (lf 139650460008506) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855787295642878112) (lf 69825364451359) (lf 3514795)) (node (lf 10625756950164884652048) (lf 936859236700815496) (lf 197920146923592) (lf 3522871))) (node (node (node (lf 319495) (lf 3375485) (lf 319495) (lf 319495)) (lf 1433647) (lf 5704933395) (lf 13577312605488510795824)) (node (node (lf 14161240211) (lf 16912449543) (lf 14161240211) (lf 14161240211)) (lf 9224227824150619963546) (lf 1794139) (lf 210015244632158)) (node (node (lf 120407060603027) (lf 138552693194836) (lf 120407060603027) (lf 120407060603027)) (lf 13624729795) (lf 122610245099679) (lf 3293455)) (node (lf 6644097059) (lf 129206509461699) (lf 130307900137643) (lf 3227973))) (node (node (node (lf 1417361) (lf 1187845) (lf 1417361) (lf 1417361)) (lf 11745452199) (lf 5704933397) (lf 2056437)) (node (node (lf 954848892909928580) (lf 15033171985) (lf 954848892909928580) (lf 954848892909928580)) (lf 16980091053) (lf 6510305365) (lf 1153061708313116862)) (node (node (lf 10805813403) (lf 131956428636256) (lf 10805813403) (lf 10805813403)) (lf 1630279) (lf 123710025113761) (lf 3277083)) (node (lf 11879637157) (lf 15906480331) (lf 16175177963) (lf 3490133))) (node (node (node (lf 1302673) (lf 15033475168) (lf 1302673) (lf 1302673)) (lf 1974449) (lf 119311441649815) (lf 141303956283609)) (node (node (lf 963853893275631750) (lf 119856968712216) (lf 963853893275631750) (lf 963853893275631750)) (lf 17114325151) (lf 12839366270349736509468) (lf 17249050849)) (node (lf 6375858207) (lf 57729259987013) (lf 15906414757) (lf 3309867)) (node (lf 58827831894059) (lf 16040730831) (lf 1957999) (lf 3408225)))) (node (node (node (node (lf 873787397950718084) (lf 3506547) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094009381) (lf 132506252353743) (lf 16040943791)) (node (node (lf 1543675923) (lf 14362001415) (lf 1543675923) (lf 1543675923)) (lf 16711622809) (lf 136903762026697) (lf 208915598770236)) (node (node (lf 7969822190145161560200) (lf 123158724870216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1153025970560958624) (lf 105785658228184424664121374) (lf 3211529)) (node (lf 123705863954585) (lf 1663051) (lf 59930565173291) (lf 3522875))) (node (node (node (lf 1368199) (lf 3473789) (lf 1368199) (lf 1368199)) (lf 7449485359) (lf 6107586627) (lf 132507192107217)) (node (node (lf 46730922074131) (lf 10200743953) (lf 46730922074131) (lf 46730922074131)) (lf 4094124077) (lf 6107586587) (lf 1720444884026638398)) (node (node (lf 120409073901723) (lf 128657222615126) (lf 120409073901723) (lf 120409073901723)) (lf 1613893) (lf 140202699579551) (lf 3522835)) (node (lf 11476983971) (lf 1053955576194228418) (lf 1126029664986939562) (lf 3375433))) (node (node (node (lf 1679493) (lf 10201636888) (lf 1679493) (lf 1679493)) (lf 16040452263) (lf 972894631594852500) (lf 16980582645)) (node (node (lf 47830433718291) (lf 16107044881) (lf 47830433718291) (lf 47830433718291)) (lf 4228341807) (lf 6107603021) (lf 141304359002337)) (node (node (lf 12684894365) (lf 131957099724906) (lf 12684894365) (lf 12684894365)) (lf 47834057990211) (lf 141302345441441) (lf 3277089)) (node (lf 11879637129) (lf 1062963875027697860) (lf 15906726093) (lf 3424599))) (node (node (node (lf 1433735) (lf 16107217008) (lf 1433735) (lf 1433735)) (lf 169328549068820) (lf 972895731106496662) (lf 136905573990584)) (node (node (lf 13745439023113) (lf 136349643374616) (lf 13745439023113) (lf 13745439023113)) (lf 12819341497) (lf 53332690034767) (lf 17248952545)) (node (lf 14966595743) (lf 12101532530700077023300) (lf 16376168612) (lf 3211569)) (node (lf 102816082665643) (lf 14966972615) (lf 69826572574799) (lf 3228003))))) (node (node (node (node (node (lf 548899) (lf 3285391) (lf 548899) (lf 548899)) (lf 129205167055019) (lf 62127843434569) (lf 13503584176538449985582)) (node (node (lf 927837191354318982) (lf 17046683653) (lf 927837191354318982) (lf 927837191354318982)) (lf 170428463513622) (lf 136903762043093) (lf 16980599003)) (node (node (lf 10330428900450345598996) (lf 117660227125306) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 17248542897) (lf 53332690001951) (lf 3219847)) (node (lf 14966579351) (lf 114912455614661) (lf 1949862) (lf 3506485))) (node (node (node (lf 565253) (lf 3424633) (lf 565253) (lf 565253)) (lf 12684992683) (lf 8265082710607389065360) (lf 9372026984762365821102)) (node (node (lf 5570256915) (lf 15033491552) (lf 5570256915) (lf 5570256915)) (lf 1414163272302936090) (lf 136904298930329) (lf 9445872513900345131196)) (node (node (lf 10404224882845128286226) (lf 139651399532616) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 5033746499) (lf 123710025162959) (lf 3260685)) (node (lf 15100813465) (lf 12175328513094859710530) (lf 13355938164705535279146) (lf 3211583))) (node (node (node (lf 13490135177) (lf 3408255) (lf 13490135177) (lf 13490135177)) (lf 7449468967) (lf 14295916691) (lf 1153054011731837104)) (node (node (lf 83418980732527781374738436) (lf 13422960712) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8389107741) (lf 120410684874907) (lf 141304358756543)) (node (node (lf 1286173) (lf 123159932829786) (lf 1286173) (lf 1286173)) (lf 13490495683) (lf 9371954918370892693662) (lf 3227927)) (node (lf 11611185315) (lf 7315497035) (lf 62129722712109) (lf 3342667))) (node (node (node (lf 253969) (lf 14227767301) (lf 253969) (lf 253969)) (lf 1369121227842879504) (lf 52232641470487) (lf 2007253)) (node (node (lf 5838725143) (lf 16912621692) (lf 5838725143) (lf 5838725143)) (lf 8523341871) (lf 6510256205) (lf 141304358904033)) (node (node (lf 4228128799) (lf 138554572243056) (lf 4228128799) (lf 4228128799)) (lf 13893181639) (lf 1153045214564843680) (lf 3162407)) (node (lf 96768164659336) (lf 6375989323) (lf 16175177933) (lf 3277149)))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 1597573) (lf 1597573)) (lf 3288703019) (lf 62128917192777) (lf 17114734831)) (node (node (lf 401425) (lf 10200743943) (lf 401425) (lf 401425)) (lf 466969) (lf 123709622509721) (lf 17114816699)) (node (node (lf 84122774184073) (lf 131953878499386) (lf 84122774184073) (lf 84122774184073)) (lf 17248526513) (lf 69825364451415) (lf 3350935)) (node (lf 53328528793625) (lf 114912455614601) (lf 15973531814) (lf 3424567))) (node (node (node (lf 1613957) (lf 3539321) (lf 1613957) (lf 1613957)) (lf 12684992677) (lf 5839167571) (lf 13577312605488510992464)) (node (node (lf 14161191059) (lf 16107233392) (lf 14161191059) (lf 14161191059)) (lf 855787295844155546) (lf 9150562459341049888920) (lf 1153060609204256956)) (node (node (lf 102815008792731) (lf 128657088397396) (lf 102815008792731) (lf 102815008792731)) (lf 13356277955) (lf 140202833862815) (lf 3211535)) (node (lf 2885984291) (lf 129206375243971) (lf 131407546245323) (lf 3547567))) (node (node (node (lf 630801) (lf 3539327) (lf 630801) (lf 630801)) (lf 11879702695) (lf 14698569923) (lf 1153054011597390000)) (node (node (lf 117108525703317) (lf 14362484822) (lf 117108525703317) (lf 117108525703317)) (lf 16980091067) (lf 1126021967331803290) (lf 1153061709118554334)) (node (node (lf 4093878293) (lf 138553095848026) (lf 4093878293) (lf 4093878293)) (lf 14295834821) (lf 1585320401457250336) (lf 3162395)) (node (lf 1368227) (lf 893005) (lf 68727060930605) (lf 3375445))) (node (node (node (lf 647199) (lf 14630469637) (lf 647199) (lf 647199)) (lf 16174686383) (lf 1540278906820018198) (lf 25233924152)) (node (node (lf 118208171548823) (lf 109961363914776) (lf 118208171548823) (lf 118208171548823)) (lf 12819325087) (lf 8389402653) (lf 17249050873)) (node (node (lf 6375596059) (lf 139654889193596) (lf 6375596059) (lf 6375596059)) (lf 14430101703) (lf 7181459491) (lf 3162411)) (node (lf 1400875) (lf 14027448523) (lf 16980484301) (lf 3318163)))) (node (node (node (node (lf 1335443) (lf 3359091) (lf 1335443) (lf 1335443)) (lf 3288703013) (lf 123709085573325) (lf 140203907735727)) (node (node (lf 1450129) (lf 13422362631) (lf 1450129) (lf 1450129)) (lf 1515673) (lf 123709622493385) (lf 9372081034554964132026)) (node (node (lf 7969714099905612644488) (lf 116561655005256) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1153025970829459632) (lf 69825364418639) (lf 3547567)) (node (lf 10805829789) (lf 972888033719779464) (lf 1925227) (lf 3359035))) (node (node (node (lf 581639) (lf 3391869) (lf 581639) (lf 581639)) (lf 3288719403) (lf 6107619411) (lf 13577312605488242360368)) (node (node (lf 945840594210685075) (lf 16912539772) (lf 945840594210685075) (lf 945840594210685075)) (lf 1126003273486385306) (lf 6376087635) (lf 210015244632126)) (node (node (lf 120409073885339) (lf 139652204838996) (lf 120409073885339) (lf 120409073885339)) (lf 14161600707) (lf 140202699612367) (lf 3326223)) (node (lf 6644129827) (lf 129207314800843) (lf 1126030764565946570) (lf 3342661))) (node (node (node (lf 1679505) (lf 1089553) (lf 1679505) (lf 1679505)) (lf 12819226795) (lf 1531270608053633044) (lf 2007251)) (node (node (lf 954848893111279748) (lf 15033573472) (lf 954848893111279748) (lf 954848893111279748)) (lf 16980091037) (lf 6510305357) (lf 1148555359906676926)) (node (node (lf 10537361557) (lf 136354475212896) (lf 10537361557) (lf 10537361557)) (lf 43435608825923) (lf 141302345490593) (lf 3178785)) (node (lf 12416508069) (lf 14027432133) (lf 132507057873101) (lf 3539285))) (node (node (node (lf 1433745) (lf 15704342533) (lf 1433745) (lf 1433745)) (lf 4094107669) (lf 122609976533143) (lf 141303956054201)) (node (node (lf 963857191877664902) (lf 123155503644696) (lf 963857191877664902) (lf 963857191877664902)) (lf 140200551866543) (lf 12839492374438240419868) (lf 141303956250849)) (node (lf 10805829787) (lf 40136939708425) (lf 16376496324) (lf 3359023)) (node (lf 58827831861283) (lf 13893198023) (lf 69826572574827) (lf 3440993)))) (node (node (node (node (lf 1089541) (lf 3539315) (lf 1089541) (lf 1089541)) (lf 7315234853) (lf 123709085556937) (lf 140203773485263)) (node (node (lf 1812111379) (lf 14362402902) (lf 1812111379) (lf 1812111379)) (lf 1531963) (lf 119311307448473) (lf 141304224719085)) (node (node (lf 1269787) (lf 128656283091016) (lf 1269787) (lf 1269787)) (lf 1153024871049330848) (lf 123710025195735) (lf 3227913)) (node (lf 15100813471) (lf 58829979623499) (lf 61030076801067) (lf 3178813))) (node (node (node (lf 1630343) (lf 3506557) (lf 1630343) (lf 1630343)) (lf 3154468903) (lf 6107586579) (lf 141303419363537)) (node (node (lf 5704425491) (lf 10201735192) (lf 5704425491) (lf 5704425491)) (lf 4094124061) (lf 6107521051) (lf 1720444884026638398)) (node (node (lf 120409073868947) (lf 131955757547606) (lf 120409073868947) (lf 120409073868947)) (lf 46734143692867) (lf 9371954918371161194702) (lf 3178773)) (node (lf 93469629776035) (lf 1053962173398221003) (lf 1126030764498567338) (lf 3424585))) (node (node (node (lf 1417373) (lf 12482723845) (lf 1417373) (lf 1417373)) (lf 16040583343) (lf 1098997070630109332) (lf 2040053)) (node (node (lf 2080579607) (lf 16107315312) (lf 2080579607) (lf 2080579607)) (lf 4228341791) (lf 8389353557) (lf 17249067261)) (node (node (lf 12684861589) (lf 136355146301546) (lf 12684861589) (lf 12684861589)) (lf 12027628456416746422278) (lf 141302345375905) (lf 3293473)) (node (lf 12416508041) (lf 1695823) (lf 15906726061) (lf 3490135))) (node (node (node (lf 1695879) (lf 16643981317) (lf 1695879) (lf 1695879)) (lf 169328817504276) (lf 999917878962077846) (lf 140754200232120)) (node (node (lf 31337759301653) (lf 138548666662936) (lf 31337759301653) (lf 31337759301653)) (lf 12819341489) (lf 69825498701915) (lf 9482770506747171700960)) (node (lf 10671579287) (lf 12101424440460528091144) (lf 134156257886372) (lf 3309873)) (node (lf 102815948431523) (lf 16040714439) (lf 69826572574767) (lf 3178857))))))
set_option maxRecDepth 524288 in
private def p2300350 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c36414878e96170264049836907312c263ef87fb0f25035e06b80b694c329844134b0794ba208a582c42f1607038c2364b0181c61c643ec846c95ff038c061846d15f609ea57ec5230acd2bee52e878095f317dc35a4af7877a134a57ac6830d492bce28286b495e31a3c3684aef881e18e2576c40f0c5d2bae21c870095d31a1c2a44ae78f1621143a44ae58d120ac2571c46f06ee0422382c8330e0926464c8807295c316ac2d283c7074928c6060827a9397030c51846db8132025c36d89ca95bf0ac44614add8e42014256dc5f50c912b6628482e700e52b5e148866e95ab1ba43264ad38dd623aa4bdc97b0e452b4614a866e959f07042bd4acd8dfa237a381c33d07291c06381870095970b6c564c2bb06352b1e41d87138e26209c33747118e2220da562c0730c0a1cd43f788089587138c2728050958326e42c247c390621f0a55fc8350e32210c4c04abd84fa09fc14682bb063d29b62118a6c93ef0b5c4fb4abb87b20f5c2bb4ab98c262ade0e9858695672acc55ac5ef0d492ace4c386a4952b0dbc54a4ab18922128c49d4aaf8c261932556c945090e24da555c6830d0e25b427f894c871b11ec1c68480955305e40c2831a954f0d9c2c249b98c2626e2552c2750c9d1c463888aa3904a19aa550c1d103d6094c2c34a9f84ba07aa54ec32f0af92a6e4248a99949a19aa54bc8150f812a563088584952717042bb4a918886196a547c1cb0b1d2a3630785869517072c1424a8985c229a2543c1cb0b0d2a1638c87d908d52a0e4f688349503197c33e4a7f93aa11aa53dc8290fb9297642287d894b3125433e4a578bb61ab2527c733100e1ea23d0c8330f411aee35d887f052a0094011827d0f061c4441286bb14ad28ae1f18a5c94530ac410489cf92e6196a39bc7f10e1f01cc38787368d77038c35d49cd85820a923dec40f0a9d1c562248a588d7721ac35d87150cbe0a3433d47158f7a1bec3778873110629ec14686610cf91aee43586bb0e2a1234243887310ce28ac42a801f09d21354441886f0d0e261635486a505ae0b544c247158d7621ac06c80250046293c433827d0f0e1c543ea89cf10e628ac33c47bd891a121c43988670dde28a235dc6bb10d61bec3778873110629ec37288870dde220c37d88730882198426c886f05c2217c34a865a8d7721ac06c86fb0dde1b9437c88731106221c43d86bb090e29ea35dc9cd10c629ec2078027004211044e1866108fa13e41aa837f0f7a1c6442186bb0bee136443b886f14fb1a4432d49cd939a29ee274886694f313e42a749cf804e008c4e74a77827e0ae253ac5e700c929ce2ea864894e30d3c2bb4a6f8bd6193a536c5e70c9d17b62f585ec92ef25dc3c24a6b8cc2127433e4a698a0a1ae2533c6230d9d29961b4858494c727b43f9425b84b6021a530c7130fed297e284854f14bb0f9435a4a5b90721e0a4e7c457139e10b44378a598a3e11ea2c6c5f50b1917b62f6806494af19bc43f4a55905a294e3fd874c94a30da423e4a4f8cc219e2526c713104d1d3e418874e94971ae41f686b6949314ec0434a478d1e0aca522c07302521cbc3a8c8330ea1290e32e86ef0cf5290623583eb0d6928fe2fe86b4947b09d418e4a3b86aa28e62fa8584946f126433c4a35804e008c5184a338d120aca518c42f08ad28be2438678945b0a6433d4a2b8cc219744338a2989d2220a513c839106d28962468a238df619e2510c661090e19f24e7c0270046273a50fc661090e0a6433e4a1d93121e0250dc6e50cf5286634384cc942f13fc35c4a1589f211ea509c441090614a423d4a11804a008c507c27d1417282c3c14a0d8a6a1202505c711141320943374a07850a28163c587191407208c3374a018bea161a4ffc44309991c5e38b878893fb0a644fdc27503d527e62f2864e93ef0b5403249f593de19ba4f9c65f0cf527c63fd87868fa320e43e849ef904627b6422884293d70d1c00e49e98c6e279e413882910212796299848093c71f0440a882a8ed720843b547978e321e5a4f0c07307be021a4efc6df0d492776012802304f927361b489cc93b70d3c1cd49d98bb61a1435349d7893a19e24eac7dd105221224e9c6f90cf51eee41087ba93a30d542c549cf8862115a4e6c441090a11f24e5c60f0c9926964d287828def1bdc33c49c986d2162a4e3c2c104f127162e685cf00a1270e220848708f527062be857907b617a403249bf8afa15e41ed8352936b0ffc4da49bd8c4a0ffc04349bb841216fa4dcc611010d26de1fd89b584be021a370c6e10d9d26ce09b813f027a26cc00e81ff040601941d48086936704dc09e83ad076601940fe808693630ee4104801c935f1b7c36749ad8c4a265a4d5c6df0da526a617c82f7010d269e331865a934b20e441249a3818623da4bec97d0011268609782b2933f0bc436b499d85f214f436b499b817209f24ccc0e3050d265e29c8537010d2656228844f0039264e2dc85bf04660f5403246218c42187c04349918e5e263e02887078e0e1c8a4c6c1d104c11c06380800893170024028870110621c824c4c8450f15178e2f1872c930f17c403249858bde01922f1c8310f9117862f185e100c9260e33286ac93030b8435b497f86d211e24bec0730e0a20cc397497b8e0e25e6397807292ef1c4c41d4975866216da4b9c44b089a00724b8c1cf0b15) (ReplayFast.packedGroup 6 0x7253ac92d0a0a24cc3358823108a1f645f58a3b08e11e561aa85848f232bcc2c6cb1f0c61160607182751262098c46488671132072c14782890f221e5440a88130a9a18e21c8c0470952046a020ca9f119621a402082bb059e0b34165893500ca0d345ec865f0dca1bec33e8937125a12a447880e3051e053c1c8858d0396076414485810f1a1704604458d83ca070413c87890f5e213c2c6414f83da07ac0e081cb04f228741444041953e232443388cb10d20c540c6804112660a443358825104620b441c88450ff61e0c3c5874d148e07b40f581c10392072c13c827d0512053c07180e511e2031c0d0874100ca20841e1872500a20b1449a86890cc617bc356404186e6232443388990cbe1b9437c86fb0cfa24dc498892d095223c4071828f0f2a0a240e581eb00820e44085874d0ff621342c6c58d15e51e5607185050f161e5442287af0fe61d24427854f02162bcc5d88409008a17fc53a4bd992660a443358825104620e442287830f1609e45ec81c1039607b41448047170b038c4784b5b93aa2c0a523c041008e23c40718293021528ce023839a8167036454f8465113602cc13a826d04e20c4c1878b5b01f203d40bf8047170a24cc5ee84a5148e28ca059c0d9153e119444d80b312660a443368825104620e442287830f160a240e581eb17b2011c18a817901ed02ce44d8465180e24d432f86e50df21bec33e8937126224b4254850501ea03dc059817916320c5449782bb0b862be4602ca830d3928ce51986fe96b7005c0588b5b055e1a4c1064b85808e12a433e8b850caa3012604c839106e1a725e7c0ab179d301e34482cf062a2d6c0bc80f8980b05fc1594beb926624b42828b56953f226c465886912520da46008bdf0b16161449981cb03a217d4148899d153e24dc3368823108a1e2c14480d917d612024cec89b119619b441188450f160a2406c8481133a2fac49b4c03862e0c74166817d03512676362899c980325c44b94bff83960a22560c369062a2f9c32c8ac102fa12025fec3690926011c0f681eb073206e40e8897308fa11e407783f3010d2fee33186a697e7232c43482bb059e0b341658279126a01940e0834d0d3a17042bd4a9f8d1e1b443698bf30a76011c4d4826d153d178e49b88c911321bfc2a586b50d6e28ac208817505ce178a4cec68f13392fe632c847a97ef1c5423d844d0285293e0398a4f05d52fd65ea82b297e71a3c36886d3080214f429489a904da0c5c18e82cd03512926248867e8bc7178c039499d933a292436b4bf189fe2d5a5f7c97317db08241584beb89f22d5a5f4c401010d2f9e1598bd506292f9627c86b497c702b41594be184ea24c25efc49115012f76148866d104a208c41c88450f061e2c14481cb03d607a418981c1133604725ecc2bb061e2f625edc5c3125d2f6613c81c103c92d760bc831116b92f5e29986d697ab05dc0aa81a897a7011c0d384a5023527ae0e289ea97a30aec34e4bcf859a03525e6c6d10da610040c38086979710dc4954bc98dfa10943264bc7919621a418e83150de60aec16682cb126a1a7403285c1084219225e2c3ab076a019400e82cd178704cc1594bc18c622efe34e8a27101d2ef61a6857697770ae4158815913252ee61278255062a0b344c94a7580e62e2c38d45e98bd229d24d8c4cd099e11444d882b88f7320c43dc4bb78d2216e25dac2e105492ece1b3858a97630ba428c86b8975f2c844c04bad81c611ba5bcc69516f12eae1b883f107fe19225d4c2b3055e1a4c12c820c974f19bc5d2c9a504f12e8e281854f07c30f842354ba18d1a1a5448a4b9f92a21a3c48449bf937e2e76017857c973700b40e2897297330f642134b979032194a5cac1c50af1096e01e825a9727185c17b86d097231104243845e9353021c4d4853d0da52e3e0c28480971b265c19cc4cd099e0ce41de4b8b90621cb25c4c33107792e1e015802f08c12e1608d811d015603e25c1c6d916952e06227865a94e7026404b860914e52dfe24e89da8fa720a43e94b7d8cbe196a5bdc61916952de64ca865a8e9720a43a54b7790521efa597c485165d2c9e04c8097164d2b6e56d898096eb199c32d4b738bea2a3a5b8c7af0f292dbe06c848096db1ba43674b6b889229f25afc2db012e025417088c3059e0c540898b5e96d3278c1be4b678892196a567c0c3159e09f25b2c01906da03cc2404b63838a06fa5b0c29706292d7e03a888d16bb03cc5adc0b105652d6630c86ce96af19ac5aac9ef0d692d4e08b88be96a3073c2c34b4f9052209c56b4b4d8df6238a4edc0990126276a5a5c6830d9d2d2640a8812968f0cc42bb4a99953220425a2c2910ce52d0e08e88be968307042bc4b138132025c58949f1888211e23eac7d513e209ea59fc2db06352cf634285b6967729fc35a4b3996120a1a59bc355166b072c2c54b3381b227e2398c73100e527e614b81148ddb1bb404c809713f12cc621b84fb16051b6e2c886db11bd1fe63fd87f8965f11044bf4af7803204fc57b4b2d851a0c52595c34b0aed2ca621b8b02964f17043274b258cc228ba088c075111a044405580f29647210438b8278964318bc58fc843108a203258ec2bb06292c6e16d831c96331a4c32d4b178d06196a58ac099012e1794589c6f30c9d1c664118719108628e651c86b49623030c13e4b0f9092)) (q (ReplayFast.packedGroup 6 0x70c0a887650e522712383c69d0c5e1efc16382c508161c1a612c0510e531fbc3944c238a1e308621b846a97ef1a4c49785c317ee1c4615d87110d392fde349892f0b861a54495889b062a155c2ae81a7033e2fe407980b10cd60abc412882703de20e441488011092169c25c86b496bb0c542ab855d034a069c0cf8b5d17ee0aca60fc139003930763498bef062a155c2ae81a716ba11ea60cc40f1831265e06b89330082245c335882710521fdc4128839106e103c347889b11961b5c27c854f09b20634495899704da0c5415d81d104c2081c4978c1b8b861a7260cc5f50c5e2f4e2e18619125d2efe14c89f296af021c0cd84ac939f191c1ec864c8f7f18c434e82c504cd035e14c80d713e504160be831c81af035c4948041122e232443388990dca1be437786fb126e24c449a892d081e273c5798849109620a440a87850f7e204c31785c109de1a6c4e2865f0af215dc39181c1067a20cc13f83850e3a09e40828042939f17d42c381cf139d291e071828f05122c2423849cf8df624b437789350cbe226c4348b79179919d641487bf070502d600e82b3016a196a06bc29901ae27ca2f1cbbf0c5d035e06b82990dca1be437786fb126e24c449a892d135a2a0424a86750bc526b634a8bcc8bc7226c4658869008201242f1830f03d6073c4e745e39196010448b892d081e2f9c1318637101a211442186b509fe2d9c495447581b20a2206bc299119621a42fa85e301ae24c413a8647062e193416682cb07b2019206bc5f515e224dc14c889b119621a42fb892f145a1a4c33f86570b0a161c246849508ea2eec1b681cf17a60aac00e82cd01ad178e2fa889b10d21b9437c8937126217dc49786930b0e073c4b98b7c8083010414c8933052e23c42f18373051a26b449b8a4701c619c441188450fb21e2c14382890396226443388c9105a1fec3a682e705d22f943d38b5697cb141428b80730e661cb440388310eba1c6c0228109021603040ca4a4790d2226c49483691802291c020828d053224cc14b88f10bc626b449b866d104e20a44248be50d2a1ad449584f909fe11e4245892c97cb0104146829912660a5c47885e3135a24dc3368825107220dc3c18bf3104e20a44248869113624a41b48c01148e306460b848b17ca11e260cc1db0b15305e4658ab296df2dbc1444c15859e17b4609c1a5063529d63318984935b1a3c53a8671104621143ec89ac8e0b1c140044ab397ea0c6a4d6c89b11961b4436984f9160610dc4d6892a94eb1a3c44d88cb12521b44369853b0c4a26a24cec5f515e1178e020829912660a5c478828d06e6232444c866d1056209c41188151052211440988490f161f644ce80e305120a1c1228ab3126e0ba45ed8b5517d6145c37e86f500e624c449a872d14ea20c42e785cd0ef6178c133863697b7072c3d34ab380820a3414c89330cda208c422878b052e23c44ce80e305121ba436f86eb126224d44968a010cda208c422878b01c60a1c1448245039620ac40a8813104a20e441b85870c322f6c5594a01839628024cec041053224cc1468929148e267253ac62914ea18ba4cec89b10d20da4600858b039607444ce4ab39192219c5594bd98bea1a3c36f86eb0dae24d449685338a662f3626c892a956718c4317869d081a0b1c1628a9f84ce1c1e02887070ef91ed641087b494eb0f242f14a478bea29924f0c23b04720a1220ac2070561010620a88f1051e010454f89f3126619c44128839106e1e0c4f08a47031a2fcc18c4a558cc62aca4f0c37311922264433841511e22a7c02089f312660a3c338882d0ff61d34071882510721e0c41188450f160a240e581e9038209e415d8319031a042c022871b10621cb4143824514aa09c4136889b11962f6449b8a7505d2067c4f04a55882a23c41478a9f01c6010418b831d057606340a78a4713e624ca523c67114aa291a20ac8690082011c44d88cb13e624cc1488671104a20e43c18c1104da09c45e68c130342066c0328087069a10541b3839498270c640c882bb017209ea608c31703da0aec607c1c104f1303641987b297a72fd418c4bcf808e2f3c5e94c0b859e1a9a603c2cf0d121aaa5f1c5f517bb2ffc2c34bcd80821eac0238a9f1136232c43480d9179a24dc53a8bcf894a069c08e8bcf06312f363478bcc8f5712a433f47a78bea1acc1c84791815a055c06a439188e20c4e1aa85888323011c08a40b3831a0c52020c0b3153e0dcc020826304ea0c4c1878931072224cc148866b104a20ac41388231072205441488450f06204c424878b032224dc3c888f101c629d414486f5039624d42c385f50c6218dc2e685e28f2324cc1488bd30dfe1a243c84191953e02cc020826d04e20c3c1c889330cd620b43fd874d104621143c5882b102a204c41288390f060a4413a89310626098c14f88c910ce2264358868f0dbe1bac49a892d0f2223c40718289050e09145ec8a470322063c17587a70f5620cc3f787230e6a2714039863107ca18e25ecc1cb0d1e07a40e285870c322f723c8c89b119621a40238115017209f40e081e90b022f6400c834706c603541ca858500c20fd42154581837a0ac21c8c27512620c4c13183730cbe1b9437d83910cfa24dc49688f10b021e425eec20d0561160632f81d50b022a4e2e085788f23161c2c585f507122a4c3c84bd997c6) (ReplayFast.packedGroup 6 0x226c4658869062e0c7415d81a704f223c402481c101c62ffc0f14a4f8a521b4a390c0d712660a44336882710521fdc0598041122e1c841678935149e170453c893104ea0c740c6860f0daa192c27c84050a9d29e6020891701ae24cc0598721059e24d4148866d105620544098c1915e11c8618b831904c609d40c687211261293e020891701ae24cc148866d104e20a43fb882b102a204c4128839106e02cc527893104ea2f4418b4a4f881e2bbc31782630bea0c7436a818d14f11c86207866b1056209c40a882910261fdc31b854f0bea13e436a40b381ae24cc0208917016624c413a86e90de61bf449b8935125a293c146829711e215362a683e58cd6209441c84ef104e20a442485330f062324433889907ca1adc35a82e70a121c821f2c66b104e20a44248533104621143c5882b102a1f0441288390f0624c43888ad907ca0fac1c1869b020609ea56cc24709de232443388990e4301cc39788330e462f622a6c66b104e20a44248533104a20e441b88c910ce2264383872110621cb42a686b715b21ad22a6c867119219ac4128839106e1c1c39088310e5a209c41488490a66208c422878b105620543e088990bea1c44123854d00e60fac1c1810117b9293e06b8933016624c437489370dfa24b437989350cd6209c41488490a66209441c8783106e23244338899149e1adc35a82e70a1201cc39788330e460a44277870717b313b434d805117a7087c13c4a4f81ae24cc05989310dd224dc37e892d0de624d402089170cd6209c41488490a66208c422878b105620543e0882510721e0c41b82751192219c44c8291048e13bc388818d062a0aec34e827b04f213b42a6821f00a21c843938831100e1cb43ae807303260fac08183828e2319ac4128839106e208c422878b0522091c2fa88271052212429987f7105620543e087831192219c44c8a5f00e61cbc396883310621c8c3d9871b0e0e170432484050a9e1acc276869b068a0a1c13d80fd00850d161c1838506420d12383c69d058e0b142768050848f092412382848a670ba41c8c50b0d7102ce06b89330082245c4648867113202cc146829711e22b44412882b104e208c41c88151052211441b8783102621243c587d90a661c4449480e3050e0a2417382e903960e4437a89350182206435a87070a2e265e4bd89c49033038c3d3439181c624b45f585050bea0e42388c53301ae24cc020891701660a5c4788ad1104e20a4424882b102a204c41288390f0620dc186828d1192219c44c87110dea24d461687ed8d6e0b9c17487070b9e03044e287210e4620c4419872d0efa01cc13384070c6d030606082c704f51c46358893315a2208c422878b104e20a43fb882b102a1f044098629125a1bfc20786890e2220623dfc2e713211c46207828d113621a42fa85f7125e2fbc4d885870b0a072c1aa828902020e0a299c0d71266010448b80b3052e23c45688823108a1f643c5882710521fdc146829f1192226449b86eb125a103c299892901c60a1c14482450e22141c2818a4e8e23153c238818f06b6293a299c041122e1bac496840f01660a5c06b86df126a1a3c49988f115a220ac40a881317b214cc3178bd30dad02ce06b89330082245c46488671132265c49b8711125219ac412882b104e20e440a8829106e1e0c40987f710921fb405986f5126a2ec435b86b505ce145c039872f0e5a20cc41887230ef61efc4e28ac3852225ce1638a98816724dc314892d0dfe103c28282cf0c6e153c13180b28fdb035c4998041122e1c44494866b104e20a4424882b102a204c41288390f0620dc4cb89371192219c44c88cb10d217d42ff85fd0bee24bc34987ed0dea24d45d880730e5e20cc391897304c609c456185c1138a16dc0a3806507a60a441638bb9981e15ea561c8c910ce1a7431c815308160b140284973919217f444c85ff01ae24cc020866b104e20a44248bb100e61cbc4198723104621143c5882510721e0c41b886712e6069c18a829105761a744e28a9982a209ea4b9c89b119621a4478804901c60a4c5ff81ea8fdb265c49b85f7125e1a4c2fa80d71266010448b8711125219ac41388290fee20ac40a88130c52226c4658869125a1bfc2078505059e153c0c6831504c609c431c85c1056216dc1048585178a30a2388c997126e035c4998041122e1c4449a8689059e1bd4496840f0cd620ac41388151052204c3fb87ed103318bc2e086630d591fb644d88cb10d217d42fb892f0b0a2fbc4d8858706de0db40c6858117721ca661380868e23265c49b862901ae1a6437f8c2d0a9611944998041122e226c4648867113221a438885c30b9e24bc148866d104a20ac4138839102a20a43c188191026212435b86b505ce0ba43948c1d04c618dc20380730e5e1ccc41988070e461fb4561851a8e5313e42e1892f0d26170444d88c910ce232c43482bb059a0b2c394827900ca06ac0d881c112e6194c2bd84b707a613244954711932e24dc31480d70d321bfc61689330e22098c54c86308e23226c5fb871116b930b644d88cb10d217d42c2858706de0db40e881cf010e0074295819f027230ae078818a932f035c4998041122e1b7c3758935125a19ac4158815102630644cb4c29866a0dc2613cc1f056526c644d88cb10d2153c27c84ff125613244d889b317751ca62e7827904f6))) (q (q (ReplayFast.packedGroup 6 0x106c1c7459391922264146866f104e20a4424853300e61cb441887ff0b250e3e18a817703a216241c781ea953b07440fe826094af1c4449886f3126a1bf449682750bea226c465886914ae1efc26c892b026e0aca52bc6490562108420d8201040e01944d080868e2317d4020889b119621a4388826d061e078c49b85f7125e1a4c4cb89330b2226c448b49c58b0e16142c0872893631a4c15882090e5216124cbc89b10d2161c2c2858103aa197c54e80b48e530d9c1b187288e23010431588cb10d21c4415d82cf059a0b2c49a806512f624dc2fb892f0d3a20ec4148785132e16441488279122e07042ee834d0af5265e38882cf126a010431582bb0bea25ec49b85f7125e1a4c16688cb10d20b2c03289330cbe26362ee85b707a615da4bdc6e5126625ce14887ed8cde302441247118bea078c49b85f7125e18b461686fb125224cc3f6828d052e1c4447847ed8bea078c49b85f7125e18b437d8933185a24a418a81a711e20a44388cad101c6208c422878b17c518b634981e30c52153437f86218cc6295a2a6c89b119621a414c83150b0e16142c081d107ca197c33e80b506da0dac5ab43e586ce05de04381770565078e020889b11961a3c37289330b22245c36b85870b0a07441b3808701af060c15940b3886e24a2020c0b3119621a40f182970c5a24c413a871107ca18b4498827501ae24cc020891703c60a5c4788ad1104e20a4424828d0c4202cc46588690d6a13e42a6892d0fda0b3418582cb00ca206621185668fdb010448b80d7126618840f1828d052e23c4316893104ea153449680b31136232c434831b034a067c3f6889b119626e22a6c54d12610f96316893104ea078c14b80b3119621a41f28711926a1a241678ab3182a1aaa1f2c5f50c5a24c413a80d71266010448b81e3052e23c45688825107220dc14686210166232c434871105760b34165869d00ca17041f2864b084624b2388c5f50c5a24c413a86210166035c4998041122e226c465886906360634388892d034a067c3f6c64d139e191c20e8065010e08a44c647bf8bae1764032462d81ae24cc020891703c60a5c4788ad1104621143c588271052212441588151026209441c8783051a188405988c910ce226446588690c5a1efc49a8689059e2f644968819125e1fb40d2831b0d56098c2e086309033232444c8af90d6e05d440c85c117f52066318862f13c2101c039872d10621dec1338219042e09e23f6c68910311efe56888271052212441588151026209441c8783106e1fb2316c1e3052e188405985f50bee24bc3df89350c5a1f060ed85868c5b0b3c34988cb10d20c6c31687c09033178435547c18d26305a3dfc62101ae24cc0f1829711e22b4441188450fb21e2c41388291092209441c8837051a232443388990e4224b44d880e3050e0a240e588188e4317f42ff89970a6625ec38341e38166035c49980411136232c43487bf125a078c4988275063a069c02482910cda209441c87831821078e06b89330c4202cc02089171192219c44c82910cda20944158827107220544148783102621240f1872104c618dc31884070b821ecc60389348f670a4435b82e705d201cc39788330e4625cc4e2472181ae24cc148866d104a20e43c187bf125a02cc020889b119621a418e81a7009230420f1c7bf125a188405988cb10d217dc497869303c624d416783190c5b1aac0d285e083c71efc49681e304e209b431085f7125e1a4c2fe85ff01ae24cc148866d104e20a4424882b102a1f0441288390f0620dc0598041122e23244338899171618b42e68c2d12522ec4039872f0e5a20cc41887230f661c6c390804306892e2e2fb892f0bea226c46588690d3a0aec18c81a5033e019404383ab0bba16da0f1c0d712660a443368823108a1e2c41288390f0602cc02081e3136330b449447bf81ae24cc31080b30082245c46488671132232c434866b104a209c41c8829106e1e0c3fb8849136224c413a8317063a0aec16782cd0596063449a806505221c4413c869d0786087c29984ef0d6e297c3df4ad9971601ca4d8c0d71266010448b866b104621143c58827105221243fb882b102a204c31080b31192219c44c840f052226c4317863704c6278418b831d059e063449a854f0a12265a4d8c0d71266010448b866b10562054409840f104e20a442487f70c4202cc4648867113217d42ff85fd0bee24bc34989b104c618e42e08ad9132f14cc277899693631a4c44d88cb10d20c5c18e82cf059a264c0c68935041226c426c8995125526a618b829715652676114820c8c4324dc34780b301ae24cc310829711e22b4441188450fb226744968a4f125226a421b892b1727148c36949a9960613e4369499d81ae24cc0208917126e188414b88f115a2208c422878b10562054409882510721e0c14680b3133a226c465886900921a3c2a58bd9126209d44d4892901c60a240e58b93057609e40e081e697271a3c55949a98d1e1b4c5c9853b13512f662a588f11192219c465840f0c5e18dc131821b13c2099c3be88330e461c8449a82cf15651c8606089c48c431a3c05980d712660104148866d104a20ac4118839102a21143c188130f161c844968a4f1252078c1318be10d1e267431885c10c422b6649a82cf0d55188644d88cb0b8624bc3478af10c4229e629786d283c7) (ReplayFast.packedGroup 6 0x1bac0f1880904da09c415ac78b05660ac41558627041a073c5d942ab8b62186c104857b010e0d1c60f41e3852e23c449b8933052205dc1c7889b119621a442181e30cae0acc15882ab0c4e10641b38bb303be0e64245874c85570a5c4788177071e226c46588690c3608240438729030605fc240874c83c7210c0f182ab0c4e2ecc0e781d7016a0d1c2be42ab8bbe16c42ee861b05560ad2421c25905612026375893707ca24cc148838f11360c540d388f116ba1d3649983731192219c44c892901c619bc413882d16aa20a43fd851910921d345f287b385ce1ada3c5c1c503aa1ca42c54785925a0f9449989310522226c46588690cde209c41488490f0a24dc37f866303c6176c2f785f1125e019457c84f909fe14144958929026e0da460084cc8f0b05dc44d88cb10d21b7c31186190d8a189449a808709b224ac316813d03c62e341ea84ce87cb0e3c14c86e50df624dc496865f07ca19f2316c65705660ac44d9813d17d213222a6c04702390f9624884a9125223c42828af301c60a3c42488290f1e1f741448b3708e10c460e481ec83c715dc2bc81e3069a07240324177871e0104465886902ee0c4448b8af1126e2efc4998591126209d432382910c9a17a4166831b034a0c3454a8b9886230e3c18886950d1e24ac49b8a650b0a24a41aa84370a1e2cea1e0c65514590c460bb838f1192219c44c83e505760b3c49a831104ea0c244988af1126e0f04499829114ca24a43378825104e2d5441c88290a2e20dc3c188490f661a721e0ca490cfe1eac49484a311e2161c2c2892d03960d54388431187ca0b2c4658869059a01940bb838f11362bc449b8bbf12660a44532830d069a161c2c281d1039e0d9c1b18087003a067c09c831d0572075c10685dd0af50c364968933125227d457942ab810e04bc0324177808205dc13a830f12620aac48b859112661bbc37d8935125a26b44cb42ab82ee09d413882ab0caa1a4c344858703aa15f42bc834d0be50aae0bb886911360c3c1e041e38aee15e41a381c5178600720bbc38f0082226c46588690a9a24cc0bb89170b2224c437486fd126e24b4148866f104e20a442486b515e613e427f892912562a5434a85870b0a078c0e881cf06da0c44043801d027a30aa0f1c89b11961ad457984ff125224ac54a858703a2021c09e82b282ef153449988cb10d2078c0bb82bb059e0b341868311059624d414880650c5a24c415586550d2624bc1a685c30afa1a740e08b228e5b20a43c2462d901224ca155c933126a0aec44d88cb10d224c437f82ab0abf24bc201c5c30fd90aae1a6841f0576264c10385dd055616dc2bd85870b0a0fdc0ec8087029e0e6c06c8553031505de0f18937071e05dc37e892d07ca1a542c2892b06aa0da427f89290d6a10dc53f417783c624dc0bb829711e21e2c1f2c86911360f0646583c087bb01942f981330aee27ac2bc43c18b0e07444e241778a9a078c44d88cb062a05dc34485870b0a1bfc0e88367033e021a0bbc54d126624c4148831510d2226c0f18937071e232c15982b102aa18b437a85570aba157c0bb83c1045217cc1a6839307ca0da41b1820312520074337813f16aa143c49543c185620acc2018065069a0f741c983f713660d8c1e04403953a27120bbc2b10412081c100872902ee2f14201462d8562232c3168be70e5a011c0e881cf03da07241064801907220020f1c54d1266232c43486e90dbe24c449a81e305760b341658065052225ec1a685c10c5715ec0e08ba68a9b0e3c44d88cb10d21b9437c86ef0df624dc4988935125a26b432f854d0b0e0aec16682cb039e01944c6892f0b861a7441a884510861ad427f8b7912550e3e020889b119621a42fa838f0c5609d41388931177e24cc2c88af1122e24dc2fb892f13620b34032834d0bba15ec0ea8586936309b44d84ab382aa0c62388c505148d18ae1c785f50082232c4348711059a0b2c03289cf126218ac48b8591177e24ca315c041071e17d438882cd119621a41658065139e24c431582cf126a0aec5df893305220d3457889370bee1a74497883b0bba20a42bd8785181d1c461c785f50082232c434831706360a644998711122e164449889cf0c8e19342f481a5084e1f661f885848e230e3c18b829711e217d457889370e221e2e34a85870b0a24ac0e5835506d224a42878a468e230e3c18b8299126617d414b8af1126e23c414688cb156630b4494866f01c6208c422878b0fb20a245ed8286871f17d446588690e2224c413a86f912660e3c15d82cd05960a44032866f0bd22094324883907ae1e0c5dc4809958e2f1a1c7c71112621ba449b86f3126a1be449986fd125a09d42fa88c910ce2264465838f06e62024146866f104a209c41188391052211441b88490f1614cc1238b8b125e1a4c5ab4b8b89de1804039872f10661c8c52b870696af17542db864907de0f4421348098e2224c437c89330dfa24b437489370de624d413a88c910ce226418a818d052219bc4128827104620e44148845106e1fdc424878b09de14cc52f824700e61cbc39a88330fde1c8c40487070c0a295e2e585c900a10e3e38889310dfa24b43798935135a245c38889310dfa24b437c89330dd224dc13a85f50082226c4658a57125e180c3008593071e1924396858103a22674158472d83d6011c5f3438f84ea)) (q (ReplayFast.packedGroup 6 0xcb23c4c839172d02a641c80a88f0b20e43f1478390721e6239cc8450e711cd642287348e671ebc39947798f5e1e72395c7fb0e551dde3fd87de849720541254653903e194a39ec81d0ca51cee40d86528e73205c32945718ffa15c2196c7b10659092e3bc824a8e6b1ddc12540a98e7202a2399c73d01511cae39d80a880e71cd403947278e6601ca028c72b00a11c9639280508e1b1c9c02840098e1a0022385c70b00111c2638480088e9b1a4c4dd40b58d1202d2397c69317751ca633789568e4700fc5d54721802a2d92383c45115ed18b634982b08c570a4450845b1807e26f2074c03301d109a60478268832702340c94195811a0652063c023018d099e0478266838700940e141cd806a07321b0c03706c10d7e01b835e8687009c1a1441181221042021c0210085104e0488412808b008402245938d16196a0f0c6ef03c1157e04c8b98885719845c84371807e0dc2213c099084d10a604c842a81ab026421440d180560342069c02b01a5012601580d4807300e402441a9812a06a22aec03f136903ce01d80f281ef00ec07b40f5807603d207cc03b01f10d4e01783528aaf02545ea43dd80561e421c7c3d3171107765d08b9e83b7011c08d40b5859e1aa2020c0411136232c17682ef010e02d40ed827513721f6432641db80820bc449b82db071e0a3414c893303ba24cc14681da8727159c2b081a7095d0e3e1c789331262010417889371136232c17682ef010e0b6c1c9829107ba2124414878f104e0a1433681cb0b222ecc48b43dd85b61ada1c9c2db0522076a1c7c0b513e50c3e58f86b6861b068418f42b588020fcc32642ab8c8e0fd432741e18d12197460540b5808202d449982f1126e0b6c0efc29103b607764fa86b683b717d42c381cb140d05de1428b0f0d6d053e42486b6816b010417889371136232c17682ef010e0b6c464886711321be437786fb126224d449689ad0cbe02d441487dd029e0d541b789290a0a196c216846a829f226c46588690b0a25c44db840109b224ac4ca84c8816b20ec42487210d6d0106020889b119621a41c7817703b6245c0a7826304ea09b4498859112660a6432f89f30cfa0c3c37786fb0dca24d44968937081e26b40ee892915e6212c40a88130c6a17042bb8579038a075405a832f0b15077632f849503ba020c514862683bb021c20083ff12e230045b280b4829f076c48b8177071e010444d88cb10d2053c0ee89330b2224c430786110c2626e414889370cde2094413883910521e0c42486b503be0aec16682cb04f217a403281c10c9e0f5c2bd41df9136232c434831b032e067c2f4892d0c9e13fc213892b15761a5431641dd977e053e0ed891702ee0e3c020889b1192219c44c88cb029e24cc2c882911262183c30489b90de61bf449b892f02c624d4496866f104a209c41c8829106e212435b86b505ce1424039872f10661c8c38384ef14ad053e0ed8177071e226c43482990dde1bec32f86e5126a24b449b81dd0576053c4948af3108e20e441b869d09b217044958579038a2de20a7c65f0cfa226c4658869092a23c4024828f03da07ac0a781c11736160c06c827909021e2427c87af109e1ad20eec6ef126a1b9449b86f91262076c48b82990df624b44d6865f0cfa103c1c788cb062a06340ee89290a0a2bcc531854e83bb1bec14c849517cd076e0ed81df061209b413a82cb119621a4166806505760f740bb89f3069a24cc0f0829103ba0ffc31385dd0c5507761a6858b03ba075415541e3902a200a0efc3dd177e078449b81db0596232c43482cd00ca0e3c1a681e3052e23c4499829103be0da43a641df869a162c0eb81df055715ec1ec839483c70f745df81e303b6078449b893305220b2c4658869059a01941ee838f179e107c394836909160e4a0f1c3dd063a2efc0f0893703b624cc14882cd071e226c4658869061a0da45fe8c010352300c0bc848083c3076c4998291059e24d415d81770c1e18642af893083b70f740bb889b119621a415a81e304ea09b40ed81e10aae2ecc313869305660aac158455784da1a3c311808701ae1b4a0f1c8cb113605dc1ee831b0b26155c1c782b5051a0a5c47887850b62078c32c86930ab9164e31285928f0b226c46588690c1e26e449b8aa902fa1d341b48c01090116c649683dd119626a42d889ad12690ad646583dd0aae24cc0bb838f113621a418b831904da09c41488593126e0ad45e781a5033e0194043834d083e0d9c1c9848b0e510ad6465889b02ee0f7418c831704da164c13a8271125a0ad42d8c6890cc61aa215ac89b119621a449a89ad0569164e3478623010e05f4369455785320f0418c867f0f56128c5fa43e583b20e521eec3dd07ca24cc14885570f5e1e245638bf28aaf20bc33743dd86e60e3c02083e512660f7431486e90dfa24dc4968557051a19bc413882910921adc35a82e70a12164a2abc9331196226c0bb89b904ea0e3c18a819b02f223c4560829306190f761f2893302ee0e3c44d88cb10d20a442d886550cb21a4c36086890dfe15742ab826d04e2189c20c83671766073c0ee8ba9072a0d341ee455d926e0a5c2ae862706ce1004394848b08f1157614b825d13921ca22abc3e5126616c434481770d821bfc49b865905220e3c18a85570aba069c4bf87298e9a23c22d8c3e502ee226c46588690f0a) (q (ReplayFast.packedGroup 6 0x2c264880687230b941c84c8193c218da08bc02b0052069c25281169677145c59d4c7f90ae007c21780e316060a1c1228c5908dd09860e8826d04c131f616087ec98f7091c4bc4c7985ce091c35b4c77840e16e263ac00f001a002c2748c73970e1f7a638c60914c931be287879898db1b4429e853b05e6021a595cb2b04f92bfe2178afe98d70bc437286d298d30fe42684c0b8906302a633c5df0bba0192632cb710ca5318e2ea86448fab10bc06187d508ad31860718900844f0acc11382b898bf18bc4f3866c98bb08fc0d981f88f8b235c00980110f89316e32b86550999316601b898f18a9293e3758a4e98af05fc0794c5587d2314e0ba8978848b0a1c122828898a310e41ac846e989f02ec13d4c4d808e0e5a625c013002a00ea624c1a70239311e3048586988b00ac017846298870d442bb4c41884615aa61fc0ab01a130f6139864a9877030c56889a5934a09ea61cc1af042207ea59dc5fd06b62cea61bc1b1038530d6583866e9867030c0844c318f362124151859b0d6d30be27184e5112930b63bc88409857069c2b247378e6e146a614c33507ee0dc2613c5650ad60fcc06a4c1f8172115a60ecb490c5d3066048808f0c6d305e04a80990acd30561718a758bfe1ada4c3c5ef130d21e63f2894910f229d22d0c2a90b4213023f2c6630fca176c016802f0afd304604a80990ad5303e3328c0b8882117a604c35101a9300e21880bf024a1caa600c65708f12ffe01b803308dd29d63438a7493171304092812109ba262a560c2bf15811f9634289b505ae1f925fec441164525fe245897e97f72fdc27784ed15b92f3e20784ed0a9e13bc5e74bf785862fd62e7869c97e70d3c5f7c6670aed2fae38f872497d315b43844bdb86b22f6a5f3c34f0882121422d4be58cca2d5e221845e8c431a1431041b7836e2d5a5f0c4a9150125de4bb827a97bb1104221884297b710e42354bd9911a2eac2a74bd5885e11aa194c32906bd2f3e0c78990978f0aec13d4bb3976613225e2c5d50aed2f0e228865a9777103c0a6854e9773102c2e2862e9767060c2684bab83261c9c3ae4b9f82ae02b4068436187060d841c2424384f60a9415180bf02de090a5cecb97173a0f244c74a99857e2a625cec6b3172e18bc1e7898e9737176c2bf4a31857e28c25ccc2c30d3a08541514b9785ca0b8c4bc4b9187a2109a5c6c4e917992e2641288230f0627b415284bb0d712de60b580a302511f9e27a870d0fcd2d9600987b0813b027421d846c96bb263c4bc8509145613b4429854e96af16740fd46bb8046008435d810896ab24cc221866708bd2cae3c38a5302112c8e333834f08b52bde1a5845a958f167c0fd4ac1818a09fa520c51714812aae1f5846a953b14144f54a8592aa17dc4a94a63886610d43824a578cbe16141b689be94ab06f41054a518f1a211c14386b9142b036450a4a49885e2512522c49314a128a61928788942326cc4bc4871850e091c43880e8940f10cc2b6873a93d710bc23649d9857e031413d417d82fa0c6a4e2c015002200f21e3c5a5078e16aa4dec09f0251090e1218a4493770fe41c749b98c1216124dbc5f7130126d633189d8936713ac273898e93630a8413d49ad886610d438049a989f203644e1443f887e1c22442c66511090d861908360932f15b421e8788932b122422d499396aa19b24bdcabb084d22ee4ae840f123d22de54288229167115c13e833d115f07042be48ab93aa1ad2340c29b0d01229e170828691470ffc1b8489f888a0d2c19d489b87e2109a44ac2e505c62642448c12513152236048808d0a9d1ede46980150022004c3cc4009868600243db484f909e049a442c6850d4a1aa416b85e090e31d1c39848598f12211a429c1930e1a1d72427c75112f1211621b846c9087210c42289470a1e24ea422c4ff0a0a24e2421c95b128a13ec4a848399556255a41bc95709b22532419c53b0a7a0052418c2090e5d20be07184709053256c26c8950835305f40d4482784b209740df482183a6163a3dfc7bf0b6d03de0c380f6903f00b45ce481d85c21ae22a1c0810a8d14fe2a180830a7d206e03f807b0a8d205e0c380f8902b220447180649027038c47a47fd8ffa2026160869c8447088c2dc48078f3213643e24803807e00f42c742298b6e08a42df47fd9216136448447fb8de602d23f7c66716551f9637a8a548e43112c39047078d2a1c1a00ec87d00391f8e43687e28fbf21a43ef47dd910a1f723e2c8750f891ec644087b08f5f22243d747ad90f21eb23d5c85d0f551e76430879c8f3321c43cc408790b2021a3c8c8590f2100e601480388087022c021404581160112021c031008501160188044810f214c0434015802a021a009c013010d00460088086803b22bc00e47e3913e00723efc89b00391f7645b801c8f8b229c00e47b1916600723d7c8bb00391eb6455801c8f57224400e479d912a00723ccc8a300391e46446801c80fb01f400e407b80f6007201fc03f003900f601e801c80ff01fc00e403b80760072028c7ad00a100263d6800880e71fbc039470b8fde1c2a3afc7ef0ebd1c9e40387268e1b201c3864571904215c2384c8210e111d8e41087628e8f20843a3474190421d0238fc8210e3d1e3e41987e48f1720cc3e2477190661dc23b7c8310edd1d9e41887668e7720a439d432d9052) (ReplayFast.packedGroup 6 0x2c03f403d801600f201fc00b007d17a600585e88e5f002c39745ed801617b24c2c00b1309234e00589f6915f002c4e04065801601922f0c00b0bc120563e8842f08ae0cf452d881511a62bf446b84e9115e239a57ec099012a2bf2457c8d30d1a198c5e386a8902b137c47386830cc61aa415d88af05011c0e229805700aa014c40a8c4500f201d403b87b7086e13e423284af117e030c581809901261f6c3e8870308ad311603c807500ee1edc21b84650a8213e4148868306aa11ac3ed877714b620b433886db118e125c25283890cc6232c45f857d0d52030c60ec1c1057609fa5facc1d10552e9628786b49007002c4014225844a082a5c3c789167320943384b178d061a2417d4af585222e943364ae387c6314a4bbc1b30399222636e8af4910311bc1f4846c90fb038c083486d894619e2434c6930c3a31da432c6190da1215e2878af890a318f42b3481f886e143c2364817883a19123eac50f0d711eb621b84fb08d91eae26484010b6d1ea60ca879982ce05a435c4735833e158a399c4350f11180605f873285fb1d8c0e141458a2e0d6c23541178d121ab2043c5f70d6d017635c8a4b0e6d016e3828c54805f10bc06187d504f61e043c38a5d14a62b8a016c10900572b9c14440298df62efa005c00b1102197c40f401f8df219fa00ec9770d39003e3008ad8801b0ba414381730d71002e007800d00162c5c02e801d11122c5c1488145001e003400581170cde208c52e801f0906126c333886d0f562e1c216844318de2c0a00fc01d11122c5c0a28117052219bc4118989104a200452d80870cd2215c007800d003e002c43484f109be13cc3cc869500521eac25783971876030c28f844905760b1434d827d0992133456e8725073a04f43b181c3035a06c40d782850e7216a416d87350f5a0ac41ef87a88053051434a805b005e00ac014800d001600b414b81a7091e045407c8817030a020409e82b9099a133c10686570b6a15fa08bc08710ca003c006800b05fa1eac08b887d04ea0a4433788231312016c014800f001a002c0168b390baa2fd40f385c110d2072c3f684df050a0aec3cc82db0d2a0ac412a820c822f0a44337882313120e5c4128a5b018227b44158b49144e215c428801f17122fd443484f11876263c34d81170bfa31ea5fac66718892e261628bf4872f0ba406f8286822f164442b8851003e1ad435b862f02ea0b9c203840b1321021e0438b89052200bc014800f001a002c1cb8355022e0da43f141179892045c42e42fd852e0bf242ec66f160e11ba08bc0d901c6045c42e4c49805e00ac007800d001610b4217845d0fbd2e26148800f001a002c252848b092e19bc3d5886d10d2208c61d84f109e6262452e82c518fd2ce6017802d0af526b622184608e6b262442b8851003e26b456c81ad035e0b9c4f082470e692cce164870d0f4521d60e581e8828b003c006800b028a21d258bc00b001a003c43ac7dd0cc6207a430c65d04871bbc516414590c2021c00e854b1112003c006800b028a21d43d882c105c2215c428801f0fda19bc4128823144e296c3c189ed17321adc40e8a4b17122a641e782430fcd21d60a282c111120b84007800d001621d42468499094e21b443487ab01c6030c527c287143b287413d48758df6201e14c867e85fb00ac0148c48828b00ac014828d051e0a4442e8881094e3122043c00f001a002c02ec87509b21e6402e800f001a002c2748c7508861f7a02ec00b001e003402e8874803b003c006800b028a0bf43ee801d05e60bd4043800b001e003429b852d100d007617e801d103e195436886eb10ea002c006800f0fba199c27488688f53081c04342fd85fa1ea414888810dbe28b23d4c00f001a002c32e82910f610bf6331801d028a1ea4436800b102e1b7c34184f9001e003458b842d0da20b6c17e87ab0603038c59c8b0285fb1aa4015802906020bf408a47a98dbe1a0c6364145803a0512281c6590d9d05160a2881e85d7039c2364145801a002c00786550d9e1bac36f88750fba01762748c8480b32624144401d801e00340058c8700b20bd4041801d0fc6293c29e86d30dbe1f7430c800f001a017400583bd100e1124641401d990e31cc02c800f001a002c0a287b105222814007800d001605143d882f5005600a43d4885d03360074369818713f100760cd82910d6200ac014800f001a002c37586df0dd221d43ee801d0cde20944118a2714ba0bac599846c85d7066c1488163005600a42818b3305d5321633387de85d7215c428801f048a0bac14347a9801e003400581450f620a4417a81630d62215c428801f01c609141438c850da61bac36f86e90cde21d43ee801d104a208c5138a5d1606140c175c72715b21ea45fd82ea990b13e4360cb030eee20b4568414585ea003c006800b0dca1b4c29785390226197440387dc82271b945164059801e003400586830d1a1f74403868d00b2002c34781450d921b0464382f5010601740cf818b190a03d42b38565094a044c06a86410639321636486c100ba159c2b2848b0c1e0352639c00f001a002c2168c850caa1a343cc843118e53216007800d0016321c17a8c850da61b7c3ee86eb085a020c02e8619077a320a642c00f001a002c29c853d1909321e3128c8699131ce44114c878c46021a642c799086e21b2641c00f001a))))) (q (q (q (ReplayFast.packedGroup 6 0xccc47389f909e6290456688de95a71ae40b8c17108d92b3656b88230e0627b44128a271116022442a8bb115571fc45c4899094830ccc473802f0d5e129c47184a502d223ac56b882313da123c2298099012e025437e839309f21ae416d831b063a2c9c15d828d0fd91abe0b488eb0666239c03b807500f2304437d88e3191e1aba4fcc33309e2239a08ec0950126014c08e811b015601220b4c6eb0666239c04c80951906159a017c9f9013202542b3802f11d60ccc64188e6805f27e404c8097012a00bc46f856709f205a435a85f50c9905a60b48099012a27e42b384f9085e2d6c45f402f917e05a4217833311ce00bc4718ad11046297440a870313da209451389f91116026404a808910aa2e2427984f1131e159c4bc84f9163900be0b489f9182222fc04c80950946159c46384f9085e025c04a80e316060a3c3f0802f16e20aec59f899893f32d3445f82930cd20ccc47384f302d210bc45f846508a6026404a866f104620b44f68a5d14a62c0c27c8563095e0dcc07188810a96222c04486fd0dd6237c47588150fe21cc4393871f0eba0654022810a8fe317fc3d9451d8e1e1fc428e481581c2146423647eb87da2aaa381ca5d13da290228dc451027e1a542664169919e05a447186fb182d05a645f8c7b0fd6146c37e88df119e1c0c40a89f911d619bc61d833311ce208c4f688cf00ea01dc03c87b708920b044618695099a132409f8acd0d3605a2566c6950d6a2be42fa88db0b720ee464649f98dd61faa40ac33309be239a381c33311ce01dc03a80790e051fae467833311ce026404a807700ea01e43f5451b8a360aec63d85c106661fb4473451b919e0ccc4738099012a01dc03a80790a361fae2b387038a3e1abe26f87b68a372b34467851b118e122c585451b917e170402a8057066618a42f9851b18f6233c473807700ea01e42c88673104627b426f87b70a3e112434884c90b6a2b4c35c8c7d05b62b7a28dc8cf0132025427c85630916231c4448ad302d3233c04a809909f2158c24588c70b2220ac5a481730666239c2a584f309be13c40b4851a82e70f8c1f6862e82d320b4529817302d2030c14a81068a37222c04488550a361fac3f8898f0e1e09942ff863086671bd4199467187721322199c099012a30442b384f90d5e0ccc471867111d61c0c14a88bf094a231c40a88890bca237a444c5910cd5205641189ed0bca176c46f8af911b51c0e19988e30ce223ac3578099012a159c27c85e50bb6237c46d89f515f11bb62ff89788dbb01140864671968601d403b80790dba1edc21b833311c6026404a856709f23044376849b092e22fc46382950db619c458088228ddb0ccc4718b430dba026404a856709f2304446586ed094a231c36d87030eee20b45a2470393d60a4406c86db012a024c3388825102a02e44fc46ed8e06232a199c099012a159c27c8c110cba123424c84a3094e22fc37686830d520aec341865d0cf60a3419988cb0186233c21781c105022c043c043338afa26fc199865a8ddb304424684a30d5e026404a856700ea01e42a486870cba01dc03c86ed0bb6189c2c28b8106e11abe04c80950ace304403a80790d5e238c32e848d0d4a222457446af8d5e324633188888d5f1aac15d8099012a159c608807500f2198c35286870a92123c24188bf1876232a355c6af0caa1aaa647c099012a158c28f899b119d3236104879098770a5461d4c8b8132024c1a78394990f103c4634c8380ee01d403c84e909be235c29187b698ff0aec1404c17891a30425a1c8cf0a52305a42cc43710b21f5258ec2e70bfe1af251cc9ed147d266e5a188c7163a036463f866f104627b452e888b011221544cd88e719061ae435a81710bea092451c85c10fda054c64388cb085e13c40a28979058a263a643c667190e111457b4c8788ca01e45a94a399906119403c8a390cce15dc1a58b5386e2161251cc8cb085e1e54235499b963a036463f866f104627b44cd85db0bca236c46f8c8315f1266e3318b43163a036463f866f104627b44128a5b0fa2119403c85770af20cf40e08b5311960d2c1b8899b00ee01d403c8be50f6e143c51c4b53812a024c21784570172030c5a94c7f812a024c63f4b1d99062c7423883550e321194643866e963b2d0c4638099012e02543ed8a7b0eee289c424882d0cd6164446f86b50d7217d416d86490b821794473866f0d3a0a3458e4c83813202546414c87812a024c03a828d052622fc642c11b023a02ac07c4b438132025404989db07320e6c4658355067a10bc64287db0eee1f4441684570cde02e41468293168532162178099012a11ac641c4f90a0a158c46b4c7f851a046c63dc293117d31de0e781e698eb09d432348658d162192639c693041216f2637c70f101529d611d8a7498db0b3409b816098d31104330848708b510fe21e843e909f13040b6814b109d319e2188b8698ab07442c34c5385ea1b4a625c6df0d06312631282f30da12a963798aa4988b109437e856a8ba3014440285d096e70b844c08b7305092bf62218c6913fd034e05780d28dbb1b7457e4bc780ee01d403c842d088611ac27d87b693ef18642c2400b8016312a4c3c00b130d27160058c66910b002c44249c180162712418c00b106101f6005807c9037002c40d47bf80161efa03dc00b00f500ee005803a80ff) (ReplayFast.packedGroup 6 0x5a64718099012e04442e0816916d2164401788d7081e012419e81110b86236c56b882b152e0df41aa89f682d300bc46b88e30222222c044885511d62b5c4158823149a2d244f684ef0e0e237c20785cd0b9e164452086ed15ba142c56c8a7502d11c1e01788d711c623ac56b84ef104627b408885c1005e235c4458099012e022442a86490bea29cc35b86b511b60b9c284850b0b9617244c8404993860124467857715aa237c38388e30b2200bc46b840f00aa015c53885f311b617042be888910562d2431785f50bee161c47581b90d061e3c32d47078092233c63488cb00aa015c2bb8ad514e217cc46f857d038201dc03c8b43173a0db43c8811311d6189c2c381d70cfa236c2fb802f11ae01dc03a807900ae125423988bf01860a3c13e878113da2be44c084ff11861c1c3db404986e611944e1857d1336015402b857715aa29c42f981c100f22e741aa837100320cdc59f88cb009210bc45f80c3051e2eb457d827c973b01dc03c858b0b0a075c31386d913e52c8603c801b03720dc42c5499b805e235c4e1857715aa237c2078a7111b61704232837311c616444cd8b9d11d617dc5908b1c973b015402b857715aa29c42f9857d0d06196c03c8447088a0dc43c881b90b15266e01788d715aa237c471805500ae29c42f985c108ca01dc03a8079119612ac217866b133620ac41188eb16922974341862f0bea16141aa837108d60cdc19a84f909f613243db4b6991be183c32449c38cc6239c01788d70cce270a58ec50515f129c62e085db14e12ba623889d514d1034600b80d095ab17042f28a718222239a3ccc6630d491bb601788d7109229043fb888b01122154277854f0d6a263c3cc86ec9483142451f4a0f8cc6277c475802f11ae01dc03a805300f2015c46d8af909fe13e43db86870892286426486ad077a0b3c00c814093bf1a0c4ef439b89260e6a088c02f11ae04444e1c4e911951b16160801c8d87030c147827a8093014c0248095012601d414e811d14820452088cae9022200641a584450d86238c333857d0382283c23046c398d22cfa088c11115d2231c333869900f21b0c1b885850d8a044c47146c58c1e237c2c8829114e11b0e574811116861e4458e88c70cce1a6436188e305221b142c2860f14e2164446f46c3938628bc361865a8d8b2ba408886c50b060d5458e88c70cce1a6401788d700aa015c148866f10562a5c56a88df081e16441be833d0aee164c2f94ad58132025c56a46c596861e4446386670d3200bc46b80970126015403c805703d6161c2c5828d0c32183c1aa837111be17cc2078577067a1b14471859116d219ca362c9c30d8a28ba5a1c0970126071463b4b1d80f22c72088cae900f204442228b1d888e11045a1411191d62c744618b4511c604445c0c81d169b211c5138808968b0a4463e4a0f81720a445074b3f8cce01e459f846106962d0e3c8837112e12cfe3338053167e12840684b3f80a619f4593c29d01a12c7601788d70cce01dc03a80790cb61a54585c4d90f6d270e21580ab13852c0614e867c95d3199c01788d716fe276c1a78c8b06d2238c24f857d06aa0d8c46788bf03820714149879115a2111c412882314b629744e388c315be23ac282882e95bf1a3c32d4111805e235c27c8505119e10ac2438a810222270a538c667005e235c02a80570bea186430785f311be29c46438c5e959b294c08646818df21a02520c49501f127e610485b893cb11244f2478f889a112c3c846af805e235c2208bc7119d181e637860686671a2432d41698bfe18da017c169169a025404c802f11960ccc46384970ac601d403c86af11d6323c5fe85488d5f1bac0b4433382d21bec47186eb11d61bf446f802f1196026404a8889104627b419988cf090611042b184f915f2236c40e88c30aa71a4c5ba44f589ca138c4c7433382d21bf446f86eb11d61bec4718889104627b41b9802f119601dc03a807908ca266c2a986af0a1e1edc22183330d6e17d42fb88db0d2213241dc8b52866700bc465807500ee01e40b486eb11d61abc28787b70886146428b86fb11c6266c24d88bf0aa61bf446f833311ce22244118a5d13da20ac5a4882514b6289c2c8854b1116022416d86b313f2230c34a84c913fe038c14987f118a225e43c78a4111b6170c5dc869d02a613d2520c13f0d2a222c42a83b90f2206ac104870505620aec62749f9805e232c221882b16922094513833311ce23ac46f888b011221545fb8b9d02a61a742e188db0d831a445ba46af805e232c0b486eb11d61bec471899b093622fc37e88df1112208c52e807700ea01e43578b290f6d1abe0b486eb11d61bf446f882313da2be446d802f1196110c348802f16ea232a0b4c02f11960ccc4738099012e02546088567093213e447181690a4623ac35788df15ae20944118a2713da1ad435c85f505b6192c18d85c117a11abe19988e7013202542b381690a4623ac01788cb1822120c467849911c613e424d88bf15a2208c4f686b905b620b45298825144e12d42a580970112215418e831b051a0aec34e85cd0b9e1f9c0a8814d10f905a601788cb1822120c467849911c6126c45f8099012a159c27c807700ea01e43db84370d8100be0b4802f0132025403b807500f210bc21888cf0f6e123c28f856282d305a4475802f0d5e129c471848f119e)) (q (ReplayFast.packedGroup 6 0xbdc17c80128997097c12b85b882af132c32c84ce8283055c0a04ca9926210bc49f4ca7920e10bc4824ca592de250c2828958994725a449f850512a9328649984e912ad327e4a0850512ad2a6e54d86b8993b0b3c3564c9b87921f9a07cc17f016203e264cc06100c60b624bac6fd12e919c6348844f0ce10b7e16e82df12f1325e37a86a88f5f14ac29380130f5d310637e8c40992b0f5c2b54afd88862bf41c784d09927118405c8c8f941609ea646c43709f611aa645c497164532260f9826698f7186463d4c87838a26fa641c47908f60dbc077800a98ff189462a4c7b8d161b5a448c121112131de1608809185a0a92637c78f0b1531a6331896e98af20b43fc854e985f15ac29380d4982f0494054464b84a2192a3d7c011002a1eba608c61d0c36002a607c7630e492ff630786e90da92fd61b6836f17af004401f4bd18d1a2f5a5e3c06506a2116a5d5c06102b603542b14b9d8936117a4edc6230c4a002a1b2c36508fd262e29289da847f06b411f821113152e4614b81a70231003e301800e931707344c581c294f319642df82290125288e24c8a229147161c451858a89eb20944118a2713da13d453c85fd16ff144c35a4a7997ee30ba27ac82313da30544128a2717ee1ae4525851509ea25e2281c6e90cb2140c30b861500260bd453c4b69840a004a281c6590a061b440c4852d05e6004a5b2c1cf037d209e413858696bf18943684b43837a161a59fc1c70af10b4e16682cb00c90b4616982d100c92c9e1cf89909617073c2c747e388822c2c2c584450b0e0ffc1b884470fc62c8632b8b15869e2c4e0e2857c961711042238445039e1f8a562c6b714962b1257fc78317690ab61568a0e930f255c26a894c805f00bc4c34879805e21e24e2c02f1389221601788848fcb00bc3f24831805e20c23dfc02f0f7d004e0178012802300bc0084015805e00522f4c02f0bd117b601785ec930b00bc4c248d3805e234a2d8c02f0b6122be01788ae807300bc01c455d805e1572032c02f00c9178601785e095f7198c32f896a95c710bc644866e95ab18441b3858894e71a0c3438950906700bc00a8b648f6300bc3d8853d0a7600423d8c02f0a7a14ec00988330f6129c64fa87d494af198c342898c94ab00bc2f085b890a318ec4284a2f87f6112426440d78312035a50ec5bd0b6e096410540f581ea062a3cec02f0026004400a879c941f095c105401f8532007a4efc3f7066a0eea1dac01b076a08324edc02f0762019409884cc9387071441349c18c4a1b5a461c17f1185190e2b286430ac5266e37e8c7493171d9c3b04975834e15a2475c1890acd239e01786450846234c35540f181e201ea471c3ef1721237e170828a91b703ac03d48d7839e07a2467c8470d7d232e0c485870b0a0ff402b48c786d23002461c0b10281002e0178011001522fe5c6892d09be251a445c3ef07a210a2397c02f040e1cba42aca1d13311f760178013002a00443ee4791808e07b23c7c25d00ab00bc02a4707851e26620dbc667036d1bb6017815700c91abe218898a84b70a3c57f4225811a2eaa0ddca6514ad06de2f38c4282d3184c62a411d81222b8a04cc6190b1d025e2418c0e812b08540db409384aa2952044c1bb044901e60588c5680ef2a9c03ac02f00220054009880280af00bc12d405580262702024c93512de2a744a1402f8092231c02a88e316fe232c32f802f11ae1e3c51640558092231c01788d700aa015c03a88cb0cce0d3c4ed8c8b0132127c0b4857d06aa233c45f8ad514e2070414a88df11b617cc56888251046296c4f68a5d163a1abc47584610dbe1a0c05c8c7f0d5101d6148802f11ae1bb4473866300f201dc03a8097012a024c044885509aa139c27587b70d0e19bc41288230fa2296c4f68989023a07040f681e70af215f414b81cb14e20cf41c788bf050a30ec06182db0576087422b831b184a10b436f87a5099223ac16484f91039047602488c7162a237c3318453012a09f413c8b1101720aec45f86a90c420a5c08e86df11b6064447585f716be1ada376c02f09d2235a215c1c107830cf42bd416980922fcc46341118cce0d3c230409980922f9c463405385c20a12024c04906e601dc02a807900ae05a432f86ed0e0e0d4c0298ad514e217cc31386ef145e2d4a029c1690132025c02986f90c9d014e0b488df00a6236c08888e70dde0f043c841118b860442029c04900ae0dcc383835302d2197c2bc842b00a51e4637787988857012402b83730e0e0d4c22381690cbe222c32d868511cd014e02987911642121c2158b271501222e01788d70092015c1b9870706a605a432f807700ea01e4223865b0d222c2a383c02f11ae01241a588cb02d21c1c3c7c6ef09d2239a383cbbf02d11bb60b486db8dca2efa0b4c8e302d2239c36d88eb0dda1e3c46f870711111e3e58988e68e0f208c4f688e70db623ac376804906e601dc02a80570e0e1e3c34285f50b7225d41a98983059e2d0c105478f805e235c2c8882313da239c36d88eb0dda01dc03a807917e21edc473868711d6198c35682cf1302230a383c02f11ae236c5078b1d119d1bb601788d70b822b5453888df11b6103c2c888890bee2fd236dc663005e235c024833d0db60a444ef8ad50dda237c2fa840f0ce620ac54b879506f91bb601788d70b822b5446f840f18bd) (ReplayFast.packedGroup 6 0x343c28d865f07fe363c6a085811a9e15f41a682d284b72df4227851b100601f46cd86570d2a35240de8be10bea189c12c82b10576341412d8da1926e256c541c4e912dd096e697825b125224b449a8af31506306a12dc25b183620ec41a872d13da2be44108505190f1b0c47b425b994a250c12d88fe90072df428d8c8718de113c4014b7d8d2a2df26cfc4e912c1367601e803f0b15366e32e86ef0169366600a80131b01343e0428083089e343c2644d978a36186c338883100fd36560098803807e200a6c9c58b0b0a09743134c6f90621874009480398de200a67fc5f7125d2a16542895a837b1a542c381d3037a33fc03a4d05994634126c8c58b0f1e16126a4c3711a9226fa6c7c3fb07ee16126a7c6950a3613242278d411a9d0ffe2c383ff0b1535266a0858a8673055c19c83d31a9129de34a8a769b1b1a5412b4d8b8a4a321a609cc130bd1301660286b89b1308044e285bc9b0f00e40f64d85846215dc1ea8064846315f41188576990f321c09e851b19fa01ea643c0810106321a14ec29d1501360e43b88a911b226426c0c03f007612026bfc8ff1afb0a3c5884d7b8532274a12bc257056d35e6061810c9aef0a7452c4d75818600b26b9c1c90af135c6372865d016935be1db8cb109a135b614d84ac878317041e04d6b80c2017c2f942ad8b7e32c41564d69844e08326b3c0e505112c062548b00990f0ee46434d658d721ad416d85f51061358e4248a7b1539183637e826f0baa18343234d618cbe21b26afcb090e0d041637c829904ea0ad42a381890209157e326855f0c8d357658189008fbf004400a80130fbd10a61ec84289ab71a1c55a4d5984e207243c8442b885609fa6abc22f0af53556252819d0ac9349e1a6806487c70fb41f1863494df10845374b8b92d62bec6a846038c062e2a64bc6891a4d1c8622587208f570ee43d54ab58cc61bd464b8ab511a519fe254867e9a4f09b46934c9d8d1232724cfc68f133d28e628b8a388e430db43904d378cca196a686c5251a6d10563498414990f1a54686498b8036321a473c6911315180637e88e6886b10d430047e989361fa20bdc69102f534e62978d38992f198c64b4a558d0a295243cc6f510f12616343898497db1a4c5f64cfd8d2633f2663c663198d32b61fe8cac8f5f14a43d743b5810a0ed23f2c6f50fc91e4614b87909aa7027c0fd4d518bb6351e2bb8d470af1353e22789be9a9b32a449f88fb19462c0a6a5c64f0556109a5c2cb85125135261ea857695d710ec575485581860a3c42a4d479976351667080890b792f8614e8be09a871bec253867f853619fa43ac1c110e92bfe08f8afe8e7b1ddc39e4d41837200f269fc2e1120908ae115822f0635293e07280bf149d34f617982f5106534ee0ac80649a731bac6294d37938a16bc0988156945f1a34517417b876e08a208dc17b030a046a69ac2f305ea1f72699c271062934c617986d49a5f33ec4b04d2d834a159a669c29706391b1e076803a855b1a3436382ad09a52d5e66989ac8fd3033c5ab44f780a21fa427b4d2b85220a1a694c209037d349e16782ed0aae0aca0bec18902f9095e12b82b28f8b00543e24d2585a60bb418d4d238886199422d4d218582243268fc80919e5347614b81a7063d1f2617682ef1065104e56c854f0f92104a68dc20100c91bc637886aa9a3326044874d1783c6212a68ac4f309e22b72689c2c10545344615d8af49067004441944cb889e114403d441589961052681c2ed1a05343e1d98014987b30f40324d0d889e005409e84d28e4311e424787209a1724b42078916930b19744c24d098802189a683c5210a4a005267dccfb12a53416498893f04b623ea681c26f06351eae34887aa9a0324cc21789409767038c14447ab889e2ecc3d58ce1002933fe09e82b88b1b2be42fb858c899f133c0e9801283ff07fc0df407d80fa01fc03d8cbc97d32fa439843938dfa0e4a67cccf9126133f610482b899f713a449744c5898a0ae2267c4cf0025150e042854295fb110c6698afd071e05060418140904320844a14cf992ce13a44aa4b938d1a1b8c5c94cf78892147c2644cf58b8618c2677c81d19de2432058c0b1007528362248a0c99e7244c678c90b09d2241264fcc9f12d92926524893699df2be448747ab8d221eaa676c0cf08bd33ae0678b9c8f570edc3d54ce992161414483422d845a0b62673c691076e14842644ce58546338e0b68128843718dc10d862e939724b449d89cb11ed07ee15382a5048207ea559c1591565223644688d4904324ec27489288aaf0c5c18d82970aad200e03a8821100526964d2866c815702ac01d4ce18b6e09642de4cdf852209ea66ec943126a272c47f413b827601ea66dc6250b1f07442c74cd9922a25bc66bc2c1054d33565b48bb699a713242688cd183060502667c2e1122533364a1870711fd26163778984999724d421789429987020c6614cc9920e038c4764cc78d1a331636f89848c97097c3254cc3810a0bea655c91112be25ac6558964998313a44978c1b126132fe2408479092a01e265cc91512de32e44044cbd8c4e01d265dc3d306620d4a42dc2a512211aee35d885a9973258c2e18968996f1b144874cb5865e0dc2659c3d7084d32c6227845100fd05060568140995f32844b54cad88e60dc2655c5c31011133e10181be85ef))) (q (q (ReplayFast.packedGroup 6 0x151c148827c8f23209442386bd0f21261e1a685771b0a27140ab8843080620944238cef0f232b5c4b644039086289c2a38cb9080633bc4d78849125224ac53d8c8c89531084023829715420c1c0f5879100aa046c17a84a9094a1bfc0e4863f01d63504401c363068e0e5231fc66300ca00bc5de4547930e24ca210c047052e2a8413a89fb0f2201540e4804704ea0a5c4fd87910842066c03280eb1a820d8c1a383950a8e05ec18f818502be04522a3c63f0b0903ae14b80c901d510860308421069a17a440183948a831504005854693cb06842a649d7960e27aa4e0c431085e24e24d8c94b12aa1eb449f49af917e13544a749ab810a020413681eb00ae0c52075c0eb033606424cfc295017609f2419c66114451b862188950802311ec07780108d1b0a64540467b8d8a244232eca4905d625120b2c16702ca0a1a2ecc2e901ce34aa111c5d90446191a19cc4191465002e19c89d70015148e36188ec80171a34005852306721b4c69c825a8c3f17242e587248a6f2a1c14243398dd6002a0bdc19b19a5002e3468537001605ec17cc6190dca1b3a0bdc68d0016197c5b3817b0016270417c867b00ee16c46c8417b8d1a14dc00586e105f231ac005865f02f6113c2288d4882f7002c0bd865f197a14dc34684c885f31b944eb417b801614dc34686d917061b4c533861902f6060432e833882f705ec00585370d1a1b645338d9082f7002c29b8b830c321a3436c8a670da619742d881810671002e635800b12ae24cc4d8817b0a6e1a3417c8a2f135d0be6005853702f61a344e0883305f226aa00ac8010b4d002e0bd8537002a002c5178584802b002c1b7817a801714dc4e0817b0016112400882f518f5002e0bd84490a6e1a344e08011001628340bf84cc8017002c29b817b1382112400882f9002a31ac6d58bfd17a217d41b48cf30806367c30f84e912cd187e27488e5110624941488889081e1644412882b1046317c52d8b49131217142e389d90c6e278454f44038806256217cc4490d1a060426640158a6e1a344d5401180223662005c17b0a6e2704224851b002a2f44346800b055b04f4266401585f20bdc00a8d808017002c2d889e482f7267c1568c5b076e187c346817b196316fc0498586995f04a40d782a698b7267c4e0853718b52fde5fb8d1498b731ec30c8d68855b14dc4cf89c10d1a31ec30c82f90d9e01d41db8cb102f60ab24d8c4e912d5267e663899f18d632ba4cfc9b11b5a267c346853716da13a4201c90b12a6255416082910805267e29b899f0c461a3429b89c118b6365600a8d949b6f0a445714db5984a36be3b281c2936336b466389b11285318e3928add0e12318c0728244936310bc4b08959116a220c47284b5052219bc412882314b61e0c4c48a5d09d60bac6d789130e7215b42b784e71b66039405f80a9136234aa6d9c7010e122b743a981f3057a36c609482a69b5f1a3429b89c1133e188c3ee8c5b827a316c19c4dad998e36ae6358935125e1a3429b8b6d1262170c1488c7d008224126d4c137005d318e56c870101ca220211fc23f05452a8e3c48aa296bf0e3c6c248af915e072403242eb8a0e0baa4e0c5370d1a270229cc60b18c514de63f85370a722d7c6cac0111b29057618b831d05a608cc0ae82d88b1f0d542c74d0b9a1624c25d9c94311fe0a545d94da7839207920edc29703b536964b382c1121d0cee1b1833a9b47199c2bc4d9b95b22fea6cbc6df1109338e67182a69857126c615431184e20c426c5c03903cd08b618c822d063935c65fa85849adb01e42404d6985ea01d265ecd8f071e15dc6b58d8493830bcc4e04c6f9012242a5b6c60f16d931ae346844316e9314e0cd8b60972713241de84cd00c2230a5bec3350b091b8630786e096bf14dc29c80149573128414e49d78d1a14dc533481b8cc2044a3efc66113ad19ee372868d0a72314a2aac61d18a906f66c783351b2104164838ca7160623b203ec61d0b7d00fe34a803f00fa14e4635407d807e1a5437282f11ae231ac5af8b930a6e1f143ef84e90fb900fe03e81bd0a4a00fc29a81048573020415c44cb9ada19ea239cab9002506f601f86f900fa29dc6c881bd0a8e11cc40341bd94ee06f40098d8a837b184c1378aaf139e1554692403f80fa00fc09e8189037a33f426581bd098b197c58c41bd80fa00fc0c4813d01021a5415c80810106189c0de403f80fa13145be844f08a2112401f881b1962151a01fc52104b636446378521007e362a262c07d0d2a29dc65e825b04aa13145be4a7787fa10042c242b99ad20ae201fc6950c3a081c2df8a77077200fa6c5c5251a0e00446ce425384a6093c2c3425584aa09642c34d61928a1c1c4804cff99fe24c2516c6fb1ac101f603e8b7d0cae1bec5164d4f924217dc48f4d17870e158a687c2ef1b15200e2c1864880fb01f44018d05839e0ffa658c3b70c361d32401c07d1b1e01f46588695099101f603e836b85de096a185c44f08a2367212dcd9100ae15742c340f584be189a03fc5a31a2e1ada03ec69500fa01fc2248a9504b62ae432d8013027a316a03fc07d0a3603d430883ff0b0a0dac0e7807e81eb146c34a86f904b62ae4009813d18b60acc33d829b061603d212dc51b1b3a113c34a84c9099a04f46c88335007d01f603e844916f901f634a851b04b6365c687807d0d2a) (ReplayFast.packedGroup 6 0x2c26a894a86bb027424f89310f4a208c52e89b108ca32a417585d901b220b43fc898913da20943e883730a9603ec4b48ca317aa13ac2738297008e297c2098ba306ba06340c981150eb202e4606834308ad104e46e88ad044a104a52fc2e7048e1af24d8c54b08ca2a744d8800b12d11e9662d89650cde176662d829112c9027662d854b08ca12ac646896918b602745448849149a365a04ecdf908ca152c6468ca312d2114c62d89650522365c4128823105a296c4f6898914ba1fe42ec809c8ebf0684636409d98b6259407d88dd115a2bdc04e8cdf04fa08740a982c90f3e1e9456c875f14bd027657b809d02a2031c39f874115b21d6c52fc19314bd37e6232854b191a328c4b48c5b12ca03ec46e88ad10f6365c4128823105a296c4f687f909de2ec457b84ed16ba0a441628bd30fd93236490800b1296323426c89669b2f2b5c4b24c8d8016316c4b286df1b2e2574148866f129610dc332854b08ca2374456887b104a208c3c48a49131229742b78c8d13620d541ad80e5016a162c382890f03960b7c1424df78016252a6fac1231321316e14d8c5b09422a0262dcc5b0dde1bec67c4df38dca316a23bc36d08ed37c60c4825a9bdf0a645ef4ded86b62f3a6f5cbd10b1132fe5878288855b1a5415649fd9af605a432b865504ea1be400f848d09222a5401c8d950abe27f429a8583197e1332656ca77195a364a6f4c36d0b09379e0cf852b0ac930be617856495c306cc5704de5839e27226f1c90909aa2412593c3a1164d37863a5810a9a7f34fc49b4ddf85c226626eec0b71b39148e2918904951f0d5454746e18dc224da127c25d049e191a6edc40108ed37660d386fd063d29864448a610f79375e0d384a50ad51e1e3428786975f17dc5d74dd58dea1aaa6e9c4950539358e6b18b1c9ba31bec2564d518d0a35426e4c52d1b91373e3418ab49b9b10042a04dcb963e2be26e4c52f1b29350600d88a2900f006c00b8d410af1132e26588069b8f113432d4b9b8cc62e6a632cc650509371632c85b907f616f26e1c5b90b7e0f541dd444d889a112c6ce4dc183123652168c2db05a136fe29e8d949b7b12645e3845f135e36ee0668d9c9b730b4c1594ae5859e2b926cdc50b1b35146e338851b1b392f365e6892c856f1a4c10482b69a5b1bf46964b21888e11145908d9c8e6b14ac39a482783a6209a6d6c36d1b5711e4293847788fa11dc23c41798a562fe40bc85629b3f24042fb88f89b33113422589711b393606293852b1b21061e23e8479030e35a653b8d909a93186c30e8d949a4f161c1ff86269a47120423d836909652e3e0c48b8e91d71bd40cf88eb063134562fb896494ff10dc53f4cd384ea07925adc96d11fa253448889410a1e10dc5ad881c98d71174230844109611efe1e885b680b3175413a85d718d618244b68649188e072c2c283f1084e10845328901128a0a4c071866f00b2208a2ebc60900c2018c2eb864907a21efa635c6fd19a51efe3df8c6b0b75334e30485d518e9331e16982ef063531ae0498c4698c3069c25281da98b70a6c4f94be5926e137c4a84bd79266137c4a64bd18c2618446ca44af8ace159421284ae88c71bd4469831888bb117432b84629797186c03b47bf8d261efa5dec9f510392df642b884d0ff2143c2a5888d108e20043c185f705c20aa426b84bf0b56169c2b6856f0b8e22425b3c60f14c92d4e37385290da9285650a88a6960f038c4cc8b09103d27563ea89d5103d29fe2878a7f0fa92bf6019803505112bde35a82490d7128f614b8a3c955f197c50d46ed88b6117c1ed86ec866f228c19b858a88d7172c162869c874f10dc287884f08d60c9c1d347878bc21ab206ec437024a037405d8c4f0e561e1a455c81f0a1e22aa541c66508bd295602f820114a9292621c856d0f1128ce1aa882e93af275c337447f89160da423f4a2f87ae159a511c49b135d03b65418936807703bc0768473007511de23b81871b21283653b8d91030e11f24fdc29504f526d64a88a7317ca2bf469149af8cce2bda4c3c8d1001623a20ddc1d7037520a60fa82a28fbb2df46c78b528f8b20a44b747919276250c26c89388e23113c2288d9d0cff073c451457390922c344534561927610bc496455d8a0a29a44ea8bd48953143c5ea44599492002c1dec3bd138224a2201c81312710ef64e08bca8733094c55743958a5215821c4c69513fd0b4634482d105650d9622984a118c22ab21a9c8bf129e256426a8934866b149c1b242ff8ade1e2208dc38906a60dc422c8c0a81d72454483890b0e2223b2057c33500f7363c1de40759ab2349a01ec047052e2a8403a849f0926129401e40758732046c1b18bd680ab24dc5248456807b00f417a825a807b35640238803095219fc16d8421052e2a8401e8075033606141778189030201ec08a8573015e03ac0f480650c7e072c1a6857b072a15f44e283550caa133442184030f1a211c6778285052225b201ecd59008e200c2548421052e2a8407a855d072a0d34032803d03d607a417f8573136a0bbc02087dd09d21f1201ec05501d600f22aec297008e160c2ae81eb03d20bbc1388573838212a433f804710060b6c210829715420bec0cd81850312060408a80b900f60324032863f05b20d3418f839503aa0d544c386550ae6161c2fa80f5143a0ec4421879114b6)) (q (ReplayFast.packedGroup 6 0x5e404d828d162607140e7838b03d103c64b2895f0bee01f449986b1015a0a7c43f88b10caa262c078846506da26fc04d81c105c2260442488470e5a2c345038a270f061e146be8cab0d0e253421887890ade1c143a2876904b203a446f81cb039a08d469342598a2a048c2d041798d6214dc0bb8627046a0732078c96512be17dc1aa80ad053e25044c08849108e29ec51384a90bbd01f60bc807d124602b414f896505c203c41aa825912be17dc35b8849108e29ec51385af1282308c4a644c39506033c0a1802f178e2cfc065425992821a4453f894c81e302b417086b112820a7c43f88b112ca162c2c28971039617d44c08849108e21345868a270ff2237c38380e711fa09644af8d93195603c41ef8687093625344ab8c9f081e2eec5be854f03ea089212cc6590caa1a1434885ad12d61fbc0658b9d106d03c632c86551b26363c44f80978196117a03ec1790cb2130c03e8097141a27c204bc96512be17dc0568981108e289c4248b0d05c21ac432c836f06da025c2c38c550396073c6ca828501e22fe40c18ddd051e032c47e40978c4e270c04080ad053e196432a8cab0d0e09645fc8545012e36ec0178d73178d096606c86c7050e0a3c47e407d815a0b844b2895f0bee248c35886590caa120c244895711fa103c2d98839103a0a3c424884d02ee2c345bb87f90396229c2a7858b0b0e349c080835506da096403e837f067a15dc2308dbb005d16ce4b2895f0bee0a7c55f8caa89871a14348896b0986131e2418836898706fc348894d0d0a25ac2aa8659098611f45fc8bf50a5613644ab44c388ee30446b844778cb2020c23b80f0837f19540e281cf0af216cc0df41798cb205e40e3894082f305e44af86910d6202b414f865908ca130a0bcc6b10cb205e44a084c71916327a263c96515f2211c5138597015a0a7c26385df929a16be3438caa898f1194358829f0cb212d4261cb23093e2d6a056c9110d26257c4b28695129a1a3c4b680ad1282215c4248a7b0a1e10dc2618689098e16bc58188fc8b5f25ac32c865509b2255c28dc49b099f117c0a180ca815b130c32c80ad038f12145914179890a196459140ad9222130c3448695129a02b40e38956815b133c24186590a3611e41b787c902f202b228dc4cf0a4e14ac3e48d9503fa02b2267c4830285080e6ca81fd840601f20e3c4d912d502b632c86550906071c293852b1b2a116c22f83511b7602b4169806503fa0aba0e3c4830cb2195423d80ab08bd05e632c848308f20dbc32a845b08be0d445d5806501aa071c0bc84ce898f1a4c34781c5039e209c69344c392221a54344849197ae25aa228c6d90d061b42227c959081e259a225c50515d1111e0798dbc85f3112438842b982720ae2126c44b1b59050e22289ae81e71114079413382663672096c12d1b3904e609c8d9c819303246ce40cb8196367209fc13f1b3903ce2238d9c815b02b46ce409b8136367200cc0190285005e00b80f282b7302c0ad8c2e840b144407389ea83bf35fc49a415598b623ea09ac1a5184d041634582f881ef03dc22186c081ef176c28d85c1019a03dc09a896b122224cc08288fc826b004c07b865f0d1a04d45b584ac826b176c00580130d1a146c2e080f7026a12440aa896f194a333c35c8b0f1999055607684e91042141426141359216256447b892d020b030c14786c481ef03342ed8691020a25ac57d80f6820b176c00580131b42004c3488135020a255a09ac5c10bb6146c00985d51a3e20fc3fc883513da03ec4e2814709d224cc48289311132197c6e98b011252342c1c88c150a0a28e45ec41058cbe03de6e98b010e22196a066c00b0bb6146c066896f199e077a066c0130a3633c42e08b44816f04d46ce407d83a62d8a009c0130b5e2d4405b4013816e177c28d869100fa32c405b861b1a1a004a03ec20500f902de28d8691138a041433384430fd205546ce8135019a27fc60580f7016d055622186670d220ee41a58b56820b066434889c508a2367422786710772341c27c851f09a2047c0ac81550a36177c34883b900fa283c00585db0b82131c12681ef165a19bc41288230f06297466c8bbd16c20412263c75f12d511462ed800b0332146c34889c50b82114409a84cd19ce13e428f85251b220d54263896b128622dc49a44c7898e130c3af88b78522128a3afc96d17022442261c905126e34fc26144c7928a2e0448344c385823012251c42f116e19ba0ccc6910cbe2f0c34881991b3a19c41dc8d0704aa01f20ccc1990cbe146c34889c50262196c26388e70c3629e41ff41998cbe27143af84490986055c1db85af0fba161c2c28ab7094606e4009857d0332345a261c6910a4a148426188e79b2a2da403e475f8bbe1a442688ce711ce16bc55b8d948a37146c4d8803e8a37146c3af85250a42271409b8d950bba0b4c6c6475f8ebe26c4650875f0a3627142e08973026e0aec15b869114be06246b78d8d1b29297e34882bb05651d7e2ed89c512b225ac3af89351363199c2218b188ebf26c4148866f104a296c27388e511060a7c0a3875f043a2cca3afc2911afe1d7c13e49b1852230ec33788ff104a296c13d875f81721d7a28dc9c5026e177428d82d3056d1e9621787028bb3069c252856288272f2c6ca433589160cd21aec4650a9613ec6fb8ca2813b027424f893106ba) (q (ReplayFast.packedGroup 6 0xa744b485f508a2259c005894b0dc613644aa445188a20b6c371800b13e211445c182f30a750a7614e84a710c2259a43bc65f1449129e2538cff053a257443b803f09be27f243bc155051e030c34c80eb1b4a32dc4ed82e10e5a30c2253c29d115a21ec46e815512ba1ac44198a85143e24fc65185f513fe208214ec877053a2ae467f429d90ee0a7422988770bee21842538d2e90ef17dc43b802912a521de2fb886112c217f42ff88770fea1fcc51389ed09de2e2427685331b0521de2fb88610a9634bc3588d9f0bee21844b088d910ee22a42fe85ff0bea0a6450f8a6b127a353c2828bcf171220ec4ffc58514f628ca4fec94b0bee25224f8c1551296255449f8d5f1661276e16086c29387256c5428980891b121c2468495136322fc4fe8699117e00fc0758da105c233e44e1865f1361270e45f803f01d633ec2e18b4d010d26c65b588be815b1bac62480ac933b26741574359818e000c6a9432586b20c9462880fd070126be28685110e6125c634a803f11cf110c330865a918f17f428989928503282c1404767948a124c3b348b7805e1aaa449c4e50e49217e29485648dc71b8c5df485b95760352414c8f5018624aa413cb1f1749208641d88490a66180a070c4370a220384236453b8a7636fa3d8c6fd04ea1094327479d886e2e1a320c19f0dfa19042118cc68a5f14bc3d846818dd21a043ce481797a237a409f8a9508e51fa629a85311b291f2637e8bd1102e1e723d8c2f517f91e765e88d9504de191a3b4cd9908fa1d9e23c80ef1ad100ee1b6836f00751d7e2528c448e2b1464569471184e6019237bcdc90da91a06374860f0fb219122d4c6e90c1e0bc45784375907620d452689ed0cde1ae44a684ff12ad05fe241836f08f102c633180b081e30cf456740b181d60dd42298cf31226137c48480f1018623b405889070016245427886811222217c4608893052219bc4128823144e296c4f689890f4a003463c8979131e03361628bd30d3902c61ba84530cae1954075891119ee147c24784cd0e2a30040bf872107ee1e745c980b1019a187466a40f192260dd426f890900162454278845319e603ac34089110caa217c46088930e221bdc14882c50cde1c944c7882510461d8c52d880113da262413e800d18f225e43d2890719ee0dd422980f119760e740e081c3036206bc2bd85a901ee2432388c9130d361bda215c42b08ad1bde07589110522323a36cc6090d8b11d42db468186ea198c27989128cff0a4400644858c1219546238223012511d613a8c750c921bf44714321834e1bf451e40f1864203c4485867f090a11d448a800b1bc519fe53283690cae376c4634475864203c453283690b16072c2fa80eb1222121424988ed052619bc41189ed131203ac48888ed0526195c35a84f908ea348a078c3690cae03c2190c67f01d62444190866e8cff03ac148891086431a0433f8915120e217c4608893104a208c51389ed1762199c331890512261e9427984f11556243c21286fd01d6375c19046819216199c331890509d2244a33fc00b1212199c331890509be244a265c65f0df2132a075c0eb0df619fc4828661146e03ae33f890501d6243c3308d7a81d71a0407589148d0319fc40d890481d719fc482829914d62ae452189131206287c664890712161414476885f1182224c14780eb15e62124423884d161a29ec51387f9048a11c45c48dec81d71ac42fa85850b0e0d540e580ea8cff114c33f854b09aa33cc4c289088cff00a448546718a2e28fa2efc65f0ded16ce25086808b5f1ddc4f545a186a2234a263c9ed0a6512a653685e50923234c355437792fe379422643438a5603bc23f432192262444476829308ca332446088930cde275c41185190a2e27b44c4832118f225e2190c4651992244447682930cde20b452988250fa210bc42e84f1181a124422b810906420ddc1a14491818623b223bc6310c6a164420843758cce24121b3c0bf04f902b66e486d280fb1db40e6405b80fa25b402d80ad03de0d9c1ba847717f21ec43648c5488ef11dc4ed858518aa2fd21bac1c516c903760b7817510b502b603e896d0d0625ac0058367106e259402d80dd00fa25b4341896b0d16257c2e180ad14260dd41c5c809185a344a1bac52905b61bac6f389db0da90d9e02d80dd00fa25b4341896b0016131a06ec07d12da1a0c06e896a84b3169c2d485fb0bf22fa202dc07d12da1a0c4b5805b01bb002c5eb405b80fa25b4341868b015a0a7c655894100fa25b4341896b0016253434580ad0cb2195441d88371916016c06e845f028619fc06541798e121c1439882df1051037653d800b129a250421b88fd175a2c0c1aa84f90dd616143118d91033e159202dc83b14f62c3441a843712d6257c43f88b111c2126c47e82c10e720a3c38380e3175a2c0c06e856d0ade091402d40f1891636aa03ec07d12661ac4056829f10fe22c4470865901e2162c2c281cb03a217d44c082e11092211c0bb87d3161a29ec513878311be03640bc895f1b2634246558a0707be12043438941077a2534287885901ce03942b787090e021cc43ff81f50b2a0a8c13b8bd506ea115a078c07d01e205e63428691092103c603e8933015a21fc458896512be17dc078837306d216544a087ff085e1d9c1b183670caa0b844c08849161a281c39d856f0e02) (ReplayFast.packedGroup 6 0x1bde51382c1003e20241e78b89183610ac3c18a5b096a137c2728bd710ce22643868c250e4a1d0c3ba86cd04f209fc14a83588d9b289c2728809079e10ac3c18a5e84a70b041528cd7048230e2056ca3f003e0bcc12986550159094e00f82f3147e0a7c129828d0dd6002c34c80ad17ae196414788fd034e30ac24d8dc90d9a117c18e8319019e09ac16c4253803e0bcc51f800b14b60b0413d80b904a61b266058bd684a7296c160827b0172271c00f825305e6002c4a68a3f0dd61e0c43284e317ae02b432c845f08c2125c36488a9010a0f7c37b82db1a26084454148a98dd634f465a8cdb0ded1b2637586250d92188c6ca819f0ace28bc06a40ad8dd602b436786231a7921961798a3f003e257c192c68b0dd6186436742f3947e1bac1798dc9064a1a2c5ac46d59a723652192ca3f05e6372452d82c1144e094c36a829104f602e44e389dd0dd6002c215878312ba2524454880917120f3c54c89ff14261c943338a0f189e2914605891f0f1224f42c8866f036220ac4118709152e297419242f394b6289c12986d50522271c4ee800b08561e0c179895d129222a44048b89079e2a6453f42f385e628fc3758864942727fc61588f88dab0a441608a271836296c36a89c692fb315437b46d584a6002c4a5887b115a10ac513880909ca1b5430f47ab944e202422985cb079e152c2158a5b13ba271c54c87e70c3e1d8c36a86e78002070a36ac3cf08561e0c16086d5148a1e2236ac56f0b961eaa1cac6e71426120c31e839484a7094c51f860f0a5e17a436a81691b911b5637386d512fa34b2281c50301e52aae69685e8952705a46ca4a138dce2d4c2418a13072a06144bec41d04b5094e30782528da322c443f897c84a728fc37386450c8e1074129852f1b291b3e36886cf05e63722548c52f0f912a0e00f887f116210ac3c18d13139a07d40908df494ff1c9452fca4502aa1e223d5c783132e16743d54a45897a10fc0d78cd6947f289c4048a5b147e271c0e0869900160d4c3338a92947f002c00f8291106d0d1620783448f5722441534155843e303c61b401f8f56002c00f81550cbe296c5138699053e28fc2508901051e271c6bd81c1197203dc2bc4a3f805236823d5c01f02aa1b6c3d549ad94ee37c23d5c69912a21f1424c85b389be24da0aac65f14b6289c33e828d1012271c2e08b40803f1eac4198155135a1eac3308a5b0b6623dc147801e935b1eac3308a27101217045a08155144e0b0440485c109b21eac33086b114b609e413f828d017228844d68939108616cc409857311e926b61468a6b0cc226b41a886f904ea352a2b9c28f0ae62072514c06d025105563d58a290582289c40485c10f56198452d8579038209e451f828f02a928fe3d582c114b6198451388090b8215e40e0827904fe008c27783cf08a610ac3c18c1b17122fec386876f0e860a3c1ac4a29944e20242e0866114b60b042bc8ab9038223dc14782788f57296c51382c1053e28a401487ab09d228fc32f8955183620244a985c10d2215dc2bc81c11a8a09fc65d8be1134528fe37c89f30536321a3d5c029145224b451382c11012170427784ed10ce10ac52d865f0af2070413c827f051a27cc37c893119822e243d5870d038a1d0c04d8a33851e031a514c029117d007e4e381c1003e0a6413a84a1093a361a215c42b119228cc470866114b6289c40485c114520a3c55c88bc946f199c05c8b4104fd28ce51388090b820a4421588c90cce296c514cb41138d10ae27488d5085600a4470442b94b60b04215845519bd10ae16084df144e20242e08a5b0fa228a405f842a94531e24513880900d2019c025878314521d4c3b98129012a335a514c789009a296c1608763186e286e1488278941f0d3c24b845c86470c8c51448858dea2212115c22b0af5282e4348d94847b08f42e08a0b17e63682506c82515ad282e50586671b41282e11e896f0d3608f42e0857912d225b4493859103822bd211ecda10cce28343e2844308b608f4493849f12de25b45f980f7141e0f544808667088626b414a8c7d173e2e84268466b8cd61b8e4f38638847b25bc4ad84ed09de25b44b488e9110e164433588251056289c5a48aef0dc608f45054a0f8aee08c42f94a0d92da25a44ad8da1069e249c2c8866b10562d24371859112de19ac4158b4915de08f44128a2709da13bc474888714171a7410c8a9e845f198c05a415f845e057c032486d8df621b24ffc94909be24ba4f8c8611b4116f601f869101ee351a228c5b90b7a0fec1dd436590c200a46d089f10376114441e8b4912c625a44b785c3124e256c346840f0c6a098c41d8b0d1572240401c8365051e0a240e5829903d527c64658da08dc725a4576895a88a3114449b883308a224dc371896312d225bc2e1895b0cc2202426c81dd15221f12465c29914d51b8e49b866104851146228869908a6137c4a8803f197106ee01481ba8a0f29dc2a044a789be24a2228c86112dd0a7632a86d111961b3a0ddc299148606ec14e8aaf1b4106ee14e86611572044c14c890114860a744b7845112c617e42fd81bb128a2a144748887117219842fa87c5096a110c2c28587197a0d540e580e3148e0a3c14484f90a0e1e3456c8a2717f6077426441bb943e17d425385870cbe289414e81bb14363682253c5870dde290c59281ba88a3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd96375885e855b004c462804d11aa0a4404580910cde20ac411882d152e27b452982a7117a27441c1859111ba161c54685f500d723a435b806985b60c82033c49b009f199c261404d8096233400988c50522022c048866f088e20ac41184f9152e27b42c583550706164446e836f0b0e0db454685f511d2260427f88c111a21a5417c82ac8027004c46a89c9119a012e1e984468027023c035806900ce013c0258091009a174446e85870bea0d9404180810026360c3138ad710562d2431a85c10b86324447240138ba223742c385f506ca023c048861911d227242c588cd06aa104c00985c111a2209c31a441385221f945f988e5119219bc25188250a1e03744688d0f11810d962c3836511b2187420943658ba223742c385f50522023c048858b13920d542d888cd11d21b0431a85c10b862fcc47288c91ab60d9425146c185221c4c40845d1951a23a4148808b011a161c2fa85d1117a19bc411882d13da294c35a82a7021613e446680d908fd187e24b85df96422c8a2e8cad5084112f663088bc891b0acc239c13300c90a9e148808b011a0a9a223c291011a024462b866e88570a442158a0887a713ec282898682ff149c0bf42ad855a1334239813e86cb143c468435991aa23a44468505091a2332153c0e30215094e2ea860904a62f1432a85b884a718245db85bb07a6277c4dc422d811602441c189e30cd907ee35b86b502ea07ac0fd897911a22e9446641fb91422e9444e41eb8a2e144c49c419994ea099a02cc0ad00b105b61388064815b00a405640ff815a126407f81990bbe0d9207fc0ad1b4619840e281c9088d02b634680ad13e219846bd83650532290c24e848701fe15dc2bc834b03aa228a07fc0f70f8902b64f886611af60d9414c8a4312de127425080391202114c55681ed03d606e40e580e301e60a3c144878d0002154c48a409f8cce33ac2f44001800207ec05680dd013e00942158783144e0b044ad84d91012087c1e7870d0eaa05b407f8003035e338a000c0ad01ba007c000896c83f702b406e801f12da296c0fd416d813e1e0c116414b8936123c68040dd82da037404f878302960b84116cd13035e03fa0a5c01f012a25943c18a5b05821a6414f814709de052c54c8957054a0a3437e81a705b608b20b6ca5b02da07ee1488a9882db289c40482c1079e027c10f802508561e0c38687250eaa1d8c373816d01fe000c0d782a3054e0b9409440ff813e289c404821f079e10ac0128db481bb027c0128095003e10ac3c18a5b144e0b0406e8965115a23ec404816d052a30ec0608c4f043e0f3c38687250fce1d543b18ad10386208c0d789ed054e0e4409440dd81fe03740fd825309b222940b64253944e0b0440483cf013e087c012842b0f06296c47a8947052a03046278ad10e1a0d6439241fb81fe037451382c11012170404f81c1096a094c6d18a2710120b041e7809f043e0094215878314b624b447881fb09de0a546278ad10c3e1c341acc8230ec61d544f681c3072232ba129c4e9187623da0fdc8f1144e20241e7809f043e009404a842b14b60a5406085d081bb289c00f80ff10120f3c04f8025085623f441b8957096a13bc0aa8789013e0094513880905820f3c10f842b0e1a1d5400f8783053e2ed4053812916f203742b940ff803e000447e828f0002007c47e8a5b0182027c012842b0f060b8468981af042236d4160801f013e03fc0008a5b11fa03046278783176a0b8468981af042209d40e0829f09c60bf43a9812902c603741cb8d95161a212435f85f5179207446c5400194b60a4454c842b013e009451382c110120f3c0aa8789043e30943ba854b0f06296c13d84550fce05b425e800111321eac0fd416d813e289c404821f079e009421586cd112503fe37e8a271012170413a82aa8143069c20e82ab0c9a0ad4428409f94b60b0413f802304f202542158783144e20241e781510142094c38685d10eaa1d0c1ac82950f12167415182a702da027c07f812886b310ac04a8a27058220241e78a5b04fe008c0a882530ba20284056801f0f0625b43c482e10b3a344a129ca5b058209e41488a27003e1e0c5cc80ad05c225b2050ca5b058209fc5138151101209e400f842b0f0610b422a80a104a6172c10a8b99054e05b425e81290ea61d04063829512be24cc360894c84a7028422a8151079e008c3868743146503fe26f80c6812b02b400f842b0f06296c51382c11012306c5c485c1079e02542298253096a139437b827904fe008c05c898f0e1a30943a1877506b20a5407f88b112da20dc3338bf30d92248c4a0843716762e5c4ea46f7812a289c40485c10382368a171cc370f11094e129829f0d32289c00f862910121704160809508a60f3c5c48c1b08561e0c52d887f129a32ac3338bf30af228dc0e08b5504fe05443868c250fce1d0c3ba854b06b203ec5b584b0812b289c215801f05c621fc056893317ee1dbc3a784f312da1bdc16088090f06296c454827f08aa02fc4328789012a0a92171c6f704a7289c5c482c118361e0c17188a90296335c12981af05fa1dca454c025144e202416083cf1712306c21587830e1a30940aa87550eca1dd43c481c304a6029c0d78ce490cb289c27988090f06115405f8789025205b443242e38582296c50d409585c60b9404a8db090cb344c4e68a290129) (ReplayFast.packedGroup 6 0x17042a3cbf30a8d00564a6862912ae016c207883712d61a0c4b687670ebe2ee42e2839f002a203a3b3c21b101a27b435a475f90fe1a24341891112da1bc421f83a109b61d4e30186bd108e1e0c154443f898210fc26d83ae8e931b1c23d44a18942136447b47438a4e12f239bc50307111b4625483888027004c368415580260552398c01310a500b60168013135d1c9e0098c9a80bb00b4009805c8e4b00b4009882082f300b4009817884b3004c01682588e27004c0168b268e1f00b40098d9a8c0f004c0168606874f004c01683a68e1b004c0168db28e1700b40098c628a3b00b4009851c8e1300b45754009805a0022382c013153d13de00984f68e03004c01687368def004c0168ac485bf004c01682de8de300b40098890801f00b4009800e89eb004c01684f48dcf00b4009884e887f00b421f411d805a0472371c01317f51abe01680130d5d1b360098c588d9300b40098bce8d8300b453146a7802626ca30ec02d00262842301c013005a22522e8c0130fcd16fe016801316b9089601682248b0700b400988708abf00b43854557805a1c12293c02d0e11140e0168700898700b40098978897b00b400987308953004c0168ad8892b00b4009870e88fb00b4009872680e700b4009807288bb004c38643ed80263092028c01300a10ebe0098724872b004c4c7438980262b721acc013005a180a156c5bf07f2370a153c2a71302242a153cbf1053b26044844213833603bc08c40a5802600b43c18981103a0b844538c79001a0fb44388073014a028c3ba8789176a0aa41098ac6849f0a8c154814916f108b6293852b1b2905fe0d3875e825b068418a410b812a2092048c44102fd011613a8648806f065c6dd812d02c100d62c88aec805b00b44118989006a2bf2016c02d116219bc01ac02d052222c2019cc7f008900c61b484930ed100b60188897145a00c444b88a5005a002c37288a10fbe135444c402d805a227445288b90a0a00dc01a889917aa1f845b8803314860a3457e40338066226201ac02d113a229445c8505006a00dc55c8a47111d00c601880911572223a048c091117200b444e810b0a0a22944198030821700dc016889d006a291a048c81b006300c4447829b1a86229444c8a43006713a445a403186e600b407d8031051a2a046e889f280632264016889d085e00c401980c302121d2452e8bfe805b00b443088b4805b00b4450865f012219e437d84d9114900b64c288b5005a0a3457e878d003e25c40754091805a0a3401a80310066121c24a88991aea223a016ca210cbe29644478899018600d40188033051e00b2047c209040204e409783af00c902362af83f10c99022e2be832f137d011629d8c828043004c0108beb008900ae009802100622642009c091119a023c472802b0d62004c470808b011a0a640858661157220cc33e88bd06b2038c1478de10fed042e04888cd011e2394015801311c2232408588d1007e230400f82c105c2211c42a8a89117a350c46a410b811e093a048c01311c2197c00988e10122289446a4091811e239400988e10532288427488c8811f004c4708a4300260a64470404b8c1e0a72015c8e900261b6c47040138056237400988c50b220a44336882b169230642fa87950459004e0478291011602345f988c900260ab445e40138026073c0e58291056a23340258ad711aa208c4c4828901b23182047c02b11ba004c0e58291011e02442e0810b0b222314337882b104620b45a4898914a618d414485f501b22994466804b054e12f446a42b5889a0da43b3410b8b8200ac46e8291011e0244371866c8057042c37e838911d200ac3078c748057042c1c488e9056a2324281801303960a4404f88bd072a233415380e300550e2608586fd04ea29b41c188e50026072c14883890b8217a40d2866f0fda208c15d898906360b6c1424447904a208c51389ed0d3a2b2c35b44278bea214427c841393ea1ad21c4c6fd04ea004c0e5829118ea0aac32785f50f1e190446082e102ed0e0e2f288d30de10ad6148866f0216004c0e5829101160234411882d1312294c13a86fd14da0ad402988c105a634746bc88bc856b042c47489871b9e093e26f88e48217235408586e90de623a447284e91192012c466801303960a443378447104613e427f898911a2014c4608389027a205a085c27511aa0a4408588e5009623341c1824f0b8217a427488c9071a19bc22387ed104a208c15d89ed09b223444c382b509f219342fa86b713020b6c460855707110ad613a8427056a0004460813707110e363338be6849f235413a810b11ca0e0c02588cd00260aac63a824f0c9e352c3c78413071a10ae32b88070899104e3f484d911a10e361c68aa905a610ac46043838096233400981cb0522179c4e7864f07ae15ec0e2866f088e113441184f90b0626245b7410b8bca198c5528abb002609d41558c750f1e2a9446a8d4b11a61a9c554817d009619641c688cc80d709d4254404d84ea29b2009c10b117a013446a8013118a0a4404580910cde20ac411858b0b0e2a5c4f683550bea0e0c2c888dd151a01aa085c2910116023408588c9055b104c337410b8026231415688cd009a2354148808b011a02443f1848315a220ac4168a9714a6043408580b901b211f41aa837f067a1172209c82d14a635e21e9c41d1b29)) (q (ReplayFast.packedGroup 6 0x1dc49b80c3038e29941b4858b0396097414480d909aa256c3d7847e846301dc5f2896e838f262420884df18d106a614b80c9022904460e781c50f9a0c0c0f3407797e621d403b89c50352227203bc875069e2c84591849f093a322c0e386670afa07041188bf30b820f9408880b9173e01dc0d48dbb15be361431f8827047a0a0419d82bb0a86224c4b545438d3a20d44f686b512e6180a19dc20d055d0a065908b23093a0d3c333823107ca044443a81a91b7618fc03b8d850a8e322c56f823d038e127c5cf882705b61ae44248b0d149a333456b883683530d3c33383e50afa0d8c43b81d90b1501de5f9834f07ca044443a8b21113e0a040d4889f135a2c84591849f069e199c1188111173e361431f81570d2e1b2c62a82f500ed06a644f8bf3069e0f940888875164206a4140c0611ad636ec3438897067506a65908b23093e0d3c5f9866704620f940888b9f0172127464581c70afa07042e0837300ca361431f82d9078606a4005854312d6250c47f89591226253c148828101c62cac26d82bd0041150e2a1883b0ff9150e53d8a4d03ae0a444a0894d12ae2cc447e41d78cde19ea0d4c6970dfe055c2a181a91a4e075c18c489f96422dd21f2cbf30bd221d41f28363113b36ec08843e58cce0d3c2be8bf30b0a162c31e83e4912f363c1df420d84aa083243bcb2119160d3c5f9880306760fbc21448758cce2c523e6c1c511ad056e030848302b51b5630486488d9f1fac2fd84c28c47188c37586ce8c47188c31286d4811b1ba4307808c8ecf25ac56888fe8df31be427184df10ce0e5237cc86f125613c41ca46bd925613cc2788a2710de1e240aa869c8d1b13cc2788a5b0d1a09f2171c677129a24ac52d86bd125621bc27984f1144e2e241d7876305c51af614a8b108d1b06c413d82c505fb0bf41d746798cfe12a2334c00114190d9624781a706c90e5e47a89090526377c170839700b916f6039877e861b0a5c186455d84ea3472256c6fd04ea304c63a429b8d26362200fc029003d00fe06188ee803f13a4229801f0cbe2f8447b89a3051e1a346f78ab1012615842088a5d1609007e00f84530cbe137c2de8676803f007c14d865f13a612b400f8df3015a114c049895312aa170c26f8af90cee211c01f8a2718dd12b66e9801f844612b44aa88f708a602b426f8677007e03ac00f878d108e0a3c6ef82e1072e305402e44cb8dca19e2256c00b08a622fa084c28715ce0422208c7cf0f0222ca188c1390565092e57b84c2820b104402887cc81ef08942a740dd8db6037433b896f01ee250c014895906a62ae447f8b31051e038c3f088ab16e22f8a06ec0dd10661b6c55c88ff01ee32944a1896f01c615cc4b8891281bb00a406e892501ee132c22789670db632944ac803f199624d434684ad01f603ac06e892501ee250c36d896f1676220c6678a890aba1af4424884b06aa1fcc53d84e709d6162c2c2854f05d6072c2fa82250e6209940f8824a81ef088c06e8a1f0db625bc082803f199e197c6bb8039131624d4334829906222a8410586f910921adc30180f70ecd1be647f828f0e5a2c346bf88750509041650f887706a503766f786db1196250c32f896f17c223fc071886d12b2012453d884914d2333c01f83528127041436d8843007e03ac0498223015a0d7406e889684471be45df4105820a1b6c42141058cc2024c44b800b015a35ec1ae81050d2a03ac06ec0dd108e26da082c6611af6110c33080930d3213e465e84c8812713e408288430d22239c27c810510861a4401f889d0df2182462382230126094a44ec4f9020a210c01f80eb015a19a406e88470cbe03dc2bc855501121d9c4c048998ee2130a1aec35d12a9031605f80c50e6d01f62af807c912f254c49e88958a0a13ec056800b0ced023613a808d0b0905ee17a817a91270a44140480d86a2324a2d0c48908821684332880c8b43110433286851306168422d4891852e2792447c4ef0da11bee2fe84c28d7b27b452e86bd14762f5233bcbbf0dde1bec1a98bbf0df6251c37c86e511961a3424380ad127219dc55c803911ea252c550888f01d6131420189491a4e0a3c58e81cb197d223e5df86e5015a1bec4a386ef129e007c4238a88898b232c34684870f8a13120f5c1eb09511aa634186df0d5122362ed86670aee0d44438c8d30c412196312858690bf00bc429c8d31ba9213e2f286f3036e1242389c1f503e61c4a41cc1f70a05209e27c815710852086398854e902f20744d488a68f871f0c1c4480d99da17821aec35d127d201e22087c48fef15dc2d089828fcf0db444f47df81b20a2a3e2c79501e51eae23d8bab187d1e560e78d408de31bc4154478f81b2229a3b9c68916e91dbe06781608aeb15d423047678bea2edc301c1bb0c05044659081108ebf054c2e847538522257a301cd1512bd16361488ba68a8f1a54185813f09a112fe2e585c9071110264ab8941193e13ec005894c802b0054341896d0d1224444a6887f0f0620042d283c70b56171c1d084db097e180c15440158d0625b42a588390ada15bc57c88470f0a102400a89228813253440087830a9618a402d887f0d121a0c41c891112da1d7c204840d0a8e170401785a5028e15b42b787530b1a086417082a28ea71bc43a945478a96151a3afc54b10721a0c4b6862900b61ad44258b490c5e) (ReplayFast.packedGroup 6 0xb4c4848001104a025433b894d06422b4447a423b8216253c1f28019129619dc4a6823b0b8217a41668c7d121108ee00c894b0dfa1912085c3050033042c4a780190d122ad200cc3e50216253c171823b1212042c4a786f5003208fc17088d30dc10b8e6e78950847f24244a4862913fa0b844db81770d96212442382bb0e5a1e0c11f82788477042c3f2894e83f719dc4a6828d052e19b41cb88228217025411d841912a207ac412810b144e242441882e3171207ea171c4f3125603cc2a941fb847600640f588251056208c0858b4913da2624484869305c617042dc8207061207ea047c2070402023c6ca83ab076a11ca0fdc86f0b9a0e5452d854b0d3617443f884c307be17f46ca81fb0e6a1b0c24788f4861319dc33f894c85c719dc4a6854b05e617f42ff830909e20f24495867f00e61dfc13382e30c710c2633b894d10de19e41c442f38cee253443786b50d6e0bcc1ca83e30f9601c453a847685e719dc4a684f107920bcc495423b8cee2534314886f1292170c18481eb13fa20944158823144e20045a489ed1712306c0438af9058e0eec12083e309e20f24495862f0b22246c24b823a87c705d41c4839509521df40cc83e2877716942d3856d078a0f9c3e183a4861302541848950847725242e18677129a0064314854b10de07ac4fe88251056208c4168b4913da294c57c84f90ac606340d3823b08a61c9c179c62f05c7164424f423b91ea0f94495882905c6041c21689c10453036423d40198c5219dc4a6840505e6253c20c895103d6209441588230032289c5a489ed0ab22e24114894913fa170c60d862f0c6a0b1c2c8819912361df42ef86f884530bcc4a781eb021624244128a27012a118c34e82bb04521a4c11d8065040218b211dc3d90f7d08a6179894f03d60254085890908c62094513869d05761f6434989a10e5e36520f5c3e505010066179841912a219dc4a6894f080a18a4412882b1046289c5a489ed171200644a489fd0b86021c57c862f0c6a13e40ba85910476066448d837703d61dea00cc2f3129e042c4848825144e0254231869d057611a40d2819f0032105c1ec8a0a80331a4c032822904020fbc1dd8019055d11a633b894d05e6253c20c8825144e1a7415d8b89104629744158b4912a2101404a831b0632098c31a86390bfe164448d829714ca01dc2a388f488c71a4c2e088690b6e16e41f783d10402365416989a100c9106604a83098dd625f2179cdcf0cee253414880950a96254420c82f306120b3c469841f072e246c411825086131bd434b831b034a01942f886aa85e71bd404a82f30d2e1f040b642f384da106447a88d306120bca20cc677129a0a4437a8095034e0a5c0b68319083e0f641e882cf1236242459e8591129219b44f789b682db1bd44698463062e06940b642f38cee253414a86f5080a18a404a8417083e0f641e88d951236067c2c88b3d063a19cc4fe826313d102561f28677129a1a344a7809505e6252c20e836b12120c8e0008a0885e702542028677129a0bcc4a8868d129e0b6c2a58281104a20ac411810b152e27b44c489090d6e021c35c8a4b06d617fc20c800d1a56246c14284bd00ba11a42c8846715460df40da83230ae102563fe82f312a202544a587af05011ff633b894d05e6254416d854b0dfa252c1408825104627b44c486b70d72292c2ff800d1a560a1425e805d0ed6119c3c487e9836a07323d7c677129a0b6c2a5882313da262435b86b90bfe13e40068d2b00ba204c0d38566812b025432646e18cee253450189ed010e1ae44a484f90dea1aac2b381a50bc11b2e03088b68d1b0bcc4a882db0d1a0c16182894a8d2f0f6435543058bca1802179c2db05e224246e78677129a253c179878d0a6d09462c8866c812b19dc4a6830704a20c1434b82f105ea37244848d95083a10644a5891b0b222d2c4a7809516711a5e16d895104ea252c34b868d8d1a21e234bc9510cee2534182827512961014128826305b621bc4a786970b22246c20c8d9505de19a633489088d2f19b4412882b1046289c52d8b4913da26245c48ac30c721fc4525800d0b9a1b42182c27512960b6c182894f156a21e4539868d8bee1adc4248587161a2a2a182c275129619dc4a6830505e21a5a182c305060e0b6c34689508d2f2424085866e8d1b19dc4a689f50d7213e42b3454792560f9433b894d10de24e41de881509e6071a28ec1330675127e03b891a893b2124526828088ff05940ca4397931227b433b894d18f20e5a1f2c677052225321f0c2751bb10d3e3828636850319dc337894c84bb208c52e882b16921fac0b983e118bd08c6073828702ea275a0e3c66f10461c0c27886d0819b19bc411898913da31e44128a5b144e1e2406684f3050e071c47984f110ba1b344eb41c78cde2094061868c80f301dc1b980ad12da24dc14881c700f21164118407994ca0da4224858b039609743f4848101b201e414484cd14321e345d0800112dd08c625a80ad12da0a44118896f186a2814480894501c602b44b682911ac2091448080e31aba22040ba84e90a3908c6480894501c6030c056896d0522198c208898914ba358414482451aba22042378175097a1dac3dd835f000e07320e3c077126e240406180ad12da0a444a886e1038e08c4331841114ba0a044a2830381c60a2459b846e8503))) (q (q (ReplayFast.packedGroup 6 0x92c4a585d5003219dc09c894f129a0f94085866f104a289c000890905022544022869d05760d4c00d824b129618243498597104626244f685b70b72023c1848c790dee0b6c1594045803204e41a9894f0cee25341f2810b0cde209400089090502092c4a586090d2617042db807711c6011214ec9df0b09092e09c894f0032251c27680190496251c4a8850b0272253c33b894d07ca19bc4128a271712208c4f68a4109de21bc1ca87f10985092e33b8019129a0f94337894712a2208c4f685330cee006409c894f129a0f943378825144e2e244a384ef10de0a74125428185e231ea125c677003225341f2866f104627b44a389511482092a085c10b12a204e44a78677003225341f282a70a7a19bc412800103ba251c5c680770f8a2dd2085c4f90272253c085890903d70004423881c82170064358853f02720a9c0c4818302c613e44a7894710de07ac4a5828119fa042c4128823144e27b42778b8915ee0dd652082b589860a762768394821719dc1f2894d15a2042c15a88f4850304e4153816309f200644a783e5128e21bc4a48305050107ae00c86b10a7e04e4153816309f2253c4a3886f053a25240f58305904a208c51389ed06b21ad214ec5d505390a9e00c8375054e31fc29d42a78032141a09cc2a7060a24e41998951027219dc4a6839707ca2ef44848689059e035a1cbc2a7060a24e4199801906eb29dc2a24333989614ea182c2a700321194161853e854f0a9c4a581390cee2534148866f104627b40fd895115f225245de890905ef0b3c31042a783f6254433b894d052204e45de89090cc61fea09cc3e5003213e40fd884302722cbc48d8bdd0cca19dc4a6866f104627b4427894b0b220ccc42781fb12a219dc4a68019054e22344fe413989f200640fd884312a204e44a4892b0cee25343378823131227b44128a5b0032251c284850b10de31e426184bd0e8e0bdc2b7856d0c3a155c05f8367043a09ea17bc78b1256200452d8019128e1424285850509f221bc3998789085a10cc36082f701f603a414382890d662b8217bc92b003219dc47a8d231afa03640d6828885eb25dc12741fb8d061b7c62581fa827313e400c813905ea210a09cc4f902720bd636f8b7a827319dc4a684f90cde208c4c489ed12a204e44848981040f28040294139859e1a1433b894d05ea081c1b7836d0271081e5f6844d0522120406c866f1046262459a828882732fb415982b10272081c3db42f586d6186c179c36f0b090b0e331868319890ab62db88e30c910a7663886930db108fe2e582c30fd90826007898083f71b4c17a8a671b2902661048dc48037006c0fd868b0c32026463d8b43055902660fd86190132164c220823f053a1d3453c8586853b006c1fb807706e108fe4fb81fa813307ec16d8619003219dc4a68665129e0f943378825104628fc4c48909050a0bdc3a681cb07ee02620fdc597003219dc4a68951047e0b6c14e894f07ca19bc41189ed0d722f743338b1903f6242214ec6850cca08fc16d8677129a00644a3895107ca19bc41189ed053a2c641828908853b29a43f1423f8cee25341488951053a253c33b82f31212199411f894d0cde208c182c019128e27b454487e30cb50bce1048ae4853b19dc4a68019128e165c43783e50cde07ec41288231212289c4f6883117da359429985f50c120aec28486b712961a7417385cd0b9e223a11fc677129a1a143498669129d0806000882483f70b841f28677129a00644a3886f177a0dd4337850b0a12208c4f6898918f21c3c37b410b923619dc128894c803300642fa810b09f207ec4a883e5093a1ad20fdc10b003218946e4410b83f62544085894b003219dc4a686230c3229cc0ee8949129e0b042e183e50fd907ee14e81fb129e08fc10081a7003217d4085894b0b86252417983050b9a173c2a5886f072e114c24d86670ba2158c0a181470756018c1e88bc718e603ca1d5cd1b08a10e5e0fd894f047e07ac495869b07ca209452d827b08aa0f9452d86bd04f1080633b894d003217d417988f504020aec1698397187624aa1cbc6671885080633b894d0032042c4a585c3129217d41798397060a23d4100882915a2209452d869b13f50e5e30d836a84032fb407983ab072e0d2c228820109190e5e3338396875703cc3338351072f11845cf82b2860b1a4c179c90905c70004423898083f70a7433b894d0dea07ec0d388f5052a1aac42982bb187624ac33286a50cb220320fdc3e50dea0a74085894b0cee253400c85f50a961aac4298567059e101420f866f123620ac4118591169227b40fd86370d6e098c58d429d8216252c33b894d0b8208fc4a786f5053a0a0414a88f5034e1594252888912350a762e0823f129e208c4f680190bea2ad4344829c847f042c4a58677129a00642fa854b10de0f9411f859112360ddc03b8939077a24ac171866f034e12940238c61052e321441187ed01b2058c4c482c7058a09140e342e392560ef41f28677129a21bc20180cc847f0f9433b894d0cda20944158823144e2d244f68b890d3a0b1c179410b8032042c31e8aab003208fc4a886171b9108fe00c810b07ca19dc4a68427021606942f4423b8dfa2064429410b8dfa006433b894d04ea01ac5e8864f129e190433440958dfa01aa00cc0950032252c256810b129e00644a5823b0846) (ReplayFast.packedGroup 6 0x8a437e88a7051e30ac07f4007800e023c0ea8afb09561ba402541d5800e023c2e083570af22a3430785770b0a07541f8832c83ab07543244357800e023c25582990d06170436f8798865b0e1c4bd40078b820cb42558afb0532001c64e80a4800f0ccc19682f90b82001c255829915f60d5c04388490e5a15e40e08577067a35cc5ca85c50b8e044c1a98ac1075e1c7c1e58d7d010a0d4c1d7871f10922ddc35882f906be03fc02182971542011c125840f06fe0d546c943cb86660be404388490e5a0704089835f1afa010c08981c106660be404388490e5a1ac46be80ff16ee2c3419e8d270396076414580d9087a092c65d840f06fe0d546c98a77079510f61a3863f035306840d443cb90922ddc17c840f070a016c26a83a3861612521abcc9d05c20292196c00706590cee274829881d709d40758cd2865b1704089835f09d2090614c8afb0de60f2c25940078b82001c14c84ab04820c2605282990cce0d7c03b82750002211c1848a8904450c2654a897b15b5090600382990956199c1af85c1036e0b4c3f78133152a0dac0ddcd73115e2e5428e41338fde06dc16980770cce0ccc1a98223100e35cc13a88af172a1c8c0998dbb03c20cec6ee8b0d05b60bbc06c8deb03960a2a00ac2410375001e33385c1193a001c2e08333109e180c17c8bef06a20d2c05285210a4a0d7c27f86671ae633bc2bc8065108e07140a3809b0a3d001e2e08333109e180c17c85c717de0d4419e80a50a4214941af84ff00ee092c3338353000e10f42b683a31ae633bc0328849108e051c1968785002a13441ab830903ea048c25445258cce1fda290c66708aa1fda28fc353002a20e4268450788822652269c4490cb513462e385c50711133602888050ba5132e22184c98cce114432d44c589f20f9225bc13d056512d63798c0688c7121c2318d948967115435244b18de631d2257c49519a200620a0c9bb071e050424644ab8666170c17c44a192860a642518934893f12dc3de449d81ca155a24ccb670119060e0c18d948797044c26a835e84d318c41e5863683330664134429b80be0a6a24bc4b50a910efe25a83be8033134400c449589920062246c4cd003104ee09d8018827f04fc00c40b7816e00621d9c3b3003104c60988018826f04dc00c413d827a00621d6c3ad0031121e29a801888ef149400c44738a420062234c51f00310ede1db801888c714c400c43a9875200621dcc3b900310ec61d8801886170c2c00c444988920062221c44300311156343801888a31a5400c444b8d22006200ac687002911161488c78865f337c17c40a18dfa028209ac0610269046e197811a818b2ecc14c40238046031221fc6631aa10ce63338bc682ab0cac4da4027894a0ce2004c027001100960128154887318445534433888a288a213c69313f1016631583528017002c02c44198522044a204c291011d100e1a38c4c82af055c00c440189a6006200fc01f0ecd075e00f81d687ef007c3a943f5803e102200ac01f00290fbe00f8c6a847b007c11e43e5803e348a009c01f0025052e00f814a80b7007c02d43e3803e12ba1e8c01f0cf50ef600f8b8a876b007c69e4393803e0e4a1d5c01f19550e5e00f84aa86bf007c4ab4353803e21fa199c01f12bd0be600f8964853b007c37f4299803e25aa125c01f1245090e00f84b08447007c4a04201803e12ca0fdc01f0e51044e00f893281ff007c47e40eb83ce0a5c01c40dd840219b2005c00b0dd214e2005c68b0c1617542db800b07a20a72056c4951015024e4b7806f8d1211044d34029803e2c0c4a0401f8052197c12186db015a197c11180ff00de0dcc08980eb01ba007c4988001108e07ec0498bcd15f20be453e892e83f7037407f86db0cbe35dc4d84129866607ea07fca1f00522efc37780dd0dca02b4049811303d603aa037c0ff00de092c48b40ff8db601bc056811301d6197c4368be1053221845ef80dd003e024c4788b850ae501be03b866100de246424384cb015a01bc48c8a21022603ac07f86ef01ba0004423878d00de2464146881681ff01bc592891880df01bc03b8029123901be55c811301d622543308d7b053229ac477892110c6038c1a980190016261407f80dd05c21ae42258849108e2c3453d8a270f06237c236843b08721b8c277874f0f721c240d9835f055201bc0944353822603ac3d68a7b1092206c54480ac8657002c00c430989ae10fa153c5a50e26168a0fcc0010f190786424872515e506ee44c81f882270c24330883304860a646bd8113144219f4056897103c203740dd8019054e1e42184c0410497007c43080dc83c313140f0824a860b0cac29341e18bb60782178c40107ea158a153c8ab0932038c2504281886e1cf4236424b81ba007c0204139818e09fa085c54b0586023c27f8019130a198c34484f908120b3c22486ad1b521332052c0eb1221023e056896c808b0e8c1cf8736803707045cd4003949602940018582803300644a38677129a04e44a783e5021619bc412882b00022d24484801b129201144a881dd16da0bc436b894b0bea170c01a849f1719011633b894d07ca19bc411898913da31e400c89470cee04e44a7894d07ca19bc4128a27003613bc437894909da11ac1ca882313da14cc18285090985006e0858139129e19dc4a683e50cde209400089090502)) (q (ReplayFast.packedGroup 6 0x21345868a7b16921fe4576863500b6098c18a82fb021601fc328856f03c6088c07b82eb0a9e11b41328731046e03941e2825883c70dbc1ff8a771b32072c3ef848081ef088c17580f680ff025c0a3835300fe0e742d2873b085a083c11b8705073e0cc20ecc5ef0b820b842a280a504c618d40858dca812f078c400884b101e021c31a82630a8901fe03f85a30a8a2004131880f0c6900d644489e70069009e148835f0746102429e89c50c060fdc0178299051e03fc0d382f9010a020c146802700c635641388da7046615140e581cf062a1adc17d8849108e2c34513828b18360b1c0ec86670936201c219809683b30a3c07f8353081210642ac84df09e215c42bf8223087a0482013c9c5005e0a6429e828f01fe069c042828d00ca105c1ea83db004e152420c85590ac6123c08ac4df02ae03e41ee81150afe125432a857d03b2349a2bfc65713160c2a2b8c42f01ca0a0c35b8849108e281c51382ff0a062e241c4455b885e2be4424884709e629ec5038a2705fe27ac5c480e50e6d156626f84728a93199c24d880708b50e8e1af853d051a018402f85490be60a641d1835f051e03fc247855386de1da22a8c5c10d26112c2d680a505c200041608847180a1f5427c850b044515260428083156a2c5c0b643a394ee186c14780ff0a92126c252841909be112c1d145498c360a3c07f81a70fb2158a29ec5c104ea17942f485e70a7a151c148835f051e028407f4547881209d4148828d05320a3c07f81a109b2151454a853e8a8b0b6c170831505a6029229fc54b07ea301415d82c109d202941f881128a7b0cac37486150522193414c841d0a7313641af4535876e16da298c44b0c4212541d888d28a3f019409b848c87471f743ca83a28a17123c6f48587039e11343a44507861613361db8473092912de1698667093612cc1a880f3038a15fa19cc6670672033c60544b385960b3419c443d891e0932210c50b0a121acc31b821b14ea106e2de819887e304dc3b743cf8762125211dc6fd11a60b5c16785ed0846330c3258dc104750f2e3328506875b123c2b2438385ae18fa1a3c37f04ea0d1c324437f8c2210821abc19b17a10d1e20d8420861b1bcc13a8aa50bd617b4469830c866304dc00c432d808e0d1c0d48074854b115424a426f88a212520a4c3ad0662355c032412188a204fc246404d8dfa10741fd8d2d1879012e37e804c80470dac18c40078292001c0908451156a0a64255804b0b82008c16d826f0f9209de37e8451027a11dc0cf848d08920f8a137c6fd034e08241378d9508ee05dc2b3842305a509be0d386fd04de29b46924209883a11cc2b3417788a212da0a7c4b71b29008e2e08007024205242288ab5053212ac0a7832b011e0824199804b02260d4c13b802305760b1c35b8177097e21245868a07050e0a9407f8d7d01b606b428142a58dfa15720a7c6fd051e09d407f82ab06d60c82011c6fd08a22ad414c85c90b960cac04785c104ee1b0c13d80ff034e008c0a7842f0296088c2348564829f1cec0a740238ada008a13bc32b011e1e044f689890d7e0a1c27c80d90f9204f40cf82ef03150526090814905321a2455a800684e7340c6ca421585ce12a2104c4ab000e1bf419983530b8217d43e486470c8a058c1398423001e01940a384be83ab1bf413a819f14da331a0a4c04b0247137c0894121800e17040908a9102460a64025811309be023c09182990242029400383330b8208543e481490b320b8a0a4c16306a6194c39d87791092075417082a90546052410484be842b001c090804b02261704217822308d2085432a82770dfa15dc3e4819f145e22ba13bc2150caa001c0258113085e088c23481210b8234b421285770f9232ec0988156842b001c0258113011e048c14c8121085e088c234842d091a10bc1118469085a1bf410a8061034a159424a848f015e35b210ac0a505c20852110c481044211e2114c28f01fd088624780d901fe0a3c1434215814a047c46189cd08f61e6c247872d13b603fa091c699000e048437e8629014a012c08983530b822bec6e784b3011e0b84114827701fe069c10a83cf0245075639d884903a908562e08221042a0a8c11d878309f2233a13bc0a5000e373c04782e10b82048437e869915f612cc314804b02260d4c13b812304420854151879b0e5a1b0a13bc5c1000e0f0c42942298bea18020eac59b1301048e27084cc8243029400384ab0532373c04782e10096044c55a845508621bd419982f90b8a171c57d83530b8207543c08123045209dc090873b140e008e2b78022845315e460e86aa83ab1e5c39c856d0ade1674378412385c217142e385c113b2134409182bb0d55048e218827b017e048450381d50e7504863cd8849054a0a8c09181210b3607d41c486bf0a2612a20eac56f0a05012e33380070b82012c25582991886214a025c5c10cce15dc00385c106a20e0c14c804b0906126c11180ff04520b4c0528001051e1e346ef81d48453126c07f8483044609d407186fd0556191c327838f0aa2156c18d831f076a0dac12f828d011e02946ca8ddf03021e4c0ab8777103d012e00385c100961f240cf86fd0aca09d40be404b800e170402583510cce110c22f815f0af1012e2e0804b03ab2a44047404b86a20e0c14c82d3014a0004423878d103a13e428782230882) (q (ReplayFast.packedGroup 6 0x35cc5ca85790aee026c1d7873103820d443a082e900ca031c29f869b04fd05be27787f50fe6289c4f68a39098e2e243f882b482db27b451c84c70fe208920aec61b0a69056654a8a92827304e42db40c9834e032209cc3b100c900461168010822b110c33387ef172a0482088c37f18e9043e2208489009d03d64f687a51762130a064c4a50045029e1ad8470810b0a44114401381ce0394009407f881618e202bc4350aad00f609b82b702c20c2c06483b9003100261488008804f011c2528aa10f9a10a46ca880311b606a2011c0470a9a076c3e680ab06c6100a004c009051a0a3c07f80270812008c13a85e50bd2179c2ea8299034215141fb814701fe0d4c2e0803d06d6029400082c1101231dc1c58847180a20ec0b781f303ee07d435b8a4b0e5a12a4261859f0e7e1d8439d81c30d82029c09c403d834209d42e08315063a0c8415d82cd0c76301405284f907ea0e2c04281ef04c23652011c02708120a3c07f80090b820a3417c803d0532015c1af829d0046066c0d08d95138a09b41fb84d900fe20d44f68533136e2be407a80a509f20fd40ae845108920f5424a407f85321a741d582bb06d60c5a011c03d004e015c14e829900121704146807f108e289c000869d014a0aec011407f807a009c02b829d06be0a6417c840900120a34299807f04da365407a8319021e0b8405282cd05a627141ea83f715f2136427c83f508920992087c35f010e1ae419984f907ea13fc4e2844b089204c424640f58b820b6c1b580870d721adc52580a5066613fc2ff847d09860b044048c77071627143aa8771107630e40a3872d137a09fa03fc35f063e0c7411982db06d6021c35c82d9066613e41fa84ff02b2112c224848c80af00f414c802708120a3c07f80090b820a340d380571b2a09b406a884701ea0c5416d807e81eb0a342e0803d004e0a6414780ff034e002402b8d9504da0354423840901ea0294170807e81eb009c01e84090b820a6415d869d107e20d441d828d051e03fc0d3800900ae365413680d5108e08d417c82cd05a627141ec83d507ee021c57c828305d213e42b1849b091e052c20c82230e061cec50384df0ade055c009811f017e1caa06aca2700021a7405282bb05da0c5203fc6b70bea315202bc28f01fe069c01e8299004e0be420480090b82058c02b807f05761a7441d8835161a27b406a85dd138a0b4c0ac80a505c20e2c35c8c15149613e425e818b0ed603644bb828a81ab009c01e84090b820a6403f82bb0d3a20d44f6823301020a3c07f81a705f20a341fb85f315f20f641ea83db09f217642b1849b091e045420c407f80120a3c07f802708120be401e829900ae069c1468d3300fe271403283f707b20f6c06a8847144e0eac0bb84df022601dc2a440d5936e2be405284f902ee158c42b848f044501fe146828f01fe069c004802708120be401e829900ae02046b5855101ea211c06a848f045a01fc5d5821281ab088c06a8981174a05dc05240f5851e03fc0d38001014a04bc0bb876f032103560a3816306a617fc2fe84c301aa211c5138001171202941ca84e302ed035611180d505c2268405240d58d721f5427c8131091a05840c5830b021e1f3202bc1630b820b6c1b58189014a0004160880918ee0e2c4238c051076021c35b8a4b182a1cb419985f508fa130c4e287550ee2142c0a38c39044609fc28789bc807b0a3c07f8009051a00bc2f782d702da00f437a8d1d04da3654475818518c2035201ec5db004e00240b680f505b6102414780ff005e068430182d705f217041af84290d6e2124423884b109a29ec3c18b490ff200f4125840f15da18d402d80571bd2096c2c38181039e03240b0405786be0dac052828f01fe0d4c11183f50a9e044402b85410b120cdc1aa8c2918421252088c2db0342051c0b1818103261dbc3ab875908321d3c3538a9d09aa083c127403d851e03fc0238111007905b601384090bb60fdc14780ff005e068430182d70bde0be41a980090b820a340b6831506be098c1368d9503b2103c12580770832042c4248847109629ec5038b490c6201fc1118a9d085e165407282ff0a061ffa03fc0ef00fd042e4db86b5021602920ecc5c10c6a0764187407f8926076a013c02700120ed4146807f04ea179c374815c810b066c62980ef046634ec0c5407f851a002414780ff076a021403f433b808e0e6a138c4d9065502160d386eb063a09b46ca8dc91aaa159c1ec80d4801300241958291051e03fc0138299010a14b43758c2b0323137c20c4085852201fe14c85390655009e331802f05ae1aa2004c53d051a1024013829105f20a3c07f807f049601dc20c833b0bb600bc1fb81a10062088c58e842f1ac6212442382ff01b2039427387d3140e06440048c1e80ff0a4429e80270a960a3403f89c50bb60a6414e8084812f0edc24a408586e61364274844b076e044c40383310032330c559407f804e14f414882f9081e0a3c1a984090b820a341fb860300fe0a6413884ef010a025a138c02705220a3c07f854b07ea154c244826f89d21062132c2e104de029204bcaf9108e212c2768a2716922e243828634810b103c1a9854b00da0b9c35b8849108e21342768b0d144e1fe40f18b8907ea208203fc2f9081e03fc1a983df010a020c2e0802f0bde0b5c0a381a1012e076435b88491096) (ReplayFast.packedGroup 6 0x92c328805b07ea0d7c030832b0812088c1a9828d0b6e0fdc2b7856d03c229ec109846d028a0c2c0098495003208d41f9818280d7014400486fd18ea0a44028828d010a0f840d3806106560c8411d829900d60b4c0528001108e330c16d86fd00121ec420485f504be1afc6ca84f9030230ac0ab8cbb0afe15dc050c655091901ae37e8c9904120daa030c291010a0024028806100c70a64379827515f631d42bb830d05560dfc0358cb280c30a4403080a5010a014413a8539064202841b540618522016c11180850012014403084090a1e07aa030c27500c1016e02882750012021402d80618dd205ec340405b80b60144004808500c2018a063c2ef18a5018613a80611372175c44d86d480c701441488009010a01841af8063096a0a64063814b17a2184c26c80ef05de118c0c5414b810a0024028806300c212d4148829906be37a4179836b15262d4415c84d908a1031e0cd815880c70214004805100c20a44003840900b602940638c7506ae018a063c2e106be1bcc14c82e3058231dc26c8c050bea047c27c847502ad018e148828d010a0024028806100b609d43278d4b063e0f5c64c83cb0d320902030c1a70dfa266c5e8852b0759016e0288009068e0212028c05b00a2021414680c880b7014403b829106be016c137829880b701844698291010a0024028805b00ee106434c8afb06be1ab426a845480c3018c030863f00a1016e37a8dd51bae107c4694051852200240428051018e016c1af81a70dea375446987e50cc615dc1a48a2f195a32520a4c4551569016e0288291001205240898521018e10241488051001205240898665193a029417c824b081e02140a583f7000e2ebc02d852482970be427f881d109a1fe44238783109229ec170824b081e0d4c07d86850b42260c11182bb177610dc17581450a9e135c15180f703e21cc20a4c4d500a2002422a814b02921e620a5c05108aa114c063840905220be434c800907ee180c57d857702163274356857f1976211c05282bb15fe00620a4c45508a6049c31088d305aa1a841d8898b1439049e22a82cf035221a430d836b029d035627584e7059211743d140c780a2002436f86830f310266347862280a3014419582910532026434786230a710266148829900a2026414c832b07561364192835e81330a4405282c101320cac042883b0e5a09fc05c827106be188c32a8659173a064204cc291001207042bc86550cce188c20c84e906bd01461488009010a102406380510bea026430140cb891e004204cc0990b7616dc32a8693037e35cc2aa820a8133026408a8cba813315ec0e2855503de1f72028c0c708120a4414c824b05f20d4c0048085051a014402d8099022a106427984df09e20e54065811d01aa1ada065c0850012045420c829105320d4c1468847109a000405281db01960fdc27c8469044615c42d740d58532137c27982f906a60b8417382e9014a035427c86b510962d24278870503b6001c31a41158936199c403816c81ab069c1a982650196137c2728113072a130c24d854907be30242b140cb822a15fc24a848d197604f42bd81c5037a048204cc1a705320a345c485cf107620f441a8a7b169227b435a86b7130213e416d8283014a026431a82630426151418a81f7061601840a44099880a0de42b1814b091e11bc1114051810a031c0d3840905220a6412582f906a600241468051058a2e242e78bc1107620d42f182170e5a29ec4f68405023a09fc35a86b7130213e414180a50ac6126c0a5848f08321cec11184df017e31440ed85570ade0fda028c085034e1024148829906a60024146824f1092211c4258b0d00022d24052805104c218bc31b80070b9a098c38281db05ce08e426f828b0226036424d84330cce12dc5c883151632032c04c836a80a30a4414c8409049e211c00080a510962d244008849161a02140d38009051a1014203840b0466014426f8113093610cc333856301aa001c34984b7082a035c1168b19092e03cc178842681ab13e424d835308ba1d541d780010f0a069c31882630e0a035403682e7047208b4145822301b210dc07288591722049c06584c103560c12028c29106a601443e3854b05320024042828d03b617441fb8007140e33d41d28705046e169a119c2c709ca096c119424f810a069c148829906a6002414687f10d6a1adc4c084f9014a09941278405023a158c1ca849b09e61062127c26506a603ec130824e84cb13c427184cb0225098616384e50bc6096e0ed8006849f1c1436683950c6e1c7440880430ce904763f886b5023a1ada119c69d178220d44f687f10d6e066417485bc845319442d14149892a05240904213838a073c0f2420f838a073c69441ef891e08b40f741f789f2143c111848f03df113421e874883b7069c0b7836b03b60b2c69941db8d26069c0ec83b105a600f403241d98d2633846398d95061611dc24a416f8d260edc6398506818f0024148829908120d7c04280c702dd062e09e818a835321a422584270b6e0edc1dc83b106d636541698310832717fc37d416f844605bc14c418d8fe214cc35a85fd044905be0b7835e830b2e546e3416f89b2112427481130912199c0b6c7ef08be2e5406540c785f2092c207835301f6119428284ef02de13642a784ed09d206340b68113106a1e0433387ef1712))))) (q (q (q (ReplayFast.packedGroup 6 0x19bc41189ed03c61a2403b8663005a149440385f1005e17bc376816d05a2031a08bc02d016a0024337882313da22342ed86631ae6045c06b843f02830e0c3104117828217d452b887080b70b3c22a8663091a016c08b4139801219bc41189ed104a296c09c40b5816a061400481c90cde20944118a5b13da062c27f813999de207409c8040839302d40c28009088219bc41189ed00c20b6c13081c5039208340c584ff15ca33ba130c6630af215f42f7834b00f61dcc67784f909fe0a9205ac02d11ee06144a980090cc60984496866f1346209441187d114b627b45888135010e070416d85790afa0cf422b8431031202d2130c02d030a0024220866f104627b409a8689134d06162ed86850cc60612127c1e3091204ca04ec09d127d08d62078420817f03a4254879f017d035e167868901ad025e2248463012d066e02988a705c20bd209cc05900121a6457c88f918762c44097c21d01a9035e097819b0cae105404b846301ae373411a8a550271025e04b823b891a04f46ca423788ca208c4f68bbd13020b8427c8236846b066c32b82cf0d0a04dc198823b076e093a097c19b0cae1a1434f85e1192e04bc19883b71b29066e16782350f0e066c1854235859e1a14356878706620edc2da836b15c9078e0168cef026a078c674420599de13fc09a41f392aa243c0f1c2e100c104d64e1890a824b069c33186f50ad615941f9885a817b2ad432c86630dea187c22d813506a2217a016c6f5045e078c0f98ab508aa00b449b89150fca258c4b48663002e0024493859118ce19b42b6856f104a20ac4118b49131213844008783124e24dc443898b017a157c28185570eda1dfc268812505be0114142806d0399049603883a10bf2101c2d38c890c6502f605e809b087a240205ec431024a036c05e80a883e7078c4a286f5045e24543f2896312d200b449b8887156a115400480a30cda1644493807901930a5c06440a388622094411882d0f061e144008a4905fe262452e84e1040a08d4281855709a21b3c022850d0742169c0f986ae808b140c26885570a4e05e425e82df057a09140fa82a9008a028a11ac0e51805078e13f8ab508aa1bd411787e50cc600b400b800903c601643378825104627b44c4826119de10c427085130a2a1e2411a8c15097a1dac132423588621e2452d8009121a265c2b78c7904dd078e004887b1262257448784311316078420880b9018623ec247843d0d8e2e420f0c2e113121ce402981e30ada15bc0e5828f1b2506461708431104a208c52d899705fe2624029853703c6064431381c1046a0782147cd2706da026c11a807c84ff2ad422a86f5045e09fc49f890f05c2143c148828d10921afc2fa85850b0e0d540e58c2316120a12146cb0d14f6014c59b8c2284ff2ad422a86f5045e1f9413f8cef0a1e0a2e49e89b7120d0a0e4948cff174a09fe5a7884884df130c3d080bf0aad09963f48052817f1a6405f836704f608741644261925e34fc04340b3886202ca097c685059e0bbc35582b3025e17820adc0e5103d00b633286f5005a1104241845b0c3e0d440ad885e84bf02442418441165e1eaa016c149110a1bd433280b50012019c130825f005a258c49e82e114e100b60168437128a23cc4db89ef15a100b6004866f104a208c4f6898914ba1ce44cb856f00b226dc4a28d611202357416e80e3005a149c05d8c1684c325a4487893f11f60b845834067956a1964033425f922a24344838cc90bee22aa074c5570e8a130c074824484b7091c303424f81ae1502120c25302d2022211dc685091908de412882313da2624453800301b203ec1f24233946a21aa10bc13d08ee12320d1c931187623ea00bc48b14ca0da42c58dab1b2611342158083066a005c01781a305e1082e2fd87eb0d9e12f42ab87bb01ca0ca423741f7879a13da0f8c44908d211e2082c269020907861b3807c837f11244bf4105820a18da0dec51901ce275a09cc6850bc204e20cdc137056d02b605686048323078c0458d928317198c22a84d282d7262c6e340a3814605ac12c41898d1200bc3518183826e0aca090c30b024105ee4038b7482eb27d40a041718176036c083406389b6153c1ca8062800b001419386e682db04dc00c846108b6033c121414f91e61f54480414b8ce6208c52e88c7124e25141ad850d184104ce33284430266117a0a0cba50d6a13fc49d4019803226ec24641338cca115422184af0282116a077c4fb09fe2512063ca170faa24ea053c517014d02160d3849b188101ae0ba817080c714042614061942e11542218d3680b704dc01740518bea06a4301400980a20024042834700a203bc30480ef0bea018c148805b00d60fd4030832b0812014413a808507ee001c5e886b5108e289c40085a3073a04cc379829905c61a7405282bb018d04ce0cd8a3d031206040ab40ef8522016c035806106561024028800901de0d7c258829909d2044c099830881df0184028800908961b12031c051001202141a380ef001201ac030832b0522092c328805b07ea0d7c204822300a20d4c04285f50d6a21244238a7b144e11b45ed80e50c120fdc031856f08d613b4277873681df0a44035835f00c20cac0288275001231d432486f301de1954225857912f62aec00381c90a8e0192077c29100a2002463a86f3053201ac13a864911c6) (ReplayFast.packedGroup 6 0xbc21b850f00b61bd41178067014a03fc170830080b7088c287843704960be41af8b1d081e22ac59d8849109621340718b0d14f62d243fc86351776278407b402f802e000c446833300ee092c00488070c06001c33182f908aa0524292835f021600bc2078849109605b45868b49014a04cc02986350486072c1318297019e15d40f24055802e000c089835f044629ec4248a89014a011e26a80d6806f143c1404017802e1bcc13a85e5154a02540228111006d011637985e50556198c4bd4037802e025433185e5172a113455286f304ea0aac63a884f17a235cc4bd8383155205f41f240238ca6319438b8022806b0dac18d402d8f9e1f5c4c4871700a6008e6be81cb0045009e336882509c2137452d8d7d0d86087417e4023838203aa00bc023006a000c37a822f014a2ad422a87e50cc604a40048017004e00b201ac483017900b607f8333011e0d4c089898b0862030c0f08410804f123c09240238252008c001811306be13540c54023821e000c1af8009011e008c0c5800301fe0be403b824b081e180c199800706a613fc0378af9014a2124423884b05c215cc3968b0d1002265c5a4828501b6037c518863504720a9c0da807c80472234001835f0cc6176c2aa8b95089a008c23185308047135408940038586000a00dc2cf005e068409b816080070024001802d00aa19bc4118a5d10562d244128783126e00dc14b804508aa006c4b1866312b625a4443803506e6356402380310c7e0e0c3e68aa1128a116432e814703421ab418580230b82009c041805b122a2b8c17d8a4905fe082c18a82630c6a1014206880301361c3202dc45506620fe402d40358012000c01680550cde208c52e8937008a115401b801b12c6198c4ad8969124e16440c5894508b2197427580350af2070468886ac806b1644004866f105a1fe422a80fb0cc6170401a825d0bf6035411284f90f79015601b8297008a11543318003005a256c4b4844300ee249c2c8840f0a4a1704017866b05ae068406782630ede1184109834b016d0116001802d008a256c26a8936808b000c016895b12d2006c03b89271112208c52e898912c620944cb88010f06164401b80fb0012221c02a891500ea25140a584370f5a039426d82ff05d6011203ac10f006d01564938889105a1fe44118a5d0b221a6434480930a4a2514077814b0b8210dc3de8bbb006a0bac2fd8224806f01d4016800312022b444128a5b0fa2198c01b89371afa07044808937018601e4100857f011615f40c3833d00a900de03a801b00ee110c22a8663000600b4292802f006e090c0b6815480eb000c480802d0006256c4b4801b15a2209426a893700ee249c207859110462974598894512c6265c41687f9131220ac54b8a5b0012198c44380370aee1fbc2bc8b95067a026c0e0838504fa040c07e849f048a0a2417f807c806f000c03b8927005a256c4b485c1005e00d416b85f50b0a31546f48b51006e2fd200dc003001200b44ad888d126e19bc4128a5b09aa01d400d862080eb045c446843e80c3121c6b4404f94b610ec05d8c4f054202a2001c04f017e018407d802d001201d44aa89310cde20944118a5b13da26240438533121e34641708a890005021e4aa887b0012198c34c829f059e327401781a1026e058405c832f025e09f203ac0c70012013c05f845500c200b4093808701f227d467784f90a0a0a2c2248493091a12541ee888b112201d419d40f9817e01840438047052e031c00484550cc60b3c1178c9d005e19bc0d08137104a26ac0b08a5b017209f40e081ed03d20c1c2c0899c810f031c004804f017e11540308663005a19bc41189ed010e33bc27c80d5852e15fc246849507ba32ec6c281a102d60e5c07c8118810f013c02082cf053e0024337882313da016409380c7017e01843318699193a17040178087034204dc48f88bb02c2164433580b9134a086406a4127818e002405f8663005a254c0fd882313da04d464e8087845e021c16d8188818f02fc0278061005a031a00dc2bb11a609e41a6801a822f176c09340c78282035c21f404f80ee02fc446802d00c2013c00489f5049d013e22184550cc63274027802f091205b205fc02d017e255406384d5126102fe0a680c700c2002405f80fb09fe045c01884d5050502fe004814d018e018407d8663005a21cc4a98a85125a05d42188465006204e448e8825104606442c88a5b132e0bfc4f68989118e13843f8800d017d0536030814d028335640a0414d818e0bdc21f40c7818e00b44aa84ff0cc601dc0048bbd121e1a24403865a813b122404e40c7911a00b400480c713ea081209cc2511239031e00480c709fe223403b806101f6045e20985ff0bfa353c2c88a611536059c0a68224818f0024446802d150a01bc0ba40b5852a30ca030c02d016a23ec14980610cde208c52e8d4d005a2554149866f104627b4299882514b624c443d84d50d8635f42248237043a1a6406a4061816a00b44aa88fb0cc62b4441189ed03e6018434482cf05b6031c3568183005d031e34488fb15a2208c52e8b310fc6269a05ac02d0d32002405a8059022e031c33788251046296c4f681530272141449e88f3125226dc361812f1af9054e004866f104a296c3e8805911ee2a144e5892d02ea1b0c6be8153043a07da063c117005a02d400480770486)) (q (ReplayFast.packedGroup 6 0x1e0c52482ff04f20a8c2af82111b5d027e37e842508720e646ca819f08ee159a038c0b70dfa199c0db807101aa22bc0d28ddf04121e4c3bb808b09f211dc4178bd10b1e3652045c6fd036e199c45781a5041201dc03dc8af02d23654098815700f61f744288b4680e3110c03b86670dfa069c615809f0866018410484770af20dc40dc8dea80db2824045804b01121f44513800102ba08cc279890d194e241c278846b0cde0e24022882300da01c44f6813281172824221804b14b600044ee808b0cdd028622186fd1856027c23b87c88117208c4f68907176229744c480771206022448681b70cce1bf413a88af01e6051c0d288ed19921c1c14480a7039604cc3d384bf088d012e044802f08d2112405880ad01161e044c488a700a603640e584810b0e012c075836d015e2f440e2813b02ad022e01786fd0156033c54a844908d209d40b48d950196067c06a81190d86070415d831b171e0604050808a81a319bc41189ed131219fc222805c816302c4504403b9b5600ec01a40b18a961bf4055846514b60004337882313da262433f844500ba0b6c05886fd009609d44578321034a2b2429140ab88d2199c61584831816093401a85650156069406840898dfa094c2ea860d011212142bc412d8002211c3c682e105c60034123805c807300e406a81e703822c42079c667013e2e54030c6670a350136221841d08e634b424a85e907520132005c0011229001e005800700330d7c26c80d6800f002c00380d706be005e2748112800f002c047844300ee06dc33380d704ea22bc0a68007002e0fd40f581530149005e33381b7115e110c06b8a9502d2118c6ca813102ae12341c7845108c202e41e8400b8016256c00c801680bf111433f800f16fe12a202ac4e30711006605f80190093137c496401990e602fc3148077123a19bc4128823000227b44c48a5d1216111433f80191276015421b870302b6292417f8742803306dc1698667115e09d454a80f302d20efc1b58d950fce01240cb81bb0c76331a00bc00b12b6005c05f866f104a0004485892d144e13cc411898913da21cc00c895300c211ac49d8561088a011200bc00b12b6110c03b81b70cce21cc05f8275115e05340a389530cde20944118a27000227b44c4846b121619fc228813702da123427c812e8017002c00b805f01db1354067405f801602f400b84ff0cde208c4f6898914ba285c35a85f505b606dc3338275115e03e4169804900de0a5c09640498cce06dc457805f1bd203cc5a8851c802f002c076866f104629744c489ed104a033c05e80e50032037c00b80ad088a018405b81170092292407a816785fe1272030c16908c6018200bc82313da033c1c88167002e02da0b3c449046d03b600580bd0cde208c4f68989088601dc0db866704ea22bc0a680ed016e2a24056815388a205b2076ca9502d2118c6ca8131091a055c22880af16e602b2005c00b02a603b20afc2ff14921c2a0a9c4d90032057c0a8c4e9008101862288a95089208ea00cc2750c12175436a814d035209042bd83870b09002e13a8667036e01dc45788070cde2094030800b0002245426c80770cce077400c816d02a2054a030c077036e199c26c814d02be114409b833102da1234057806082bf19bc02c8825000204a4486414d8c1205320aec0cf000224120aac90509d202b2094c8251046289c4f684ef08d613b40948388829b17540a640f38cce175458c8b9501e5006609b84510031054e337882514b6199c2be81c104fa02e41f741518882199c4ca414d88960ab20a4c2af05622e7c32a8c0a810b09d406b800105c21e3414282871332072c06c80ff01d6126c0428d1d02be2e420a0c44300ea04e46a48d9506d61cba09cc44b099904d62fe841a812f1a4c26c80968267003c3d984a8825f114435c86b505b617d40078de916a20e2409f83c31b7104a629983590d6a1adc28482148007000c250401f8006007a093c00304790496001844e8233000c0ef41178006332a076c00301d904460018ccc818b000c062410f800634d2085c003194903f60018cf881f3000c66740f780063372024c003009103be00185f281cb000c44140df8006258206bc0030531035600188fe819f000c49a40c78006259a05fc00312b102f6001896e8177000c49240b78006250a056c003122502a6307852f04ea19340b483d281330264486408788a2021a04ac98913da0b8450a86b88127143c594408782ba282a03ac451042d01be001894311fe0314547882e80d3000c06280690509019e52e89ed086e143c5d287030e2a2bdc056405b87d602b200dc1a50035015652e89ed086e1f545d28715028a09240564047858e05444d240458cde208c52e89ed0e2a071a01ac469089211ea017c469037d006e16680348007000c04a80030bca2a943798275008a29bc24840178a0a128c33783550e31000e00180170586023a00bc0170006088c01780470666180c004801b0dea2ad41178455014a143c17086bf051a212200dc0030446044c217866306a60be41af8b1d1ac6212442389ed01ce03940718a070f060bfc20884d509ce13ac07f80b90e1a029400d8c9c808f000c01781130cc6005c11186990d0a1f942ed835f07ea15dc5ca8055153a2c1406c80ff065a011c1de402f802e000c111888d00ee001c19986030012) (ReplayFast.packedGroup 6 0x5ea016c00b065601dc26c80488017002404b80070cde20b4529882314ba26244f6882514b6289c093800b0d7600b44aa88f712761fc433f86710126030423e84c30eba02243d4892d10fa01dc33384430172090c22f402d800e19bc4168a530d76208c4c489ed104a289c09380eb000e19bc4168a530d76208c52e898913da23ec1ae893f18f219fc094882f00b61ad2005c097000e19bc4128823131227b44158b4914b6289c093800b13ba00b44aa891d12762e243f8867f0b2219c4023807309861dfc1ca81990b9a01fa016c0070cde209452d812713ba208c4c489ed144e03ac003866f024e13644128a5b00022774016890f0252199c04e844312ba083c267400b812e001c337882313da209452d8a27024e01dc005804113ba03c44aa893b011203ce3f880f481e319bc03b8151001503ae3f8867f01e1025e0048096815712a425e871b0f76010c1b04097800e049c04b866f104a20ac4118a2714b600045a489ed131227740558b890fe219fc07380f1123a23dc2c880c101b603aa078cb8909de0dd2075c4490fe22e2456180cb06ea242c264892c81cf01dc4e48a651bca072c2fa844d05121ad406c84c4812f001c09380970cdd02be00082e114a1025e01888251056208c4168a2714b600045a489ed13121fe44ee80ab015e164448e89030252025c48f40af9712277433f84451586032c05780db918e138c36840af95862e2407d80af121601b449640cb9712022427880b18326008a057c4ed0b7d02ae4128a5b13ba00040038955121e04a44ae80978aaa025a04fc48f088212cc04f40a98436066431b40a18a22039c422402595ea009434e409f890611040d382971a660ce2046c2cb17da0482044cb8909e213cc1ca408580ea04e46ca408188fa12f43ae871f08fe1b7203dc451052e069c0ed89c5059a00f2034c51905ca1ae202fc501031e017a02ac3ed075e1d9402a405f8f7a0e3405d40558386267c293404b858a1a7410f858c807711241e7402d800e03f2011c3950e0a047431b40078012001a005c825000205544854007800e1ba4011800b0152088c06b832b07ea183c2d48585014a0d5400087db1841002e00580070dd202a2005c007065600b400580cf09aa02fa005c007065616a4005866e805b001c03b808c8047008c003852f02b1008e24c80068017209400084d91215001e01d800b005a001c14f800b004600ec314804b000b02cc007866f00b2143c41288230f0a27b452e870300ce1c543ea8af7103e308c00281670985006e02f8054800f002c011803b000e012c3378825104605744c484df0099001e003803b0046002c016804b019202cc337882502ba137c034400f894e02da005c007003607540038023003601ec0b186fd00ee06dc33388af028e002c042808e8017008c337882510462624026800b004619bc4118989009a27b402c800701121bf401d80810bea31d42e087ed05763484256800f05b601540a78999047e241a040cba51302241a03dc077036e199c24d880719da22ba026c0bd01f2044200dc0770046001c01d804d17a21bf40db8667100e09d44578c750c9a06942e0841d1b2a125c00d81d10c8637ac075811b0382118405c807b010102160528085044502060eb801e80f7209452d8abc809b2f442c2804d07fa125a026c6fd1855008e01d8007009a008c025c1130073137c06b4023800e00ec0268023005b16cc05e402382b207540ac852b0096067c0b1804d0112022c07280ad0176033c06f80390bd2051c03d80d501f2030c218854b004600b42b6856f08ae009c1bd88510212161c06d81cb0a4e014c3ad8793032a2b3203dc52b0102123c4ba81ef0c7a2d4201cc15900961bf4026808b019e10c4056808901be039403d80d5013e1e344238c7504ea03e42fa8d2b050a008c35f80db039615b42b784bb007201f43c081f50f2e0aa204fc0c30fa2296c078845681170c8c26f890480f7012c0408a9500cb032c0f786571315013654a8a9309061bf46f3404b833e1bf4212852b091615a201dc007009a001c05584770096023c01d80ff00ca02c4025808f007603fc00380ab00ca11dc044808a80cb11dc06b80a500021e34160844900ca120c08980c304f61e0437e8089033e1e5c2b38bb508460b8408f8221015e055a032c78f006900ee0258007015603cc047803b013e067405084770106035c05280010f1a1bf404483930846014c0e585870c7a019432a807a80cb123424a8131030232ec115806481e701dc017847702fe02c637e819f07c502ae02580a500962f4406b80010f1a023c54380528097001c026804a813f110c2bf407188a2123424a813716bd0136026807104ee1bf45e8809f034a02aa038c071034e05fc04f813d08ee0e4c0ab86410fb9027e37e8bd1013e02ae2f486450c8e108c388409f8dfa0b341048272809b11440db8443009a0b4c03a836b17a212b2038ca95089205a403a8d9480db1124264404b809602f419189148097012c003403b8892123c01d404b8a960224025806d01ca02dc0568071019e027c05d80ab01aa03e4016885501ee0afc15e834109ed02ae036804b011202b403880cf013e045c034c0bb015a022406f80b701ca1bf42ae80f90576293c055878d0fb601a445381450396039c07581c104f21e043cb87390ada15bc0bc40ab94b6))) (q (q (ReplayFast.packedGroup 6 0x240444389450cde20944158823105a289c52d800116922a5c4c48a5d14a62e2448a80791ac2249c071859101820a2412281cb001e003407084e302961b42007c94508b224dc278806b110200ac05a400d92d21644443854b08a605044b185d107922ee41e685f506260df2002c01b0016001c006800500ee19bc4118a5d001e01242c888ef01262462007c93f012623ea002c00d001e02cc02c866f0646143c0238825104600140208a2713da2974381808915ee1c54261400d80060094010800d002a050401f40158cde208c4c489ed0cfe20945138b891002296c1918059000e008c2c888ef1232247c6a780e30e0e030433885c315f20eec14481b30029008e337882313da1fc44c4867f104a289c5c4882b1692296c02c8ac3004601142e6840b0c5e04d43354045872a0112011c7f1000e247c6a785c300460f2462f400d8cde20945138b89104629744c489ed10562d2452d832300b2240c4768907199231e400687070b2228e4060828900e6130c0e5877f072a1e9c0cc82688043000c012854b06e601dc02c866f104a208c4168a2713da294c5c480470082022427884f30eb200843d48d7901e623ca023c323120a332465380cc804b000c003887b127e23ec3378323104a208c4878a2714b620044f6898914ba038c33f8707088a0304025828903961e9c35a8517097a01cc261876b0eea0e540e68c5d09e206d449883c70282257200dc00b00060324003801b12d2221c49389450b22222402388251056208c51380011692262452e8b89122a0194271814b0f3a00941ca80a10986091c4f0869b0c6101964a28887006601ec22c804112c613c4118815e8037002c00d4011900e00d4333849b002100d610780608037006c00180c900660c8c02c866f104a20ac4118a2714b62d244f68989006a01045c4808909e613c4022859101e62462022c67f0fe202c201ac9030b2200d2019c0c9100e1e54030401b800e21ec49f866f104a208c51389ed131200cc033846b003500ce003866f104627b44c48323121e11144128a27127e21ec00180c900f625742358033126232a427980448067126c33388070023018422d8115039e07140ff835101dd002e0048003000e00cc008800b00ca137c49b8483088201e449385910cda209400089150966199c048885b00bd01960018007005e01242c884df122e120c0488667088202bc42d89030966017e001848301220dac39a814904aa3652024c66d008e20944118a2714b627b44c48b8913ba017a017c37706d23602005c0030022002c017866f105a294c4118989104a296c513805908d21124019854b00022e2401f890103ba24dc48a80c30d8635f4561808909e20aec3ac83af08fe1d8c08381c301b206ac0d68481050a0db416d813f005a089c5d4403f8cde20945138b89105a294c41189ed14b60164001854b009216444778917007e030404484f10eb200843d4810c809319bc4128001104626244f6882b1692296c5138035008213cc33f87f1019500d6482867f0fe22b0c06540118006069c02480350066004449385910cda209400089150b6600c6048836b013d0046008803080bf1fc433f80da8093123c02440318062017c26f804080c7123c2a9803100c9017e26f8867120a245c27a82508023000c247809108820ce4008826b052e07446d340358006123c22481f1006a0db41b786c70022016e14b826d042500ce003800310f625a401984df1262120c3338441015e243c33788251046289c4f689890096006c58c895c8037139400d4049868629941b482f11b2100ce003887b08ca000c2a58449025a243c228801f11f6002c49881a30cde034427982bb058a209441182db05ce0ba452d880113da35f42788395098600b42fa86b507ce17d443d83af0ec6070c0d881af0b56257403a8d48805b16145a88c551bd20c445fa401f8892123c0f8803506da0dbc36381fd0021002e23480070cce097c6054003800e002c05f80c70012000c195801f016e19bc27d84371056208c4168b49131229743fc84d518422cc417580cf00ee02ec09285910f7a2eec1ad80490449007e001832b0012002c00380c7017e00b406a801f104a20ac411882d16922a5c4c48a530ff2135406780770176049419584d5019e01dc05d85910092017c52d84650d62039463f853b006613f425e876b0f760d8402d810102060a2413e81ad0399016e27e8591009220040b8849f0972135c55180630436096c2cf859905fe0962019c0cf00ee02ec2c880490656136c26b80330f7901261238c808067033c03b80bb01ca00cc1ef810f18f6037c2fc821b069d00ce25e84c30f6a0e541a2821b02022f8a016c0030656002c05f80ed0882122401940038012002c00380c7017e049c016810b0cde208c41689ed1312297426387f914821fc435a84bd0bea1eec00180bb0f7a2eec0c680fb00dd000e05b837300ee033c00183291b6d00b600381270016002406380bf08ca00b406a801f1056208c5a48a9713da262452087f10a6612f425487bb0ef6012405d81250b220d8405485f50b0e072c1448285020208d45304049800e007c411898913da049c00480e6805b119400381270016031c05f80fb006202ec44481250b2220ac4118a9713da29043f885330155002e005832b005a00243378825000209c448580490d1e) (ReplayFast.packedGroup 5 0x212005c46900160a6c1dc83b706d6023200ac07309861dfc0448267107a2d24082400b8d261124234803b0a3d0016001835f01ae005c001835f000e0be403b824b081e023c1a980d7000a088c1fa800b15e62124423884d161a29ec51387f909de2e242a784ed02ca1cc407180a7048a1b22005c003000e00141fa80d7011e0d7c0f580a500ee201c33385f50c06083c349898d05a6002c12186030cce035c26c845f028601446dd89c48017000c00380d7011e07ac052860301ae136402889c503420fc2002c077100e0d7c333808f01ae001417180a509b201b2002c0d70bea180c2c38b19039602940fc80528007002400280030c461a3c192832b000e002c07280c701be02b400a80b70036033c051866e8037001c00580c7002a02dc03b80bb1112208c4c48003000a0c9406f86eb0b220cac3ce856f0ada2094311868f015a039463f8dc91856035408880c501c60b74027807c802b002c0018005064a037c00386230cb214a44bf800d019e02ec19580c70b22319c2b780e506ca009c06a400b800a000c311868f0656002c045400f8c4619643758c2b00c237240e988648017001419580030c461a3c03b800b001a003c21b86eb064a31fc6e48c2b0cde01644128a2714b600043c48b8909ca23b404c856d0ade138c02a400f9232241c2c880dc801b188c32c86eb0a52120c04884791bce36542d88d308017001c191890e800b002400280bd000e031c0728003001602dc00680cf0cde2b8c0de88251046296c3c289ed131229743d287f1098601cc3c5876d04ca02b400780df002a01ec538815b09ba0e9a00ac119018a06c40e6400f949215bc2ab81cd1acd003600280b70006001c06380bd00ee201c05d8889104627b452e800d01261f5442b80d501f200d406f400d800e001406380b700ee02ec4448823017a28e44c4800313da19fc3f880730eda130c3c58a5d104a200401980d5009a031408880e30282072c0e687a718a2037c0da8ae0801700140018007018e02f4072802f0176164433688251056208c52d8a9713da262433f87f10016033c00688c709c2319c26e84c309520e5438d800f01aa046410e8c3a801f033c01780bb08ca039407d848f00c610f43b4804300b615541aa83810136037c19f856f01d100360028003005e02ec00580cf000e031c05e85910cda208c4f687f1131219fc4158a971692209452d84650a96017416d80f9003e114406a81191876070415d802d0bea264c3808a2b02e60fa41e0837c8017001c00280c7000600bc05d85910cda208c05e848301221104333885b012a02b4259803100bd0016004801b0016001c001800512d2)) (q (ReplayFast.packedGroup 4 0x35c03b8122802b00140058013000e000c01780d709be044c0088667090611040488c0b09660dac12f814904aa08b2009c003011e029406b80010f1a081c171400b8006006c1118005000e023c0058603002e0a7c19980d709560be41a9801f022610bc279801504962cec010851900261fc44248847161a29ec5038a2705fe13c45c4870a802710bc1a980d709861d44044812b10762104503873b0ade004c02b401581ae044c27982230a960d4c1b980c901fe030c071801d058a008428c8517002a21243a58b0d048a020200ac35301ae1fc409980150ffe1652010c4f10ab5007e228854b0006114c03b8667088600cc00f84f9092a01c461483fb07662c2c090401f81fe001c301833301ae12ac17c835315f2150c4248847058a29ec400875f00520f14114401b800a000c003808f0016180c00b84690892114400d80831a0a363c390813f0801006e22484511b260db4246813d040604fa00bc003011e035c17180a480170014005814100360b4c00b816f010e0dac0bb401780360b4c22589c5034a04dc0b0803d002d002e001800b0446001c04782f901ae0294000878d108e01a460a867100e611f43b6875503d6229c132819b08ce1cec3cd400b800a152c001808f01ae1194005812d0149006e2ee83b102de076200bc0d304ae) (q (ReplayFast.packedGroup 2 0x35c311868f014a00043ed878d001e0c0c07f4007800a0cac0018018800b004c0058005000e000c0478015044610dc287801700362e944248a7b005203fc01c80110225006e00382f901ae180c2ff85fd0036048c40380348037088c287843701fe038c01489d5006e1f841748b7100e60a243b687e8802f) (ReplayFast.packedGroup 0 0x12000c06b80050656048c002832b0006001c0068223086e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2300350 : (runProg 6 (evenMask 217) (s2300350,get4 s2300350 0) p2300350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h27 h44 h46 h58 h59 h61 h64 h84 h89 h96 h114 h115 h123
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u90 := (R u26 Z1269 26)
  have u91 := (R u27 Z1322 27)
  have u32 := (R u96 Z1587 96)
  have u110 := (R u46 Z2329 46)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u116 := (R u115 (R u114 (R u84 Z2677 84) 114) 115)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1220 26) 27) 57)
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2300350 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3803,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1039,(R u71 Z2004 71),Z2820⟩,⟨⟨(R u71 Z311 71),Z3934,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R u26 Z1295 26) u58 58),(R Z2222 u123 123),(R Z3104 u116 116)⟩,⟨⟨Z532,Z4031,Z532,Z532⟩,(R u96 Z1616 96),Z2386,Z3317⟩,⟨(R u71 Z726 71),(R Z1823 u44 44),(R (R u114 Z2593 114) u116 116),Z3563⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3854,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1077 6),Z2049,Z2847⟩,⟨⟨(R u1 Z377 1),Z3961,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1431,Z2265,Z3197⟩,⟨⟨Z590,Z4109,Z590,Z590⟩,(R u1 Z1644 1),Z2410,Z3372⟩,⟨(R u96 Z777 96),Z1866,Z2719,Z3599⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,(R u7 Z1124 7),(R u121 Z2093 121),Z2895⟩,⟨⟨(R u26 Z433 26),Z3987,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u26 Z1488 26),(R Z2302 u61 61),Z3239⟩,⟨⟨(R Z627 u69 69),Z4129,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1704,Z2430,Z3415⟩,⟨Z845,(R Z1904 u69 69),Z2753,Z3656⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3912,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1158,(R Z2168 u110 110),(R u121 Z2975 121)⟩,⟨⟨Z481,Z4009,Z481,Z481⟩,(R u27 Z1547 27),(R u46 Z2336 46),Z3295⟩,⟨⟨(R Z682 u110 110),Z4160,(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1772 u51 51),(R Z2482 u110 110),Z3488⟩,⟨(R u84 Z988 84),(R u7 Z1965 7),Z2787,Z3724⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3824,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1048,Z2019,(R u115 Z2833 115)⟩,⟨⟨Z315,Z3938,Z315,Z315⟩,(R (R u27 (R Z1346 u25 25) 27) u59 59),Z2253,(R u121 Z3138 121)⟩,⟨⟨(R Z551 u44 44),Z4081,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u96 Z1624 96),Z2390,Z3321⟩,⟨(R u71 Z732 71),Z1827,(R (R u115 (R Z2643 u113 113) 115) u116 116),Z3570⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3861,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1093 70),Z2060,Z2859⟩,⟨⟨(R Z391 u25 25),Z3969,(R Z391 u25 25),(R Z391 u25 25)⟩,(R (R Z1454 u25 25) u61 61),Z2269,(R Z3207 u110 110)⟩,⟨⟨(R Z602 u5 5),Z4113,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u1 Z1656 1),Z2414,Z3378⟩,⟨Z787,Z1880,(R Z2725 u61 61),Z3610⟩⟩,⟨⟨⟨Z189,Z3883,Z189,Z189⟩,(R u7 Z1130 7),(R u121 Z2102 121),(R Z2908 u116 116)⟩,⟨⟨Z448,Z3993,Z448,Z448⟩,(R Z1505 u32 32),(R Z2323 u110 110),Z3251⟩,⟨⟨(R u6 Z641 6),Z4135,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u114 Z1725 114),Z2434,Z3432⟩,⟨(R u114 (R u84 Z884 84) 114),(R u46 (R u6 Z1920 6) 46),Z2761,Z3689⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3918,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1189 u20 20) u32 32),Z2188,Z3052⟩,⟨⟨Z496,Z4013,Z496,Z496⟩,(R u27 Z1553 27),(R u46 Z2341 46),(R u96 Z3299 96)⟩,⟨⟨(R u7 Z695 7),Z4164,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u115 Z1780 115),Z2486,Z3500⟩,⟨(R (R u84 Z1001 84) u116 116),(R u7 Z1976 7),(R u114 Z2792 114),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1063 6),Z2033,(R u115 Z2838 115)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3944,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u27 (R u26 Z1379 26) 27),Z2257,(R u121 Z3148 121)⟩,⟨⟨Z556,Z4087,Z556,Z556⟩,(R u96 Z1629 96),Z2395,Z3331⟩,⟨Z752,Z1834,Z2664,Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1102 70),(R u57 Z2070 57),(R Z2881 u64 64)⟩,⟨⟨(R u65 Z405 65),Z3973,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1476 u89 89),Z2274,Z3211⟩,⟨⟨Z610,Z4119,Z610,Z610⟩,(R u65 Z1673 65),Z2419,Z3385⟩,⟨(R u1 Z802 1),Z1886,Z2730,Z3625⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3897,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1144 71),(R u121 Z2109 121),(R u57 Z2926 57)⟩,⟨⟨(R Z468 u90 90),Z3997,(R Z468 u90 90),(R Z468 u90 90)⟩,Z1516,(R Z2327 u110 110),(R Z3259 u123 123)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z4139,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R u114 Z1736 114),Z2466,Z3443⟩,⟨(R u115 (R u84 Z931 84) 115),(R u70 Z1935 70),(R Z2776 u50 50),Z3708⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3922,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u96 (R u84 Z1200 84) 96),(R (R Z2195 u44 44) u59 59),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z513,Z4021,Z513,Z513⟩,(R u96 Z1564 96),(R u46 Z2346 46),Z3304⟩,⟨(R u7 Z703 7),Z1794,(R (R Z2511 u50 50) u51 51),Z3519⟩,⟨Z1006,(R u71 Z1991 71),(R u114 Z2797 114),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1071 6),Z2042,(R u115 Z2843 115)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3957,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u96 (R u84 Z1419 84) 96),Z2261,Z3158⟩,⟨⟨Z576,Z4103,Z576,Z576⟩,(R u96 Z1636 96),Z2401,Z3341⟩,⟨Z769,(R Z1850 u116 116),Z2701,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3875,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1116 7),(R u57 Z2078 57),(R Z2885 u64 64)⟩,⟨⟨Z421,Z3977,Z421,Z421⟩,(R Z1480 u89 89),(R u46 Z2278 46),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z618,Z4123,Z618,Z618⟩,(R u65 Z1684 65),Z2424,Z3403⟩,⟨(R u65 Z821 65),Z1895,(R Z2748 u113 113),Z3642⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3902,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1152 71),Z2158,(R u121 Z2940 121)⟩,⟨⟨Z474,Z4005,Z474,Z474⟩,(R Z1532 u90 90),(R u46 Z2332 46),Z3291⟩,⟨⟨(R u70 Z667 70),Z4145,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1748,Z2478,Z3470⟩,⟨(R u84 Z980 84),(R u70 Z1947 70),Z2783,Z3716⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3930,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R u26 (R Z1291 u25 25) 26) u58 58),(R Z2217 u123 123),(R (R Z3099 u116 116) u123 123)⟩,⟨⟨(R Z526 u91 91),Z4027,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1576,Z2382,(R u96 Z3308 96)⟩,⟨(R u71 Z717 71),Z1805,(R (R u114 (R Z2589 u113 113) 114) u116 116),Z3540⟩,⟨(R Z1025 u5 5),(R u71 Z1999 71),Z2809,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3806,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1041,Z2005,Z2821⟩,⟨⟨(R u71 Z312 71),Z3935,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u27 Z1328 27),Z2250,(R u121 Z3132 121)⟩,⟨⟨Z538,Z4078,Z538,Z538⟩,(R u96 Z1618 96),Z2387,Z3318⟩,⟨(R u71 Z727 71),(R Z1824 u44 44),(R u115 Z2639 115),Z3564⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3858,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1086 70),Z2051,(R u115 Z2849 115)⟩,⟨⟨(R u1 Z379 1),Z3962,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1450 u25 25) u61 61),Z2266,Z3199⟩,⟨⟨Z596,Z4110,Z596,Z596⟩,(R u1 Z1649 1),Z2411,Z3373⟩,⟨Z778,Z1869,(R Z2721 u61 61),Z3602⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3880,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u7 Z1126 7),(R u121 Z2096 121),Z2899⟩,⟨⟨(R u26 Z437 26),Z3988,(R u26 Z437 26),(R u26 Z437 26)⟩,Z1490,Z2313,Z3240⟩,⟨⟨(R Z628 u69 69),Z4130,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1716 u50 50),Z2431,Z3417⟩,⟨(R (R Z868 u20 20) u50 50),Z1905,Z2755,Z3661⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3915,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1163,(R Z2169 u110 110),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u27 Z484 27),Z4010,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1549,(R u46 Z2337 46),Z3296⟩,⟨⟨Z686,Z4161,Z686,Z686⟩,(R u115 Z1775 115),(R Z2483 u110 110),Z3491⟩,⟨(R u84 Z998 84),(R u7 Z1967 7),Z2788,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1051 u69 69),Z2023,Z2834⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3940,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R u27 (R Z1348 u25 25) 27) u59 59),Z2254,(R u121 Z3142 121)⟩,⟨⟨(R Z552 u44 44),Z4082,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u96 Z1625 96),Z2392,Z3325⟩,⟨Z735,Z1829,(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123),Z3572⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3862,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1095 70),Z2061,Z2860⟩,⟨⟨(R u65 Z396 65),Z3970,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1462,Z2270,(R Z3208 u110 110)⟩,⟨⟨(R Z604 u5 5),Z4114,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u1 Z1659 1),Z2415,Z3380⟩,⟨Z792,Z1881,(R Z2726 u61 61),Z3611⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3884,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1132,(R u121 Z2104 121),Z2909⟩,⟨⟨Z451,Z3994,Z451,Z451⟩,(R u96 Z1509 96),(R Z2324 u110 110),Z3252⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z4136,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R u114 Z1727 114),Z2435,Z3434⟩,⟨Z898,(R u6 Z1921 6),Z2762,Z3690⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3919,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u96 Z1191 96),(R (R Z2191 u44 44) u59 59),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z501,Z4014,Z501,Z501⟩,(R Z1558 u32 32),(R u46 Z2342 46),(R u96 Z3300 96)⟩,⟨⟨(R u7 Z697 7),Z4165,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u115 Z1784 115),(R Z2487 u110 110),Z3501⟩,⟨(R (R u84 Z1002 84) u116 116),(R u7 Z1977 7),Z2793,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1065 6),Z2034,(R u115 Z2839 115)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3951,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u27 Z1385 27),Z2258,(R u121 Z3149 121)⟩,⟨⟨Z563,Z4088,Z563,Z563⟩,(R u96 Z1633 96),Z2396,Z3333⟩,⟨(R Z760 u32 32),(R Z1846 u116 116),(R (R (R Z2670 u20 20) u50 50) u51 51),Z3578⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1103 70),(R u57 Z2072 57),Z2882⟩,⟨⟨(R u65 Z409 65),Z3974,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1477 u89 89),Z2275,Z3231⟩,⟨⟨Z612,Z4120,Z612,Z612⟩,(R u65 Z1675 65),Z2420,Z3386⟩,⟨(R u1 Z804 1),Z1889,Z2735,Z3633⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3898,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1146 71),Z2117,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z471 u90 90),Z3998,(R Z471 u90 90),(R Z471 u90 90)⟩,Z1517,Z2328,(R Z3260 u123 123)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z4142,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1741,Z2467,Z3445⟩,⟨(R u115 Z937 115),(R u70 Z1938 70),(R Z2779 u50 50),Z3710⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3923,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u96 Z1204 96),Z2201,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R Z521 u91 91),Z4022,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u96 Z1569 96),(R u46 Z2348 46),(R u96 Z3305 96)⟩,⟨(R u7 Z704 7),Z1799,(R u114 Z2585 114),Z3521⟩,⟨Z1013,(R u71 Z1993 71),Z2803,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3837,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1073 6),Z2043,(R u115 Z2844 115)⟩,⟨⟨Z368,Z3958,Z368,Z368⟩,(R u96 Z1420 96),Z2262,(R u46 Z3178 46)⟩,⟨⟨Z578,Z4104,Z578,Z578⟩,(R u96 Z1637 96),Z2404,Z3351⟩,⟨(R u96 Z771 96),(R Z1851 u116 116),Z2704,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3876,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1118 7),(R u57 Z2080 57),Z2887⟩,⟨⟨(R u26 Z424 26),Z3978,(R u26 Z424 26),(R u26 Z424 26)⟩,Z1481,(R u46 Z2280 46),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z619,Z4124,Z619,Z619⟩,(R Z1687 u113 113),Z2425,Z3408⟩,⟨(R u65 Z824 65),(R Z1900 u69 69),(R Z2749 u113 113),Z3645⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3903,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1153 71),(R Z2164 u110 110),(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u123 123)⟩,⟨⟨(R u27 Z477 27),Z4006,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1534,(R u46 Z2333 46),Z3292⟩,⟨⟨(R u70 Z670 70),Z4146,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1751,Z2479,Z3471⟩,⟨(R u84 Z982 84),(R u70 Z1950 70),(R u114 Z2784 114),Z3718⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3931,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R u26 (R Z1292 u25 25) 26) u58 58),(R Z2219 u123 123),(R (R Z3100 u116 116) u123 123)⟩,⟨⟨Z527,Z4028,Z527,Z527⟩,(R Z1586 u91 91),Z2383,(R u96 Z3309 96)⟩,⟨(R u71 Z720 71),Z1815,(R (R u114 (R Z2590 u113 113) 114) u116 116),Z3545⟩,⟨(R Z1027 u5 5),(R u71 Z2000 71),Z2810,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3817,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1043,Z2011,(R Z2829 u51 51)⟩,⟨⟨(R u71 Z313 71),Z3936,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R u27 (R Z1344 u25 25) 27) u59 59),Z2251,(R u121 Z3136 121)⟩,⟨⟨Z541,Z4079,Z541,Z541⟩,(R u96 Z1621 96),Z2388,Z3319⟩,⟨(R u71 Z729 71),(R Z1825 u44 44),(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123),Z3566⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3859,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1089 70),Z2054,(R u115 Z2850 115)⟩,⟨⟨(R u1 Z383 1),Z3963,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R Z1451 u25 25) u61 61),Z2267,(R Z3205 u110 110)⟩,⟨⟨Z599,Z4111,Z599,Z599⟩,(R u1 Z1650 1),Z2412,Z3375⟩,⟨(R u96 Z781 96),(R Z1874 u5 5),(R Z2722 u61 61),Z3603⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3881,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u7 Z1127 7),(R u121 Z2098 121),(R Z2906 u116 116)⟩,⟨⟨(R u26 Z440 26),Z3991,(R u26 Z440 26),(R u26 Z440 26)⟩,(R u26 Z1499 26),Z2315,Z3245⟩,⟨⟨(R Z631 u69 69),Z4131,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1718 u50 50),Z2432,Z3424⟩,⟨(R u114 (R u84 Z875 84) 114),(R u46 (R u6 Z1914 6) 46),Z2756,Z3663⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3916,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1167,Z2170,(R u121 Z2978 121)⟩,⟨⟨(R u27 Z490 27),Z4011,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1550,(R u46 Z2339 46),(R u96 Z3297 96)⟩,⟨⟨(R u7 Z691 7),Z4162,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1777,(R Z2484 u110 110),Z3495⟩,⟨(R (R u84 Z999 84) u116 116),(R u7 Z1968 7),(R u114 Z2790 114),Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1053 u69 69),Z2025,Z2836⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3942,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1375,Z2255,(R u121 Z3143 121)⟩,⟨⟨(R Z553 u44 44),Z4085,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u96 Z1626 96),Z2393,Z3327⟩,⟨Z739,Z1830,(R (R (R u115 Z2645 115) u116 116) u123 123),Z3574⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3863,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1097 70),Z2064,Z2862⟩,⟨⟨(R u65 Z399 65),Z3971,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1468,Z2271,(R Z3209 u110 110)⟩,⟨⟨Z607,Z4115,Z607,Z607⟩,Z1661,Z2416,Z3382⟩,⟨(R u1 Z795 1),Z1883,Z2728,Z3613⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3885,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1139 71),(R u121 Z2106 121),(R Z2910 u116 116)⟩,⟨⟨Z454,Z3995,Z454,Z454⟩,(R u96 Z1510 96),(R Z2325 u110 110),Z3253⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z4137,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R u114 Z1731 114),(R u46 Z2450 46),Z3437⟩,⟨(R (R Z921 u20 20) u51 51),(R u46 (R u6 Z1923 6) 46),Z2767,Z3696⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3920,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u96 (R u84 Z1194 84) 96),(R (R Z2193 u44 44) u59 59),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z504,Z4018,Z504,Z504⟩,(R u96 Z1562 96),(R u46 Z2343 46),Z3301⟩,⟨⟨(R u7 Z700 7),Z4166,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u115 Z1786 115),(R u57 Z2505 57),Z3505⟩,⟨(R (R u84 Z1003 84) u116 116),(R u7 Z1978 7),Z2794,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1067 6),Z2038,Z2840⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3952,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u26 Z1391 26),Z2259,(R u121 Z3150 121)⟩,⟨⟨Z574,Z4089,Z574,Z574⟩,(R u96 Z1634 96),Z2398,Z3337⟩,⟨(R Z763 u32 32),(R Z1848 u116 116),(R (R (R Z2671 u20 20) u50 50) u51 51),Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3873,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1110,(R u57 Z2074 57),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z412 65),Z3975,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1478,Z2276,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z613,Z4121,Z613,Z613⟩,(R u65 Z1679 65),Z2421,Z3388⟩,⟨(R u1 Z808 1),Z1890,Z2736,Z3635⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3900,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1148 71),(R u46 Z2124 46),(R u121 Z2931 121)⟩,⟨⟨(R Z472 u90 90),Z3999,(R Z472 u90 90),(R Z472 u90 90)⟩,(R u96 Z1522 96),(R u46 Z2330 46),(R Z3262 u123 123)⟩,⟨⟨(R u70 Z661 70),Z4143,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1746,Z2470,Z3446⟩,⟨(R u84 Z978 84),(R u70 Z1941 70),(R u114 Z2780 114),Z3713⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3924,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u96 (R u84 Z1207 84) 96),Z2205,Z3090⟩,⟨⟨(R Z524 u91 91),Z4023,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u96 Z1570 96),(R u46 Z2351 46),(R u96 Z3306 96)⟩,⟨(R u7 Z706 7),Z1802,(R u114 Z2586 114),Z3524⟩,⟨Z1019,(R u71 Z1994 71),Z2806,Z3759⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3840,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1074 6),Z2045,(R u115 Z2845 115)⟩,⟨⟨(R u1 Z370 1),Z3959,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u84 Z1421 84),Z2263,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z579,Z4105,Z579,Z579⟩,(R u96 Z1638 96),Z2406,Z3352⟩,⟨Z772,Z1852,Z2707,Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3877,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1120 7),(R u57 Z2081 57),Z2888⟩,⟨⟨Z425,Z3979,Z425,Z425⟩,(R u26 Z1486 26),(R u46 Z2283 46),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z622,Z4127,Z622,Z622⟩,Z1693,Z2427,Z3410⟩,⟨(R u65 Z830 65),(R Z1901 u69 69),(R Z2751 u113 113),Z3652⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3904,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1155 71),(R Z2165 u110 110),(R u121 Z2973 121)⟩,⟨⟨Z478,Z4007,Z478,Z478⟩,(R u27 Z1545 27),(R u46 Z2334 46),Z3293⟩,⟨⟨(R u70 Z673 70),Z4158,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1757,Z2480,Z3472⟩,⟨(R u84 Z983 84),(R Z1952 u110 110),(R u114 Z2785 114),Z3719⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3932,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R u26 (R Z1293 u25 25) 26) u58 58),(R Z2220 u123 123),(R (R Z3102 u116 116) u123 123)⟩,⟨⟨Z529,Z4029,Z529,Z529⟩,(R u96 Z1614 96),Z2384,(R u96 Z3310 96)⟩,⟨(R u71 Z721 71),(R Z1820 u44 44),(R (R u114 (R Z2591 u113 113) 114) u116 116),Z3546⟩,⟨Z1032,(R u71 Z2002 71),Z2814,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1045,Z2017,(R Z2832 u51 51)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3937,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R u27 (R Z1345 u25 25) 27) u59 59),Z2252,(R u121 Z3137 121)⟩,⟨⟨(R Z550 u44 44),Z4080,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u96 Z1622 96),Z2389,Z3320⟩,⟨(R u71 Z730 71),Z1826,(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123),Z3569⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3860,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1091 70),Z2059,Z2856⟩,⟨⟨(R u1 Z386 1),Z3964,(R u1 Z386 1),(R u1 Z386 1)⟩,(R (R Z1453 u25 25) u61 61),Z2268,Z3206⟩,⟨⟨(R Z601 u5 5),Z4112,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u1 Z1653 1),Z2413,Z3376⟩,⟨(R u96 Z784 96),(R Z1875 u5 5),(R Z2724 u61 61),Z3608⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3882,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u7 Z1129 7),(R u121 Z2100 121),(R Z2907 u116 116)⟩,⟨⟨Z443,Z3992,Z443,Z443⟩,(R u26 Z1500 26),Z2320,Z3247⟩,⟨⟨Z633,Z4132,Z633,Z633⟩,(R u114 Z1722 114),Z2433,Z3425⟩,⟨(R u114 Z878 114),(R u6 Z1915 6),Z2757,Z3670⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3917,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1184 u20 20) u32 32),Z2183,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R u27 Z493 27),Z4012,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u27 Z1552 27),(R u46 Z2340 46),Z3298⟩,⟨⟨(R u7 Z694 7),Z4163,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u115 Z1778 115),(R Z2485 u110 110),Z3498⟩,⟨(R (R u84 Z1000 84) u116 116),(R u7 Z1973 7),(R u114 Z2791 114),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1060 6),Z2028,(R u115 Z2837 115)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3943,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u27 (R u26 Z1378 26) 27),Z2256,(R u121 Z3144 121)⟩,⟨⟨Z555,Z4086,Z555,Z555⟩,(R u96 Z1628 96),Z2394,Z3328⟩,⟨Z746,Z1832,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3575⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3864,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1100 70),(R u57 Z2067 57),(R Z2880 u64 64)⟩,⟨⟨(R u65 Z403 65),Z3972,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1475 u89 89),Z2273,(R Z3210 u110 110)⟩,⟨⟨Z609,Z4118,Z609,Z609⟩,(R u65 Z1670 65),Z2418,Z3384⟩,⟨(R u1 Z798 1),Z1884,Z2729,Z3620⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3886,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1142 71),(R u121 Z2107 121),(R Z2911 u116 116)⟩,⟨⟨Z460,Z3996,Z460,Z460⟩,(R u96 Z1511 96),(R Z2326 u110 110),(R Z3258 u123 123)⟩,⟨⟨(R u6 Z650 6),Z4138,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u114 Z1733 114),(R (R Z2460 u44 44) u64 64),Z3441⟩,⟨(R u115 (R u84 Z928 84) 115),(R u46 (R u6 Z1925 6) 46),Z2768,Z3707⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3921,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u96 Z1198 96),(R (R Z2194 u44 44) u59 59),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z507,Z4020,Z507,Z507⟩,(R u96 Z1563 96),(R u46 Z2345 46),(R u96 Z3303 96)⟩,⟨⟨(R u7 Z701 7),Z4167,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u115 Z1789 115),(R u57 Z2506 57),Z3517⟩,⟨Z1004,(R u71 Z1988 71),(R u114 Z2796 114),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3833,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1069 6),Z2039,Z2841⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3955,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u96 (R u84 Z1418 84) 96),Z2260,Z3155⟩,⟨⟨Z575,Z4102,Z575,Z575⟩,(R u96 Z1635 96),Z2399,Z3339⟩,⟨(R u96 Z768 96),(R Z1849 u116 116),Z2700,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3874,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1113 7),(R u57 Z2076 57),(R Z2884 u64 64)⟩,⟨⟨(R Z417 u89 89),Z3976,(R Z417 u89 89),(R Z417 u89 89)⟩,(R Z1479 u89 89),(R u46 Z2277 46),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z616,Z4122,Z616,Z616⟩,(R u65 Z1681 65),Z2422,Z3390⟩,⟨(R u1 Z811 1),Z1892,(R Z2747 u113 113),Z3641⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3901,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1150 71),(R (R Z2141 u44 44) u58 58),(R u121 Z2933 121)⟩,⟨⟨(R Z473 u90 90),Z4000,(R Z473 u90 90),(R Z473 u90 90)⟩,(R u96 Z1523 96),(R u46 Z2331 46),(R Z3263 u123 123)⟩,⟨⟨(R u70 Z664 70),Z4144,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1747,Z2471,Z3469⟩,⟨(R u84 Z979 84),(R u70 Z1944 70),Z2782,Z3715⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3929,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u26 Z1281 26),Z2214,Z3097⟩,⟨⟨(R Z525 u91 91),Z4024,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1575,(R u46 Z2353 46),Z3307⟩,⟨(R u71 Z714 71),Z1803,(R (R u114 (R Z2588 u113 113) 114) u116 116),Z3536⟩,⟨Z1022,(R u71 Z1997 71),Z2808,Z3760⟩⟩⟩,⟨⟨⟨⟨Z35,Z3841,Z35,Z35⟩,(R u6 Z1076 6),Z2048,Z2846⟩,⟨⟨(R u1 Z373 1),Z3960,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1428,Z2264,Z3195⟩,⟨⟨Z580,Z4108,Z580,Z580⟩,(R u96 Z1639 96),Z2409,Z3353⟩,⟨(R u96 Z775 96),Z1860,Z2713,Z3598⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3878,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1122 7),(R u57 Z2083 57),Z2893⟩,⟨⟨(R u26 Z431 26),Z3980,(R u26 Z431 26),(R u26 Z431 26)⟩,(R u26 Z1487 26),(R u46 Z2285 46),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z625,Z4128,Z625,Z625⟩,Z1695,Z2429,Z3412⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1902 u69 69),(R Z2752 u113 113),Z3654⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3911,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1156 71),(R Z2166 u110 110),(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R u27 Z480 27),Z4008,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u27 Z1546 27),(R u46 Z2335 46),(R u96 Z3294 96)⟩,⟨⟨(R u70 Z676 70),Z4159,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1769 u51 51),Z2481,Z3473⟩,⟨(R u84 Z985 84),Z1958,(R u114 Z2786 114),Z3722⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3933,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R u26 (R Z1294 u25 25) 26) u58 58),(R Z2221 u123 123),(R (R Z3103 u116 116) u123 123)⟩,⟨⟨Z530,Z4030,Z530,Z530⟩,(R u96 Z1615 96),Z2385,Z3311⟩,⟨(R u71 Z723 71),(R Z1821 u44 44),(R u114 (R Z2592 u113 113) 114),Z3550⟩,⟨Z1035,(R u71 Z2003 71),Z2815,Z3793⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2300350 ok2300350)
