import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2477971 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8121147479) (lf 155653) (lf 155653)) (node (lf 15503581351) (lf 10201464856) (lf 15503581351) (lf 15503581351)) (lf 140200686117039) (lf 999920078253867162)) (node (node (lf 1695919) (lf 70927023726687) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 14362001492) (lf 4228243495) (lf 4228243495)) (lf 47834058006599) (lf 6913040483)) (node (node (lf 2066179465188917542920) (lf 3277119) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 34638441930791) (lf 1053962173398221003) (lf 62129454243913)) (node (node (lf 10805829787) (lf 13422878792) (lf 10805829787) (lf 10805829787)) (lf 103916399648923) (lf 4280059003001081724948) (lf 62129856897103))) (node (node (node (lf 303109) (lf 16577781943) (lf 303109) (lf 303109)) (node (lf 15637733513) (lf 138550545711156) (lf 15637733513) (lf 15637733513)) (lf 35738356260897) (lf 14832853149)) (node (node (lf 14161191059) (lf 1148553160883421374) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446957) (lf 139652339056726) (lf 62126769446957) (lf 62126769446957)) (lf 127008023109831) (lf 15772442819)) (node (node (lf 7969822190145161576596) (lf 57349) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 135802505322647) (lf 15906611405) (lf 1117020816129425608)) (node (node (lf 106113677910169) (lf 16644104312) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860077) (lf 122609976631495) (lf 1144045712696983758))) (node (node (node (lf 9740205138888510980100) (lf 136905708339416) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 96218878664867) (lf 109963645616186) (lf 96218878664867) (lf 96218878664867)) (lf 869299194305118368) (lf 14967070927)) (node (node (lf 6641530511650192507012) (lf 3227907) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282405043) (lf 136354877866086) (lf 12282405043) (lf 12282405043)) (lf 119310502125765) (lf 1062977070778040516)) (node (node (lf 120409073901723) (lf 13422862408) (lf 120409073901723) (lf 120409073901723)) (lf 66524279119897) (lf 16040714439) (lf 1062978719843958954)) (node (node (lf 15235063971) (lf 13422960712) (lf 15235063971) (lf 15235063971)) (lf 139100906021037) (lf 48934106505241) (lf 958547))) (node (node (node (lf 1417373) (lf 2072701) (lf 1417373) (lf 1417373)) (node (lf 7315267629) (lf 126456722931776) (lf 7315267629) (lf 7315267629)) (lf 55530505150531) (lf 14967087321)) (node (node (lf 118207768879251) (lf 3211543) (lf 118207768879251) (lf 118207768879251)) (lf 4279914871868140961812) (lf 8560262138234951729288) (lf 128108608413863)) (node (node (lf 10805813397) (lf 16644087928) (lf 10805813397) (lf 10805813397)) (lf 12416622745) (lf 5704933443) (lf 130307900350669)) (node (node (lf 125905692565667) (lf 16644186232) (lf 125905692565667) (lf 125905692565667)) (lf 69823350956087) (lf 136903761928345) (lf 1859763)))) (node (node (node (node (lf 1335429) (lf 8523800631) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 100067638165556) (lf 127005875298467) (lf 127005875298467)) (lf 140200551866551) (lf 1810525)) (node (node (lf 401425) (lf 4722938507100450177086) (lf 401425) (lf 401425)) (node (lf 11879702695) (lf 15704342612) (lf 11879702695) (lf 11879702695)) (lf 56630687948871) (lf 7181492323)) (node (node (lf 3246879176145877762056) (lf 3178833) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 4353710855362368126998) (lf 7315529805) (lf 66527500738633)) (node (node (lf 10671579287) (lf 14362402902) (lf 10671579287) (lf 10671579287)) (lf 105015911211163) (lf 52232775721031) (lf 69826438324327))) (node (node (node (lf 1351813) (lf 70926621139033) (lf 1351813) (lf 1351813)) (node (lf 12416491657) (lf 109963377180726) (lf 12416491657) (lf 12416491657)) (lf 4722659250934311747616) (lf 16980353181)) (node (node (lf 12013756563) (lf 70927023808625) (lf 12013756563) (lf 12013756563)) (node (lf 106114751783085) (lf 14630649946) (lf 106114751783085) (lf 106114751783085)) (lf 8486466157489772093574) (lf 57731139018789)) (node (node (lf 1269787) (lf 1187845) (lf 1269787) (lf 1269787)) (lf 9076626847213796245654) (lf 6376005711) (lf 131407546245323)) (node (node (lf 10805813401) (lf 17046757502) (lf 10805813401) (lf 10805813401)) (lf 68723839311925) (lf 135804653068439) (lf 1144045712428351662))) (node (node (node (lf 368657) (lf 1121531562716496056) (lf 368657) (lf 368657)) (node (lf 129204227498147) (lf 125356808634426) (lf 129204227498147) (lf 129204227498147)) (lf 13356277955) (lf 17114587351)) (node (node (lf 810733705035423876) (lf 3178765) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12550856883) (lf 136355146301546) (lf 12550856883) (lf 12550856883)) (lf 114912455614601) (lf 1062977070777794724)) (node (node (lf 981886983818403986) (lf 14362386518) (lf 981886983818403986) (lf 981886983818403986)) (lf 12416639157) (lf 62127843434569) (lf 68727060930667)) (node (node (lf 12013887651) (lf 14362484822) (lf 12013887651) (lf 12013887651)) (lf 139101174472885) (lf 66526426865689) (lf 974931))) (node (node (node (lf 253969) (lf 4722929499901061333052) (lf 253969) (lf 253969)) (node (lf 12684992683) (lf 138551351017536) (lf 12684992683) (lf 12684992683)) (lf 55531042054213) (lf 14967054497)) (node (node (lf 100615985488019) (lf 3244321) (lf 100615985488019) (lf 100615985488019)) (lf 103916265447603) (lf 113813212455107) (lf 131407143297191)) (node (node (lf 14832345237) (lf 17046741118) (lf 14832345237) (lf 14832345237)) (lf 16711688377) (lf 14430134467) (lf 139104127590605)) (node (node (lf 15369412773) (lf 17046839422) (lf 15369412773) (lf 15369412773)) (lf 69823216705583) (lf 4501419935184131276826) (lf 8121131109)))) (node (node (node (node (lf 1597575) (lf 17114800375) (lf 1597575) (lf 1597575)) (node (lf 12416508069) (lf 12080283700) (lf 12416508069) (lf 12416508069)) (lf 140200551833759) (lf 68725718605901)) (node (node (lf 1450129) (lf 140204310388959) (lf 1450129) (lf 1450129)) (node (lf 12819226795) (lf 17046683732) (lf 12819226795) (lf 12819226795)) (lf 118210990497987) (lf 7181459491)) (node (node (lf 101715631349911) (lf 3342685) (lf 101715631349911) (lf 101715631349911)) (lf 105015777091763) (lf 13758980293) (lf 15638257893)) (node (node (lf 14966579351) (lf 15301927012) (lf 14966579351) (lf 14966579351)) (lf 855787295844155546) (lf 4353854988144777773126) (lf 69826438291503))) (node (node (node (lf 319495) (lf 4722911483303528431672) (lf 319495) (lf 319495)) (node (lf 15637815433) (lf 125356540198966) (lf 15637815433) (lf 15637815433)) (lf 106115691421873) (lf 69825364451415)) (node (node (lf 46730922074131) (lf 70926889590849) (lf 46730922074131) (lf 46730922074131)) (node (lf 1466419) (lf 126459138850916) (lf 1466419) (lf 1466419)) (lf 57729259987013) (lf 4280113054993776934948)) (node (node (lf 10404368998033204142098) (lf 12080021509) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953558581) (lf 14027448523) (lf 130307900137643)) (node (node (lf 1335331) (lf 12080783412) (lf 1335331) (lf 1335331)) (lf 68723570810909) (lf 9076770979996205891734) (lf 4722875450107926216784))) (node (node (node (lf 630829) (lf 8389615707) (lf 630829) (lf 630829)) (node (lf 129205167055019) (lf 136351925076026) (lf 129205167055019) (lf 129205167055019)) (lf 13624729795) (lf 122610245099727)) (node (node (lf 47830836387863) (lf 3326221) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550824083) (lf 16912449648) (lf 12550824083) (lf 12550824083)) (lf 128107132035269) (lf 4353927054535982596166)) (node (node (lf 4093911069) (lf 15301910628) (lf 4093911069) (lf 4093911069)) (lf 106115288719513) (lf 114912858317001) (lf 68727060930661)) (node (node (lf 55528894275619) (lf 15302008932) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971869) (lf 16711885015) (lf 1007667))) (node (node (node (lf 1302673) (lf 139104127525053) (lf 1302673) (lf 1302673)) (node (lf 15906250925) (lf 119860189937736) (lf 15906250925) (lf 15906250925)) (lf 125907840311491) (lf 14832771233)) (node (node (lf 6715326495144419672198) (lf 3227941) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101716973625493) (lf 129206375243971) (lf 9076843046387410583718)) (node (node (lf 2214846487) (lf 12080021511) (lf 2214846487) (lf 2214846487)) (lf 1531963) (lf 981902380672499858) (lf 1067481769849749676)) (node (node (lf 56628540137507) (lf 105563317338136) (lf 56628540137507) (lf 56628540137507)) (lf 96111964126363120197550110) (lf 121510733439179) (lf 8389566549)))) (node (node (node (node (lf 873787397950718084) (lf 17114783975) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879637129) (lf 126455917625396) (lf 11879637129) (lf 11879637129)) (lf 9371810785588751483038) (lf 12839352759550854397980)) (node (node (lf 3422773267) (lf 140204243271902) (lf 3422773267) (lf 3422773267)) (node (lf 16040583343) (lf 128657222615126) (lf 16040583343) (lf 16040583343)) (lf 127008023060679) (lf 15369789603)) (node (node (lf 119307280490633) (lf 3252619) (lf 119307280490633) (lf 119307280490633)) (lf 101717107859607) (lf 14832771277) (lf 136904835899593)) (node (node (lf 35736342732825) (lf 15704580202) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026805) (lf 119311441748167) (lf 140203773485263))) (node (node (node (lf 1368199) (lf 136905775456473) (lf 1368199) (lf 1368199)) (node (lf 1044936279761125512) (lf 136351656640566) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 106115557171377) (lf 69825364418639)) (node (node (lf 86321931657363) (lf 3162371) (lf 86321931657363) (lf 86321931657363)) (node (lf 3557187603) (lf 138553766936676) (lf 3557187603) (lf 3557187603)) (lf 3837319124235667931144) (lf 128108474425509)) (node (node (lf 120407060603027) (lf 12483338298) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023607) (lf 13893198023) (lf 129207851638955)) (node (node (lf 6644097059) (lf 12483436602) (lf 6644097059) (lf 6644097059)) (lf 139101174472891) (lf 48934106603593) (lf 4722875450107657584688))) (node (node (node (lf 1679505) (lf 8523833403) (lf 1679505) (lf 1679505)) (node (lf 1053944579064430763) (lf 12885590080) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 15235375299) (lf 140202699612319)) (node (node (lf 84022336846697872777953286) (lf 3260687) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 33538930286629) (lf 139654889193596) (lf 33538930286629) (lf 33538930286629)) (lf 128107668971721) (lf 128108608643271)) (node (node (lf 10805813403) (lf 15704563818) (lf 10805813403) (lf 10805813403)) (lf 136901614297241) (lf 941365585509941392) (lf 68727060930605)) (node (node (lf 11611185315) (lf 15704662122) (lf 11611185315) (lf 11611185315)) (lf 9298023808193998979228) (lf 136903762043033) (lf 2023651))) (node (node (node (lf 1433735) (lf 139104060407996) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486564) (lf 13422690376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1026930679425286276) (lf 122060556337312)) (node (node (lf 7896026205551422750854) (lf 3178801) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 828761849185206420) (lf 129207314800843) (lf 62129454243941)) (node (node (lf 6375596059) (lf 12483354682) (lf 6375596059) (lf 6375596059)) (lf 105016045559987) (lf 4280059004650550607940) (lf 1957999)) (node (node (lf 11745419427) (lf 119856968712216) (lf 11745419427) (lf 11745419427)) (lf 140200686117051) (lf 122610245066907) (lf 7852433461))))) (node (node (node (node (node (lf 286739) (lf 8121147447) (lf 286739) (lf 286739)) (node (lf 15503646887) (lf 136349643374616) (lf 15503646887) (lf 15503646887)) (lf 140200686117023) (lf 999920078253801626)) (node (node (lf 927837191354318982) (lf 69826438225983) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449468967) (lf 14630469716) (lf 7449468967) (lf 7449468967)) (lf 56630151028807) (lf 7181475939)) (node (node (lf 3246879176145877778452) (lf 3350935) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 34638441930775) (lf 1053962173263995074) (lf 66527500755017)) (node (node (lf 10805829783) (lf 688135) (lf 10805829783) (lf 10805829783)) (lf 103916399583387) (lf 4280059004650550493204) (lf 62129856897071))) (node (node (node (lf 565253) (lf 16577650871) (lf 565253) (lf 565253)) (node (lf 12416589989) (lf 139650057355316) (lf 12416589989) (lf 12416589989)) (lf 35738356162593) (lf 139103053766861)) (node (node (lf 10403111059) (lf 70927023841401) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681342992) (lf 125358956118106) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 7896134315035445444742) (lf 15772442787)) (node (node (lf 7969822186296669536392) (lf 1105925) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 7010591510958326464662) (lf 8707854109071898132676) (lf 1925227)) (node (node (lf 10805829785) (lf 16912449543) (lf 10805829785) (lf 10805829785)) (lf 68723570860061) (lf 122609976631447) (lf 1144045712696983726))) (node (node (node (lf 13490135177) (lf 136905708339384) (lf 13490135177) (lf 13490135177)) (node (lf 102816082665643) (lf 12482936890) (lf 102816082665643) (lf 102816082665643)) (lf 869299194305052832) (lf 17114587355)) (node (node (lf 702645114753925252) (lf 3350935) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12550840499) (lf 138553901154406) (lf 12550840499) (lf 12550840499)) (lf 128106595147973) (lf 1062977070778040484)) (node (node (lf 120409073868947) (lf 688133) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023577) (lf 16040845519) (lf 1071985919098699946)) (node (node (lf 11476983971) (lf 688145) (lf 11476983971) (lf 11476983971)) (lf 139100906021021) (lf 66526426882073) (lf 958515))) (node (node (node (lf 1679517) (lf 70926889492573) (lf 1679517) (lf 1679517)) (node (lf 4094009381) (lf 128655746220096) (lf 4094009381) (lf 4094009381)) (lf 55531042021443) (lf 14967087313)) (node (node (lf 100615985504407) (lf 3277079) (lf 100615985504407) (lf 100615985504407)) (lf 4279896855820162596884) (lf 8560262142083443769480) (lf 127008828350631)) (node (node (lf 12684894365) (lf 16912449541) (lf 12684894365) (lf 12684894365)) (lf 16711622837) (lf 5704933395) (lf 130307900350637)) (node (node (lf 125906229436579) (lf 16912449553) (lf 125906229436579) (lf 125906229436579)) (lf 69823350956079) (lf 1117012018962432152) (lf 1728691)))) (node (node (node (node (lf 1597573) (lf 7986798679) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 102266661453876) (lf 127005875364007) (lf 127005875364007)) (lf 140200551866543) (lf 51133398294605)) (node (node (lf 663569) (lf 4722938507099913306174) (lf 663569) (lf 663569)) (node (lf 12819243183) (lf 917588) (lf 12819243183) (lf 12819243183)) (lf 98530627489893313900199942) (lf 6913024067)) (node (node (lf 88520954929301) (lf 3342673) (lf 88520954929301) (lf 88520954929301)) (lf 4353683833214512447510) (lf 6241755205) (lf 66528037642313)) (node (node (lf 12819095707) (lf 14630469639) (lf 12819095707) (lf 12819095707)) (lf 102816351084699) (lf 52232775720983) (lf 61030076833871))) (node (node (node (lf 1613957) (lf 66527500640313) (lf 1613957) (lf 1613957)) (node (lf 15637880997) (lf 12214501430) (lf 15637880997) (lf 15637880997)) (lf 4722659250934043246624) (lf 1135028616763637916)) (node (node (lf 14161240211) (lf 70927023808577) (lf 14161240211) (lf 14161240211)) (node (lf 12953460911) (lf 136354072559706) (lf 12953460911) (lf 12953460911)) (lf 8486466157489704943750) (lf 4280131071041755430980)) (node (node (lf 50031738724379) (lf 1187973) (lf 50031738724379) (lf 50031738724379)) (lf 9076653869361651826838) (lf 7449747535) (lf 131407546245291)) (node (node (lf 12953329821) (lf 10200743953) (lf 12953329821) (lf 12953329821)) (lf 68723839311917) (lf 9076798002144061571270) (lf 62129856946257))) (node (node (node (lf 630801) (lf 136904768684216) (lf 630801) (lf 630801)) (node (lf 129205167038635) (lf 126456320278586) (lf 129205167038635) (lf 129205167038635)) (lf 13624713411) (lf 14967038111)) (node (node (lf 1237015) (lf 3195149) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 138554169589866) (lf 12282388643) (lf 12282388643)) (lf 128107668906183) (lf 1892455)) (node (node (lf 1286173) (lf 14630469637) (lf 1286173) (lf 1286173)) (lf 101717107974297) (lf 62127843418185) (lf 62129722712141)) (node (node (lf 15235113123) (lf 14630469649) (lf 15235113123) (lf 15235113123)) (lf 139101174472877) (lf 66526426767385) (lf 974899))) (node (node (node (lf 385041) (lf 4722929499901061201980) (lf 385041) (lf 385041)) (node (lf 15906218155) (lf 139650862661696) (lf 15906218155) (lf 15906218155)) (lf 55531042086981) (lf 14966988961)) (node (node (lf 118208171532435) (lf 3277089) (lf 118208171532435) (lf 118208171532435)) (lf 101716973740197) (lf 120410416455883) (lf 9076870068535266394310)) (node (node (lf 14832607389) (lf 1187975) (lf 14832607389) (lf 14832607389)) (lf 136902151184537) (lf 14430134419) (lf 139104127590573)) (node (node (lf 125906229502117) (lf 98966247473176) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705567) (lf 122610379350227) (lf 8121131093)))) (node (node (node (node (lf 1335443) (lf 16712130791) (lf 1335443) (lf 1335443)) (node (lf 11208532105) (lf 117659824472116) (lf 11208532105) (lf 11208532105)) (lf 7084410014100092207262) (lf 68725718605853)) (node (node (lf 1712273) (lf 140204310388927) (lf 1712273) (lf 1712273)) (node (lf 16040452267) (lf 119861129461846) (lf 16040452267) (lf 16040452267)) (lf 127007083520195) (lf 15504023779)) (node (node (lf 88520954912905) (lf 3318163) (lf 88520954912905) (lf 88520954912905)) (lf 105015777091751) (lf 14832738507) (lf 136904835915977)) (node (node (lf 14966841503) (lf 15435874311) (lf 14966841503) (lf 14966841503)) (lf 846779546229620890) (lf 4353854988144777773078) (lf 140203773485287))) (node (node (node (lf 581639) (lf 4464643554372395663416) (lf 581639) (lf 581639)) (node (lf 828759099600830600) (lf 126456051843126) (lf 828759099600830600) (lf 828759099600830600)) (lf 106115691421857) (lf 52232909938719)) (node (node (lf 46732801122323) (lf 70926889525313) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691421747) (lf 128658162139236) (lf 3691421747) (lf 3691421747)) (lf 48933703852103) (lf 4280131071041755185188)) (node (node (lf 102815008792731) (lf 12080685108) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813337) (lf 14027448519) (lf 131407411962059)) (node (node (lf 2617548835) (lf 12214255633) (lf 2617548835) (lf 2617548835)) (lf 106115557187765) (lf 9076798002144061472918) (lf 4722875450107926216752))) (node (node (node (lf 9887797121271134814212) (lf 8389615675) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167022243) (lf 138550948364346) (lf 129205167022243) (lf 129205167022243)) (lf 14161600707) (lf 140202699612375)) (node (node (lf 47832447000599) (lf 3162383) (lf 47832447000599) (lf 47832447000599)) (node (lf 6863008549520194945170) (lf 17046683760) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 128107668906181) (lf 4353927054535982596134)) (node (node (lf 6241394717) (lf 15435874309) (lf 6241394717) (lf 6241394717)) (lf 136902151184567) (lf 14027448525) (lf 62129722662989)) (node (node (lf 55528894341157) (lf 15435874321) (lf 55528894341157) (lf 55528894341157)) (lf 7084401006900703232156) (lf 14564384921) (lf 811091))) (node (node (node (lf 1433745) (lf 16980476124) (lf 1433745) (lf 1433745)) (node (lf 12684992677) (lf 125357748158536) (lf 12684992677) (lf 12684992677)) (lf 125907840344261) (lf 122060556402896)) (node (node (lf 7895918115861830975622) (lf 3162407) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103915996881045) (lf 129207314784459) (lf 9076870068535266164902)) (node (node (lf 4228128799) (lf 12080701492) (lf 4228128799) (lf 4228128799)) (lf 4501284810151336230954) (lf 48933972369429) (lf 1135037413930401964)) (node (node (lf 56628540203047) (lf 109961363914776) (lf 56628540203047) (lf 56628540203047)) (lf 106115691405495) (lf 121510733439131) (lf 8389566517)))) (node (node (node (node (lf 1089541) (lf 17114783959) (lf 1089541) (lf 1089541)) (node (lf 15637815463) (lf 128654940913716) (lf 15637815463) (lf 15637815463)) (lf 9371810785588483047582) (lf 12839492372788972978204)) (node (node (lf 10134659219) (lf 140204243271870) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 14362214486) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118211393151171) (lf 15772475619)) (node (node (lf 119309428007061) (lf 3187075) (lf 119309428007061) (lf 119309428007061)) (lf 105015642841255) (lf 15906513101) (lf 16712016101)) (node (node (lf 10625473221738958618640) (lf 917511) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 35738222026797) (lf 119311441748119) (lf 140203773485231))) (node (node (node (lf 1630343) (lf 136905775456441) (lf 1630343) (lf 1630343)) (node (lf 1044936280432230536) (lf 138550679928886) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 106115557171361) (lf 69825364418591)) (node (node (lf 99516071190675) (lf 3187075) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959873587) (lf 139653278580836) (lf 3959873587) (lf 3959873587)) (lf 3837319128084159971336) (lf 130307766132933)) (node (node (lf 120409073885339) (lf 12885426181) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136281) (lf 14966972619) (lf 1071986469458690250)) (node (node (lf 11208532131) (lf 12885426193) (lf 11208532131) (lf 11208532131)) (lf 103916399665325) (lf 66526426882133) (lf 974965))) (node (node (node (lf 1286277) (lf 8255266907) (lf 1286277) (lf 1286277)) (node (lf 1053944578930204834) (lf 117660629778496) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8338874188302428700867) (lf 140202699579599)) (node (node (lf 84023517546408279781031942) (lf 3293455) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 31339638464533) (lf 8560262142083443769540) (lf 135805726957799)) (node (node (lf 10537361557) (lf 917509) (lf 10537361557) (lf 10537361557)) (lf 12953526453) (lf 1728595) (lf 68726792429645)) (node (node (lf 12148056227) (lf 917521) (lf 12148056227) (lf 12148056227)) (lf 1564735) (lf 16711885001) (lf 2023635))) (node (node (node (lf 1695879) (lf 139104060407996) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 136352864600136) (lf 1433647) (lf 1433647)) (lf 1026932878448541828) (lf 122060287901856)) (node (node (lf 1253401) (lf 3211569) (lf 1253401) (lf 1253401)) (lf 846776247694688404) (lf 129207314768067) (lf 66527500755045)) (node (node (lf 4228112407) (lf 12885426183) (lf 4228112407) (lf 4228112407)) (lf 105016045559979) (lf 3394597273064513765396) (lf 62129856929895)) (node (node (lf 12282290339) (lf 125354526933016) (lf 12282290339) (lf 12282290339)) (lf 106115691372719) (lf 122610245001371) (lf 2023543))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 8523800679) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100617059360931) (lf 138548666662936) (lf 100617059360931) (lf 100617059360931)) (lf 105015911309487) (lf 990912328639266970)) (node (node (lf 139273) (lf 4722938507100450308190) (lf 139273) (lf 139273)) (node (lf 7449600047) (lf 15301640276) (lf 7449600047) (lf 7449600047)) (lf 56630687899719) (lf 6778806339)) (node (node (lf 3246879172297385738248) (lf 3211591) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 31339772698647) (lf 5436448837) (lf 66528037642341)) (node (node (lf 12819112095) (lf 1106004) (lf 12819112095) (lf 12819112095)) (lf 105015911276715) (lf 1761367) (lf 69826572574799))) (node (node (node (lf 1122437) (lf 9372063017957162926262) (lf 1122437) (lf 1122437)) (node (lf 11879620745) (lf 102266795671606) (lf 11879620745) (lf 11879620745)) (lf 2398355985748246003744) (lf 139103053766813)) (node (node (lf 12013723795) (lf 70927023841393) (lf 12013723795) (lf 12013723795)) (node (lf 11216124835161333661712) (lf 126458467762266) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 8486430125394151096454) (lf 8634112179769926238370)) (node (node (lf 7969822190145161576584) (lf 1106053) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9076653869361651925158) (lf 1695823) (lf 59930565173291)) (node (node (lf 12953329823) (lf 16912539772) (lf 12953329823) (lf 12953329823)) (lf 35738221977645) (lf 118211661586583) (lf 1076488969238724782))) (node (node (node (lf 7379382255801213173892) (lf 136905708208312) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129204361732267) (lf 117660227125306) (lf 129204361732267) (lf 129204361732267)) (lf 869299194036617376) (lf 14967070879)) (node (node (lf 810731505810817156) (lf 3178761) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170915) (lf 139653412798566) (lf 12148170915) (lf 12148170915)) (lf 110514274869385) (lf 1044961022799544484)) (node (node (lf 837756402579759250) (lf 1089620) (lf 837756402579759250) (lf 837756402579759250)) (lf 11511308769138242404376) (lf 8781650092566125297862) (lf 1941613)) (node (node (lf 12013854883) (lf 1187924) (lf 12013854883) (lf 12013854883)) (lf 106115557138605) (lf 66526426865737) (lf 1007735))) (node (node (node (lf 1679533) (lf 70926889361469) (lf 1679533) (lf 1679533)) (node (lf 11879686315) (lf 12885819456) (lf 11879686315) (lf 11879686315)) (lf 46734412161093) (lf 14967087265)) (node (node (lf 118208171548823) (lf 3277083) (lf 118208171548823) (lf 118208171548823)) (lf 4279914870218672078868) (lf 8560262142083443753096) (lf 135805726941383)) (node (node (lf 14832378013) (lf 16912523388) (lf 14832378013) (lf 14832378013)) (lf 136901614280857) (lf 6107619411) (lf 139104127639757)) (node (node (lf 12148121765) (lf 16912621692) (lf 12148121765) (lf 12148121765)) (lf 69823350956063) (lf 1794139) (lf 135255098540210)))) (node (node (node (node (lf 1204359) (lf 7986798647) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 105565196386356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551866527) (lf 68725718605909)) (node (node (lf 1187977) (lf 4722938504900890050622) (lf 1187977) (lf 1187977)) (node (lf 16040468655) (lf 16643981396) (lf 16040468655) (lf 16040468655)) (lf 98531217785703672605851654) (lf 6913024035)) (node (node (lf 84122774184073) (lf 3342681) (lf 84122774184073) (lf 84122774184073)) (lf 4353710855362368028694) (lf 7315628109) (lf 136904835916005)) (node (node (lf 14966579355) (lf 14630838362) (lf 14966579355) (lf 14966579355)) (lf 855787295844221098) (lf 48934106488855) (lf 61030076833839))) (node (node (node (lf 73735) (lf 4722911483303528562776) (lf 73735) (lf 73735)) (node (lf 15637717129) (lf 117659958689846) (lf 15637717129) (lf 15637717129)) (lf 4722659249834531618848) (lf 1826911)) (node (node (lf 7748434236364146507923) (lf 70927023743041) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460909) (lf 138553095848026) (lf 12953460909) (lf 12953460909)) (lf 1646665) (lf 4280131071041755430948)) (node (node (lf 50031738707987) (lf 10200743941) (lf 50031738707987) (lf 50031738707987)) (lf 9076653868811560468630) (lf 6375989319) (lf 130307900334283)) (node (node (lf 12953329817) (lf 10201735192) (lf 12953329817) (lf 12953329817)) (lf 68723839311901) (lf 8191327264458147414166) (lf 62129856913457))) (node (node (node (lf 237573) (lf 8523849851) (lf 237573) (lf 237573)) (node (lf 102816082649251) (lf 128655343566906) (lf 102816082649251) (lf 102816082649251)) (lf 14161584323) (lf 17114587343)) (node (node (lf 47830433718291) (lf 3244301) (lf 47830433718291) (lf 47830433718291)) (node (lf 12282388627) (lf 139653681234026) (lf 12282388627) (lf 12282388627)) (lf 119310502125705) (lf 57731273252903)) (node (node (lf 4093878299) (lf 14630821978) (lf 4093878299) (lf 4093878299)) (lf 136901614297269) (lf 12396576851988690042896) (lf 62129722712109)) (node (node (lf 8338730055520019054755) (lf 14630920282) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139101174472861) (lf 12691760790363645214744) (lf 1007715))) (node (node (node (lf 647185) (lf 4612235521360850026556) (lf 647185) (lf 647185)) (node (lf 11879686309) (lf 13422461000) (lf 11879686309) (lf 11879686309)) (lf 112713432342723) (lf 14832836817)) (node (node (lf 118209782145171) (lf 3178789) (lf 118209782145171) (lf 118209782145171)) (lf 99517816152213) (lf 129206509478091) (lf 9076870068535266394278)) (node (node (lf 8117414157133615939732) (lf 10200743943) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16711622809) (lf 14698569923) (lf 1135037413930598604)) (node (node (lf 8412526040113556504708) (lf 100065759117336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823216672815) (lf 122610379350219) (lf 8121131061)))) (node (node (node (node (lf 1597587) (lf 16712130775) (lf 1597587) (lf 1597587)) (node (lf 15637733541) (lf 119858847760436) (lf 15637733541) (lf 15637733541)) (lf 9371810785588751548590) (lf 68725718556749)) (node (node (lf 1204243) (lf 140204310257855) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 125358687682646) (lf 12819226791) (lf 12819226791)) (lf 118211393167559) (lf 15772459235)) (node (node (lf 101715631349909) (lf 3342687) (lf 101715631349909) (lf 101715631349909)) (lf 105015777091735) (lf 15906480331) (lf 16712016103)) (node (node (lf 8191210140627843104918) (lf 15436144742) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855786745484361882) (lf 4353827965996922093590) (lf 131407411994831))) (node (node (node (lf 1122439) (lf 4722911483302723125304) (lf 1122439) (lf 1122439)) (node (lf 1044936280432230564) (lf 128655075131446) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 106115691389089) (lf 69825364451407)) (node (node (lf 46732801155093) (lf 70926621089857) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959857203) (lf 15301738596) (lf 3959857203) (lf 3959857203)) (lf 48933703852101) (lf 130307766132963)) (node (node (lf 120407194837147) (lf 12214255621) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136309) (lf 14966989007) (lf 131407411962027)) (node (node (lf 2886000675) (lf 12215001142) (lf 2886000675) (lf 2886000675)) (lf 106115557187757) (lf 9076798001593970114710) (lf 4169459615997977296944))) (node (node (node (lf 1286289) (lf 8523833451) (lf 1286289) (lf 1286289)) (node (lf 837765199746654370) (lf 139650460008506) (lf 837765199746654370) (lf 837765199746654370)) (lf 15235342531) (lf 122610245099679)) (node (node (lf 47832446984211) (lf 3211535) (lf 47832446984211) (lf 47832446984211)) (node (lf 1482805) (lf 138555109113976) (lf 1482805) (lf 1482805)) (lf 119310502109321) (lf 4353900032388126785574)) (node (node (lf 4093878293) (lf 15436128358) (lf 4093878293) (lf 4093878293)) (lf 12416639129) (lf 14027448521) (lf 62129722662957)) (node (node (lf 10773132750418740527108) (lf 15436226662) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 9298023808194401632412) (lf 136903762043081) (lf 679987))) (node (node (node (lf 1695889) (lf 16980476092) (lf 1695889) (lf 1695889)) (node (lf 15906218149) (lf 126457259802696) (lf 15906218149) (lf 15906218149)) (lf 918844288368394372) (lf 999920078052524192)) (node (node (lf 7896026202252887867526) (lf 3227943) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 846777897163571364) (lf 120410416439491) (lf 9076870067985174806694)) (node (node (lf 6375612447) (lf 12214255623) (lf 6375612447) (lf 6375612447)) (lf 4501284810151336230938) (lf 51133264076821) (lf 9298226494919463764140)) (node (node (lf 10846928735012479320070) (lf 10201235480) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 106115691405487) (lf 121510733373595) (lf 7852564565)))) (node (node (node (node (lf 73733) (lf 17114783927) (lf 73733) (lf 73733)) (node (lf 12416508041) (lf 12080513076) (lf 12416508041) (lf 12416508041)) (lf 9371806279240076607646) (lf 14832853197)) (node (node (lf 10403094675) (lf 140204243140798) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 136353804124246) (lf 1450033) (lf 1450033)) (lf 127007486173379) (lf 15504007363)) (node (node (lf 6789122479188201341064) (lf 3219847) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015642841239) (lf 14832738501) (lf 15638241481)) (node (node (lf 10625612834976808796176) (lf 1106032) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 68723839311931) (lf 122610110881991) (lf 140203773452495))) (node (node (node (lf 1122313) (lf 136905775325369) (lf 1122313) (lf 1122313)) (node (lf 1044936280432214152) (lf 139650191573046) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 7121298999747529801888) (lf 12913148743045081579550)) (node (node (lf 99516339626131) (lf 3195139) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691405347) (lf 128658296356966) (lf 3691405347) (lf 3691405347)) (lf 3837319128084159954952) (lf 130307766132901)) (node (node (lf 102815008776339) (lf 12885991488) (lf 102815008776339) (lf 102815008776339)) (lf 35737953542169) (lf 16040714443) (lf 1071986469458690218)) (node (node (lf 11476967587) (lf 12886089792) (lf 11476967587) (lf 11476967587)) (lf 103916399665309) (lf 48934106603545) (lf 1007733))) (node (node (node (lf 1417349) (lf 8255266875) (lf 1417349) (lf 1417349)) (node (lf 1053944579064422562) (lf 119859653066816) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1613893) (lf 140202699579551)) (node (node (lf 87421443301523) (lf 3326223) (lf 87421443301523) (lf 87421443301523)) (lf 2213861519564692815892) (lf 7969930299079227113608) (lf 131407277777095)) (node (node (lf 12684861595) (lf 1089648) (lf 12684861595) (lf 12684861595)) (lf 106115288703129) (lf 5839167571) (lf 68726792429613)) (node (node (lf 15369281699) (lf 1187952) (lf 15369281699) (lf 15369281699)) (lf 35738356244535) (lf 14564270233) (lf 2023603))) (node (node (node (lf 1433759) (lf 139104060407996) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 138551887888456) (lf 3288719399) (lf 3288719399)) (lf 1026932878649892996) (lf 120960776274080)) (node (node (lf 18143619768341) (lf 3309873) (lf 18143619768341) (lf 18143619768341)) (lf 846777897163456660) (lf 981897982156300482) (lf 57731273498697)) (node (node (lf 6375596055) (lf 12886007872) (lf 6375596055) (lf 6375596055)) (lf 105016045559963) (lf 4280059004650550607892) (lf 69826572574827)) (node (node (lf 15503515811) (lf 126454038577176) (lf 15503515811) (lf 15503515811)) (lf 106115691372703) (lf 120410684874907) (lf 8523817079))))) (node (node (node (node (node (lf 1204357) (lf 8523800663) (lf 1204357) (lf 1204357)) (node (lf 127005338427555) (lf 139648178307096) (lf 127005338427555) (lf 127005338427555)) (lf 105015911309471) (lf 999919527894007962)) (node (node (lf 270353) (lf 4722938507100450308158) (lf 270353) (lf 270353)) (node (lf 11879702699) (lf 15435874388) (lf 11879702699) (lf 11879702699)) (lf 56630687883331) (lf 6778806307)) (node (node (lf 3246879176145877778440) (lf 3227975) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 4353710855362368127014) (lf 6241787981) (lf 62129454227529)) (node (node (lf 14966595743) (lf 14362001415) (lf 14966595743) (lf 14966595743)) (lf 105015911276699) (lf 48934106587207) (lf 69826572574767))) (node (node (node (lf 1220741) (lf 2039929) (lf 1220741) (lf 1220741)) (node (lf 15637815461) (lf 105565330604086) (lf 15637815461) (lf 15637815461)) (lf 4722659250934311747632) (lf 16980353229)) (node (node (lf 14161207443) (lf 70927023841345) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 128657491050586) (lf 11879702701) (lf 11879702701)) (lf 8486466154191170060422) (lf 1876069)) (node (node (lf 7969822190145161560200) (lf 139269) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9076653869361651925142) (lf 5436465223) (lf 131407546245347)) (node (node (lf 106113677893785) (lf 17046683655) (lf 106113677893785) (lf 106113677893785)) (lf 35738221977629) (lf 122609976533143) (lf 1144045712696787118))) (node (node (node (lf 237585) (lf 1121531562716496056) (lf 237585) (lf 237585)) (node (lf 102815948431523) (lf 119859250413626) (lf 102815948431523) (lf 102815948431523)) (lf 869298094524989600) (lf 14967038159)) (node (node (lf 810733704834072708) (lf 3211529) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12148170899) (lf 15704391786) (lf 12148170899) (lf 12148170899)) (lf 128107132035271) (lf 1062975421309026468)) (node (node (lf 981871590655615122) (lf 14362001413) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719541) (lf 1712209) (lf 62129722712165)) (node (node (lf 15235080355) (lf 14362001425) (lf 15235080355) (lf 15235080355)) (lf 106115557138589) (lf 48933972287513) (lf 974947))) (node (node (node (lf 918828892453732484) (lf 4722929499901061333084) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11611234469) (lf 136352327729216) (lf 11611234469) (lf 11611234469)) (lf 55530505183301) (lf 14967054545)) (node (node (lf 118209782161559) (lf 3178785) (lf 118209782161559) (lf 118209782161559)) (lf 4279914871868140847124) (lf 58829979607107) (lf 135805726941351)) (node (node (lf 12684861589) (lf 17046683653) (lf 12684861589) (lf 12684861589)) (lf 12953526425) (lf 14698602707) (lf 139104127639725)) (node (node (lf 15369347237) (lf 17046683665) (lf 15369347237) (lf 15369347237)) (lf 69823216705591) (lf 4501428942933745877066) (lf 8389599349)))) (node (node (node (node (lf 1335431) (lf 7986667575) (lf 1335431) (lf 1335431)) (node (lf 11879637157) (lf 109963242962996) (lf 11879637157) (lf 11879637157)) (lf 140200551833775) (lf 51133398294557)) (node (node (lf 1319057) (lf 4686022498755334094910) (lf 1319057) (lf 1319057)) (node (lf 11745452199) (lf 16912449620) (lf 11745452199) (lf 11745452199)) (lf 113812943986883) (lf 7181459523)) (node (node (lf 101715094462613) (lf 3277149) (lf 101715094462613) (lf 101715094462613)) (lf 4353710854812276670486) (lf 14027432139) (lf 128108608659657)) (node (node (lf 12819095703) (lf 15301640199) (lf 12819095703) (lf 12819095703)) (lf 855787295844221082) (lf 52232641372183) (lf 69826438291535))) (node (node (node (lf 188423) (lf 4722911483303528562744) (lf 188423) (lf 188423)) (node (lf 15637881009) (lf 119858981978166) (lf 15637881009) (lf 15637881009)) (lf 106115691421881) (lf 52232909938767)) (node (node (lf 1220629) (lf 70926889590897) (lf 1220629) (lf 1220629)) (node (lf 864788446912544912) (lf 139652607492186) (lf 864788446912544912) (lf 864788446912544912)) (lf 44535120453701) (lf 3984965149814424109092)) (node (node (lf 10404224882845128286226) (lf 10201636888) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1515577) (lf 7449862223) (lf 130307900334251)) (node (node (lf 7084274890716363292816) (lf 12080021521) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570810925) (lf 9076798002144061571222) (lf 62129722695761))) (node (node (node (lf 630789) (lf 8389615723) (lf 630789) (lf 630789)) (node (lf 129204361715875) (lf 12483166266) (lf 129204361715875) (lf 129204361715875)) (lf 15235326147) (lf 17114587295)) (node (node (lf 30238650343447) (lf 3260685) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550824099) (lf 16643981424) (lf 12550824099) (lf 12550824099)) (lf 119311039013061) (lf 61029808365607)) (node (node (lf 2214830101) (lf 15301640197) (lf 2214830101) (lf 2214830101)) (lf 12953526455) (lf 12396716465226540220432) (lf 68726792478821)) (node (node (lf 1351717) (lf 15301640209) (lf 1351717) (lf 1351717)) (lf 139100905971885) (lf 14564384969) (lf 1007699))) (node (node (node (lf 9961593105864873607174) (lf 4722929496601989447740) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12685025453) (lf 117661166649416) (lf 12685025453) (lf 12685025453)) (lf 125907571876035) (lf 14832836769)) (node (node (lf 118209782210711) (lf 3195173) (lf 118209782210711) (lf 118209782210711)) (lf 103916265447589) (lf 120410282221763) (lf 8781695141208057757862)) (node (node (lf 1302559) (lf 10201653272) (lf 1302559) (lf 1302559)) (lf 9150449853405433594008) (lf 14698569875) (lf 1135037413930598572)) (node (node (lf 1368103) (lf 102264782405656) (lf 1368103) (lf 1368103)) (lf 69823216672799) (lf 122610379350171) (lf 8389566565)))) (node (node (node (node (lf 1597603) (lf 16712130743) (lf 1597603) (lf 1597603)) (node (lf 12416589991) (lf 125356405981236) (lf 12416589991) (lf 12416589991)) (lf 9371810785588751548574) (lf 68725718556701)) (node (node (lf 1812127763) (lf 140203773386943) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 126458199326806) (lf 16040452263) (lf 16040452263)) (lf 127007486189767) (lf 15369789635)) (node (node (lf 119307817394325) (lf 3285391) (lf 119307817394325) (lf 119307817394325)) (lf 135802505339063) (lf 14027432133) (lf 15638257865)) (node (node (lf 1318945) (lf 15704342535) (lf 1318945) (lf 1318945)) (lf 1548349) (lf 4353854987594686316566) (lf 131407411994799))) (node (node (node (lf 1237127) (lf 4722911482203211497528) (lf 1237127) (lf 1237127)) (node (lf 1044931881714614408) (lf 12214730806) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 106115691323553) (lf 69825364451359)) (node (node (lf 46732801187861) (lf 14167680482238421401664) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187619) (lf 136354743648356) (lf 3557187619) (lf 3557187619)) (lf 3837319128084159971396) (lf 128108474425541)) (node (node (lf 102814874558611) (lf 12214902838) (lf 102814874558611) (lf 102814874558611)) (lf 35737953558553) (lf 16040730831) (lf 131407411765419)) (node (node (lf 3422871587) (lf 12482723857) (lf 3422871587) (lf 3422871587)) (lf 106115557187741) (lf 1777753) (lf 4722875450107926020144))) (node (node (node (lf 1417361) (lf 8523833435) (lf 1417361) (lf 1417361)) (node (lf 1053937981860438178) (lf 109964048269376) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14161633475) (lf 140202699612367)) (node (node (lf 47832447049751) (lf 3244303) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339638579237) (lf 139654620758136) (lf 31339638579237) (lf 31339638579237)) (lf 128106595131529) (lf 4353927054535982366758)) (node (node (lf 6241624093) (lf 15704342533) (lf 6241624093) (lf 6241624093)) (lf 16711622839) (lf 14027432137) (lf 68727060930637)) (node (node (lf 10773348923200854310916) (lf 15704342545) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 9298010295745849426076) (lf 119311441666201) (lf 4501537042519412064306))) (node (node (node (lf 1302663) (lf 16980345020) (lf 1302663) (lf 1302663)) (node (lf 15906349229) (lf 128656283091016) (lf 15906349229) (lf 15906349229)) (lf 8412634141899923931268) (lf 122060556402848)) (node (node (lf 7896026205551489900678) (lf 3309863) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 846777897163571348) (lf 129206509461699) (lf 1908841)) (node (node (lf 2080595991) (lf 12214919222) (lf 2080595991) (lf 2080595991)) (lf 4501284809600976371738) (lf 48933972254741) (lf 1135037413527748780)) (node (node (lf 10847144907794593103878) (lf 117657945423896) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 106115691405471) (lf 122610245066955) (lf 7852564533)))) (node (node (node (node (lf 172037) (lf 16577781975) (lf 172037) (lf 172037)) (node (lf 15637880999) (lf 136351522422836) (lf 15637880999) (lf 15637880999)) (lf 1581121) (lf 16980353243)) (node (node (lf 12013707411) (lf 140203706269886) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446959) (lf 138552827412566) (lf 62126769446959) (lf 62126769446959)) (lf 127008023044291) (lf 15504007331)) (node (node (lf 7969714099905612644488) (lf 3211649) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015642742935) (lf 15906480325) (lf 16712016073)) (node (node (lf 10805829789) (lf 16643981319) (lf 10805829789) (lf 10805829789)) (lf 68723570860085) (lf 119311441649815) (lf 140203773452463))) (node (node (node (lf 9739988966106397196292) (lf 136904835801273) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 105565599039546) (lf 1400875) (lf 1400875)) (lf 869299194305118384) (lf 14967070935)) (node (node (lf 99516339658901) (lf 3219847) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691405331) (lf 15435956326) (lf 3691405331) (lf 3691405331)) (lf 114912455614661) (lf 128108474179749)) (node (node (lf 120407194820755) (lf 13422362629) (lf 120407194820755) (lf 120407194820755)) (lf 66524816023605) (lf 14966972615) (lf 1071986469458493610)) (node (node (lf 12013838499) (lf 13422362641) (lf 12013838499) (lf 12013838499)) (lf 139100906021045) (lf 66526426882121) (lf 958563))) (node (node (node (lf 1679493) (lf 8255135803) (lf 1679493) (lf 1679493)) (node (lf 3288703013) (lf 125357211287616) (lf 3288703013) (lf 3288703013)) (lf 46734143692867) (lf 9371950412022486253726)) (node (node (lf 100615582834835) (lf 3162391) (lf 100615582834835) (lf 100615582834835)) (lf 4279914871868140961828) (lf 8560226109437932765320) (lf 131407277777063)) (node (node (lf 14832345243) (lf 16643981317) (lf 14832345243) (lf 14832345243)) (lf 136902151184565) (lf 6107603027) (lf 139104127639781)) (node (node (lf 99517413499043) (lf 16643981329) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956091) (lf 16711884953) (lf 1859795))) (node (node (node (lf 1695903) (lf 2089087) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 139651399532616) (lf 4228259887) (lf 4228259887)) (lf 1630279) (lf 1859683)) (node (node (lf 48930482233367) (lf 3211577) (lf 48930482233367) (lf 48930482233367)) (lf 1499191) (lf 1053955576194228418) (lf 66528037642343)) (node (node (lf 6375858207) (lf 13422362631) (lf 6375858207) (lf 6375858207)) (lf 103916399648939) (lf 4280040988602572242964) (lf 69826572574823)) (node (node (lf 12282355879) (lf 128653061865496) (lf 12282355879) (lf 12282355879)) (lf 140200686117047) (lf 999920078253867210) (lf 8121147495))))))
set_option maxRecDepth 524288 in
private def p2477971 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xd043f6893517b224c249ac021003e2ef2498c341181d24a65f4895f06821fb45f3401b97d2257c5e68be912be006c49a89291276032c498894710462f841ff896705820d1c1948c170406254c6258c7511bf1ff4416419d81b6067446f891b11cd24a65f4895f179a2fa44af8343182e008c00f894317b61f242bf49238ffa20c2295c5290a55006e5f4895f179a305c5f4895f126231bc49d833b128e24a400f801d0036248c3ee881b12ce04241ad8197178a258c1e4887510ee111c17b8521055a05a40334bc5982e2fa44af833b1006302a491cc1717d2257c4988c6f12760cec4a38929124631c44b38c7712c62f144a986491132227414c879d0806020a5e2c3c910062f144194c778676200c41888af12b531c65f4895f18e231d6454895a98e712642714c7197d2257c19d8c1712292f161ad8bc498df0cec4018bda98db0aac21e4c6b85860ecc17a4c698e1620d2601c33b122b200c41848dd922a230e03788c311b92fa65f480d3126a305c4a18c0312621fe45ff4c678fc21cf2632c3db111130a62b38c2897d3251c2e88be898c71f542bf4be98196305c5f4894698c30b241ab832697d3250c40a884517d21fe41b1893098bf11242524c55900a3152620c34d108d2fa6011801f17d1305e6208c1698bb0efc43d4c5b902a306a60ec1430729305e60e8c1698b30f2443b4c578ffa222262ac78f1109314e3bf8884983b30744a34c518c922272627c8a711113136400882c98971bfc4ad4c49903a0ffc5f04c478efe311634086d08d671a0436a46af8d5e1efc3594c0787e6301a621c2030dd9300e6018bfc9883034c49a85b70b86257c40b8c3f86ae211261ec65b18771e7444c4c3989321baa5e2c6f70e061bec5e24c37852a020a61ac47f0da130ce3fc8b9098630d34422452b8a562212617c35f108930b631688849857173c2d74be98afe2fa42ad894b185318fc2d74c17982e257a613c815184b0da44224c238fce2bea610c77f110d307e15d8306983b20542db89430b8e24fc60dc71f1081306638f8bce982f17244a14c15900622c46084c138326106a2c1c8890a5e221a2bdc57b0f82160a608c7e71061303e3f68830981b1e144424c0b914620c2604c3bf071d301e1648326980b20044184c03902e0d3442189430fea1c6c4a74c018c6222225ffc023003e2fe25fec023003e2fe44a14bfb83d21c743614bf98aba15fa5fbc81705820d341934bf5873a21aa5f9c65109f2181a5f8c76b00cd2fbe38a8bed86d2210a5e2c93f178a253a5f5c81517612fa6011801f174d2f9e010801f05660b8a5f2c3f916412f8e31685ae97c30b041a3832697bf19242d74bdd8ef21bb25edcbd9179a20c25ecc8b512b52f5e27d860697ab18b44474bd38796019a5e8c2c106920ca25e7c363108d2f363f58942979722d441a4bc986b607a411a4bc7915220d25e2c923003607a417a87e1058e0b14362846f00312f0e3f486b09783194c2da4bbf89061b4247ac91911e90b9e1a9884285bb0b743e182e6977b1f2c1714bbb8e1a21025dcc75f10e92ede24485910a5e1b425dac47f0b212ece1af8842976317444204baf89321bc2483c919120d2eb63f588329757202c2b2862f091216425d4c34717492e9e2af857e974b0f242234ba38582205c1a6832897430f2443a4b9f8fda20ca5cec8a3105d2e6e28e806697331fd423486b0972f1a043564b9590222e4e2ef88449723216c5c7c55f0fad2dbe2898b6e971b1b14361851f08e92df62a08b7c97171e7c2a080829713094c3a14b878fd620b25c2c1fd0e2a1bc25c1c8130fc92e064518b7f8ffa221a5bec29901052dee408889896f31fcc1d488a710d12dde27d825300312dd628a826b00cd2dce126839496e314543024b6f8a2a21ca5b6c7e3070218025b5c40d0816020a5b4c69f0fc92d9e3a386aa96cb07c40f98b0b961600125b1c339105d2d86057857c96bf02943f24b5d9036103432e88a096b70e3c0c9860096b3050c3004b5787ee0e3a5aac4690e0e1aaa5a9c0d306112d460698592969f0e3c3ee889a969b20645a5c69b0fc92d2623485b90af12d1e38d86c0965f00140e98b2e968b15bc2b680189687188c0334b4187862c9259fc2cf05a2006259ec73d0e8609dc28a806696770a540e648d591aa232e02988bf917e232a59cc77b0da522e645c8004966f1a8427d8740966b1a843518018966702cc05b8b31800a2cbe02988b912362322596c7050d592ca659488d296570ce457b4b2992362422593c5b710592c963b3876500cd2c8e27c86570bfd2c8616183b3071d2c7e3f682de963b1bfc4164b1b8fc21f7457c4b1990120f9c4434b178ea22c561d48868962712642d54b1190161b42587c48f161b13d422d4b0b80de22f448e88d4961323540374b07825202bc0564b0585761f5a581c44f08961cea41bc803105a20c437f833914c920d641b87bb10692c062b4856b00312bfe0fe86f095fb039c2d84afb8dfe1ffc4174af984061bc257bc7e90e0a20ba57ac7eb10612bce0f486c495e3286437f8a1c95d72bac5724aef867e289a576ca870dfe2a2a575c1e915cd2ba651485bf14592b9e19782f515cb2b8c513833f14112b8e19a833914192b8656f8ab715821be45674adf95be2ac437f8ab495bf1bec3828abe95bb20b43f487eb15092b6e0a2800700cd) (ReplayFast.packedGroup 6 0x16ec40087eb0122023403a807113d2197c30f89e51146334c41886f7065e0d044d88ce1047a27540f48d759a22274266bc091011e0cbc19d8cd69abf16ec3f5808f011a357a6b4c9c5011a35840478d69024a26b46ba88449aef337c4d84d75939216f42ae862d102e35ce5a889b49ad327244e2862d0c1235a41b689ac9ae31c644e085b91a7935a66b48d6713612d464078b509ad315746188d6906ca26d44d680d30b7a164a6b0c0cb138a27242ae862d1ac22714304862d1ae226c43fc89c91ae626b42de8cde9ae7023c0468055125635cc06f8359018e049a6b9c08f011a01c44b580f901360db40934d71811e0234038896b1ae235cc4f08c3101ee0d940934d73819635bc4e44d7181962724038896b013603e461889e11adf16ec6b64c31902e30c26b6c55d1002164a6afcd5f023d35ae05780b505ee26c26b4c801101e27841a689b49acf16f46ae4d6580e2015405581469ac701c44b580a701e535864f088010b76164a6afc0af1a7935763fc8cde9ab711a42bc4d598e9e1ab26abc6430cf1341641e89d90d0634126aac55d0af1354e3bc86d09aa302440468d4f86ae32d2696c5db1a5935363be88849a9715bc0a24d2d8b6e34b26a4c6831a8f1d1c3564d458ef22262682cd050d59350e1ab83289a83137c22e857e9a7f0d8c4214d3d8aba15f20cec19d13a93386048808d065e0cec6704d3b8e0a20d269cc2bb1a6f15743eb4d3584121bd2699c2090de134c630f88769a5f157c2be4b2d8fd22cb268fc4ff0c0d2f0640d8bc099b71fa466d4d038d4a1f9249ac7890da120f64ec8683039e24d44f08d03107a347a696c9c5138234ae2ae8d2988d215fa41ec93513c227646818d29137a20f4619c363136120f641e883f065e073c3418091011a0d5c1b68237136a26b40f782b306160c1c06983db07c227244f489c5113a194c61989cc9a5324d44f083691a0624d44f081cf13b21a0c68f4d2781a6348615d83089a3f02440468233047a07bc37b871513ba2ce44ea4d039a0624d44f081cf13b21a0c4ee87471a42347a692c5db1381348e1a682c105e9347e3dd8d1f136a203c4e48cfb0d55348638a89d5101617444e44d1f812202341ab823c9a0724d44f081cf13ba1bdc048808d0e0e270411e85d506ae340c4e44d118fd21ffc37d882c926b16dc68889bd0fd2073c4ec86830122023468f8d2113aa1bec419832f068626b411985d30bba07bc4e48935138134863f48cd510660cbc19c8d151369347e68e8d1f19aa20d268fc803136a1ffc4ea832f1a29347645a89dc9a37192444c4d158122023410182329a23073c4ec8091011e344468a87fd100627a468cc9b5069e334268ac7e90d0634541978d1799aa20ca68ac091011e0234119823d03de1bdc4198447079226c419a8ced136a27a410189d51a271e243694d11839e2794048808d1a221ffc40189d5136a080c1a782329a231fa466a882d1a1f22bc4ee4d0d88ce1aaa685c3dd061134263a788689a0f015449582f505fa0b1c0614d058e8e2772681c80f1369340642e8b0499ff0e5c17a4cfd81a6041a67dc5d5138211a44e24cf98fd21a0c3a387050d5522f648e88bc91ab23540374cf788fe165267ac0d3061533ce159830899e321543c48cef87c22dfa676c091011e0cfc19a8cd713792fe605a8bf899d70e642144ce98ffe20ca673c33f056a0e6458f4ce584060cb2464c8c900a5333e42a885d199e27a2671c39f10d5338611d82031369337e2ae8cdd816a15f266dc709198522ee1a18830917322ec45c4cd9890a1642669c091011e2e1c41988b111460cbc19d8cd299af33444da4cd58e0a2772669c9bd136a27a4668c3ff0889333e1fc89b8999b0ea4458886a999702d41704cc98d06331e3a78cc2998b1d244334cc388d21aaa5f9c56717e532963f28457194a17c44394cc1915a0f7c4454cbf8e9e1aaa65ec44b0a2211ea65dc84d10d532e605280f0996f0d3c65ac20304752f4e1e68bd29967146c28b86c09963081c3784caf8ace18aa656c34f064932ae55b870715c2126453d4ca7994e189c3b48872994f2fc46534ca9835618a433b4ca790e621d43148bd2994b2dbc27e4ca3913222742018b7c8eeb148403386290ee9328628e8474993f174454a4c9d8bb617445374c9b8a3a11ea64cc08f012627242e8867a992f2a5437c8a96992332343b4876b192132564aa895119271a4c3624c919686019c647c3cd10ed3236439887507962d0e3128b429917126c22d4c8987fe2272643c367035a0492642c3c905ed320e24b86ea9903199408f4c4d8b7e31325d6c801175931fe23786c497ff250c2dd8bfe98fb07e411c4c7b83f60ca25ffc7eb17fd31e63f1832698ef1c0c4164c7590b22222638c647092a16ca637c7ed1229312e3a286c0982f1fb44174c0f8dee20ba605c20906512ff6401882e97d307bc1834be784e6019a5f0c5b710612f6e1f0888697b321dc43a82f702d22c925e6c36510892f1634d86ea977b1764423494787c20c1a49dc809120124d624286d492030f8444443f180de0fc446c8917120100065f4895f179a0002494c631124f0f7c44440018002305c5fe4921879e21d243cc8010d121bfc0cec4850da1013634a87e48037187c43c4001982e2fa44af801b125224d41a0804d124e007c00e8001124204240b8819c926b)) (q (ReplayFast.packedGroup 6 0x2754713881f0e1622bc3f58e29136238ac4e88cc913b2388c46f89e89c571a4c70e4e298e1622bc1a088349c4f270438588af138a1fac4da88031059389640f8015093e03c42da4e238f2612c2710c70b115e1fac6f985b71c3f1ffc4164e1d85821f9270dc6811c331d446614e178b9220b270ac7790f61384e2e289c49c230d9c21e4e0f8c3e0672706c0a3071d382e16987e49c130efc2094e0793aa1e244ec4e058df220146234e038b9620b26d7cdaf0d8538063bc88869bff1c043684dfd87b60c926fdc2c3009937e638686ec9bef172c41a4df5863a1f920cec19d1be716046f8c093011e19ea6f7c07300ea1a5434987a49bd31c2c2e28b869b1b206c2d54d77858e1f920cec58100aa01640ce89c91932278431585b70b9e27042e989ad1bc216045d48d771ba636344ee4ddd8d2607a438886c49b1b20d441988b51bba26f26bbcba91b1a27a26b8c3df110d12c640d8898833b16dc4e686090aca12c44f085db138a27040ce89d11ad71fd46ad4d658f26358e4ee8ca593b220f43838d48833b12c44f0805900aa18ac2ed89c10bbe26b44e285b7139a160465287bd0f761efc3e187f913622e944de8d6313d2204444c889d07b606744da80d3066e0c220cec77910220d3442186f70e1a06726b1c5650c622d444da8817069a210c38689dd13aa22b46294ca58962278402c80550c56177c4d689c5139a15942db8609194a27a43188cdf136235cc5d289ad0b0a01cc0388609102e0d3416088431ae202bc6b582f9077e1ae43f284191ac62fda652c4b113c2177c4d6805900aa18ac4e285b70c1232946bb8ba58122023c1af8ba4994b016402a84b113c218ac2c088111132177c4d689c50b0a16dc039805700ea182465289b919be26c416183bf10ea1d7c3d28693170635941c982571bc7004c00b8570994b1604408889d0b6e01cc038860906e2104c6528d3c9a3b0ad41704ca58b02204444c807300ae01d405780b513620d3416082f705f2210c43881e30e1a1ae465282550e821e92258c9cd0b6e160402a805910023784258863113d218ac68e8de3175237a26f5c7110d81379e37f89dc9b0f0cbc6768d87136134762db8de70bba37ac1978ced1a3a26c26f5c9c11ba637aa46bc8d700dd379e2db89ad1752357c5d488010b6e27746f786ff13aa20646f3889c9bdf2ea46f5c8011065379e1ed83ff07f226d4693cd271371379624285949adb1c2c4164c7798ee2752258cde10b6e35b44f484b11b163012258cd6d13d237842db89cd0c1237944e28ba9135a17744e08d8b0aca20042bc859109622e1a5d4c34306760d044de89b5175226c26b6c05500b235b46f38deb0c5537b666b89bc9bd70cbc67689b11bc220042db8d87136a36a44de83431bd326b42ee89c11ba620b26f3cd6d1bc2378e2db8c049adb379c6f186f70b6e02440468dd3138a27044ee85dd116a1bfc4d689bd13aa32dc4da80d31ad9379e1978ced1362379468ecd87136a36a468e89bc9bcb015402c862a9bc7378440085b7106537863f589c49bbf33644ea4ddd8ff6200c64489b49bb71e244424dd987ce22226ebc7e90d5937561ed83089ba71c2c4ee4dd1802a050c68f4dcf87521fcc4374dcd8fce33164278cc49b970cbc21e8aea9b93206c2d74dc7839e1ab26e2c75113a1370e428886a9b831d444374dbf8122023c1ff8dbd86a61112671c85319c5305619c8c1497eb214c5fa4dbb873e21b26dcc7e71b6f170c6024db58ea2219a6d9c7a90e7536c6161838e9b5f1d144334dad875236ae3f9886a9b5302440478cd09b4f1dec6d2c6890da1368e15982de9b431bec4174cd39afe1f922c0ccd30c92160239ac7350729353642a8d4c9b3f1c343d44d9d8e8a1aaa6cdc093011a126438985d509c536662ea88469b2702d4171458193d2334c4e2862d0c12198431f89cd0b02278440a884510820d8c4d88d9313a20db438f89ad138202d46cbc5c708d215ea6cac2b30fad364e3fc855f0e3227044ee8d95136a0d646c94d958ff2215c2af8d8f137a0dac6c9c9ad016a171c2be4d8f915a24ea6c4c8151b031c544204cdd88d21aba2c0c609138a27a4669863f139a157c6c089b10cc216044de8d89136a0cd466e89ad0ffa1fac6c685c51382363c6c5882e9b231a043eb4d8f8126023437b84e30b4e321a6c6c7fd1b1620c266ec7eb19b936263f586091b1226b466ec5c919b93626047808d1b0b039c1a881249b071fac6c445818ffa334c31f89cd138a157c330860911560cfc2c04d8199a618fc4e689c50cc2360430489e90abe36144da8d831b1722a44ee4d898b9220ca6c1cd870ffa16063f585811b05361e048808f065e0ce45d289bc8b031fac049808f011a20bc41886f70b8a270427184e50b4e117408f80af0b0136163fe808f011a2ea44de88ab1b0a22ec4d680e7024922ee3f585c9117536163f5832f0696360e41885c913592ea6048808f17513606669805900aa18fc3154d5f9abe26f266cc80b19b135fe00980150d4935f637b8d049ad3202c2ae8cd89ac3024c046807512d6016449584ab08f6137a669c9c5139219846b08d6919a627844de87eb0b76357c6bdc08f011a0cbc1a181251359357e68e8c0499a727144e48d6913c216ec3f58d610c12016402a8d5f135a334c321862b1aee024404783c91af30d6c2234cd39392) (q (ReplayFast.packedGroup 6 0x2a147718a8d1de22a4476485cd0fb61f742d48b35151e0ee41c68b770efe2034486888696ef26144e2894510aa215c5448a8304962d0c5bb85fe966b2a443bf8a8d1d92387c515880d109a2e04486caf706023aea2e6ca851de22a445408e1f14563b8c5468ec91d8e173454780e10bae3b247638e1f145626144a2890d166a3af43f18b3f1db712442d54ebd8772038402185d701ca2a1470f8a2b101a0e3c76d8567028e3af40d381269db7175c76d4b358efe2034616490d901a26144a2885510ae2a245418b350ace1f941618eec8b9b2a443bf8a810bae03ec546880d095a270c4c1884d1db6159c5c08885105a173454183ef07da243431a88c29de32a04628c81b18a13bbe4fa833b105d3bb65088eeb866a20ba774c5670fc93b8e5408ed9902a3b6276dc77f110a18b42d5847f188d387e70f8821102e2a34576834f1c3e205c546881d15223b24763882315021fec76d8ee29dcf010c0d685dd02493b6e70f834f1db6205c546881d15223b2476388230ff620b4772ca8d150216dc2e189f51dc3010c6434edb9c3e205c546882115da387c1a78817151a20745488ec91d8e208c54087fb1dc23b6c771ca6d0b7e20b2770ca8113ea170c4164edb869e387c40b8a8d103a2a447648ec70ff6251406f8043105a16dc0d684411dae049a765cecb0da1387e1a782c9064a080c5438e1f151a3b6c37b8edf10922a1437e85db14d93b6e1a78e1f151a3b7c76d8a8a9dbf1c6c4214edb85920d3c603832503de080c54389c5130a07fc7678edb15213b763a888689db73aec5424ed98e3e366276ac71f1091387e1a782c9064a07ec0ff8c07130a27144a28e1f0b6e3b5454085bf0b8629b44fa80df00863a4c0d68019024e020c247855509c6086c21e8ed787660edc0634ed58b6e26144e28945160203bc07680830032126c769c6470b553b4624d85aa9c3f0d3c164832503fe301c4c289c51c3e2a44767c89b113a150c0c880829d9b15945414e1f9d92387a765c7d30b293b264548a8a9c3f0d3c76382c9064a080c5438aed1c3d3b1e3f487ed150a3b165088ec383d231aa760c137071d3afe23986c08edf0e541c6815d16791db63b680650edd334e0558cd29d7b05a443b4ebb8d0220143bf86d29d73080c1924eb79632221c75ac3df144d3ace7598809101e2a82759ca2d100e28f2758c801100628b2757cac5100e2a5a756c20906593aae03180610ee13aa62ff827702ba2dbc03344178d26125c37844158f821eec750432b882e01f420a432386561f741914c439042310a753c3ef1d4b18ec4444d338d3e20846994ea3915220ba750c0d30b82165274fc40716f93a76313862900cd3a6e031806507a53a660c984189d2f1d243d84da18ffe1fa46d04e9585f20bd40b380c29d270ff407183269d232034747c6890fad3a36526839d14c52e365c68e8b80561b12744c681198538261e48e089d0f1a243694e8585760f741834e8383ba1b0a740c7f50af139fe2af8d6a9cfb20343684c37807230da73dc80d0fad39e6208889c9cef159c3004e758c9212c2739c2b505662892737c7f90fee2a125b5c08316d639ba738c4111cdf197444e4e6d831e16d2735c81110362a72734c5650fad399e300860308ae13fa732c6810d062af2680c80f1a01398e42e8e5e9cc3397c52848d39236234a72fc2b50fad397622584fe9cb3383c4f282eb13c2343c72c82eb13c2237c40089c51cb716ec5c34e5993a20bac72bccd513c139563f4882c9ca701bc06c88d9122e238a6d4c32f1b0e36a44da4e5188120cb2727c80b0b2139360928127013603e2725cd6913810bae0ce861f05d539261598b529c8f20444204e45909a219a6ffc6f90d552d162428dfe85d7279446f8b4513aa202c0ce85810126023c30489c50aba19ec2db85df0bb626b44e0848513ba1c0472286d10cfe165406989b5102e0baa71fc8b317e90bae2ae8093011e19ec2db85db138238fc4e8871b05d539163bc877f16f627a271fc7f11ab538ee2f887e4968b1604049808f168a27042ed867a968b237c2c08b45033a38fc4f4861f13ca21344e2855d1c761a6c40986090b7227744528e4313a20bae3f88093011e19ec2ef89ad108624ac4b5857d0af202d422e82eb1361390e3f88db49c830e2c3f24e3f902638f63c988989c77237c304870d0e2627444e08e0f13ca1fbc4e28e398aba2d2271bc55d1ad52d164ec8b450dee1c3438989d113ba27043418747138a35f63fa8cc2968b2d146b2c8131081358e16487e4994b1fc44334b45833a187c5a2869313a227943f785db1ac627025a2ce0f13ca2d1438689d10fde35f25a2ce0f13ca204c2c0805700b2210c3b98b45113232943f889c4994b204c49580590bb632944e886c10d8611d422482110de132962ed8d6513812d1602c80571c1e1dcc4ee89e5102601cc03a87a70dd6237c2c2896b00ea176c4e289c109461fc422486c1194a2742175c6c505d6078c5a287e49c6b216458c4c998e72181a46fc8df13c2160464c4e33909a36b246fc8df1391248e45187e7124538c668889d491bf237c4ee4d1f802a028c68f4e2f935a039c4da48df833a187c46f4e2d90aa221a714c7390725389e39c83949c431dfc3be89d50d3627626f9c1e904653326054814491bf27146f985b7033a159c2c089e50b9e174c4e089ad1c42) (ReplayFast.packedGroup 6 0x1e743cf88191d9e2dac77240ab9e9a085c2d486f7130a27144a28f3d151a3d1405582ab055a088c5458705150a3c7c2e640ab938a261410b8f4d08863b0479e8a8d1e8a0d6c50887ed01553b063cf8ec09e8b27142d486f71e9a3cf45468e1f145626144a2843f08823b1c15582ad15161c145428ec51dae06ac0d28067010611cc2ab849709b6173c20b4ec18f3a2064041818711392cfe3168674882f28ac4c284168b9b1a4c7608f4f1e8902ae70f8a2b151a16a45458705150a3b147a6898506ce02ac40f8f530b9a03d2055ca8d0b522a2c3828a851e9a085c37b8985138a2514055441781ee3d4a055c693167e3b047a787a7082e07f410880ab08de324a7a7c7630e561d843ca8f4f07212cfe14b82930de20e342498b3e9ea72a344018ee59dca20c27a2c6931d823d146494f518086049a773c3690dee3b9a7a3caed15193b0636086c31d8211cc0f38066842f16a410b8f3b94da3cdc5438f3d151a1c2c5454f378b521c045454eef8c62221210bc5a90dee387c5158945042e0ecc1dc8a11151e1fcc777843915163d3479d8a9110123cf45468705066a2a143498c3915023b5c7a389f49ddf085c1dc8a8f076628443f983b5138a25141db8067072e16a437b8a8b1e9a3cec548884d164e2a343828a850d2611cc360874510d130e640f8c38964f0da44098ed91dbe2ddc5938a80842f16a437b8985138a251479b82ab055a2a2c7a68eef071e0e3479e8a8d0e0a2a14349821704ae07f40ee86ef1926125c2398f4f810604cc0334f4d8b521bdc5768a8d1e970da47734f378b521bdc70f8a2b130a27144a2843f065e0da41b3835b151a27d450888030fda2bb45458705150a1a4c79b881f1e932a047a3c5c310613d1623987729e871cc43024ec18d821b0c23781dd167e3b0400c4ec5865e0cd47624db7903e36da79bc6ed04023cda7a0c81f0fc93cd63188a829e53079c36142178d263bbc3b78253055a0aac794838f1e6a1bbc3b0821700ce3cfe0ac84409e7b204c5f74f3b9032226a79cc81111353bbe3f087dd1ddd36de6db8a809e6f1bb43758f071e513cd634d8c6704a63ca4377820f0d853ca624b84931e51380e3b0873b0a221b02623c18d071d16a66238a8d0b523b247014f3184960e3278ac4a10a89234e469806e8b53387c5158c47151a200c2d48a6d1522314454085bf1e2a0cbc1ad8b9f14213c566238a8d1c0627144a28f15151e22bc5454eed84d6095a701ce1f1456311c54688030b5229b47988e1f1456311c54688031d8e380c7764f338c9a227a6d2c4851b49380e6238a8d1d8e387c51588030b5229b41d98e0308810a161428283060d3cc61b3835b13ea28442e589309e53020c59f8f289e5f16ac2d784a101ca020a794cf29071d3cb62b285909c0706b470189f49e5705a433a4f29827a0062793c84f1e4b1d244344c4795163c945488f2115020da47938813150e1dfc70f8a2b101e311c42585b70b5229b424285df13ea034c7654f2786d2311c4214f25988e0da4791c8111085311e70f8a2b1e422a0440785a914da1c6c38a8a85150e2a2c2428f23188e2a42791c4850d02203c4088d5311353c16159880f01a63c12055cb3f00320e3c05587e49e430da478ec8150ba2211278ac3b910ea21dc21f844104e214840b280669dfb17644224ef18ea21ec22d4c5a9151523ee42688688b53387c51585a9065e0da4546836713ea0d6c50888fb15221fb44018ea291f71fb44018efd1de122f645e8004917f0a8c02988bf11f5319e633838c9e2309441c645a99c3e28ac2d4880f1e2227d478e8f149e3f3a7443b4f1d8e3e3b9e2ed884a9daf010c76b8ee69e370ee443a4f19866a20ca78bc71f0bc2212a78aca8d1d8e170c19d88329e031c7c4214efd8b8620ca593ce1f145627d421f83b314220ccc7378445032e0e5c069871f164e3bf47804f119e223b9a789c74715113c4602189451daf17740d681271dae11025bbc71f16ed3c3e0d684449e1b02740ad80c69e1706f40f64f0980860472783c1c503860e32782c33306153c0e02185e102493c06159823d1dff073c16f4efd807a041a77dc0d313e93bde02184e49deb1dfc5434eef967e124c3754ed781363b5a706c39710d12dde2f08846964f16dc42345a99c3e28ac54085a9150e1c5c5938ec316ee284454683351d8e200c7064b27928a261454085a9150e126438b8ef7103e387c5158ed918a22a345488ec710063b245938a811db22a344e289850b522a1c38b8c5115223b2470f8a2b10063b1c40f8499128a3bd41558eee9df31de43be8ef89deb126438b8ef7103e10fc2228ef507660ed40c180f10026173c0f685ab046a191c1008082964f2c9c2d84ef9978a2a2277bc81f0fbe2bfc5804eef9dde26144e289450bae010c07284e309c2020c28b853508f615a42d54ef5903e1c5c24c85d7008608f411d84e30376080458085b10b56039429a80829de720340f8868d0da516a670f8a2b101a2a042d489f51db22a34763833b1c1b31447068a9096532ca40374ee384a60e3275ec7db0b5916a67738e1f1456203454085a90e3a3b0c5088c5115222ddc5468ec7066a3836764882e9b33073c58f4b77902a366259ac815108d243623786c08b53387c5158ee3151a3bc45488ec91d8e20342d48eee8b9b0b4470645a995162a040708e1f1456)))) (q (q (ReplayFast.packedGroup 6 0x246447848d9923a23ba468c91b11e501be46d806e919f2364037405391a2014a466c8cd00a523064678052800b23040024b898d462e227a3c80d0dad2e463418b909d97202c7654f458dfa3a225dbc80b176d2d960188b6499a702a46694d1f8ade347a70dc7011c353c5e4578af69b070d046c14e25802238926e8c56f1ba1328e01d8ca2962f1fbc58b4ea790123a9a701c6951c053a8e3fe8ea29e1b203c7504ccd8fe63332660c859198134263f78d0899e322ac67848798ef621e25cec7fd17393c2e1b68f1696ef0db45bb4ebb8df23aea74fc03b1d3d2fb638d8bec9d5b0b2c7564f0386da3c0a580c82116013ae64108eb89d270d447494ce38fe6338a604c2c3181138ae4108e2a99631a7c6584ced865e33b2637c33518dd2e2e01d8b8a854b0224152419b810e066a151c0890545075601081d483af00840eb40db805e036a06cc02f01b107de01881f683eb00c40fa448b8066122a246c03309191536045854c970b1a7c5c2403f803a00fa2a7c08b0a9d010600e804096f321345bc4b81909a2e02767c2671e153b1e1af8c6a97b302445ec4ec386b63b0a62fc03b18bd32860158ca0991320746444d518e2a354264dc02b193532e601b8cb8895700ec25544a38076128a253c03b094d12a601d84a8894b00ec2524479805611e22acc0930ab1030601380c0818b009c06240c3804e030a063c027018d06be04781ae808b00d40224b7d80762df2078c03701e103ce01b80f281ef00dc07b40f5806e03d207cc03701f111d601584748193009c06442af81220aba106c039041911ee015847a88ef00ac23b447d805611f20f6c02903d939760138f0c9c9b144472e4cbd805632f26dbc71b108d33de186830903de1f5467b86f297b309941574b0185923ae221cc06507b102ae21c8b0101560fcc51583f9152227144a28a8b115222945468a8f06d2204c40a83b91e362f6443b8ecf1d3a2a1c5408a110c3e1d9c3b582b315062a2473785651d212fbe021812488732fbc5468b0108720cbc1b3835b13ea28443f68db71e8910e65f78a8d160202ac1f98a2b138a0fdc4a28ec708722a3c5ec8a11066a3d1440f8a811c9a30127a2ca8b1d8b2bec543443997de2a347638a8b160202ac1f98a2b07f22a4440483f70872207c5408e4d1e6e3b146024e4d9502170c72681ad13e910e65458bef151a10e45434e4d950226142db85bf0b8629b44fa80431c993cee27c85fe9e6f1c144164eff89f21d02773c55109b92fbe05583f915222fbc767c84d10ae2a3c5418e1f877234c25f7cb0110262a1c05583f915222a2c3bf83f3145620245f4c3db110d2c0670f80ab07f22a445458b0111522fbc5464b01951602ac1f98a2b07f22a444048985138a0fd41fb808307b62c04197836906ce10d41ad8a8d13ea284415987ed1dce20bc2aa870b14d92c065458e1f01560fcc51583f9152227141ed89451dfe2a347638b0107722f6450882b3066a3b3c40483db0efa2a2434d8be90dee3a8a5b5c4a10de92c0654680ab07f22a441ed8a8f109a2e0405583f915222a3c5468ec71c3e0fcc515880907b61df4544869b16022844159833517d21bdc5ce4b019c3e02ac1fc8a910efa2a2434d8779151e2a3476383f3145620244c289c507ea0fdc04183db1d862a145b58b0114d93cbe33c8673035a178a5ecc3b91d862f6443a887718d63aac29081e500cd2f661618bd89dff2fbc70f4ef9890a18c42b28e4e9dcf0c2441880d30b6e2a04323867a9daf13e439d4ec9834e111a70fc0ab07f22a444e289451516387c45488a5151a2a3c1b48ec89c3f2a1c5458e1f1dae2a32772c7ed15f53b5e54380ab07f22a44545877f07b610e454783b91d9f2dfc42b8d31150510e605583f915221dfc21c4ec59d8a2a1270fc369138a251470f8a8f1d930ee478d884510ee3a743378271088d387e05583f915221dfc1f98a2b10120f6c20b4be990121de45f486ec96031c144c289c5128a2bdc416833b0b6e16fc4fa8a810c8e128479786f503fa2c025b5c84d092e1c5c77c8b7e964f13e434d87950e7516a627c854488730f6c4268b7e882f213444340ab815610e420b881910262a447648a8c882f16a437b80ab17da2a3420b8ec91521105e21c8985138a226c3ce879f082d10e62d48a871e6e29b47a38ee70b51105e44e864f010502ae2d480ab1e75088e4098ede842f112437840ab842e16a437b89c5128a3d3405583b7076a019c20b8a8b0446204c3728a8d0e0a2a142ab847309be089464942238156105c21c82ab076628441dc8a8f0fe6387c51582b3076a27144a283b700ce0e5c7a682170b521bdc5938a851dbe11cc5468223066a2dac2a087a70ec23bfc3644b6b88e61a4c3788219041e2daa593c417151602ac21c85a90dee1c1454688498bb6212220bcf4d0b522c9c54684171d832a143828a8a882f3d3459380ab076a27144a283b700ce0ee454783b31422085c2d486f71c3e1a4c23984171d821b946498cb30452137a760c36713ea28ac546833510061fcc76084991e913b0623986930de2084410e8b6b8d92146c26f44179e9a2c9c22280ab07722a3c1d98a111c3e28ac54683350fe60ed44e28945076e019c7a685a90dee3b5c0d28557082e173624c85cf09b5088e05583b31422387c5158a8d066a200c1dc8a8f0fe63d3410b8985138a) (ReplayFast.packedGroup 6 0xf4a845c4c3089211da46ec3e7184118f646e863c9777204c5dd508988a214e425150878c5221da842c6770cfa14d42ac4d2b816a34aa841d0670ebe0bac4394c8f8bb637c438c88410fb23a2c6538629191d420639e823f847e0dca836cf9b0c5241b283fc64b0c8e3f4283ec0af0afd41ee04580890f7141e6047809311be19e283bc85907d241625f8c76917e141d60d68351088141ce8338aa712b23242838cd4d1591419e83386950ebe00a401586c69be337c404780930b0219f26c2c1ad0ba636127edc61f1fb541be7478ac0a0db3e6c7e583cb1d3941ae30f863f0ced41a6029890aa0cf2ee41e68ca6a0cb1a0c5b350278d26409a831c1a5088541863058578a0bf13cc2ac505d8b762a2a82dc0b50afd2c4e2e78b12a0b31e1c4435029859640a282bc3a120ab1d6443450538ef22e02828c44b0a2211da827c485096d41362af8578a09717845ce50498d861b1c38c8474a08f204c40b8a32920b0f7c63a448b920a122a5ecc5e117b1411616682cb12e5410e33f87d6a08319fc61a503f88fe116a81ecf6d0c0940ee29c84fea05b40b42ff50398cfe1b4a81bc56f059a1f9281acac90d062ada819c0cb061140c6165902f8d461f92816c18d0c0940ae10586f4a053081419250278e1e30e263cc82301ce31e47e050258ebe21ea811c39906e93ede1f583e91611243e15d8fb6918326c40068011001e24620bbc0e710460c9a098ca870efe2a2a04bc177012e04c230cc6191182243a810c00f12d5041e0658106a03f1a54363501d8f122b027d7c3531f5d406e3048ce2803b007c00e8001020940660738122a02f158c059857ca02b18e462a501390261bd2808c6831435403e50e877f1431403650d877d1439402e3be8886a01321dc43a876b1685401e23484b8a00b1a1c34288bc9f3f205c7cf50038d2a1b0a800c6931f66127c5c64fff838609525f1c3091112032c5f14ffd9fba2c946464fe18bc23f827fdc55d15413fe653583dd14793fde1cc82e09feb332c5034ff385960b344a64ff18bae12642d84fef841212847e84fc190463f027f6c5d51f513fae1e988769fd31dfc5304fe7956a1df45594fe594c61df45324fe38d062a627f0c71910813f7e0f78d129fbb18946474fdb8ace3aa27ecc36b1dfb205477e4fd78ac21a3c3eb4fd58d46092439e4fd38aba164a7e8c011001a00e27e7c6950ec61b1a754c87710e63aa43004fcd924e29627e5cb2510e93f2629d8e4c9f8f1df471a4fc58efe38d257ec82315f93f0e4e9899311a93f0607385ae99cf073c6734fbf81ce0c9a7dec57f05c611740e78c929f7715742c84fb986d6212a173c81705cd3ede1f383089f6b15042514fb38d261c3440986ea9f631a4c3604faf902e21127d6c3eb07d223527d5c7e1064d238640b88e09f53204c7d448e186b22112096c12d1661036645e88e101b13ea638988409f4f1a0c3eb49cd939a0044006800f11e13e963408683154a1e4c5534fa39522201c5404fa19576201c54a4f9f86b2210a7cec85910be2aba7cdc87310ee0f345924f9996de116c28f851d10e53da642c8857148d3ad675a8f689f2f091439f4f958cb619740084f938a6a14fc2714f919ef611542d84f8f84a61dba7c6c82d0ffa200c51e4f8b831a051a7c4c293052e07327c3c2070de93e16040853b1f071d0c5c882549f03214c4278a4c9eff3ac44164f7d8a7e14ec22d4f7b807600dc2d84f798b822d427bbc53f09553dd6428884f154d344e34488051a253dce7b48eb51bb220145194f7187be0f9c5134eb59112376475a4f6b9ed62b343a78aba9edf376451b8d4d14693db60c681449ed72b347b28aba997f399465f4f69947e24ec5124f67923a240c7b2c6830d553d567aa8ac70e9e2ad2745c0291d1537664048dd89ec700a401382f89ec31a8c7afc2c50fc93d76429884d14a93d6e0c880f29eb3064407c4f578d3a1baa7aac7490ea22aca7a9c96113c2019a7a7c00700120b4a7a6c6a10d4600627a4c0ed064d3d164288853148d3b3e169803700720c8a756c06302893896014802705f9386e01d80390de9373639d8b910eed342651c896b03860c925ecc713108d2f1e27d845a973b1c644234b918e7609ac3a14b858fea2e424d4c8af1b9926963fa8f4493431bfc5e3499d8fe2386a4ccc5691c4926562dc8d68932322cc58b4981909e34224bec7e7173900664ae801892f325244c04977928a25f24b9c93d12f125be49b897692cb25944b9496b92c225ba4a6c96912d524764ac891c9237250448d49199266246248bc92f122d244e4aa89129207254448148f3927223ca478c94d11e126364108eac9313204c5c240839256020a477c92b11dd00d60128034930b00a47674925850e2f62022c025008900fe042803e80830214020403f805a00fa020c02d0081020e492808280230044041400f801e020a006c00d010500664ce80189303262400c497d930a00624bcc97d003125de4bb801892e7269400c496f934200624b5c9a9003124764cc80189237260400c491992e6006248bc96f0031244e4ca80189207264400c48f392f20062478c98d003123be4b5801880f301e400c407780ee006201dc03b003100e601c8018806b00d400c407b80f6006201bc0370031014e481805280df244c03748cf922e233a460c9171181001648c800491b7)) (q (ReplayFast.packedGroup 6 0xffc7a75135832606341c85133831e0472898c64f010544be80c8978922b0ce448a512d8c1221aa875cb53122d21c60058009000e15ec4b588030562034c19d83088af715ec49988710fba002c004800721d625cc893c5d1185d43ae2bd8933058224dc8968e250586016c02e841f07aa43ac4b48939001600240038019115a449c38a8fc5122544b62bd8363126544ae4048be2a2531a1434388b8a24f01740128029224b08e411e8289055d15ee43887dd176215ec38d89509d1317447d7457b8e3e2504438894508d21bdc003800900163a244b287f90e2a244c3409125122e02d42e386ab0e8a21cc304857aa24b1f74891c5d922030db44224e898016002400391011d12448638f891aa23f21346da5117909a2c5a744d1010e2a002c004800700322514744911712a142e63ee87e30c9242e288ec77f0f65446e44d865d0cb610040415019804e009480c5105a20a006288bc99d122544065f588719d122544438895c9d131f8401580291cfb1c6c36248718012001c0058e891232251488b8917016a21c44b287f11cfa0ac417080070012002c43889651d1224641d4910112e6446679e8954a203001c005800910e225947448919073e23cc1d48973072e42ec4b4910107f20da4327864d087e0aac041511786da177c87ac7dd10893a264388027004a3a2449785df21ea0d948524e8985622524160893701a6203c73e82c312723a241af8d0b12793a26160893712921f7442188450bb625144a0855d21ba1c544aa4e7d800e0024005887112ca1f7402e805b065e3a2449982c31c4a0f5461785db128a250476f8f3d12a239f44894e89865e1f747448b93125d445638d871512a2441685d89129d13001c004800b10e2259419787dd06660cf44b7897305ce3b7c79e871f128a254448989411cfb267400c487192921f7402e805b00160024003887110e621dc4a287451cfa210c42286f70bbe176c48b8941220a25bc16082c912320f4c3fc8edf1e7a25447448912a21702d43fc82e0a1c7121434490e2a20b21dc15882ff21da24f419b910512660b0c8858938a20b0bfc4a2800b0012001c16a911105a618b45b6910511e218c44b451118aba444a73ece7d0c5a21c443b80070012444449b8945001625242ae836d122e444e2de8b509cfb001c004887110ee0ba488882d3001639f45b688f0a2230ba402e805b05920d4c1e94e7d90e221dc1748945129215740058009000e0d5c1b6893705a6245c88285bd12d238de3188b5090e31f740058009000e21c448d8d5d8bb6306a5a4c8571b1d21c64a28949000e002c004861f11e221c46ae89510fea15743048b489abb25142ae87dd0fc200ac005800900be001c01490490d8a1c64386875f0dee2504489801912b216e424286890ef6393c316863112d222741888e7d126d21c64a48945000e002c00486090fba1f8402f8029108a16dc2ef85db122e250471b8951209221c47128d5d123138de3ee88450b6e38da887c96f058224ca886c56519b1442e1ee90e6a2131bb437a91078e26128a882c7dd113a2dec14c87790fc20174015800b0012017c0038029059210341bc8937010621d43ce8799122625643b886890d8a1c6437b8941090a39f2881c53d0c0d44063ee90ff87f2227287ec6fd21f71a04588c4851621354e6a98898a1f3062c30350f78ea2006287ac05d00b60b0c1b283d51c49405e80b81d303a202dc598c46b08c62cc2879c7450ea21b1c4a850f18f2a3e0a875c00b0012001c7a782e9172a43ac48b50ef8316104a876c009000e0f241dc82d2a1d73d3c49c89370562002c00480071c4a0f2449e83dd066e43ac873864912f143ae49b8f4f1c4a0f2449e893907ba1f74421884505621f8c0058009000e2dec44e8299082601fc0c790e912f217542da86dd094943a619b90e7901e2d4a872c1af0cd2061444e50e38ef62c42870c7630ec2019a58ac7f31629437e4058594a1bb121478650db890e122458550d9879e0f440334b9b90ea21cc1e783d117352f9e43a88730d8605ac5f350d7890a105286ac55d0b7a416a866d0cd05c1434e22484aa8843205c51e881515421fec197836906da29ac86982b3140e034c8668309152216f4081842105c1434e3fc8a90a1a31f741c7839504d20f62867c38f04d20e52866c0b51521432e0c08674a19336c41c982911dd9431e0f486c2830f061c0d750c588120e32861c1e90ec61d8417a82f902ce019a860c687056e1f5a597c1d1165d37f64028ebb110e07bc6fe50bf8fde0ebc3ae8868a1771a0437c88050efe42ec36850bd869a0c9285dc84d114a1dfc40288850a5a42f40198887217605fc37c86810ea21fbc83d87b111a62424355852d0a0a153285ec77f0df21a0445287510fde1ec425786aaa1770a0475d50b9994616aa85bc7f9073e0b8285ac35d18d542ce40d865b0f3a2282858c18901e142be34e869f123942b60bf8b08a157080c1ab8238a1531c7402184e096731a2459c4f838fc23e0a853c00f002200da852c1ad024d428e31a8c54a143172c536509f8b96170454e4d2b929234ac4a0509d8abe3a3a0cec6270c3e06744a28bd314b1426e3188a94a13306b41a881268183026c0605097835a11027edc63f1fb542562e489309fa716ec7e94105816a0412849c29f084d424619e8ccaa11f14c42ac508d84ee) (q (ReplayFast.packedGroup 6 0x17e49b857b01020a4c3cd879f0b1a0674005805f09fe2b6c0058009000e21c44bb419d92b244dc745800b000e0024489880d00ba017c0ce8773221e246474787f912ed067689b8e8b0016001c0048913101a107c7478feb12ca21d4887887312321fe40ce5145915e45063f3882ea27f22bc57d50b98fda3a3a2c6c9370af60a4c200879f00161e6c4ac80090d4a163489b8e8b217144de188800b0012001c427885d12ca44dc47950b992a2002c0038009122624dc4bb880d0fea3a3a69ec5c9122d1636188855b0b1a1f92438c00b0012001c2af855d229916364488d3c8af724dc02e80090106150c2a0853d0a6e1e743cc820d04ae15ec56d800b0012001c00c891310e2256402e805f1d1642e43b9910f0b1a2462438c02b004a002c00480070dee1c04438458d8016001c00489130d12006401580290b1a22743ec881110361b144b589490e3a21e44a0458d901a1de40058009000e0f6c4498bed12d643b43f683090da220cc065858d0b6e16cc4bc513787f20ee41c6510f8622009c01483c905f543b6188832f066a3d8c49950b9805600940058009000e00a47f589650d8e21d43ec889d086210bc1194feb901a1a2418880270052213c7f589611d1e1fcc499906786be0be27f5c80d0fce1f5a7a7c7b1105a12cc3684e8b8016002400382bb1d160fe44794c81909e1f5a56dc31100ba016c015805f000e00a4640814507f222741c687d907721dcc363457b81061e644ac80090f3a002c00389130a7a150c49b805d00b6017c4a887710af625844088adb113a32041fc814495b720440058009000e22741fc89390576217474887ef0fee25945d089328af7020c3cc89590016002400389510f3a244c02f805d0ee2095c2a18adb1a7a24dc0058009000e3a2c2bd884f10ba259478d88f29d170c440058009000e0aec15988f3126638961d9838c9a7b002c0048007113a206c4a4855d12ed2b6e041879900be01743ce800b001225444ac8007122614f42a189371256016c1fc893915b60aec42e857b1903156c0058009000e181c478855f12ed15ee3f48e9086230174005800900be001c2bd896b0032320445a88a912e625a47128d3d221e0c447a787710802100c3cc80829a7b38944a8800b0012001c2bd896b003232044a287eb115225a445a8973226e3a2c02e805f0582322448c8d3d0c9219343278949010616ec3cd879f12b21dc4489874710e634bc5cb82db19d138960058009000e15ec4b58019190222a44b488b512e644dc3f0892b005600a4362906712b23fac1608c891a7a1934327877901061e7c4898e250e3a246a7f5c00b0012001c2bd896b003232044a287eb115225a445a8973226e0ac449b90ed100621dc30f88f10abe216c1888f4f0802100c041879d1d1e244a7a7c311226e3204004800b000e15ec4b58019116a25cc8768877115225a43ee889d0c9a193c3328083051a110a188c00b0012001c2bd896b003232044548969116a25cc3ee831111353896344800b0012001c2bd896b0ffe006464088a912d222d44b98e8b0fba1f8c49588790da225e423f90b90c9231442da85d31912063c65c4d3d8fba3d3c44d4c81800e002c0048d3d12de32048a0894505920b0489b800b0012001c2bd896b00ba016c01291470b7624bc4bc8d851fd532064a280070016002469e896f0af625ac01380251c4a24bc8a085b70b7625e40738c81227d45060058009000e15ec4b58d3d12de0b0448c87ed1d1620d48a2882c9c4b002c00480070af625ac69e896f058224647458341228e20d269ec00b0012001c2bd896b100638948a04d2f8016002400386090c3e34bc47841558fd634f20a8c42b02a2109a0a9c5050a0e35520a7c1550852054c0a78d3c82ab055c0aa8d3ca27f1f743f1913ea29f175c2d7510fa26e43b443a4e2585fe44dc0058009000e15ec4b5832f221e0cd44b9893321da3892188d1371e9e43b41888e24a29b25e432988f0a26f002c0048007003215ec4b58965115e44dc47982c30592246449b8803066a4502606c6391819452e155829aa11f06b433b86790bba423a8a4c7dd07f244f6321889ca26f45244298371227a002c00480070af625ac00c88af0fce1f743f1805b10ce21a4304839f073a24cc4b989450582183449b88f1226e25a4321889d0c02100c0a251498012002c003910f12e60cbc2bd896b003222bc3f38e8b004e00948a5896f0582451448c882d068245228a5c0090016001c8878973065e15ec4b58019115e1f9c7458027004a200c19d882d229324bc2db90a4a28f002c00480070af625ac2e48976a28b0024003800b058224642bd896b068224bc8878973065e1ff43ff880112d225544bc8f4f0406039c191514383fe0fec1914e8b8016002400380190af625ac3f086f70e0a3a2a8a0c00b0012001c00c857b12d61f84015802915ee254436286f7128a1fac417513f8ba616ba89bc00b0012001c2bd896b0fce200c89b513d8016002400380190fc243ce015802921e544de0058009000e00642bd896b0fc23a8c57b9136a21f002c00480070af625ac19f8339221d44ee128873c81ff065c0658027004a16dc07f811f125d44e642c8d7090e3137c48d43118fba002c00480071132226c0c983db06223d3c200893706ba020c48b865b10e2252289bc6f71d173a2c4a84f4f87f2) (ReplayFast.packedGroup 6 0xbe28acc0cb22b145a61d282df04bf097c2134d0b85660cc4685516784a20e528abc85b0fad40ce46d81d68a5b14b43684575902a4402088c05f127a24dc088896907c220241598331206615d27c5c8ab0b8a20c22bac575125e001c00580091f1625e42e98027004a048c0888969000e002c004805f127a24dc4048575125e15ec3fc833106da25ac4559157105d459647a81f69d8f0acc198903292570a6420d41118aea24bc003800b00123e2c4bc85d31036192444c889d19ea0a648aa896b22ca24ac08880e51d8e19ea495c5d31256009c012811f0b66068c5be5165926e200c2ba892f000e002c0048f8b12f2174c159805f127a0cc401380252066048a8aac36d17293e2e2ba892f0b0a3e2c2ef836d22a933d602f893d126e0c4402d800b0012001c1ed83dd113a226c479864d0c9e190c67a516384a2102c1ca5161914e1834719515f8752229c213515d853a07bc01280290dee08da8acc197023d3e2e02f800b0012001c4b5893d1f164562675c33107ba33aa8adc77d1c5945664a285bb0ff224dc02f893d066230128abcc9512b945560138025000e048c093818301f1446e38a88468aeb001c005800900be24dc2ba896b2106446a89bc8890b0618f288dc80300160024003909512ed420e49e8f8b916a2572763c537010534be1d487f3199533d67c5808305260e522bac9370566017c49e83310af61fe405a82e10aea2524763857b0b7a02d43fc805f127a34bc67a4ec7800e0024005896500be24f41d487f3126e0acc1988ccb128915d64a285750c1202d43fc89370566017c49e833119ea0b826e0c71b108133d60058009000e0e5c1d4887712c921c64598dc08aeb174440a857b108202d438d871f12a2365c4a0405f926e002c00480070052017c4b488090aea21c44b08ec712320acc67a8965077221dc304857b1a62410c3fc88f1122e215c2af8d6712f2174484187d69cfb1c4c8824cf590e2258467a89511cfa2fb2887c8a518a539f601580290fb239f267ac87112c233d449790438bbe410a67ac9370012001c00580290aea21c44b08ec71232017c4b4910f12aa0ccc1598809004a00a41b48715047207bc42585d119ea252288cc7f310d1443e85d895c90e315d41888027005221c449983b305f5429640483ef061205f44445055875e4152067c80907de033c1844e8b86ce3a2a49cc7ed0afe0b8c3548b9e90e324dc19a87ed00be25a40058009000e006464a8ea28aeb24dc02f89390aea21c4852892f12d2002c004800712d625940d68009000e002c8878919066a0f9c15d8809004e009418480cb06ce0472852c00b0012001c4bb80070012002c4b2910f00160024003896b123225a400c88a9214944563888c92a1db1bdc5cf50a58b9220244984871800e0024005857512ca017c4b48871126d309e15d90e690e30024003800b221e246449c83e70576202443890a50012001c005910f123221c44049043122e0c240698c2712f1420e0048007001643b448e908312a21a0488c50ed8d061a244a88bbb12a9410e1b58e8a8af7002c004800712ed15d649c805f126e15d449990430af62582821c93700be15d4499896921da228c3f38809208620c2875c61510cd410e188802700160024003802905f20d7469ecd3d128915d64b482bb0016002400387f3073e21c4821896b114643ac1708ce300160024003857512ed43ae45187f3101220c2821c87112d20f9c15d8809001600240039043214b17442ef90eb1291410e1b4884b12d2002c0048007222a0062745c027004a4292438c027004a0cbc1998335125e25842ef90a480bf24dc188802700160024003802900be3a2c438896522360f6c1fc8401080622540419043126610be17c842f05f5410e003800b0012195c478865b12921594407853f1272214c15d87f322b244dc48e90431f0944de15d87d7060e19fc34481ef0dea255288dc0070012002c4388965126e017c745911b12d61f9c876880322aa226a88dc0070012002c316864922a6252448b911112ed21c602f8937226e43b44b08f391d16001c02f911b1eb224dc89b90ed12c20024005910f12320ccc49788711e7a0cbc01280290802083421b8232a26f017c7458007001600248ad896b226e1f6c8ab515b9022455e44d840108061934041511b9036446a89bc9371d16017c89b51559036455a89bc009000e002c88789190fda200c1598311226e1f9444d867f07f2100420189390106196c32b894911e2217c734513780160024003881910363fac4898949226e33a2745c05f126e002c00480071d1624645bd8899096225ac3fd894921da1fb48aa5159866a0ccc4b09153125d455e4a491559fd6451a8a9c36b172945363ed88989d170c44013802905f20bec217889e80bf24dc0058009000e017c2018e8b12d645344998c510c9e252444e88191fd643b48879137122625943f38ce8a29b002c004800700be100c8a68c5112f1325637b802b00521c1437f8c949fd7002c00480070fb220647f58912a2a31fb419a88031065453649b805f001600240038e8b12d61fb419a88030806193c44e87d91032244c7f59147906644de0058009000e419e2dd89769fd700ac01486f70df61b144a84e8b8806204456dc64f113921c6013802506d604722c6c0b5216d15ee18880270052419a0cec4031139))))) (q (q (q (ReplayFast.packedGroup 6 0x23bc592800707a23c7a2b8c69b0623207c37a41b5800e41b207fc1b503ed017e31d83e51119016e2358463165d009e1a783f3160100960e882b705c5002e1ff8009869e0c8a003c0070012002c013892f004a017c0058009000e016c4b980838bb63eba02dc05b12d2009c456895c80b7016c012893d12c201762ed8fa880b7017402f881d004a40642c280ff0622016c0058009000e24f44b085db11c23ebc8bb916d0ae215543f280830d4a226c44e879b226100960048007001625dc0128940927b45e401340258012001c0058027004a24be8bc896a804b017c012892f126f177c47040258012001c005916b123203fc4a88469203215743fa802520b5017600480070016009c4b2805d19ea24f202ec0070012002c4b2802700ba25a4451910512c1017602f8937069e017c1ff881d20321614188805d00b6001c1938c0107ae110483a818301e540660058009000e25e400480070016017c00c901912c2420e2e88823187d40668ba8026928b03bc1934025804e017c0058009000e16dc012892f128a25ac897897920320d44841512f80160024003894520ce25aa4a2c025125e16dc470805e804b16dc02f800b0012001c07d89450b7a171c2e4897912362584012912f1f5e25ca897c00b0012001c00c8027083e22b44b4864918a22dec8b78799010515ee1ff8c50804f002c0048007225e25ac013857b0b9224bc02f85b70b7625e41aa9018a25f15ec01385b700be002c004800706ae44bc48d91998e3e212a897c5b700be002c00480070b8e16e4897892e92ab20744aa513b8d361e5c89d51978f26226a494c85f125146560c480f2805718c46a640258e2600ac01284990baa1382695c5db1081009e0058009000e017c695835712d6009c07f8951106a1c144ae43a5874a074c16e5193894a16d28c8c0cb065945b602d802b004a002c26e84ab1eee01fc8b6518f99ee1b4a8c5c0ef0659441607f895100160024003918b2209463685d8018a2430a2422250df8aca437a695c02701fe25440058009000e34ac4b58d3b0031020e041805ea1bf18c42c950438a56153a7b1c6f7106937f6462803e9a5703fc4a889450fea017c0058009000e205c7b18919108a177c2ed85d11a56245a600c05f0622102444d8325113a0a5c89849558812226a4a4c857180100a63848834804f002c004800712ee0cbc07f895100be0c440058009000e25544b088171ec624640148969004e245c19e89732316244c00c8ebb0efe07bc6fe832510b20fcc4794027805225a44aa89611292410c197802692930024003800b065e017c40b80ff12a20c4419281ef2316244c75d895c80530024003800b065e25544b08f631232017c40b9191127a0cf4497918b1226009c8c689492241009e02f8027004a463c02e80250052460c119494980be0c4419380cb01ce25242ae848521bd46464aa89612086017c40b832f06220ffc1928327000e463410d844503063c74079518f863e177c091518d865e017c40b88429ec70c447b1518b80be009401490ab8e2a42aa4aac32f01fe254402f805d004a00a46888955231a080c119823905161bdc157918b170d463602f80ff12a234444aa832f06223ae28c5c05f06221ffc3fe895512d20ffc75c51898aba16528c3c5ff230b150c39d41758f32195c450417382e605d4444518385160aba8c0c39f10d145fe19f882ea2fb0d440738c06a2f7039c2e98c289d1716ec60240ff801600240038e8b12d603fc8bcd17512b9020e2078411010545d602f83110016002400388b5115225cc4b4881d19120ffc898864f0c92226c14b8325065a0d44079516f80be205c02d8b7b113a0a643d284110a6e45b60d7867aa22b171c08250f386ae210a07fc0ff12c23a2e02f8e23902e0d5c76f4d3d86a206b421e4cf783de0cb264ac85310d124de02f8311004e00a41a382f881ff002c004800701fe244c49b87ff12321fb467b89731a7a006464a882c9a7b017c1a7800b0012001c2db8e23203234f2711c5b71292170c745892e99ef0024003800b126e24643f680ff1226256619f8afb003124de02f8311004e00a41a482f892670a0449941b7836e06cc16f493384fa109a07fc02b0052445202fc95d00160024003916d12d6017c49e88b501fe16dc8ba8c9510691f0e2ae90dc8223203c67b40ff81fe1eec3fd893710062584003800b0012203c4bc880d12aa20244b4894500160024003864910823ea45dd8e230dee00644a0895112b211a43a38f6681ff0444499805f127a24dc0058009000e03fc15d88f321e625943e18cf5916625723e1c0070012002c0888933126e03fc15d88f321e625943e187d10622009c01482fb072e006467a8868a28f18b449d50f38622009c0148feb877e0bea67ac7490ea243cc48e869512a103fe0058009000e03fc8bc896b126e017c49e83e112d20f6c8ba8cf518a23fac4a4916f228d45e649b805f127a0f844b4881119e903fe08889330622009c01482f901fe0d8c4b051318c9a44c28bbc61f0c8619dc44e8185035d03fe8ba80ff00be420a8bac11112660c441978f62a2e71fac4bb515d8fe2370e3068dc281ff03fc8b6896081ff24dc1848307022224cc02f893d0622009c01482fb072e10a421380ff22ba20d28b8c55f0c1a15f28b7c7eb128945b6088893322d70c44013802906c6) (ReplayFast.packedGroup 6 0x351e3f087d9069e0c9a696c05713c227a43fe862d0b02221434986951c0d34964e080571c26278267dc9dd138a33ec682c07300e201d43068643139933ee02b89e10fce160466289d90d2a371435086a311de015c4f087e70b021f843ef807300e201d4433886f10a2214c1cb89cd1372050c7148604994b16dc5c34c338b7e336202bcdf100ae3492371c7491949015e02b89d10d2627546f886e313891c9e30688668dc716dc1758093011e174433c89c90c5a35a202bc9dd0d4e37c40498091011a016402b86f70df21c1c4ea89c11b3617844e489ad138a37bc3fa84df1a5a1b8c05a8c330475015e4e28d0500ae27943a889d50e4e26944e047278bb637c202bcd0513aa1a9c6f882eb00ae016443987710e4e33ec4f48d8b16f533ee6b089b105d621dc1df89b9174a26f467d89c91a0a275440585811c4244e2682cdf10d3627143fa8d0499f737c433f89c50fea33ec4ea869b1a8d33ee6f889c50fea17544e08cfb05d619fc7274d619be20bac33f87f71a8e1a6c6b089d50baa33ec4e089c51c9f1aac4ce87451c9d351e4ec883d1a8d35864e489d510160b543538df10cfe015c35186a103da35844e0848521b207bc36a4d618d4e1c7c6b04e4f90e62792725c7510d5532fe3f78cbe9bdf113c23d4da98fea1c1c8da4d5387c2223266bc1430c0916066f88cd70b02278434d8d5313a9362e31685b70bb6346472589c49aa70bac049808f1aa5335e66b89e50b02278417588730fb2024c047805700b21dc434986b513aa21046a9c9c50ba2176c2ef8679139227044d6862d0aba46da667c5d11be116062c08d8b13d1160666b89e513ba22d44de8da91be234642db88010b0227443f48d168b03277468c8801116a26f466b89e50fb201cc03880750d2637bc34a89d51132226c4ec85810c86333c1ff8c59139a26d44608565056642e2693ce0f10e5335e66b8d0f9a1e278266bccd70d2639644e88b5f13d201cc03880751be2176c68c8bb50b6e27144e089cd0aba11a43068e8099af27545af89e90fb219fc88689e111621ffc4de8df11a32335c4d685dd138a270438184851aa63464242855d1be216dc3168e4e9a332724324907899af335c3ff8091011e34646f887d923e222741ed83f91a4d47c64e2855d0b6e47c28f9c703106544364ea8b5f13d2024c047807300e201d41758df1176a19e42e885db0b6e273431689c9221a27028f8c62d16a12d7e45289dc814f029c5af51ef812202341018355047547b60938125013603e2379c7d90de547ae41087e4a3d318242bc51e78b762712869c4e321a613928f2c76108e21cec2a0845aa3c70d1c17b51e18e221dda8efc3bf05860e328cbc819232d47764548884a3b7201471651d982d232848ebc015018547561298740a3970be417a81672395474e16182f523a30eec1de8066a39f0b1434c91cd85f20bd436186c502ce147c8e5c27700cd472637b89d50d2a1b0c3628ffd157e0b14163870b1be611bc53a51c78e0a3e3259dc6a30e5209d459d876ea38b0b3c168896ea387102c128879b11421f6439e427f84fe41628e0c715179d46fe433886b0eae0e8c46451bd8fba0e3c1ca816b04d2019a8ddc6830fea1f5a8dcc299083a01fc3d351b78b8233628dac747198546ce34c86c6a36314840b58066a35f05640a251ad8c8e15128d5c5c5173d46a659283d110ed469e10086ec9a1b1fbc3ad8d0ca34b30f48d191a10cba06728d1c79f0802226a8d0c9b5001e0034008896ea24f2054893519fa33a29a44558ad8a33b228c4588a6aa3370b1c34d87dd058a386c1618f830a2a112c6ee87769eb7029c7ad5179935a003c008800d122d45de1598331060d45d63f187db064a0ca40c780f2a2df0284062516d941e3364509516b8ef6286a876c4d31941438617c80a11a814366048808d046e20fc1194b9b85422352003c0071735430e00390d8a0ff001c83f50a7800e429a5f8c00717e1402600390e09f97001c7e54fdb800e3f6a7fec00721852f9e0038be69d53001c7544fef800e40227e8c0071ff932360038c8c9f37001c7f74f91800e3f427c7c0071f353dee0038f8e80f3001c03c4077800e01da01bc007006d3b3e0038ece80f7001c03d4039800e00e27a9c0071ef500ee003803a9c37001c70d4e9d800e3e4274ac0071d391dbe003876e9923001c6484d41800e3a523bac0070ee9329e0038ca697a7001c5e94b43800e2d0a5bac00716e9019e0038066967b001c59e4b25800e2c925a0c00716812ed6049808f1aad015602c805700aa3d4c5da807500e201cc4e685650b6e1fb42c28093011a178c4d680b51a8233b440090ec976b01d40388073139a159431685b710022ed2898c16b02be0e4280bc7e9202e0552897c4851c09441638090e29ddf215c77750ad8a2213f283ac26f055d37ce00387dd0fc200e401d86f70dfe37ca836c15d0289406644b85b49f531c140f489029e3f099c12a4941800e25026f9c6f1122530061ad8c0099eb030c17d4c01800e30041e488ef18b221d449782710a42019c3b8816903d20bf2600c3c910ee001c1e4835b088e23bc6008fcb10ea2fc4290877104ea0bf40d680c29803001c47780611d3a3162597c15f028d25a619a8bfc92c30d6c6f9495d8a5242b24a8c69b10321bd24a0c7790efe386c489493d86c60bda497c0070ece)) (q (ReplayFast.packedGroup 6 0xbac4f4808f00aa27943f88df10bbe17744f089c10ffa01c2039c88902f6164a038c091011a01cc0388075105a304437b87030e120cbc4ea89d1196e08f44da81e9066a230246fc5b71be10eb63f883ad05df185c4354059811e37c42ee89c10b6e0bac4f482ef13c21ff402a89e5114e1fc402c8c7688cb1fc430a84650af10bbe04785df1be1024e426888880b30bac4f487fd00aa2794453808f0fe201644e485bb105a305437b91ef1369016617589e90ffa01544f288a7011e1fc4049808d0ba601647c5882f13821bdc639429f853e2e6a175c08f00aa27946f88d190bbe17744f089c1100227744578de8811f01544f282ef1a1e0bbc46f89ad00aa2794049808f05d619e44d88b5f13d126c6316855d0b7a35cc6df89bd11662772177c8df135a01544f287f10126023c6f882ef13d226e43fd88011016203c4f089d5136a0bac2ed8679138234142ae85bd136126e617789e9135a237c2de805513ca1fc44dc89e1117637b460249b985de27a446f855d135a16f402a89e50fe2024c047807300e201d41758679176a18b468289cd10a22d442c989b5019626e24d8c57919be11a44d889d1069a1c3442149b99b7e26f46d68bf5136226e42048bf685df277402a89e511be201c4d685bd0fe20bbc4f0882d0dee2e92177c05513ca213446f8807135a024c04782eb0cf218b462982ee9a4f15b43f24d17866e0acc4774d158f0e0fb45c04ce1816a0b72667c0d10c76164a625c34f1d712d662b78b58974b30144168ce10dfe275246fc9c911be333c4f0492388ba312a46fc9ad00aa27943f885c911be27444918d1913d2228c3fe882d1a221bdc67089d491bf26b446f8ba51247172402a892313c9237e46f89c900aa27943f88093011e01cc0388075072e19e468c863f13d22734683c8a31b85248e68c892313d133b64298bad873a21a25d4c7e30ad633d25d2c9ad065e0d044d881e91a0d2d4e294852f0f612be63be913891df0f845a9405789f617fa02acdf10b6e015c4f0805513d223bc5d489ad0bba27044e287eb13ba27663fe88a91ad923be477805713c201544f487fd1a4e024c0478e0f0cf218b43af89dd13b222a46a648ef80ae27844e8805513d21ff46f887e90b6e345a02ace0f00aa21da179c8b51bed0ba63888af880ab0ba402b89e11a32383c5da8093011e19e43168df10b6e271402a85dd13822004047808d1fa6032c477832f1b0e33b408e89b513620bcc68a48ef9ba62eb202ac9e1138a1fac2db89ad00aa2ea44d883c91abd0ba668c807100e601d47078bb5139a159402b89e10126023c33c862d1be216dc4ea8de7186627042ee89c5135a1fac5d48ce880af349c049808f1c1e19e43168df10b6e17442ed85df139227144e089ad0aba23bc43b8ba51bbe0e5c40889c100ae27746a88d7513a21c3417488429aeb27744e2874516ab1fd45aa4d51938a27043a2807300e201d446087f91aa22d544e84d51938a01d4039807111821fe44e480570e1a210c1978d510d8a117486a4d51938a01d40398071118202d40e782dc974b26b44e089c513921d145d289d10ebe276434482ef93aa44446a889b485d30bbc17486c5171a335622687e4974b271423486830d0227644ea919713ba1c1c4d686af039e01cc03880751aa243644da8e0903de3c1446048ef9be227142e889c90aba177c4d685db1382349c3a28093011e383c33c862d00e201d44f4865f1a6223bc4e887f508d2277438386ab100e01cc03880750f9a2e9486a88c0974b2e941df89bd137222b449348ef9382272402b807300ea1d7c3d388ef236e27547d988130dda128c421844904221b12477c70d236e275241ec6f5043e1baa2c0c70b1bed016619c8d7b068638ba02bcdf10b02275434d88ef13a220f402b89e10fd219fc66a805913ca383c3a28872994b1c2472a4581938a23bc4e8805713c216043ff86fb194a37c26b0c2f9013635026acc455094934b61a0882e9a4b0cb410f832691df015c4f08de100ae278434989d50ffe1a544ec85810cfe024c04688ef0dee1adc41685b71a4a34b426e48ef80ae278434989d50ffe1a544ec85810cfe024c04688ef105a16dc69284e31a5b11fc368877b13b923be34989d500ae379c4f0405991de016434a89d90c12015c4f087e70b0233144ee48ef80b234b44ea805713c223bc2c08d749a5b1a4c72c4cfb82860e4a477d1e711bd0166049808f19f619d467d87df00e601c403a80590b6e34b434a869709fe17fc4e68d59138a26b434b869911de015c4f0869313aa1ffc3f385811ac220c4048808f011a01cc197811d01be26d41068339066a26f44b089b09ac3015c4f087e7015e45c26accd591a5a015c4f08091011a03ec6b0832f068226c40f4823d0e3a178a6b0cd2d00ae278434989d50ffe16dc3f385811061356603a8cfb1a5a1a5c02b89e10d2627543ff869911de16dc3f385811ab226b441886970d3223bc349805713c21f7c3ec8091011a01d4197833b068226d44d880ed03d216d411e871d094934b62db805713c216044e88d2d0d3638c26acc7df0fb2175c07091929a5b34b44e8805713c21f9c33f89d9107a3562696c9d100ae395a67dc05713c21f9c33f8cfb13d221346f88d2d13a2358434d89d9107a1d3c66accd50d59358602b89e119f627a44268df10b6e34b44e885811c61) (q (ReplayFast.packedGroup 6 0xd547df52b38d2e1a644b552b180aa430c43a92af84ea0bea810c05500224082956c89b218a0cb28e6c05503d247326b6c5c51ad94aae56983e114c94aa63dd87bd18412ff619c8bfc8a3319dc33d85190ab12ff645987e717f94a9e4068da6a54b131c33d52a380aa192462884b1081a2df46c685b3254315ac07851d180aa474294fc27704ea0bf294ec055164a1cf294dc5ab0b6a175c07850d980aa208419486f121b21bb294cc74919d94a5e29e92958ace181c5d285ff02be481258ec7ff16394a4e45788b114c9311e0c98c4697bf17445ef4d53915a354a948d28f0ade15b44b2884d12994a3e9468ad910a22aba946c84d10ae2ab2945cad1109a2b4a497c055001a00444975289839e375a943c7410e760a4c12a528580aa003c006801111e549f602a927924fa0f3c74a52818e764a0439f52838fb2224c39d52818d4649fe1488254a4fb015493c86291f9549ee02a86230c4a430c7e5527980aa46a4439519fa33e2b527e8c0551fa1446e409911aa4ef204442252758a72114427e5273802e13dc12b527180aa13cc0338621026a1802937c8130e2a1bb25d7c717175d49b6076832ca4d707747c4526985a20b3c48c5267802a03ca932c79f1141498e33b86790b9e1562902c189240949860b081aea4bf1d2450d525d8326062c300525b82760e4a92cc24b0e79495e2e48a10a4ab1e2450d5253808647b2928c33b1411234646888eca49f200c5b1524d941e16fc509524b8ea233b2924c1ad0cf5491e7458a12a48b010c26e52438806100446052418c62223a91fc1930cf1336e3418cda81d703ac03b523d831e02b291dc6091c8948e61b68f50a46f2694507523587ce0aec187523381ba01da8d7c189014646ba918c5590ce548be1ed888aa45b42ec50e412f83fe32b204cc099025d48ae0fe8238a45317442d552278376452a0bdc63b111205ec2cb52258f123112911c05509f613cc09d814300ce2cec03c4c65909a3192910c60d1c89487e3168d4ca43b2134442521b99b2286290cc5b9100e157434084850dfa336444086d0a42f12146225215890a484e37e8c44a423331450d520f94160aec504520d8a2613fa905c18f0825482630385ff02be0512903ca4f0ea22922902c0a30289480e02a889d21b22262900c6fd0df229e28ffca1d142228644ce8a0ea3fb015400690a69bff1a046ff516b943a45ac50c51fb81c2031c09351f9934a29e28fbc1ff064947d60b383d8a3e31a0469b51ef83de27128f3c40f23b5479632d91dd8f3222628edc79b1135475614c87a4a32b21743eb51918bb61c7c26d51818666439a8bdc055001e00440068964a2e312ac8a1c4e109c6145c23d511d9422264452c510d880238a286dc28b047543660c78b7ca1ab010c11e50c5852e379a85cc0ef0b5d379e02a8de693c31fbc4f05001900a376a7c5c6a1217123be19b88ee9e6f1ff47c54f1f8e1a400265fc723197d39261998e48926b201449a4e9d8fb23a723d1c2cd1e3d1bce02a815b00cd1bbe37986ee8f431e8404087a28dc7213c3714e4b8fde392a4f0c8af1e6d016e38389e08043008402d50c18066436a85ec8a5223942de15a90b69bb721546ed4f6f90b23dba85cc4e923c932962e28ca491df201c4774f8b8fd63e2a2c6c2b50b1942c63fc90d4a003409c8004fc392a63f0a75bc8591d6d42be3fe91dc999f201c66749479012251a724c80f1c91428e19e8d2ea0ab1fcc82a49698fda25a2438c7ef10e141e63fb90c0a0af214c82b4f858a863e1249ac68912693a763ef8e9c987b206c61e504b8d0636a27ffc78923b505562dd81549293201c4a44ff18fe245c27e9c80721bd3a2e3f58e8a804b1fdc012495d811625727c8c857214538ce4538e329f0f207c7f84bd990262f627a4c69f1f0d376642c8dd89e3f208c7a44f058d4647524a8c79312a13b2e411917a9d030d3c8a14e5985924312210c8110841395e1478ffe935b14e44d64e4f837a3c7a718c0a3216138be34d90ae9c530154007800d0022244a710c7511c3322cc6764e1380aa003c006801112e5320e6418df09c1f01543ce8b8b186e1bc2703c0a3232937c602a800d0022003c70d4ded84062b0261bc055186d379e0078f909bc3208c7744ddf902e0d648254ce187520cf46704dd3877221da6e2c34707fe0c926e1c3e7183d36fe0f78c1e9b4746442ca4d9b8026078c6a04d938662368a10bc21708e9362e16787e49b0f1dec3d84d7b8fda23026bac599108135ce40e82c908120c926b1c2c11046039c1a583289abf1fe46c94d1990a634626a8c0b506660b826a4c2b51d1d34861b082f89a331fcc8c04d0f83d234161ad82f499bf1f9c4334cb790321f925eec1ef17b931de3868813108d31ce0e78cdc980b11447c14bc1815e0bf25dac2530e792e962b38bc0973707ec1924b5f8026031a4f4c3dd1a4127963f486fb172d27863f78e1893bb0d0c6fb41b38d0e06cc35649d587fe32b24e8c7050fd235224e4cfaf1fb203c2084c0af0211271634086d293830d6407949bd858242f24dcc567011d26d63aa88c89363202470049ad88a2129246fc56b0fc9015602a89c485d71f9c416409187520acc170408f9046358a046c63119b101d62428eca80e31ea439e40598026051202ac05513ca023c17589e900b2228c6f885df13c1016646f8059137a) (ReplayFast.packedGroup 6 0x20045508df726df2ebc53f536d81da15ac2da536985e61ff43fd82c110022a843ff8ac526be0d1c1fe8ad307e64dac1fd8fbf04064d34076933521b21bd4388935d0a7a2b349b4807b03b64ae40e682ad04b14da63fe8abb10022a842b4845b08ba33e295dd35f0ffa1ffc1798ac510022a847df82c10ff64da41a48203269a03b499a8baf21b21c4456988b514d60f249b582f50942076c37a894d0a7a15a495d536b87fa30dc160834707f647f4194536995b24d9e4578ad2a6cb12849b1c00f26a94d862b5856912994d7e3fe82f30ffe3ccc562535d8f2e1e548fe535794d622d456942f385821fec179841126ae03bc1a48326a6b71974077841100fa263437493210b6a15ac03b535785e6104440087ff1e662a5a98cc4fb250d3cce16083491d710bce3ff880105e63ccc9a68a969e673ccc207840905e631247df934d26314d5624f84a1001a00ea9a9c2090d3e003c3ce8b6aa63319243ff87fb14c2292c7148a8726aa2e942da9353154a15ac9ab8ac3113214dc98c92e51d2a19e443b935982c606ba9abc8b1073a45729aacb7d1a371fec68d5353a64216d42b58912a6a30044006800f12f14d3616083491d254d269638df10db21f7c2da4f3385821fec179832d2692082c6f3879d1e654a6694c8a9aa6931ffc4008c51152d4cae1058f9b0b6913a627485450a2e116a98cd261267619e2179c7ff26564c647df82f30b9e314453a8abf13fa0ffc53088b50e162772179d3190c923efc07682c105e64d2424a8d8d0ad201ec9a68315269f076c6a0534d8c921fec44e534b8c1a33129a4d31923fa4d0e2078c509da3431444f42f38ffe4cac98c87fb14ea4d0c32480ed05821fec1798349064a07ec01b85691da10bce3ff8abf0e163efc4fe83ff14c20d0c1795347847608e413682aea68b1e644505343a3fa4d06207933f85820d248fb532ba63203b43fd932d26564cd437a84a10b4e47f499ec40f113d4cee0b480c2a673018c0b093378ab219d299ac69f0d3a00da995d32d263203b418f820b214e196c44f5319a6324cd4207932aa66b20043ff8a9726674cb43fd889aa65719348fe53298e2e1bba98dc39d1e494c663fd88010ffe2a5c99688989f7f0b043fd834b26324c6c7df932901c64cb499890a7265601ec104869f0dea14fc44c532ba652038c98d87fb05820d2c98c8fbf2662429c24e932aa663082c997c40f06494cae7df93192652038c995932d8f3a1e7c8fe532b9f7e1a7499480e326364c643fd86f5063e082c79990a6a6533efc1a582c11d254c9e0f591cb0d8d4c8e96e85550a8a32f426e53219f2a15a42da4fbfa6320d2c16087ff10021fec54b8fbf01ce103c2088e2926464c82992c4950b654c8e3ff8801152e196c2e985b30a824532990c7ff10022a5c98c834b05821fec7df8411081e38a432d931f8ba63f0298dd31906960b043ff88010ff6037c1948327082230dc98d8a970ad6196c2da931d8a82226298dc7fb06960b0406f820306514c663ff87fd10022a8456282031ac54c5e20488a0a4e319149385315858e0b144a64f198df63c62989c369087e1104156816500cd4c4639f873b03960952987c351180d3af605f82f69d27080c41083288b673af42d94c718bba0b044118d6301ce3efc7498c71186d4c363f5882f1cb60cd41a08a9514623b2c4fd530b8eda09e2984c3c7078a019a983c6010bfe04ec499c4f300cd23461d489330fe60b7c8b481f711a2075a367c8a7109a0f8440486cf110d4c163ef87431722395a981c56d0ade244a798c3c11e614c063ff880314654bfe1a482c123954bf697e89f1067227b297ec3430676289a97dc9ff0686298a0c3c67d030e19ca97cc85d10b6291a97bd17503f600e297ac81d11314bce1e487dd05ea21d43bacc5904ea1dd2978c1dd0d894bbe54d877f152d4bb60ed82f49f6b1bb47da86f095b7100c56d52eb95f62a5a974c24f001d4b9e3ed914d1136064c3268401001d4b963f181df079e0bea971c6f50dda1c3c25152e18f3e226a96fc3b7076a019a96ec70f19054b6e43d92d987860f0403352d790ee21cc1e18bf0a5ab1f7c5c4873d168209dc28a877684c7215c443425f84c6097a969c24707194b46197882ea59f1fbc3f98a1696771f7c3ec8b1280ab015459d51b180aa46c28dec0552379472e02a91caa3a701548e951a980aa46a28e7c055239d06d602a81b4800f015400350c380aa430a83fc05520fd429e02a90a697e301545f8507380aa41ca804c05520113f2e02a8fca9fb701547ed4ffd80aa3ff25f3c05517cd3aa602a8ea89fdf01547f74c8d80aa32327cdc0551f353e3e02a8f8e9ef701547bd400f80aa003a006c0550019004602a80109f2b01547ca4e9f80aa3a7a74ac0551d291dbe02a876e99230154648477580aa1dd2653c055194d328e02a8ca297a701545e94b4380aa2d0a5c5c05517152dd602a8b74808b01540224b7d80aa2df2033c05500cd2cf602a8b3c964b01545924b4180aa2d02597c393071a062c59752cd8b6e17142e48a6f13ee010c0d6836723d94b2e24b86eea5932ab44a48ad8a58f01546f3800d0022003c01d86eea58b1a0437d86aaa5870be40ed8036a58316fc6f252bf916a1fb419f8afaa57b09cc0f652bb87920bdc04d8c0108b611f403180c2a57301541198baf00894ade0ae8146a56b)))) (q (q (ReplayFast.packedGroup 6 0xa42d08801152e30ac32487ca99970aac11947cb8ffe200454b80e713fa02d401487cb0f7632245308ccb1fee292a665c7ff0052200454b840918a130ae3ff85a10ff600a44008a971856332c00a864926da4c742524ccb8ffe16844008a970052332c2088c5099971ffc2d080290f961fec3dd8ccb10021ffc2d08a9700521fec9a192cb8022126c9904c2b8ffe168401487cb0ff61eec9658c2b1997244c16581fb00160cb41948a6108120d5452589fd0732332a615c8010ffe168454b80290ff615ac9b4936f0cba30aa9b7c00d092a37da9b4c2cd081e07fc93652cb90021ffc54b87fb0ad212442e785b08b4300a440087fb0406168438b901925764b2c3cf935108224da4196898d059a2c6c2498978a6d300a440087fb0b424064101871725764b2c3cf9351032203a499a92030de14b2e01482030b421c5c95d87fb1002406437786ed09261f8434f897925964d449b1c40f11354b2e20880e906594aee3ce92caa0331c5c1018499175e34cc58d86ef0fbe16947b190188b4300a440087fb0b424aec6288203081e0ffc208935326aa37dc58386f50f3a004470988b500312c1e208840f26a64d546fb87e1160d4aee95d840f08224d443ce93618c9a226295dca9b040622d452d8c890016226c327932c8b4316844008a6f0b8a31a454d51b58822462e07183229da71d2468c45a18b423b4a85bc0b5147e42dc5344ed380523b4c1668ff5219b127c01d4ff58fc61f8410187fb0f931bd43e48f6381de4cb2769c20300521f1c3fd87bb0b3a1694207935505d225446fb8b070de21bd437b879d0022246c481891d236a00626fbd36d0cb60032583c7df040616742d2840f26aa4cd43e4c6490b6916962ce832d24da4cb499a9381006d168610180290ff60b2c34f859d26a6103c95a879f0dda1bdc41a859f8b9217144f9459d8822462a014c2f30ffe1ff440087cb0ff61eec5508ac5144600a43f19361152208242ce8329065a0cbc2cf85a126c64d245358a5507320d547fa459f90021ff4550859d0ffe2b14014936104121f8c3fd832d0fbe1bd49b885b30b6e1bc437b8329065e15a43e488348b3b1ff43ff8ac510022a84014936104121f7c3fd936f0ffa1fec3ff8ac510022a8401493610412169456987df15221bd495d82e9157500a63fe87ff158a200455087fb00521674077859f04163e6c7698de68b3f16743fe87ff158a200455080e7140e2c1c53f84990b3e339e2e48a90960f16743fe88011542039c50382f3144637dc535833f26d2172c6348ad28b3f1fec3fe880115421ffc56282f314464da46fb8a6b0b3a03b499a833f1ec516763fd88010ffa2a8401485af0ffe2b142d8849f1fe61674196819309420bcc5118df714d60cfc583859f12992c1e34f800f080a0a4452a8ce70399167e1ed87cb0f761f14006840514aa0e641708b0706e916763fe87ff158a200455080290ff616bc105820920fd00a63fe87ff158a20045508029093e3fcc2ce859f05e6288c6fb8a6b067e1f2c3fd87bb04063a4c1968355140e4d2452a839921994d262508e9f080a101c9a440298b6e0bcc3fe8a231bee29ac19f93690ffe2b144008aa10ff600a4076933504063d8a014c7fd0ffe2b144008aa10ff616d40148a7f0e2e4e0a014c7fd26fa2aec2db82f3144637dc535833f26d200a29b8d2b926e14e0e1018d330dde2c6c9b8832ca6ff4314378537d8ffa1fec3ff8ac505d31a4c1745379a0fe16d29b1c4a107fa0fec9b14df78ffa2b4c3ff8ac510022a843fd8a9126fe4df47f9849f1bee281c07393790b6937de9b482f30ffa288c1a0880115421ffc5628ff3093e1f843fd8203175e2c6c53f86f71bed4df63fe87ff158a200455087fb26fa03bc99a8203069e312c5d783fb21b229fc853871109422aec95d86f4a6fb1ff43ff937d15894dfe3fe87ff158a20049bf8aa0a6f30d4407382031d2600249bc82cb1fe64dc49c0c49f0de94dfe07682cd26fb0d3c749537b87e60e3a9bcc7e10d3e1a7419480ed12994dde0769334a6eb436462553698ffa1ffc562880115422a449b48ff30f9225340768e93069e4d5a3e4c7fd1fe62a443ff8ac50406200455087fb0d3e2ebc3e48abb26e71c44414c1dd17191f263fe87ff158a1fec4008aa104061a7c5d78a7f10520bcc51187c90f7611a49ba80e726e54dd63fe87ff158a20a41798a230f921eec749835526e7416c50353698ffa1ffc562820310022a843fd80170d3a127c5d786f50de229fc3888abb15a622d453592bb0b6a4dc400452bb81de4d748258acc9f7f0f3465342f38ffe1ff440082f315422b147df92bb0b4e4d3295dc7fd0ffe0bcc5628f330ffa0bcc4008aa11f7e064c95d8647186d4aee3fe82f31f7e4aec9b887ff158a200455087fb0dea1a749b453718326150c14c935f801a00444a652bb9f7e1ff43ff82f3158a200455087fb04121a7c9a68f330b4e1bd495cc54303260a640074fbf8ffa1ffc1798ac510022a847df87fb26be4aec25093710d3e08241a4934d03b6063c8fe828b25714dc63fe82f310022a843ff8ac52576127c9b4c94d01da4d3295dd2bb26be1ff43ff82f3158a20045508fbf140e1fec9b6936914d60d0c9b8894d0d3a15a42da85ab063e16dc7b1cf630de14dc63fd87fd0ffe0bcc562869f041234cc37b8fbf140e4da453583432576) (ReplayFast.packedGroup 6 0x19d29f4c02910162b029f3c6570c054f965668ad9197e2aea9f1cab3152a2ac4539848512694f169678f6a9d5f4f147578aa0a7c320b49efc7e70fd22ae29eec84d10aa2b2a8cfd19d233d40765648fff1581395644393dd1caa407456453dd95661e245584f8d8fce3e329edcac1170e2a1a9ecc0291ca94f5e1b192eca7a329f49e88ad0a7ab0d8c17a522595a62afc5638ab515364f3c7579224a7a71a7c5c153cda79a2a829e8ca9f1596441456153cf957e121453c53cd94fe2b148db8a069d5f20147574e659cca2acc3448ab0a79742ec50b53c995a6229c53253c1909a213c5664e2f8c824f049d28e2ea78f134433953c590163aba9d4cf050f421512717d3c50d7e1a6471782cf002e11d49d485111e0a180c3d083890dbe07329e2c0170ace17fc27593c38e3a11d29e0c641002e11e423d84d30a2e19ca9dfcacb13a22ae29dec6410bfd4eee17a82fb06c2030a9dccad115aa2b2c67c8ab8a75b2a145448a8b19f22a329d3ca9d273f2a5454d8cf9153138be32b93ad274e1c6c00b865708f632f423c8517273e134c71753b78fde1fc454253b5a76a203c4068a96a76b28b44058a32a75b4eb427592daa75b180c1be887aa74f4e9c32b8c3b0e3a1afc34c83f908120b3c00b86f708ea144428b8f050bfe180c2b3914d07120df40e6821f05ea38bc2db93ab275a2b4456a8a9f14fa2b0c43c8acaa75b4e849da929327594ed69d093b3958229ec5648acf27632a749d7c4851b4d4eb63f9882ca75728645098a1f143a286c43c8a0ea7531afc34c82cf002e11d428885170c0615141c484a70dc207329d3c65718761c849d2c4d12747134c33953a1805228e44078a9ca73b4e7450f4c3b903230ea9cfc47b08f2145c2618544a73b00a45048a1d142e2b8c57b539b8c8a061433a4e2fa57219ca267c4cf0a2e11d24a0c9410efe1df47178912a7330cbc19a832923414e5e40f85b0a72b2294442539396ca0c1a9c7c24b271e019c09d8bf304a2094c40a87fb0ace181c302862d0caa2d0c8de935f002200348bd83db12d621344518888a71f0944129881f0fb2159c03184f3271e1cec3b08521164a18140a0814326be0044714917b231b4634481538f89e6092c2b38651271e4c1c9c8c5210e754e3e279824b04a6159c5f986510a82050c983807b0a3a116a92dd1d124b54e360c7818907294e2e0c480a301f148d64049234a7132b0c3068aa4a70f018c03283d6a70b00a437d89c4a70716ec31f8aa080af15b402b508783d20d6c17e4ca7a10e329a8f9c029068247ca9bec5b10b5e14fc6ac53738c96191c9afc00f26bd4dbe28b851d0cf9375e3a88dd6a6d30aac1fd84449fd70b0c7f553538fea1aaa401c7e919d11ff645a88af14d6324456c40298052200c3fe533398b24d5a994c397261221ac8ced19d14ce229c56b53019aaa15e42af8a929d63019c9848ebc9a77076c9154d1b8086177409347fd9a363ac43fe8a3d260234ec51553238f262282980c65b0cba468269dceb12602346c69d84990942468499981852646166428c53239a363ac49808d3b094246843fe8a3d2666100c51b8a27116a4c8c24c8a290b8a1c2c3fd85af0ba64ca29a1c7490e4d4cce3fe8a3d18a23ac2991cd1b1d624c0469d84a123421ff49b48a3ca34b1f8417c4ff78d261c443754d3ba6023ac43fd87fd147a469451b8eb1144e22d469d85cf0ba64cca69dd30126863fdc3fe8a3d1d62346c3fd85ab0b6615a49a9936f146234ec07290a7265a010c9914d3b946e289c45a89ed25fa172469d536fa6021ff451e8eb1204e4cb49b4c18f18a14d5630686e2a6a74d0c01b930114524d4c9988a30a6a7200c0148a2b00523ac43fe8803147a192451b93010ff6412c71e8a34a68700a475887fd100628f43248a37144e22d43fd856b0b6a16ac07085cf266727b497e858114514cc63499372a6534bf441a531d83ca0bf296ecd8d0b5e128407291fc825b1a4c38886ec825704ac0964d1b900600a43fe8a3d26021e7c68d8eb0a03312649944ff58cba3fd27fbc69f0d3a25ba7fac65b1bcd37de34992dc98d3104432788a08b4b197432d8c69041616943f082cb219a1bd22d2c20b065a16942d38f4898d30b34006820b24d930ae01c832c90030b2c03b47ff81ce174c2d98c51096210445be45a181ce0d44191402980521ffc2d08a868f93103c208801085e707fc19140298b4200a440087fb05e61f245404bcb8e2e124c58d4b0786aa46d23e5c71725751f2610187c90b3a1f2c34f9353081e1e7c4c686f50b4e49923e5c2030f9216742d2840f07fe4d546fb87cb0dea1bbc3ef869d266a1bdc2d8801912e616dc19f8bca8f97103c9aa8df70f3a00444bb47c9859a0b2c86687e30fc2080c3e442f385e628442d0c7fb0052200417985a114261ffc50c8c2b160e0cbc3e58a0d2032283c2e28a1d116a31a2583c2030b3a3a4c75c93311ec62c1c9a993550de930ae17985a10052200450987ff14320b341658919093e3fd23e5c34f1855168601482f310021684197833f06821f2c1018ff714b627dc1ff800b236a4cca7fbc2030ff630ac4f880e706523fd424f904498571fec1018d7307fe32b43d182cb1fea127c76747cb8b420d0419f832f00520bcc3ff88010ff62a5c53089fd07fe039c98787a3256a3a041658ecf26423e5465145a18ffe)) (q (ReplayFast.packedGroup 6 0x2a7aa58c5590cf152be5488a6b1542288c56b94ad867e3a2aa55cad9100a2b0aa54ca8f15aa281484a8a20a94f50ec41653c38d624f0ca53856d0ade517403b8412a94f18042ff818b1c9a52960408412a7871d3c35b86b108222074054856d0ade5284301814500c64f0aa51c81b0ace02a63f286010bfe02a4a50ce4d089601eaa4bc2c105f14b3e9679496a4ab495450c549f947652765108a9f293739245025499947a0cd4511549795721fdc5104c1180523042a4ac4c32921524e68c8a1ca9231124251548f814603caa46ca511a32287aa45cacb0f122b0aa1eca7315662ac4a12d105152939f65248a5115ee293a72ac36105ed1d3e439943d1caa32f4a0986b10e9e509473e947b290f1c7c23c5485801a006273eccbd16b217fc2b6847912ca253473e8902a84b1d3c65e941307b6521c9db845d0dee5214316864126be00348bd90211c5e228ca125485997a2d642ff94850ada25944a69489914625aaa43c74f197a504c1ed83f3233e4edc22e86f7290a18b4320800d204200a4a125485997a1bdc5ac85ff0ada159ca3f897712d64d44a358e5a8e9f4edc65e941308ba1bdca408011001a45ec48e89030e9e3d9aa41c8b11cb550f672a8cbd0d620f6c1fa840b080a517430285ff06fa21eca1e4aef95de28e41988a6695df2b8c577543d88ba50f2a37c62d0c7e51baa1ed3b70c5a1bdc31f8f6b287a1bdca41546f9d6640f48cf946ea9073acca12547d94b20ce451554799cb617145374e558d6239544398cbd2826510437b947d083a1064a3c8ead28fe4ef2a3cd447197a18143ed87e30ada15bc23c8037007251e2a3eccbd29021174756947ca903195c2ff947f8ada15bc03d547da7ce18143018011001a30dc8bd87df0fb6225c48e89030dea32fa756c011001a3ab423d547b8c82004202dcabb15222b3453f8ad915a61a0c02d54798652134ca2d5477a0da21ea72ac8731ca951d60ae9204a8e71fd43f58ab6a8e351c442c8855149951c652a885d159951be444946d95762b345698cf915ad51ae014946b15ad50ee0148ac1100a2b5a72ac07d197a1ac4a2e8605289217fc321943b0e3e518c03e944909ae134c1458295288e0f6c22e86f7277218fca2d936728da39540e78232a6cf4d9c56b88a5159d51b603e8717289151a604e940ca87732f4a2e86050bfe190c03e94490c5a0f6c22e86f728761c4ca17863f1d5e51a4a1ed427287951a6a318888a8770caca318cbd0c0a512426b84d30bfe18b4a2383db08ba1bdc9dc919f28d219f40ac81af028a481404e812306964f14a1d802928d7201c54e546989a632f43029441104616c4051831d006e113c3f25465a7f651944598a58a8cf439c4fd5465a7f615744598a5aa8c73e04529885d1595518615d945f8aba3a42a2ec56d0ade01e2a2dc4350cf95166548945794fe2b144ca8aa0a8ab0e5ca29cf5510d151469688232a89f42ec567544d951e396c54f544b94ee1714544544988f211f400a8eaca88f134428b847ca88b396c544544380c601941ea54418986112423c543f95b250f656888ad14d150ee44493c4a873297c1d48a16a86f506451e880d15894d9e4519366a86750cca1ac7e70fe6287aa19cad50fda2882a18ca7d15962b0c54f887915a150be55d8ad90fde3daaa11c1ab00cd4e6e7aa9423157138be014880914711ac671780170d624e6c34c86bf285250b400781410326180c72684f304a611d439e870f0f5150b61678295285709340e6542988161034007539b8d6238bc00b847b197a11e4031851709a6135c33987170e3e4e6aa13c8a52791509681e88891ed5508e565874715a14e6e0c9800f080a102c1fa824d186e0b3c009939b18ba031ca0881cd045618fc07c8123030d506e51c91111405505697e882e96572cac56b54118fbe21ec1be8604a7373c1431683db207a467c80e802911122cae0148abb14d62b4c5958a3c9ed73dac56c503da782506a358c01700261ac43ef86b708f632f4031903d0bfd1ac6717941509a2134c35886bf28223934a0b939b001d50867ae885914a5507e5288a43212a27baa0bc29905221cf2a08d411282e064c0078c37052207343f1860502b219f2a0ec7e70fe22a32a0bc603026a003c61b8291039a1f8c2ff46b19c5e5054261801708ba11ec65e941300c65044009800f028a0a6439d94170c0a1f6c2b38f490e3e21cc73281cf07b61bdc9db86b11eba506e9ee8ad8a83320144048a328d6339543588ab91576228c55b4e559cca4edc72a5383a7062a4280ed01d15ad39563588eaf150a2a5455d8e550b764072a0bc013028a190c30153b7a76e2ae43fa8a8e96cf2ae45688b671595505600b847908ea1a6435f80630a225046a0894138326062c30154118026003c61b8145052218143f181cca81f1044207800ea81b056c0a2540ba80a2872a04c0291059501e8828a9ca80b28645098a1b220a283a717c0171c5e13ac298853b27474e8c23a54038ace208c2d554018e921eca9ffc123024a058406353fda57e284a9f4c02927d22a729fdca8b0aba2a6a9fcca890d122a1a9f7c5671b1938be717864127dd4fde5e9887aa7eb4c249f9c34705e94fc6522855d14850966165801708ea07ec12c53ef80fe005c00993eba7d6180a9f6c4d3098616aa12cc1cd00ca09629f5c14500c6056423a84d309a2) (q (ReplayFast.packedGroup 6 0x2adc56a8e4b159d1d3e054861f0e9d2d9e5428b87156d1d3e054851d08fa326c65e845d0e9e2d9aa17d39b10cd2d9ea3193b70c121bdc7568713285e39945b38e652736518c9db8867114a1aac55a4eada7724edc3048eaca9bf02a465e8c9b002a1ac42b68606a9b72a24a08ce8b15313ab69cd8d9fa986219a3a7c0150d6215b432186068d63057c0c58144815302a475694110d6e1ac481283c107860dec03385110e811ac605494110d6e505c75686b107b6538ca6d819329a2367c387871908de50ec3a7894c9b3f536c0c98ead0152504435b941729c61ac41ed94c129be150c9b8801122f621346cf94d8a9b7538c05494110d6e505c35f8ead0d621bdc02b8b5929b6535c4bb807b006e00ec27994c12092134c38790210b6650eca6194e59cb625e2a71d4110d6e3ab405494e3112e2254a6f873d0bee0e1402654e39d5a02a4a0894db0e3a5302a6ed1d105f51d3e4b2884d0e9d504675680a90d620f6c65e941319ae536ca6e94df112e4dc42a1801129c650443a0837b10f5538e3bc847900f62594a708b812041538638987a8a9bf1cec39f87df07121812a6ec299160601e2a6dc5ff0c061f7c1c48740a9b30034810802912593ab60548ead0d6e505c35886f729b2064c7c28011001a3e5c38c801929b621cc8bd54db83260034810802900224a1431683db10a622bca6a94cf801a4084014801112ee194ca678b86a9b302a475686b7282e1ac437b80571f2e134c261871929ae3cec01b896b0b6600a443994d29e7715bc79d800ca9af062c03b856f0c01534e4bb896512d600644bc87f10b7622bc4164f97a9823e5c23a54b582b219d2756c0a90d623ab2a27cab715ae2b54a278ac0a90728c419d89fa9d5b32f4a098c331d5a51fc2ff8f850a8637bc03292809d5b32f475680110c0a11ec3ef8f9780ca4a1a619c2991f2e4a02054c873015124b64a6874f8c5a522444440a98e9e1c6c358874f0d7e02a449694b50d6e0f6c37b9483207a30cc1f993a329a618b4a4494d128f65356444894ca9a74e8ca698b59294615b44b58965129a25dc4bc88a31cb5534e81e8567294618b4a44865111124d7aa51cb59294217fa619c6f70d6e520ca5a8c330835520e1fc94a2925b0204148828b28ba393466b860500f20df409d8471125930ce37b86b72946520ca5a84050e3a30caa68c00d0a76335a619c62d28f61adc4dc94c119ae25ac03d8c3310425322a65c2c90ada11c43f2831723a5335e2b78cd6986725dc4bc891b1866244aa41cb59294217fc2b6856712e625944b5897712f251aca4154a38c86102420594b516b2528ca5093a12902384c008917b20424d44a41897691a306dc46840a990e602a2769ca5115923b4c56a54bfa7462b5ca4c882ea8c32b3453f8ad3158a21e455040a98e9e1c6c054545b94aa2b345488a23158a2a8451e82b528bd4f0e9e18a8f0ff228829e1c7f30fe228424b0ce911495249e5058a0914362844a308a18922f16d42d585d91c6102a69e194b5122e10740408e4d0d6251743a780a90bfe1c4431f8824885f295456c8a2329763462054d3c3122e4e8ca31874f0d620f6c37b80a90c5a10bca1994c30e2218fc38e901d11125254416442f8d621d3c49393c3122e52d420e80811c9a517435f842f09a61344239930928b652fa217d45d05160a5435f835b12c252fc022930908e201e416380bb085d30ce2ae8c32a97f0bf4a348604815352d420e945d0d6e02a29d1c0291c5e2b5a48bd3c3124e52d43a786bf0d620f6c37b83fb122e1f6c3fd88171042208c18b93a30e3a5224a60860528d2525ca5f54898c824d7c008800d291245eaa5fd43329a1245e3a7871b124e0fec9e194b50e9e1adc35883db0dee245c31f946b297e50cca6194cb29a3407441694cf8c825336008800d20cf419c9a854cb8c8253263d38df0a97f19049b542eb80520baa48bd3c3124e52d43a786bf0d6253243f1856d0ace15bca5f946b129a25ac4bb8965007200dc48c88a3065242541a88916a9931d3c35b86b10151531ea3c8a6d0b7e2a02a62c5bf0b7629b2a4ad4951521530e9b38ad915aa22a4568500da01a288aa60c511089611d2769cacf1da6287aa5fd3f5068e1444a4b94690c054fae29b8678a7871d3c35894b50d6e4fac9e18895274717fc7268511089614c49d154afa6120bea9f5c56d0ade528432193eaa787190c054492790e6249a1baca51143e0ad41ba492d84f2019a493c92d0c5a52d49e1841901023934358945d065651c43a786bf07b6249c3fd881710460c5c302919f28d2525ca5749278e9e1c6c49353c9a792509c4598a6aa92b29fc2dc8aa0924f24b431693c328e20f6c8cf8927292a51aca57c889295d525631f892c9f9b00a44174927a786467c49686b1296a106414a829901020caca38874f0d7e1adc1ed86f70c7e5254a3586f5124e0d2ca4b80bb00f211bc80e8fcd22831fac3f38a8e9f9b18b4416938328f23f3452149278d6e52d420c8299052a0204a4a86f528d60cac8cf862d28e21afc1ed86f7297a0cbc8a08a5314d2249c56c5141a8d6450480e54bd85823584194492da96a4f0c20c80811c9a1ac4a2e85fe803b007449654bb959a1d2456953c38c864f0aa5cca89150229b45439105151552de52d8a5714c2441453254b580fe3934a095023856a408aa59ca8f1d16) (ReplayFast.packedGroup 6 0x4a1cac98645219556661ad82f8ab27051497485430c05559eac994c3193653a437b95670c7e51acace8721289e134c26b847b197a018c3029583240a20b44179383065e048ca838a852b322a3aae4c73b05261d02aced59d28d9559e64d9566ab8f0cd41a089ecab8b292471a8a30ab87376451b55c1ab7e1dfc51b8dd9149d56fe5258dd9146556f6ab6882ea31b00348bd8e29001e46349af55bb848a01e4adcc1f903994b16006917b1c52003c48180190ea24b125fcca9f151e28845fc8a04ab6f07640e655b5865e1112ad9c07d0f5121be437886b10a6481aad8ca4f19c62872ad7c79b048a1cf2ad6c13f00ed20061668800ab571d4468c532390324c8aacec69b164e326c23d8cbd00ca1d0481692e9250d51b622e94632b3a159c2b78c9b08f611e4a238cbd00c6134c38b93e9219618b432194c328d9429e853948f83fe0c941968355291d567664d959cab53079417a55a7956e3d9456455a58cf206040d755a3946242ec51b55a1a1762992acfcaef27395676ac984790e2e50eca61946308ba4e94316946da8da566ea538884ab332a2c85d8a86ab2f14f472655958c82003aac9cc9b197a564632185feab1f2aec3f48ad6ab1b28fc1f08a24ab17294451c8dd915ad562635192e90e79561e35182490e81560609a813f2b02019aac2c6452749560e2ff95750c0956067ea8076aaff51a417d557d953e2b0c66c8a7ca41f39cc907557b864e0c9401b820523f9432e30190cb028955e664d8872aaef0f9c5155575831a51a2ab9c9f70b7e27caab8d4e9105d429e00690a71bce0cb2ab7c8230b6155b65718aef141155ae52983e7147555a6a748f6aaacf32f42ff556594920f7c52f4477a0a211dc28e85feaac7294c1ef8a68aac3294453383df2039557e52683df14c555765288a3907ce4072aadc00d028955065428e5b15290de61ee8a5e81530de438d80a8aa0b2afc53c8a9b146e4fec86e8a00a997221ca53d4a70efe1df455e54a7957e1e2456340a986f202a428e947b8e3e11f2619c6410a892c0e164874f902e1f921bcc0a90c3e5504619846f0d7e1d3c2b68b0329c6113c224844b0152147422e86f70c42019ca8294a729961c4441287e5070e0de4303947b2aab0a441458278aaa32a345648acf0dc62b52a65c63f0c0e0e241be827905160ab420d54a7a986112c224844f0ada538c2378621002a0f6c20282c92a9626e4a6580110fca1e8480e93c3018e190418b83210a8a19b43388121294e512ca838a6d15162a1c43c8a80aa0b18842b680150c121bdc205840907f25544008860707120df41c382790fca08c43fd889310364eec2a280f92786031c3368671023e5554a818a8f15aa2a7c2cf9504aaab5054aa24ead8e922992619c74f2a823ab4581c44f089615b43a0941716060e24303819318653ab6054861f1d592d9e9d69473274e2d9c72d8ac920ca2b3a756c74f2a8215b4a7180a90a3a11f426994470892112c30483db08ba1bdca74939b1d5a555481e94c31c961c5c014886715862b446108ad89c972adc56486831c95556640f85aaaaab1bdc205840907f24fbc00893a10a8a1e7473294fd2aa9555e56888b514d155569cd94e90d56554e5428a951cb62ada756cead2aa3102c32b8010aa9f20bcaa6ca31066a285aaa5c2c923d5552612587409d5b40f475654e38326538aaa3c81f0fca0b441678f529fc73f8c54a554595922b3c6628ad4aa87194c9f78b7d09614fbe32993eea9bb0b0ca6e5541815254fea888c9aaa7b505c125873d0e8254ee27c87a8aa73396c4bb5537831e47f2a89ca350e9228daa1fcb4307823fba994c5bb2a091d3e054874f0d6e4ca4a0b9513002e50fc7c28193002154d62f6873b0a861ea2a99ca5119c6287aa97d3511c9245e2a95c2f505fa0b1c061543f8ada50faa73c7e51ec20b1c03b5497903a3872a1fc01509f6539a994c74f0e3654ac3a7951308de50fc05486bf0a3a54bca99861f28e200540c9860907b61bdca4b9329065610741ad93090516199422353298c120b04a8e9328aa6718fca1f5531915622a4532552f8e221d3aa96c62100cd54ae321943eaa532a3c2ae8a9eaa4f1f7416282c71ea5533e03c94cea87f02a4a8980150ada112ca7353c9a79250faa92c66d0a8954865458a9125522a1aa4bd43b2786530c80e94972a42548e6719211a4222872a86c2fb05ea0d2c06154a9a78621aca54549794862904a8685b914894ca69fa919f287640748a0949701860d2c17a93292a432a3c53e8a9f0b722e1aa4bd3f5233e525c197951fa87620baa8ec16902d60beaa77c07f29dd546e1a49496aa3333145265517948a034c4f75515a612421aa89c74f0152544638e8ca0aa1f1fb43f58a10aa1b2e1c521550b886a19ea9fac2c127e954260e68078aa0f17242dd89f6a94f530ca5355058fd63552a7ed4fd2a074a4c56788b314cd54065478a9f1cb62b52a4dd49b144153fe4578a8b1402360c50e54fd94d22b5445a8ad0a9f70aec74854f994d22b0c56894dfa57e2882619c54300211d3e3a780a929be17b461981930a3a326c6f780171f0a004277fc249001e1a8c77f54f7873e0e7450654f594922fd452f54f38a3a11f2a78d30905ed53be040841ca9db16cc9028606a9d735fca7354e9a7be2adc3f78ad4a9cf1ac430354e380fe062c72686069c97)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ec9818019273244fab28cb732c9f1c5c23c563f80f201ec03b94c896e71c445b953a9a55628da5b9c25916e6134ca6085672c0a16dc2b787e30fb6045c37b93e910e650cc9d4896b123200e401b807900f658fa9d4c2590d7e2dcc26984cf298258149d4557394c20f8451953a9a98209642b384a70fb602a49e38641113a4ea25b9c7110d7e15bc2b387e30fb6045c12c86f727d22dcca60887328665814ab9896b12ee246401c891b006e01e403d89790b7258fe9cc8832aae7530412c960508ea145cab993c6ab9b21e4536553fa78e25aca69c91b2c9e4c0a9e3c7e30fbe57325b9c25908e64b6c2b393e90ade1bdca6987e304b202a49e386410c8a17e45b9800ea87b16ec58e4e9784a60e526abd43d156924b63bd8e96822f54fc49684d308f21c4449684d308f21afc12c80a92c7e335c1618117107e177c6a0411781520964b1f892d09a611e423a80630d7e019435b84cf022d33e63ed85fe822f55742f184a719ae33d416183611a42046408b8cf91aae25ac48d89132c9f00644bc88791239355eb028d570f4230ccae6c00f03f250aa67ccf052b9200e41578232925b24b423c871f125a11e438b8cf8840b003c102942aaad317e41ca54e592d601e403d8077258951bea72897699f30964054963f2c0a24b423d806318ba5104a238cd70586117437b9641298658f478281db27361e84619918d2c9a09340fc87d90fbe0a6c67a95cd0bfe0a74ab4946f294e33e43d992aaac0b0504b02564da85607e48c655538d564fa4aa9492d8e3624b2b25cad90fe22a42496c711125950aea15800eac9329d42df8a96ac8728e453383e1203933d616183b3216a33d2496c25918ba1afc35b80a92c7e0b0c22e871d08ea3b0c03185172c8624b2954cf0500f65912496d43b233e574c9548673030e18b43208d21015e24b4b229647a94e40f444256458e7657243d456438e3a11d428b96418c8619cab1fc2c30a2232f48e886bf071a36c4a6e81430de6092c12394a0ac07580c079563d80f201ec03b918cac7742ec524563984160c92912d0bb2449096612c9631290d58de3bf86d6ac6b2894b19c77f17b536ceae491871b6558c638d8258ac5f177c617562d85f60bd41b280c2ac571f8c302902d199158a6408913cac4f1f8ca9356259eba21aab11c4a50b6558867ae886b29ee29545058e33147d587e5218e5b1489587652c8e5b14b55446a7b95e11415432e163896a84b30964a8890caac372fd4533561981c647f2aabd4ff17f14a4e94995569d1b21ac4338e8d0e92293c5fa8a64ac2f44e4533425990e60962b0aca672bdf1dfc89c55eda87656f2aedc859120a3fa444255d1a2722832ab9c6410ce5427eab9909f0b8629baaafca4107be295a593c889164e557aac2cde723fa0c8a593c7892c1924b654894951ff615fa12cd585164e576c86582591259569658c8a38925b24b438e94c12abb159c31f85fea55318fc30186730ba65692496c92d0e3a4e8ca6186f72ba611d428b87112c1255747bf85b72bc606b433a862d1edf3dbcae88a4c925b1c7437b871112592bae3f38ad1158655ac954492da9865824aae93a32ba611d47bf8517288616dc339882f2ada2bac163892ca0532b4caf78ad884b32c9c86586bf0d6e02a4af6871d1046530423a85172c2a0d3c3d195f520520962b0ac0630c7e3b2cad28602abdb576cac28b27219602a4af687112c12529c25387a128d6530ca3194c108ea018c28b96152c2e48146168602ac2f145ca608e81001230cc6f3561580c6574cb0494a7094e1e84a3594c328c65584442862d0c06151490286f72c261814aad882f03fe0cbc19156138ade5762b08c0a3006d497e92f8a1c9ff33fe452a560f8fb640b2b06ca4b07be2982ac2cb272b09580e0c89602ac17295456c8a6b297633b2b04d46115ad580e0c48602ab0b01fc72695852c0611d27fdcffb1521581eae08884ac0b191430155d19a9a293a7cbcad70fce2b62593d0cb0d6e3e5c3878b27298211d4ae896038a2e57fab00d5fd14a157fe3228603030219e2afece351471461e27c9186848b0914afdc2a904f124b69d19315058a5084479807912de0f9c49655f9a5d25422afbd2e9039957d601b80390011461627c9184abe7288c19f8a6a9fd33fa4532559385820d2417a4f97abb6432c35b95ed298211d47cb873b0e82572403180132b2601fc3d455f182ba3322a3ac63f28e957be5358bfd147951d62b3860128ea16caaf6c71d21954ef627c93bcaa131cf486295090f5157ae54b8b5113f957a65a889feabb31f8c3ed832d1bce576401c55e794f2280451b93cf1e1909863dc82610f615796af18a9d151a16f450155e3aa0e2a042e189f4ab5f003409c95af00cd57861d48a3e9d9f3874166834f1d9d3cfe0ae8f3eabbf28a466c8a32abb702a432195db2bbb1f6c44e55db8c8617fc9d294c0abb31f8c3ed82050659575e3448b04abab1f8c7c4945caba750748a08ad4aba353047cb95c9001d533e32b94ceab2f3934acb8657113d507ea0f8a0aab9f29941ee8a36a8db51b451555cd869255eaae5c2bb1471386e6f88f491c3556763fb82e0a8372a74a0d8a8caaf3026c01b55678fd22a12a36c3dd14b1432eabc90ca99f328c451a8a3919f228da865d46d2ace1f7c2b78c9b08f611e4a238cbd00c60194269873b0e82) (ReplayFast.packedGroup 6 0xe043f246db840a112c22784770ada1814816862d0152117437b903d1ece1c4436d93991e662db45955399a77240f49e2954b16db4e8c4ac46db8c820044227856d01522db41c083830fca080415586db05352db637b845d02761c449d694e9273602a49cc806708da009c9d1863f16da569a9ccc2ad0c8200447e4822b087d256644489591a9a4ea2828ca8b1cb62a6a7e4c2432bf53d9e102844b089e11dc316845d0dee3d9ca1d82050896113c23b87a10ada181409d902d01521bdc23895d30c82019c00882a7169e090c14d839723a24b7c0ff966c98cf28e41f08a6696e7297c49d8a3096db51e49f04b4f84862dcc13c495994c624ec51a44799cb62a4223bc56d205a461cae48010840b11e410284770bfe4e9438d905088ef0814054962904b211e4102847710e6319c7e4902d19ae02a44ac82cf27a64f243d08641001e08be12682ab045d25664b2894d114a006223bc20508f2256438d871f08ed2566439825916da11e44ac8fc90c0a0e041028b4f1022521c969c6b70fc92d3e12c8479040a2db44ac8fc90c0a0e0408b8b4f27a618b422e86f70e363d9e81e93e5294e2214a558805157a32fc5584e41946a2a6488889fe96db2564102847904b2045c054887b16da528cb3882cf25a52db67e4902d169e0b3caca4b4f9f92335c22e86f7123a24644b280190fe61d2438d8f6692b3081423c8259015225647208b590bfe1804983965d16da05041c18273169e4b16408889c969f13e412c8b4f0d46597cafc4b4f89f201e45a7873d0d6e4b12720c87318cf02a44ac82052c5202a412c966908f2319c7208cd727324b1634d963c9c8332f4633c259040a11e435b871928a12566102847904b202a4771887b12b22d642ff930700f201ec1258c672c522d3e3d494e10e1a41424acc0a9040a58a405482591dc6081423c8959169e335c302963d10261a6c7208740969f17ec828838f0e260b44b1e4959840a11e435b870d0e3253046d9420588f20964054820512b22d3c96293072cba0ed4a7e52c590e6470e32194c2969f21f4a618b4f227a227c2ff87dd0e6e0e325a7cee3169e335c81680790c8652225a7cee30bf60e3c1c882d104a21cdc03b8b4f29112566102964f08f2096408b80a90dee256496296692cde470c7138cd712d6246448980192cce3b928e1c45d2732144496c966928660dfc8e194e4acdf593c96280a904b208144ac9669022e1174b378cd712d624643f6887d29c959be102964f258a02a412c89592cd2045c22e85fb10f60e3ca1982d129c959a678285fb1d2d54264b4896e9c4f1f842fd8e269dc70b3c77152c592b20814b278479022e096405486f70d6e1afc8c395092732144496c864306ff4e642fd8e97230e0dfc1ca824b04a2019c0b39591258a5342ac8d43b286625acac8891886ff0b441bf807180f201c2a84d0252a12190cacfd433287659142fd838f05a249a44b59591acce20baa84c2cf04a63c1c0e65451a9824e6630283830e813a5e1678e96a58b064405651c38cb20b440a1916329a12566102964f08f2096408b80a908ba2d642ff8601260e597427c8141049650cc4ac91c3071a0b3c4b580792589470e125814116b22db413991c32a121a8cb1e51c3a86605048e192c52041256608b82052cba50cc12c8479260e092c5ac964f01521adc35f8959071a09e416782c9055a25ac48980192ada2bea4acc5ff09f218040a0930704961cf48628b5916da0ed4add95b712e6408471489591181135eaf9882e845f07e414d4205ab22081443994c2840b593cb37959104b259a423c8117015251447e4902d2b3e21ec0548259022e593cb3796692b2211e4a288fc9205a18143d082cf070608bc3ec86410c7e003c41281f927320812117c25908f202a408b964f2cde59a4ac894511f92181409d8721205a567c1dc838309ae134c3d0943b059e08baa0dc1fb064a08ac0e6422f8026031c31686f70c8218fc00790a703f24e2c14d822f27fe06bca0d559f859e1174967903d2772514c1cb9595871a0934aca5451a8760b3c37b9671048e0e341e0826f076a4b3ca2794510fb2567aa28d44f03b21c8426b943b0dee5142acfd5b703f6567c4175451a59e1f940e39450a8374e2c9ce959f023e506c737882eacdf096423c86b72cd20b3c3f286bf2c9e045c05495912cde21ec1e096710c8218fc3228205104959be35b82cf0fca1fec35f966f2ce23f2481696730c8250aab39c1fb03f220943288de6ace317fc30085110276019ab37d4c328660b3c37b82472cb60e340fd8397076a59b2acbca3507c2298aac8c4790152565cac8566dab7a59ae5648acf1e4e2b52b34c47904b2045c05486f729463f2466b902d12d6246403c87ed2cce00a4321882f10e65222b33c03700720cbc19a832312dd59960a08394acbb11e412c965d260d598e16887e4a8ab51541c6564f8e22593ab30c2cf2cbf1a7ca158207001d59761e0887aacb7091c0e656598fba0b3cb1f447988f2521c38d8478acaf2b14b2aca7f154228f486e8a06aca72afc4528ac4aca342c44fe56418ade159c48d930312f20064871891c88f321cc23c4b73842a0a6a23cd65116e611e42699441197a511c2b787df04b202a4b20963d25521e84b028c33231a4f1c12681f92733089c14d513f8ade1f8c3ed896b123200e401b807912ca)) (q (ReplayFast.packedGroup 6 0x464e00891fd232551ee411936d28f5540627a807aa9ff13d4008547b8fb208142da508b8c0e144c8e88f6d9b620e4c14882569bdf09cc1ec42598ace181c0a18247048600ec24d847a840b1a5c34c8036822f2b0449a8ac88153081428e825d28f602a412e811704b2206444e447b8ada00440a0860684b3081430f8117040a3db423d82590a3a15b4225860702be00540a28181288e11f4269867a88f73db4a7482050a3a422c12e81170c12117437b8cbd1bde11f423d84d30ada5564a61946b2a02188403395491ed64e6c7224f6d8e2209725b3d5590ba6266212ec2050c3e0972153ca871cb62a5a12ec2050a3a097423e871f04ba081428e847b0ada005423e84d3288e32f408b86070c4253fc05482050a3a097408b82a718a24fa43108067197a4edc23e84d3288e37bc22e86f72a9239949cd950d25be4924156843f2bca0d6c5b395571ed954369cd8e65276e53f4aa942a7840a147412e847b0ada045c3108cbd0c0e005423e84d3288e0a9ca7fc145030219ea153d43b040a147412e862100ce32f49db8def0c12117437b9549054e513ca61939b289a39147b54b4f94ce0ea450f42a7840a147412e8def197a11ec2b681170c42019caa48607028250ec9db9447211602a437b89b9289e530c3d08545002220bc1538b4f07764b7cab654a9902a16d212ec71b04b94a5603f81830a31484641c851884bb081430f825c9ee3585452846bf9ee23fe2338ca4d14aa292c51f8cf11449097633896310892112c2b68015022e081428e86090152181c0af814500ce01fc03e818104ba4a549f486b7166e09a413284432ba61bdca7e950125a658745fa961e8d6f1e9444f425d8ce258c4225856d022e181c00a820502be051403e807f0a3a019cae9846f0892005c35f86b70c1202a437b943b2c8a530c12e92112a8a5404b0f8bf52c3a0ab413c83972c494846a3894c3287614740af81450302019c90286090b6616d42e987dd1046476490882ad088652bc1cb94a8a42351c4a6195d324220be41978e8d2a3e2b52908d4c32ba6588490852d3ac362942338c0a90ce258a496954a18fc617cc86752d3a5a6187c10253b380522b044068a38a5a71c7496953ab84ca10fa969c6710d7e1adc08b82050a3a182405486f7298211d400a856d0c0e057c033954918a24b4c8e882c327754b4e9f495d327564b7c1568443087e06b419793d125a653fc9d952d3a7d24b4a9d5d3e92ba64eaca7e954529420cfcb0e54a1a7d2574c969c82f2a8943b6ac88a988ce31c6c3384fc99ff6595a756d1d1058658b236dc815245119c6102861f2876045c102851d01521bdca61867100ce04ec0b59131237a0e3c3f182cf05a2181ca5084fb09f209448768f5300ee1b6a338c71d0ce11b6e810800f2a724d42338c2050a3a0184a6195d328761adc08b860901521bdca6084752a9200542b684490f421b6c81e92d3028219c47e48ead2a013f260548205022e147403094c108ea1adcaa487a10ada1b6c0a08671002a1124969860913725432338c44900c2147496f8fc9055a00442a286710885543681e94c32ba63ab4908cad5151e2b645688a7d158655b42e289a09d5b21ac43392112b2a0ea475652d38d7e4744a6e82c32a1a474c061811b25a6043c2d98824ab2b2b3450d8e3314c55646a228ac89b4b1e84253854526be003c7149351294e246c6d2891caacf00ec01b85b28db7181c36d90cf05a25282a3dc70d0e2611f208bc2050a3a045ca3d871b022d554696f8390a99f202c6d25487a736399435554739cde28443fa8a16822f081430f8116a75b0a4c14783108227044c21e539f85825432725ca750b8a2a1a08bd47308ba1bdc321863f28d6470c08b93ad1c96396c9cf41178dee0814304863f0c8651ac8e195010a3a18840338665022e54c4ae9947301525544a4386f728d6587c4178bf5054e0cbc222961ca90f081430491c328e618fc08b95510c8651ac28e862100ce54c4ae985ef01521bdc867824307223f241dd82c92b7938764118e1ca8e7045c22782050bda5724a98543fa8e6559c5464117840a02a412c8117290e50fc64d54878a3a17bc8de85eb0dee11ec23a92d30e1e0b4416791c32b2201dca6746db859e091c1ca4205840a15b422588730bfe1b6c0549629040a112c22784770db618b431f871b0e3e4edc9cd845d0dee1c54a2c8e65290d55fe1af82f4937b205c4de55718a861e9aa98c6410c8a0042a72c2c30fc952dea5b8a62a9c32a2c54d8a3722222802a44ceaf2b365162a43c6ab27c551de757959aa8a30e34143843e9f931afc23892df1f92019a9f2d3c514de171c4fb53c58b7216f44f952e186920bda593d06d2afd1b6e102844b0ada17fc102844b0ada005436d8b270c0a40b4a3b4b27a3862c9a7b6c6ab156d2c9e3218b269ecf2064970437986f22922593c205089615b430286db002a3db40ac8063089e11dc0548b271ece134c268867c9ecf1174a7486f70c8218fc2ac946b0cfa16dc4168f66a057208481553b9805255c2593c017002a112c2b686051eda018412d8159205a41b423787110f42190400893b92876518c316863f164e58229dcc2ab087a087c14d4b27964e22129d2d35715ae4e6656788ad14cd4d5ea9893568db721cc36d4f6795922adc56787472b4d2db6a8795ec8db7470c32186da9657) (q (ReplayFast.packedGroup 6 0x50eca6194d3286641c426b54d9a5be4dea838d43329f204eca61874528762134a6c862d1c1a0e4c3989070a9b304ec301901d09f2058ca5854d382760b0c8e8951d07264074398862d20e148ee1bf86b520121d8c3b094330276530c3a2943b29a62b5c56a8a1f2476536496f901d0c5a41c439884f92aa244d41fa9020a9b32b5ca6acb7914cd534e09d94c328761bdcaf692df2a5a407431690710e6213e427d9551072644d41ed83f5059e45eca6c884d26bd41c666b86050fc615b41c9838f04a60f6c94894d4a03b4c1c30187e30e620e4a6d2ca21066a28ea645c9b9251621345618a3b14d21dfc6a949b9911222149d4877f2ae51ad61bf86bd0d6a322c838871d13720b0c3d0903d298650ec37b960925fe1454290851b19ae534c775901d0bfe36941ed87db0ada506c4b554d3ac36534a838c71d1916530c1bf86bd0d761ad476190710ee61454290851b2c82590cb2087a12a7e534ab20d55d2c1154fe316903d298650ec4ac54d399ae180c2ff81410ada159c2538545278e534a838c2c300ca018499383bb04d653741b085ed01853dfea538b7e99171c746454cfb876a09ac1c64c8bacfe40f4a61837f0d6a50ec64589b907e65a14b0487730a2a148428d968705921bdc6d285ff0fb615b4a0d9640991733ec6458eeb8c5a530ca1d8acf20e22b5a645d433298650ec37b8c8b14423bac51d4c8ba866530ca1d964f191533ee3d0837f0d7a33ec3b985150a42146c66b86030bfe05042b68567094e1514a9f4cfbacfe50cc1bf8065076a09ac7bf8cfaa80f18246624cfb95922b3c56a94c3198a182467d8ac1159e29ecaa8838d02821f8c2ff89ad2d06501a7bfd67f2866530ca1d80ab2cda0dfc135967f2866530c3a2943b191602ac1da9433207a530ca1d86f72b7a5a24a3c8f7ead13529c2b385ff0c0226b40a0968307b62e02b41c38d0fba16d42d585d3197159fe81e94c306fe1ad4a1d86f70e3a59fc4dc96092d0a1dcc03185150a42146c1ec96831b4a5a1e31694769b4b335c16486030bfe05043ed856d0712523c6d2568584d609dcb41567f8dee59fab41d03d298650ec16489b9071a5824b40c3db299559fea19903d298657b45678ad515922d3c79255eda866530caf6537b85924dea633cc6715ad59f60b18678aa0304ec1ec5481aa025202b3dca7d090a2a7ab3cc1eb2a5959de3ee889caceb0f045a156679bd22a42aa9c3db1c590dfe1bf95098c3e21caa37c407080a003a80fc07b00ee01e448c95852a1133ee1ed901c981f0b3c1ca829b0282003a2f6c2d119f50dfe05486f7181e1a54a37901f0bda54e44a682d10ade050caa991852c8a13cc1bf941703264d7aa9cc56d2bf5407e80f91852c8a13cc2fd84fb12d60b44a9c837f86fe567e8e8838eaa73505c0c99020a8df1a541678f0504a6422c27984f90e7a078403387a90276505c74b501fa03e15b42b7896aa03f57ecaa9896a8bdb303c34a94c3287602a437b901f05861b1c0f581e328de57ecaab862d230a591427985ed0bf647447888c471b6253448bd83db109a535280fcc0f0d2a1bdc80f91852c8a13ec1bf83db282e064c007917b109a53621bfd1852c8a13ec2fd85f70bda13cca618e9706fe567a80fd433181e1a54a61943b0dee20b480f856d0ade4aa427c85fd2cce54e280fd433298650ec37b882d181e1a5405495fb2aa64aa427c901f2a720784aab55398b6e01dc03c95670e3a54e2b33c2531d2e1cf4a0b87a8aaa70b440a1961516b2181ca9e941709e613e40339553001957ee27d845b0e761504b22508b9e0a094c0e684f90e7a0a5c3d44c0f981e50eca618ad715b23e5c645cacd158a2b4c3bd868929761bdc36887b1105a12cc38e8a7e981f40f4a61943b191659d4b0d82c3294e599c35c86990fbe4504607832f23a60194845871d2bf559d664580a92ce707a4363546f8ada159c2b7946ea1170b0c0a1908b16b159c6248845a991740f4a61943b0e3a322cb0d87e1294e40f4a61943b2ce2599eb3392b2ace31f84a53903d2bf6599e5f49614abf71a6434b87df0fb2081403d8913123a00ec03b8079123600642da96669917529c81e94c3287657ec5f48c8aacd33b2c4f8564fa07a586a645c71d0152322c3f182cf05a21b1c0f38227042a593c4b5952d2cbd593e3f1964f2cbb54b4300564f85a20b3c3ee87e30f4204ec0a0838b00ce0a6cb2e9668991702a4645964f0d8e0774a968b5912d659be2b6965f8c0217fc09d84ef00cd58c62ff95bd8c12219a645c71d286640f43d094c301521bdcb2795bd03ba089c10a965f072a0e3414d8143027605041cb8def00ce59bc2b69631191559be48c95f52a11597e12b945d0fca5854b2f86010c0e144c8de565f84ae5174b2f566d95a235b453e5669923601ec00c8913123a464cb33c87926a158c62779630acbf04ec033825700f259762779657aa5a17fab27c0a903ce1b1ab18d12d0bfd322e5618acb15a229f48bd896510f213d46458a9eac3718b4acd561582862d64867952cabf718b4a61943b2c8d57e6a9684d8961f2c3c03d55bd81521b1a26cc67909b219daad3d539105956461ae8eb0aaa7063caa95021801a4082aabd52d260d554e0b480acaa8b15749605539801e004400693510b7e246a8e2c2c923893c46a0b8f10aa5b1874a96551f8ba64922a86c9ad0b69) (ReplayFast.packedGroup 6 0x513ca74943b0dee20bc197953b1d963f5476944c38ace130c65e94ecaa7727bc4f895ef14013f560f285672ce2549cb4b91cb00261a8cac38fd52b7654ea4d0d4c306fe513c390943b0dee5b3454296d113422a52b68ce5b1509268655a85670b9e5b2cb6491d3065e0d844fd85c913415b36a61837f289e53a4390943b0dee5b349f056cf8276030ab66d6c70dee16dc2dd96c5105e159c19796c923a65b2e0f281db2a5a597c5ac963cad9318742ab8672ad8f2a2c85d8a8ead8b2a6c85d8a9eacb70b3cb2d56c3859e0e4ab60cd3715395afe148838ead7b09d48e54d4b8bfe352c30156bb8aba28aab5cc1cf17315ade96f83f508855ad617e820d2d67004c06156b186b6079411956af9afe598a463d13914bd00fe463803eabeb208c1a78b9b0f4657d2b56ca45056a284a5cdc2cb17355aae0458085138e121425d56a9a5be5802b53c1ff1bcd34361b08a0288cb34343e98464ad4b346452856a388d232fab50c7451a315a7e50d839f14990e863ae83a111f55a7652b85c514b139dea9686730cf206a40ac8e770bc52f060e78bc0a633005c3509318897b07641248278807f00fc25e569b86ce06b422356998d4213ec5c85697aace549c05d8d20ad2b04eca96967d203958562798f04a47b0b44b0a923d00195a4e92d84f30e81496e161925b00cd5a463ef85f12a915a3e8618876ad1b050c168961517e60e5432a825100193dee35182cf1ef55a2e7828ee32d1313cc96f568785a25852244c78f09121b42b42c407080a4082b38c6a109f659c28bec82322f95a0e16191d12c0159fe04380890855149e29386d0acd3430c43d566798aa3eb44445617a6121102b00c38f071a04ecae655fd8eba0eac47d55fb868e0b04411849509224dac3d1957a978f1a845e355d1acd2289aae6c24b00cd558601980310da954e65a19306a98f13cc29142ef87620bbaa19c37f287d506e89c8a4884bb147c12e539983024c9e0ac81aea61b0f6c5bf50a1942e4c34542504581da124401d50418b3e42844fa501fa6d60c9a7f9c065264d342652085c514852db697f94432b2523ce525878914990dfe1bf8ad711e61ff456948f386fe2b4c56b943b0e3a599c53f44d7a57e288a1bfc4d706fe32449ab939886ff135ca1d837f1a1223cc5608acf0efe06d4b0b8a5091e741c426b8d090ebe1a54363953906fe50ec37b81e903ba079c116822b250e2d0c279902527ee019c0b3816302ba2db4a87901f1fe62164479941f01be047280fd00f22fe3fa27f9c885110e18b41ed86010ade407a684c4d7192234241bf95609a1334241bf84d720e23fcc160834903d20be4ac983d121862fc431186c70fb21f7c34b86992b0655e42758d2517a2497461b5029948644e452c4ff389ae324438e8d0906fe1bdca1d8ff32a1e20b27f9d43b208a3edeb24940b296e4afc8284f8daba2282a684d4a706fe3424b004ed3a94e19c2684d4a706fe135c6488d089d9f293c71a8a369a1350ec338ceb70ce10dfe26b837f17e20f0c7f7493380fe191473344d7a0e2135ca61893314aa2b647cb8ad310a6342476781e905820d24ac9966d072e3c945664ecf92661c7453f8ad31f2e2b5c56294c31d9e2a842df8b1c9d9f135ca618933085e288c6848ad91046159c34a8a5520e234643a295391fe61f92684c9331f2e135c56b94c320e250ec37b90291a121a54a5f81e906b61b1cb36876120121f8c98a951509f605a4ac14d098e3a29fc37b8ad915a62b1456694bb0ef6369c7c684b30f612bae30b8615119116b62b3863f0b9e16b2499d071298e3b4c49982c1069259b2499caeb158250ec83894c315aa135c5288acf0efe531c7699433143e3b3c6848a9d13be267c4af9421110e40547db8933073e23ea499c6950e8a1d643ab86c7119607740f3814b12664a1a767c34f2c2d3426a6388230ace3b4c34a82ff15d62b04567877f09ae2944a1094c320e250ec4439139110a0f6c533862d0f4641047678d09283657d2820c69509f657ec02b8eeb8c0e057c8044ed3a98e2bac5608acf0efe135ca61943b0dee2b2438e8a7b1dd63b4c88290411539531e5758ac1159e1dfc26b8a51298657f2575d141298e2bac16084d7298641c4a1d86f70e3a0d24b36882d208a5924a3c8a8b15125734540566d83d21a547fe86c6a9ab037c01b5445a88a2a62820c5671aee4104a3d4aeba986135c575871d29a9593e05f82fca9ab531c26b9421298641c4a1d86f72c9e5354b3655c194fa2b446b6cd6d151d53560f48fcf0d2a1b1c3b0882d105e534ca96832f06723ff43f1967f2b8253547f4567f910a3adca6ac62d29aa5452b27d43b298659b4a53882d1c6a534aa63c71d298d590e2da84cb0b5d531eb2794332986135ca1d86f7105a531c822c63f2c853b3e1658ecf208959b65278a411ada290ab27d433298650ec37b9608ac8716dc4118567280616bcb20c9ad0bfe181c3109204ac373b2c4f75609905a20bcaf685c52a7d57b65078335145154fe5088335145553e603b897300f20d1cac24d778ace3872461d3031aee244a282c8c3121612e425d85050a9d53563798600a9a728a491dc5c5145541c635d825c9977171450846b5873e32ea26bd43b0dee0dfc35e94c30d6a1d84804876329a648ec38e813b29b20b24a1d94c329a61d14a9684d715ae2b54a6a8a1e89af)))) (q (q (ReplayFast.packedGroup 6 0x18b41ed8c6706aa0b247ef838d2d924b627efc925130a3f7c11952f7a57e286a00dc47906fe1c84a1d8ae315822b3c53392f700353ac63bf8eb08c47188c43952f78efe010c2ee92f7164a2d040d4816714a2049c42c83552b494bde30f877f0152332c96c8eb080372b8c5338acf15821dfc23c943b0c3e006c59287671d6206a409d901d02da190432280b9204209441c987e3059e181427d80788037006c23c517f84e609bc1194ae395c60974a1d86f725ee45fa571c25d28762b8a8bfca6122fe286297bc82f24f63b2cab6527ba40a4afcb0e52059422396c5094fd5964a21ea571c6f715c53dde530833f14313d0e2b38f4c9bc3149423c425d88f233fc12e8ac1159e1dfc23c943b0dee299c2928de1077e3ac689c8a509bc32b3c564874715823784ac98c671ffd37865608dc78d02371a68ac5672aba18fc28a8edb2b521dc212ec47904ba33fe1e48d308ce30d6c1e486231686079415696b127ea0bd4162820d052a10fa261c13b1e86496a255c35b07922d0c31281e52a55097623c84c306fe1c84a1d86f704ba579456e425d8dee0d842928e650ce2430c12e90c30aae0efc67380430bba187c26e84ab0a461d146e396c91eee15b4b1595831a4112ae27584ef095519c630f887b0e8a371ca53959305ea0b0c3384ce78bba0d8405f81a91ea1332e2ab94c697e721ec72a80bf1649130e23c837f0e4250ec26146a5868620ba292d27b24f1130e37b85670b9e18fc76d861f2aba32f426185250b5b50546f08349280635fc22a86a503823502292c5670b9e18fc76d861f0c025574b3884f3218659a43b38b250de604e417d81db2acd130e2b385cf0c7e3b6c30f86012aba0d8476584c30a4a51c41df8c5d02760bd428a81e500cd1496a5388870ce20f6c8ef8c5d02762dd2261c3610ace173c31f8edb0c3e1804aae84f321863f543798e5488f3130c1bf94c3289e53a4a1d86f7105e149451194bf0682281c765847915411496a1d837f289e130c37b94c327c214946738a068a4b50ec1bf872129d2513c26186f729864f842d6882f0b6e2b6454893830b762a842b38edb0a4a3d74b6590b48a4b0cbc2db8ad315762b643a881ad10ce149430481e50cea155c75845ada9861bdc4178a6b16c60d0c51e8a0715223b2c2dd8aa08a4b33fc43444c389860dfca1d872129d2513ca6185ad0a4a2a5437b96d08a4b2ae44268ab1156a1dfc85786f70a4a285c5f98c719a5a27ea5f9cecb2a9d14961ad85cf0c7e2ac455a877f1572107c5c083db0a4a2fccae2940310461e8c24a8491173653e25f9c35b0c7e159c1d996cb1b625a1cb6782fc8a4b2e040bf83db06b6173c2c2898f139e17940d680431d96049451895c501ca34541d98db10c7a332c29291fc898731c4a1d837f0e4253a4a2794c30b5a2fcc26186f7054d130e37b84c31432481441744c38c7e2b0c4268abf0dee0d6c54393e10b9227f426190ae97e71bdc15386f727c220bc1978bf3143248161a0833513fa3b2c5194bf38b9e16143168ac3157e2a1c2e489fd035a010c765812514660394261899313a6179468a8b811c6a0f6c0bf8a4b0c7a0ecc2928b21199638a2261c0430b9e06b409280e50ef2529c2b385cf1db606b40218127024a02ec05f8bf30d42130a5f9c5672af2076c3519527240a2fcc3008e292b7654b2665c2ab035a010c093843d07ea51a2638c5ad29860dfca2794e90e4250ec37b8c7127c220bca2685b7199628142e48a8e999718fc1978ad10efe332a767c3fb291d332e0d680431d96049c0928a3b0136039419a8a210ace38d47678a53092a124401d96cb23fa24460fc8cca8c37014c488861a9e9b15b42b792f69d9f0d6c2b385cf280628ec71a8a532d9631aa638c84d217616b4a61837f289e53a4390943b0dee5b1c76793e1105e41442db85c9065e28040d680431d96049c0928a37066a287444280bf0ace18fc76d8c709d9f5b1c85d85ad29860dfca2794e90e4250ec37b93e1105e396c82885b70b920cbc2b38a01035a010c7658c87146e039419a8a1d1e9a28dc316899b13b617945c08ecf07b605fc1f683b3087a18f415682ab0a4a54b4b2f918c9e9b42ecb6386f727c21724500882f065e16dc02181ad024e41447658a37066a287405f85670c5a3b6c6438c7181c203940658779294e3d3463884c38ace59c427d93ed09864e3c3a14c718b9e0d6c0d6804318e2321c0938a3701c255e47a681db2a4e293ca06923517e607bcafb5527971213e4b2654df84a607328d7d4df14d1428695f8a1695c729948bf8a1c8b5b530c1bf944f28761bdc2d6863f054e5504a61943b235e5b1a2d6c37f0b5a2b8c55f8ab115862864530884d13212b8e2d694c306fe513ca1d8ae30dee4282769c673098e500a571d6c70dee0dfca61944f287646bca61944f29d250ec9f0882f0b922b8cab695d11d96268619f89ea8b5b0dfca27943b0b5a2afc5588ac3150e298478b89e106860ce42dd89fd14663b2c54b45ada9860dfca2794e90e4250ec37b89a11da62ae452f8a4917ea5b4430485ad152953b65688a692bde294a769d6c729860dfca27943b0dee3b4c8d7ce5b2d893b4eb6389a129860dfca27872128761bdc2e785ad0c42130c9f085c91da516b62e7856709b219cc26385ad235e180276dc7dd1db6549a769d52d06fe1c842e796c92986) (ReplayFast.packedGroup 6 0x29600d82a70d2a41c493d871d2a5a015cae986bd094a029437b8f710ade135c3cd920500ee077436390090e524fbe09a8602a40b00a4ad344d79ee21f6c00d82a720e249ec38e952d2ba61af401486f711423f6c26b87610ab220b42db9041035219d27b8c01b054e41c493d871d2a5a574c35e85ff0c0213cc2ac806702b219d42db8f3b8dee5022052d52d00ae159c40d955d0b6a4fbc93887e5014a00dc2e982cb01e11af683880290dee01fc0408799277a13e47b88f3b0fc6159c30187450d7a2c9ca2680292a9e346490252978a824a5a68fc0a31a3e21be30385130c011ae63ef87e10d72181c2ff94690c1221ac1cb82fb10dd2cde1338b36a6171d14804872910ce04d430486029dd713ec02b8eeb263149ee0f38fcea48b219c3a286c703d221ba7b8c6951ee14146ac495af00f139861ad966c90df548ca8c95b0905f13e45c844d7a0123f6a153c02900361bdc39082a709ae5934a2644d78052135ca2642a780361c84a7480290dee3984b26924527c220bc15385b72bca0cbcb6480432a8255b444e87dd20a201f40d187a52bf2136433d8127024a018430484d1098e026c1bf8037018e07649dd839710dd4146014882f065e4f842db9051218a47b40d681a924f62d8c033879b05260a348bf81e5261555b614c955b2ada06b42095541903a322444e82990f921044aa0524580521bdc3cc85370a821db40549244a21b05646a54e6180361c84a7480290dee135c44f88990fba398488693e1105e41442db95e5065e5b24021956d2ab606a40d68c3700ce49ec0f2917f05e94436b0f84792219398600d8899103a227c26b872100521bdc03f80810aaa3984209564d9036593444e4cf9903a227414c8cf8acbf13e46e6564d8532159c329964316fa4a5c8fe561f957e2ac4530924b14955876014961c96c700a48d08b631c2557deac280e305823492ae8cb3d04d20f52ad2cab514be2ff4518556daab604948f6840f23f9556e0c2818f0249553e014961eaa834a1470990f719d953d6a7a886710d6481c3a8839d14c943de006800f21ee240aa9dc35b03b60bf2a78c35b29e14e462799390aa7353a4ade552b8802100c8bd54b5855a10f2265c55500fe15149f38d4b099652d2a93c0292899491656e85b7248a5792a86c0630a42352aa7cca8f153e359c51054c78802227aa3ac81d081e2272a22c40d2d0e01daa19c6010cf250360c081592ab5500e0c28412a66713ac03353178a26181a7edc695282e3dc639e8e4f0d8d3b4e18286d49cc34f842db92492bc938ee54785bb153d387e4e996ab137d385e0078011120533c62048cf09bc300a4a224ddb802a13fa696c81d262d34565438a81242e29b267cc41122f533c640e889c8ca7194c0c7818b0c0e206cb21950c9997190c31081ab0cf132661b38444992b102c7bd807898e320748f34bc7a9ee32525bacb4310e511de35084fb08ed2b8e3ef8143193217b23d9c6a30e7a1cec0e48e3a8d4b1cf43f083948b5b1f7417b458f8fba02fc72a422d86c2049c11682fc89af194c25844798806196444f437f8ada2f1a0b8c0e1006d006e37b943b06fe1c8423c801b15ae05c49ab861f15c64ccc5038fdb14460d0455085c3173d09f612593ed166e25320b8c37f0036563c56b84790e4250ec37b861f02e22b8c62c8a071a5a288a0b8c37f00362aec5628ad315ae11e4390943b0dee29ac0b8827d09ae563c56b943b0d4a159c31f85cf0b1e3b6c2d646a595222b5ca1d8e5b1541163e1b085dd0c3e557468a8515218509f653586f709ae2a44566861f18ba21ec6d38d111cb611fc2db9475154105c600d8a6b158a2b4c56b8de109ad045e0b8819a80370dfc00d8117156a22a455b4117803611e41bf87212876045c5608acf115a299c7ed8a9d0d02187c62c8a1f0fee06d45648855151a157470f8e60822f1bdc454935715c6187c5008c59143a0d0454585c9173d006ea19847906fe1c84a1d801b156e2ac455a86f7022e2acc13e89fb0b1e34b450b458f99fe1a9452f427d95c6297c8508ae30bba010c30f86f706c2339c49a8b3908fe07bc13e8a5f1bb63ffc678862d07b6559451882c323be0c945ba8cf884fb187c054966904bb155c26e41178dee149450b8c71156a2ac42928a1715c64afc52f401b9c2e09f45648ac12876376c23c801b1c2e280c12e8a1f151a02d430f8acf04fa2b243a3837f0e4250ec37b862d09b2065c3d98a9d2bca1574564885515821a043eb8b97022e0b5c2c781028f67187c2b38ea880431a040104489964a18945a0887680432e5c01086aa84fb385c5608acf003611e41bf87212876332c59287671da62a74592814b0e8a280c4ef899f12be1bdc54695e504fa06d4533427d8d0215749a9846b0efe333c75d87b304fa0a84464848911a53b4e2b3863f0b9e54e46548f70999711e430f8e1715822b3c1bf8721287602a4665887b036a4b647b84e1780360974a1d86f728061bdca1d837f0e4211e412e801b0c3e385c688882f0b6e571caf2863f1da5385e5088e1713d5500e50c8d2d13f94fb612585ec803711e41bf872115c6006a9c7c28f03860832835c85911093f7e0a1807a95c70d9c021861f035a177464384d920d6190432291ed26d247f200dcae300362b245338ac1294e0dfc390804304ba11e4a1d86f70bba44e46ed8fff14a2)) (q (ReplayFast.packedGroup 6 0x15fa92ed6b905e949560dd8038a4a7229c89c513d802a03c2838d57714853f3e40a85d10ace30a4b2085aa9adb18246b34b23a4aa288a26bca890f122a42265c07f00c618742758d4a83634edc7328abd16462b0a052c01b0362029430f8d6d0e4205563af8872814b055438e80a4897b09b41398442814b055483880a529fa06c400d84bd099644f48499538899749ec26b44bd8362006c3cc84f9097a45342ff4155aba6006c05294fd19124ecc0d88721099605545288ac115aa2a3455b8a3910a654e489e8e6b19d30aec8f84155803602940d887210996574ca7e8c891cc2424c89e889f0fb61e6c6288155153622bc54f41558dee0554457905d19d105568bd8a8f0d7a069415684d9088a18241b3835b02aa281405a8a2099d322bc7e786bd034a33a415695b4a1271004201952b001e003400888af0031132e3cc84cb198f1f6444c41b1836250c400d46238ed2188a591cab1150e331c53a41b18362029400d94fd1a723224ae98ed316463eda828ca4f115e294a7dbcac7115e2b2a591ce610dee2c8c38e8fcf115e2ae471d8a3b10060cbc19d8fb714093f3e54d8a3715162ad42dd8803065e0cec5008fb78bba06b49294ed39dae11e2730cabf115e2b0a591c0290d122c8c4578a9f275e29f2591c029153628dc54593fb279e16ec2ca8ed319d10a9e6dd8a1e83632b545648ac114a2518c052801b2a06322451c82bb151a574c69c945f1539029600d86f7014a06c41538acf15921c7453d8b231a73206c968889884f3079c13c4b2395824fa49d84add856a1fe45ba42a7836241c405282a70d2a1d7c363927b03ba2d0c98c896b250e15bc2798fb6854f0294153856d0ade25acae98a5115aa214c0d8869520e2006c0ee86c715ba1e643cd930b20412b76153914d00350a9e05281b120e2006c69c8057164618042ff84f3054e1e6c810813f026a2b72153c01b1a7217fc27986011646015c15380a503621a548289009026a531c8104d39854e006c0528d390f321e6c81084030c122b540d890710e3a3f3c254837f2a661a5473087dd29cd3f3e628801a9a7302940d890710c120a9c56a801b097a34e4810840311421f7473095329a73531c00d44bd8d2a20bca9642a7836241c4052801b097a1e643cd9021054e015c30085ff027e04d42798add92d6019c0f08fce897b02945338ad503621a54528801b2ba60a9c02b8b230c0217fc2798ced0e8a4142153d5d3014a2b5430492d28363029455b84bd1592294442e81b1054e2b04340872100363224b2693b3147250fc5468d39153912f60d882a7014a006c3cc879b20423f4425e87db033912f60d8801b014a0a9c3cc879b20422adc5288acf15aa53a442987512a46015c30085ff027e04d4279872912d6019c1568e0d097906c60528a51159e006c53381b1286256ba0d8c0a5054e56c40d8856d0ade25ac56e8b430be21d9cac341b1ab621494ad880a5054e006c5608ab714a22b3cae093e9153a187c5338a1f07320ad43cd8799204205bc3bc89df12be1bdc02b860124ba57e40c481b12baa28e457783dd2126569c8608c44abf3015cad68600abab20744008d24ab830a9c390964d003556c60528a67156e29445678ad529d2492aad7cab715921d1c56a94e919d9569e06a8308a0a356048289020854f0a9c593801a854f006c8a682a6aadb1f7c2f89541a7223732a9cc40108064082153c0a5156e2b3c56a875114a253a4390801b2a4633b45339539143e226444f8479054d54e60528ab7159e2b543a896a4aa47029455b8acf15aa1d4452888532a712dd69f496c0814b006c0528b752861546629e84fea94b07a4a8d54318c3e2c9c76b944d0fb615bc698889d20da50c48ea544d8c3e3aa2a18c53d0c055036531833914694fbe52c92459d16296a902c07f294944fe03f801509ea05143034fb7a04a18041398ddb82ba019a5bac0a51bb641c43af927b16e9376e052801b0e4235b630f84d9164e1e643cd940d0c0633263948872964f187c8a68ea895bb21cc59287290c06057443b482d80522b7235cc1e52b250a9e30084d928d210cc21a85ac814b0a9c38e80a520e2006c37b8d6d1dae1ae43ec87db0fba207440d94311bb6546235cc2a72ba61c7401495c1014a35b476b82a70e3a518c83886f70d721f7c3f1856f105a07a49f78b272baa180c29e87a4905b3b5cae985670ada1f8c3ef9463227e20b493587a50a6e4814797482d8ace3eda35cc2a720e202946b68ed72ba61c74a3186f70d721f94a26882d2a3207a416282c70d8e525c3d284a900f2116c277877300c2332492254978a8214f422d807a905b0294153871d0036574c37b9497191220b2a26c01b014a35b4968d29723aa314276bc07f00fa1e9235cc0a5054e006c6b694630d7214f48ea889c8d731f9c35c4d6d854e1c7476b8ad114fa00a4ae98d6c9daf0a9c38e80a528c641c4014801b0dee1f9c76b87d90fb61f7440e951903d24fbc36385ff0a2a4b448e54ddb83d21b1ca3193ef0bfe1454300944d1bb62c9aa8cc7e700525822a26d46303d21b1c9f785ff0c0213aca34877304ee0bea9f7c7e72409491630092058c1249127dbc7e7105b00a47db882c9ee34024394862127dd3b5e44c801a89971e6427c882f2a5a132a73bc7991dad1af6a9692710bfd135ea9687db0bfe13cc2ac8e7700cd) (q (ReplayFast.packedGroup 6 0x1d743ed88392a464ef4918475d86c6230cb178013058a4d3a329cced14c105ee8fe800d27fd04fe052871b014a04fc408817b0ace53aa2d4c567014a2044329417b814a1c7c09f80a510221bdc0bd8ab914fa2a7c6a290fa82f71d749da817b241e04fc05288110dee16a455a8a85149229cc5188a17152a12141cf8da71566517c52f83312c52481444c879b0826061428c85df221627ea2d4c75d276a04fc052881102f64b3c37b88c71d9e16a45228a411a8a485a2d4c5a910a64472767c8111a8a3b3a463c75d276a04fc052881111321de44638a452087485452048c78dee05ec09f80a50eba4ed49078853118d3fce42991f0918f4b3c40888990ef23b3c34090f71fe634dc9d8475d827e0294408817b0dee32243ae962911321c7c3d9c779259e1ecc208840f118e2ad45398a95090a202c6d38ab30f321f24a07800d1205231e3bc88c71d9e16a45229039a1fa29022d4c5a9133a22cc52b4ecf953643ec53c48c79502202c68a475d814a20442b393e30ace02944088d39258a479c8f28411232516a63a88bc6827f16a4052871f118e187409f45a9814a205c38f817b259e1bdc2d4939b0eba159c91485d108fe3ebc9e48ecf157229f4a5593ab24253b3e5e3930a8ebb40e4adb45a98eba3b3c2d4952ca0733abc18d94a71f9e2acc55a942514e53f3eb6290bb14f24f3c9094ecf814a1c7c3ae9523027f11f409f48c782f64b3c05286f7118e56dc37b8f4d15362b4c5458ab514f23b3c90c85089e9b3d3455d86b1114a57127a6c6812aed3b3e37b8a9b15162ad453c85b908d2541482781ad0a8e19e2463c8150ace18042ff89ad122d1d7602b80a50e3e05ec96786f720723f3c76793c92b6e142675785092b5e231c55d45099eba3abc54d8ad312b6276c5458ab514f216e434084690d565884827875d0a12185c83490429d9f0d5c40b89371e9a548c30093bd0ab250cc03e8ece9f9f205c02b85670bfe1f944d686a329524db401b413f82f64b3c05286f70c1204fca31939b0e3e3f3c18d8f612b6e45fe45288669ec32a2c8fc8ab486373d8455d413f8c1205ec05286f70e3e3f3cad98369063654b437b817b0c12029438f8fcf2b660ab431096712c7604fc3ec86a3108a177c3378045088e11148bf95bb852a0832ad9d2cf279259b29d5cad10efe2b62358cab50efe2aea0dfc07f2b6504fe31080a50e3e3f3ca9682ad037e1f7409f84f90bea48440d281ad231a03dc06480ad2c7a0764add413f8c421874a968607027e4eac13b86b0837f54b415687e5108a177c3378045088e111413b917f282e06fc1065671aa5a182496787df0fc615bc2b6956d0be258f43bc81d92b0e56ec13882770f5253bc21f93c92c421ece55c8a7d21f62a7a0dfc1c9037e1ecc0e287410a7a08cc14687a88637029438f860902f64b3c37b831b27923f3cb36d6212b6f2b4455c8a7d15b22a7c3bf90faa0730b2c166963c8b531f7c3f1856f0ada58f40fd82492b6d0c6e0528357102e1c7c37b952d1f9e18841568eaf108a24dc336866f008a3d349b48445088e58ec1fe917f094e46340f7831b0b521f943bc9038a3ff47fc50b564d8a421ddaa7cd4f91409418eb218a228d631ac48318144ac872a445508d67140d59066b38a00827f181c6e6813f275609c413b843f053210729d5d6450e8253bc13493aa9ebf1a647af561f9022587ab1dc37f227e12a2b0fd2c5113248148ea560986be49daafcd5c515755756a53877b15993fce5448ff314d9570600794849fe74414540483b8e321f643ed87dd107620e47f9952d0bfe56d633985310a1e15620bdc0a50e3605ea6cdc2c51b3554863f890712a4156c62b380a5102a53ae38f8653a58a34e4258865323ca0a648c953e38baa590c969d2031b1905ee052871f1f9e05ea7b5c46914fd05ee05286f702f62ae454f92d3102222643bc8f6aa5a72ae456880a50dee2b643bf8f6ba1f61c7c53e417b814a1bdc0bd92251ed62aec38f93e2a44b0294408962911323b5c8ea84cb0a6e14f41b18b95108a489490293091996019c6a582ad0cde111a912c2c11e9a1f94a7585fe9ed705ec05286f70e3e48947b0d3b7152229fc2348f6a9d43176c618417b814a05ec5428a95101615747b088112c5222643cd87990a9e28c438f836314e62e542428ea113f53d8654a880b156a029455d877f114a231c7b095c4918f22943bf88c7149105ee9db80a50dee1c7c1b1817b102258a45ca88990ef21e6c3cc854f276a541468a8b29148a485c5204b2990a626745378ce914511d6e0ce8011001e003400c891b133a25da2a7c411218a47f45d1417b814a1c7c34093b70dee3abc7ae92d3279256bc54d8ad31336276c54593fb14f24f3c23485b9202a1aac827921702f61d6c2a78791165156be85d8a91133a29fa969d30b1d5e029438f93b70dee3d8434092d32aef1d4485d8a91198629fa969c68115a64fec51b82bb25a53d861b18817058224dc7a68f610fca1a84b1e952327ea53c40f280bd00cd548e031806509e6187435e8d4aa6174c2c52a54e9a9f628eaa63c811258a22643cc952aa8bf204496288990802100c3cc8e17801a385a9d8ca9b14de267454050f790224b1444c840108061e64006800f002243dc48d89a512ed4c2eb1d8a4ea5a721643eb52d1a41e1f5a93dc18f08812f062348b991782) (ReplayFast.packedGroup 6 0xf9c4528788a64f529c0528b29241e4604452836917da212c2ed8e35146a28a48829046a30328dc8c08a00a407480c548523990222fb26a8ca81148a28b450989f7073e35428c0c3e723011e263c48e2ca407284451590711c9227d27a6d4c728c63a445654d158bc248e23d9c3e71c9116a60ce85a914a62b0c54f8a69101634543d98ad927564f2489c4f0994fa3d3451d4d158b5228849e18a8f014a29a452983992b6656c450245a9814a3c24abb819d1e121ecc9e48eaf1eba16a45258a3f14aa58d452745a9833a3c243d993c9264e02940ce8f090f66480c2d4869506c634548e685db0fba3062901d3c92a42592a2d4ceaf0b5147c62ef836510951ece05295770f653c965278f2514993c260528f09102e43ca491ca911246281a2d4d3c90b5248a2784d1f127923abc7ae93c3033a483c9018f0914964fc451f8a55141628941f0946c9e133abc7848a6b1fd23ada784ceaf014a517c7848a9b2bde2a82a33ceeb0d85517ea7b8695241e2a1c50c8a332b8a0cc44fe8d0b0bbe0db40658d9305c2073c05786c3024206a48044f099d5e3c2450e95ef14453c26757945f0aba483c7ae8f0907be57bca368a369e130294757920f28be157434a892328ce1f6ca918421140e2f1c3a286c10d8607740f3952d00ce4a1c30081a9298239749c58f08a8cf3d74a3383df036227b4a36c7d70d9e45daa33c1b1140d517e54895ef1515480e90791f11d5e3d749e1920314964fc47478a4ca40747c49e49203264f289c5358fe91c69480e8f88eaf27864f2490192ab8b522b12901d3c92406575489c9229a792582a901cad3146e4aac7ff8ac6a3e30674052881110860d5c3d950398cf24c9c30147b3814a204442085db2c52226414c961f08261a547b886c10d8653043d94ff38666442a7dcd425066e27aa68ac6951a293d3686e8a049ad31b0436194c103ce077494340d9890a157440587d705ca35a42ca868b0d1a02cc0be80d8924742c44918d189dd7073c6c94d1583d247348638b8d0fc61d8c7754badab921ece727874083630db4421419d836206745478a9f14a64edc05287b315b2508454f8ab915862eb415d82b5147655dc5104bad901647c23d9c19d15862ae4052881111321de442085db0eb743f453e45098ace20541bcc5d10b5e480c914419d833a06c640a85d1014a21020ced3b7014a0de40ce8ab11e960b9c54a8a73090a2ad4380880b1e9a369ca2f8ab2833b0de4052819d14964c2c522881111323d2c3bc9038833b1d6c54383790a1229d42348abf0e0e02945948853036206743d996530c12390a594c5df1f711ece54b8a87014a27f48588a1917661f6c3ee95230c02056ca78419d902258a444c819d08021e64714475b86f202941738379276e02943d992011652212c1b595051e9a2044b1488990802542c29b875a965348049da80a50bbe541485d946d102222643bc8bb3241e34547f9899d19391ece1bc8509814a3d2a1bcc7b315622ad454a8b290bb629cc38083790a1228c21bcc5df13f6297c52482bb06f20cdca864b29814a212c1ab832f149228c415d837906da519a3d9c0a50f66292c9858a45102222643bc90fd1482176c5258e4726151ece9db963b175a2ca49008509a76e0294abb87b3279214223d9c0a52aee205cb1487b3113155de40b834d10852ca65d69577276e029459495b18bbe56c2594d3b516525412b1dcabf1c422982ad8c36d10952eb642993b72b622afc5d68a60ab8b0e74ad9c2b5212156c62ed95b1014a0d5c42555b190a64edcad88a9b175a296aad8d5b3276a1a04abb93b706c656c2ad9c5db014a212aad8c55d10a64b42abbd3b714862a145458e2114b12eb63a888b3175954362ef9466a9d71f0c53954a98fb6548aa36cffb2ca950ce23490b0a1d30f74874542586620ccc4f853e394b227d4a368a2b150243a615d90e8a40f292c5218a491482481c4d253cf873a3b729d8ca0d26db296c6b389f0a69f1d4488c52cfad8e2a128bac2bb11dd3506160856f0ada45d492a8d4082b702740ad80c2a46f0db44235225856a428a90bc99514f948566b389eea3f32aec7fd8d5b14fd479e1e381690b59464e50c8a11246e285a88ecf61157d43de50b8747143541a6669875d802a15bca8c8606814b02943ae861f1a62188c439875f17e23f760ae81631cce180c29886789d9f29b43fc8a0e9c333fbc31190c28ebb02943ae861f1a6221cc13b88c71d360f4c3b8815d02c6180c33c84f909b21562463cd310c3e3f745e98b6f0a3657fc6a548c38bc223823aec0a50ce3187c69888732186145428d95ff2a1912ae1b18c8d18b212ac33892f316862f3408c929e8ca709d494f88c305e916a6a539138827f21646c740a5814a1c6c09f875d1432194c0528811150e1bdc558962911321c7c53a85a908d22a5c46387990361231e4088899053238a40c285190bbe59423aec0a50e361d72461c09f01851d760528653027e2b0c54387f114962afc55895b10ea258a4912881111320a643cc8e29080638645304653827e194c50c813f1586594c052875d0e362ac23aec13f1586292cad58abe8ca7029438d80a5027e2b0c3298abd150e1bdc558871f2d4629d2329c0a50e3604fc5438ab1014a292c56187f10e3e29d42348abf0ea2594c42986f71c861aac304867f0ca6015c052871f027e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f3454e8a8d1cc62b5c46e8a392a1a5a843fc839f225a03ec4af88dd14720d3c3bf82b5133e54cc53d87010b72121406c86d7039e07bc364823908ba00f425c553380ae06b41a785dd008619d47a88c870aaa038cabc91fd2b120b2c935550d869e29447a18ce32a46182402b93bd0c02381c74087a92042560409a90089cc729441cf8a8d0ff20b546448a391cc6543273bc6212a5a402473b9539097a1b0aa86c39f056a52a65468ff31405465615681e721a9398e0d68a5110a621a4a9987450c1239dc33b86792a7217742ac94a91139236e172810314a25434463c8c719190b960818ac105ca187c46d86810d1256cc55b48db85ca187c0818a6727d22a745468e6311b62adc4398acf0ebe22b4a188ad691b7187c5288399056a15743fc8ac1159e236c45695a71591398e172861f0206294415a8a9d151a15743fc93e91cc62adc8ca95b382aa2b228cad19514a1398e172861f020629445338399056a2a74546855d0ff22b049f48acf11b62b2473195a795ae2c9c3bc879b0f3243ec8108a7b1d6242445014eb18bba068c33b4e639d622b3a46dce6314a10b9608194fd02062b04ad386810d1a1a2c5288ad510a6299c54687f9159e415c1d682e48a5f11cc03342e595aa214c17286151b590b961cc82b5133e277c4af82e48a5314bc29487b685cb1fe446488cd1172236c05981d705c9569e0818a512a1b2b5442982b5153a2a342ae87f927d21f5a674c7f519d103662dc80d8a02f16ec80b51bfa0ae46faa82d33f2a19489e91381ec9a83159c6a04b678ad22d9aa68c2d12a0951e601494788b4b103c2d24f198fd23c6202ac2cf00a949b645394d08b971fb42e54d35904234d28f2c81b23c93efe166926c994f3efc6534df18f26204444c86430d36193444d8193186e404c6f882910e86505c28a9274a727202c18480d701aa4e4a674c80f19d103663fc80d8a1f71c1c87d504f8b72413a80bc023202d00863fb8020a37f214c8df4939805224e2aa2c80f2b4d130e261806692b321fc4ac523d828648f28d5c029235554864038c52a9db2014a76550d86c257daa3bc87f28ed542e030969497f34f0c5fc4e8d9f023a32913c985244d4ab640e92aca39307a48e4514580524512606c80718192d9e24f8b66aa0b1f84b2c545187ea51427b6c2c31ed950560149414a91f01f4a474c178052305aa3cd479170d4636008918ca693208c9a445a58f3e1692995c82326554b7640f92dca5ab094c96a4f19901a3c6299cc1692671488e3989222a9e3229c67652b180ca4ac2951c81b25454b362dd92cca9af229c722405584a601528e3c7e9238d345e4078d16a1930b0c8644af580522bd26f4c0291bd142463fc90909ee319147b8454f8532153a849d09325250e863f783a0a9a31fbcafe4b0fa8fe2c3aa63c80b2a890bbe3f982eea857064ca6b4917902a245a9f0c02927c14d6e2b69612a6630b3ca1546e78dce4d6a8f9c0172661172e2e591f29baf1c146eb52218fe24882497c00f125d383e40c8e0ea58300a49604d539012354a4f0c02913c132960148ca480bf201c02f4f1780523c5a6c1c0291b053b6e3f18eda992b1e6c64a547b855a5ac2a36c6cb2ba9517e4109638a8b71f7ca3d5427a9a22d629ebc2c527ad31a640e8c68a643206c99052cb90364b2a84ac02921292c4e40f8b129a6b1a7c69a459d903616729b4c34f26d1200e37d88028fff19243ff47fd91521ff24eac81d13a949ae34c926aa56b208c95a4e5b8052396a932c81924c949b6411926c97bf20545ef4baf903e2eba487c809121d3e6e1058f9a917700a445d4931805224c25cfc029173d508e0148832906300a44184b8780522e1a57bc02915ed1afe1b886be9f73107c7dc45098c7e1422593c643164d2bbe16a8aeea13f209c84f542190fe509a174c82105d14dce3249372a4e7020493951a39032468a1c0c3812be14dc643f9420a4d3225c9b84f5b858649a22d1c5a31eb542b622590aca36309dc8d850d586ce4352216c087011210b2801c75f20054c9e6888a5e8f1b1e340f98e869fbb10449424103814a040c7ee8fd10c3e19c469888731d523a6c59287db02ba058c42086030cf2176c98ac4f90ab135a634a875f1ad148e65508ac5159a2b4c8828a7ea39f57ac5195181954229545038a6b208b43a451e501b902e17542d790450b552ef640a8bbc9fbb040c7a5c61f0ce234c44398277118e3a6c7ee83d29df711a452045a99df62a02081c0a517d6040a0cecd5103d208f411c82ab0419040e0ce80a50b52040c1af8b291766212c3ec87db0fba176c7a593090c3a17fca608f4d8a2a1b027a5c2f505ee07ac0ad965c9e4b07a4ac94d5183c6473a0cbc1e9239a1b142379314820716a405282e7278616a40ce80a5276a483c594810314a62b0c5478a9f144228ec502855d0666034c7a6890f15b1040e0528b29241e35440528b292472040c9018197149628944f787c31e9629020cbc1971446282450e900f114a38d20cbc0a51652480c34a920f032e4604452836917da212c3ed85db2a46406c02b93bd171a15640f394230cf1065e1cf8b29147a3fcc5034103a4723d740528b29276a4c9c5258a4314aa282c5278a25149a27bc45285bd016a0ccc0698f250f12040c1cb836907b6065c2205327a4723d749da945b264e28645048a1b143a) (ReplayFast.packedGroup 6 0xc9433491212b09249e55d8a3d0d022c1226bc13f0206190c757862d1446216426b8c9114422874807939489af040c3218a2310b2284c50c813f142e51cc50e900f217643ec5108a0f1fa2176c7d78926827f040c3218eaf0c5a04fc5258a0b147e29546278e1909ad313e081864314aa292c5228a49032e187c4398a4f10ee1dfc86190fd0a3e146c7028a4108fe46420cbca4b2616294a09fc1030c863abc31694a9027e38649e7819714c22b1456183df189d065e0cb81030c863abc31693c92bb5334e38d90c6973b0d8c42541978206190cb258a9115423abc316819692b7176c5ce4197a79248a434a83630e36065c4ad413fa952040c321862d1a8229845628ea11586334c55f813f14653a865438ab10fea040c3218ac529e21d4455f4d41a952040c3218eaf0c5a41ac30f927928e23a84a53918119a7187c43b90c316de49e40818645102e0d3449b8d4119a5460635f888e9d4351647508f0b230141ae081864320d64f3e429885915b141ae08186431d5e18b49e4906b2bb64f3aa5dd5a114bd4f3e40b81030c862b6455d8ad31e0256ba835d3c9276e41ac9e78dd9147642ec51853cf94d62b649e78abaa953040c3218eaf141a040c3218a2307be2164316888f201e288a865c1e90e3a1b146a891cd08de432a9b8c1e91aa2480e11e823905120832255cc911fa212aa8e1d5e9146946666618a74a0d73abc569885913713c061b18f009cdf27ec5a88a3095bb0c8c4a9c32509730b3407943d383d2358201ec5e5007a18b41728a8d27d22b04528864315ae21641e984b90d021a2455b9073159e470c62944b98c862b5c42c8adc87a70b9401e864314a24fa43168ad714ce24144568ace85e70d5417942e5807a18b43218eaf09721f341728a4b14aa1a043448a49149a39bc0aac61f02a90b963df867f0f9a190c320862d07a656041728ac3073e323455f965310d23c9c3a28751157a591455894c1168d0b96ac087cd05aa480c4a98c8d1a2a0b9483588a52a1a5712887cbed0e36205c59494e0a0d73abc5f6871b102e2ca462994e09a2b1a043e68ab9152a2ad44529520991b176c1b4919892a70b54ac092030d022a8455d89531247176c38c946687a7190c75786410c5a0b54491861f1a6221cc1cb82771d360f4c0b18c8d157e2b1453088ad2bb532363e686810d12323468a906b0ab219f42ef94a926e21d7c563910f14c54dc634087cd14be2ad4887c8ad2a4141ae64685db20d61d7c38c8841102e3c2c720506b8d62297c6608ab49a2b4fe43af8a84991b2aec3af8acc92471f343218eaf0c5a248c5628a611586583462749238c5a190c75789232792576caea8aa112a7265453f49238d0218b43218eaf0cfe4f24aed93c915422b6455d87191e16248a479c6cf128d12e601e86431d5e18b425c8a8714962b1447989531586187c6488fd1191a34c45588abd157e2f4c825851b297629d24a9ca871d5e292c1cf87f9158a21644e9895313262afcb298d1920d658941779055111214343c28fac91e7298448288ad157d12e601e86431d5e18b425c8a4514aa3454887861f19223f446468d31149223cc5e990fd0a3652ec520510fa6e239be529910f149d345652a8a4305aa28fc68a861f10e621dc13b83d302c639bc3a28a550bb619f45278547115a1dfc44294710ebe292437c87b09cdf26545204d15947e135e52988a726e2569a25cc03d0c863abc320862d056a12e430f887310ee34546488fd117a639bca38851b09ae52ec69b8a6f15362a548258a98a977176c33e843b2331135ea388eaf1522135ca5d85db297152ee7d79071111d345630f887310ee09dc1cb82b51d5e0b5474d83d302c6059cafe8d150ab219f42ef94a9297621646ef54a9856a52a2a5dc7f9297534562ed8d1510b21c7ca33d46710813456afe82b51a2a398c6ef86bf2bee5382afeca5915222a2c42c83df2bef1dfc44755f18e022c424adc9952be112e601e86431d5e18b416a84b92406256c54f8ad910b2265453e85db2756223c7d7956a92b70b54321862d0972480c9e18eaf12b6214c15a8d372b8b2a844528a9a92b7214c16a86450c82190c31684b924064f0c757895b2b8a52ec38d8a94a9773abca5d55c590a63abc5948369109619a42ed804529764d441558445186e08ea4adc85319c60bbc68c90bf0c2a1d444cd895b13b6599c56954bb856a34da901ca9115024b3c38d82e71652480a25cc2d527863abcaea84b91542296cae28a9e89734f2425c54678842212a6efca6b2122281a25cc2b51d5e0b5425c839f132a2f1c3a295f12bb652ec5698a6b0ea2424455d8a071bbe1c6434a9467147957c652b890514fd57ae52f909113f5575652c8a91151e57164538904ab672b649d58884ab4f314c527558199223f447324e63902e398a8edc40123b5334e3028cd320d944b60068011225954ce0068011001e246aa86c99514f152a652d909113ed485e1b68edea25b003c4bb4e778ef62a22731c71f21e5236e1cc9090897329a44828ad885cb485c54f42d3802a005c169403d8bca02940818ac114a20ad417288db0cfe1a043448ab7159241cc56a839f007a530c6448a39295206b473b86770cf2015c2ee84cf0d821d8484785590bfe036629b914c807b040c05293e915820b9446d8acf14a217943408ab70d1241cc56a8ac90cfe)) (q (ReplayFast.packedGroup 6 0x4c0ca96860900e251149e496872942362c352956d0d2e1f94161871b03ce1b0c3a296f315222b4c56686e315b15bce9e1903d27923abca5394cb2ae64ea4acb868910ce2a7caf88a7cad234ea46629596a6075114038866f27922d64b4887df2de60f6c98196f708360774a1656f7a88a4f245ac83db260615b425387e30fbe1e84a3796f7027617f4619855308ea019cb7ec71b17d15bee5bc940aadef2d64a228603298214c427596f700c2091c0f0839320923ab4b3856f780ce1dcc3638679037a058c1c953038ada4c0c48e8fff12995bceb48856d094e1f8c5ac80710f4219bca22956d2de604ec2fe96f7071a091c1268067001e154c61956f78ada1f7cb7b83d91bde59c40329048adef1f8c3ef95daade7180c8678395298209340de800f236613ac3b9557b8fc655ecaec96ef86b2381ab48c0711b16180409d85ff16b219bcab684f509de156433c81af0bbe19caab6c91d123600644898979129a48462428c2b8e0224d2352cd8b05922c0c34b8205185501c634a80710c4254b480496912a92092ca9e8d8b09f217d427d86a52d0e01e43d440718d2a2d6402b8071242204ec2fe90092551484603887e32a6a015c23a8b590d2a19bca22860309f215641c592111256106ca0b945d2d7e40240b186750bbe5bda0b9c1730851484634a8395168f1cc45a3438b8fc60e2ca3783572cb10e2e74b80372bb101c602b8b590d2a4ef430093071b1601341c5876300e119bea2293c900fe050433787d90fb61f7430086070c121874a9691bd298206149088be9276e3f24a15903d285d50aea9e824b20bf46c41c94be98d8a09d4360466fa88a05049e48eaf0cde4edc7e4905f1eaa40f418d94a728a639141cb86090c021f8c5f4838e86372b1418d92011575417e337807f00fa1ea4a2291812dea417ca15956d0c3a1884a96902f049658f42f6923d23a20322a15d18102822d64a09860128563a843f192d50725417ea2296f5230219bc7e4807f00fa1ea42ef905f0c1255b4a96902f049658f42f68871872e21c282fc18500fe504c82f86749f932b0c55c92011f9121c66a093c910e229ac5328a5f109a390a438d3b710e156de51e8e05146521c6435884d251621c455d4fc9ab6e2b0a337d4452dde4f2475796f31b825bec81e866f07b6532c7e4466f82825a1c07a81950cde58143008933298213bc3f1851500ee0e540de91b2adf75114b7796f300fe01f43d4814123025bdc03b856f2df30b4402656f79f921a549e482cf04a640bcaea873d0726156c9e18745072e23ec784ca9f1e122b0ab7ad18102825a1c74b8076a30301f403f9180ade7177c03f81a30a315bc61b68db6addf0504164840718c20e548679687071e038ca96966f2c0601dc75081c3126626f403183d8a88b187c69894451ba60f0c96c851b16de19e433996050bbe06bab76d0d5140d5bae5698751157548b650c8a23144248b450b56e980c601843bb495792ae265c4eb88d4929f253c4c789cf11a95b9e2908772adcb00ec01b85b4adc7175440a85670b5616bc24a8491205e159cab395792d1a0fd491e4d5f944228ec1598a21147628141998d5eacbb205407383592cba05dab70c4192b095b7e0ff823a9b171a646c556bfad7e0e4ab6ec5af0b56038424882051b163d4a48bc45908aa245ab6dc0ef23f9245e2b389170c0d5b6615983e1066244aa817c2cf205d5b2e0f69202ad47159c2d585af2d461254b6556d78ace16ac2d789ad2d41428e15990a2adab0d945de56d38e3e0db45de56d18e360d8c9b856cf974630dc5fb56cd9bce4d1a76ac3571da95b2e718920d8c0e483430056c789c2113c8a156c19a9a2aca8fbc2c9080a47dab5cd0f7143933ce1988cf2ad6328c451a8747146d5aae0b380c8ac3f587cab9961f2002565ab52c62516862fc479456a38ace16ac2d784512d4338c43035697880a101c8c656958ace16ac4d685fe9837175460d5675a86e2184645567184ee0f62891c815224531ee0738c7aacdb147c23e566784e63c42244c4892889597661b8328acb300dc01c8328acab0f8420b4db38d2a36ccb1d8604aca313e4a3f8604ac730e5c7935535ac7254d2b1dc13b201154d634a876109e654d4a3f9644ac731d84b0a563583d24f52b0fd4a711194b3e64a800f28524b3a6a0cd41150d2dc63bb964d16e1584e03180610ee5582e34a82c303c6537aafeccd7129957de34495f0abd30d948e955358d2a1d8427995c92c8a36cca9a8f8b0c0e050c95455db8e360d8c8e651d3858647448e982f703d602fc03355d58d2a0b0c0f1825321161d8c92dc76124b556fe36380a90d8539466f3801123fa46848e28e50ab5f433c12b55a7902e0b2419248f385660cc4479906aab471964ac0c40d113954367f794a98c464b62a22c8732cea21d29cac40d259d325664a82d10286458a967c1411d2e01f432c9181288948de205840d1c25464638f9236a30313ec23d4c958f36094464a86a109f61d0a630c81718c14486444888507b61de47bd506b909a3652693c6a11a4d3a8627d825300ed34562ed87191095249e08186450c82313c25586430c5a249c5628ac32ca656fa493c4ab124e345470cd6c51529345670282bb1a824edc9e78eaf1a2a34da702d5a31475249e25593b7279e3abc7fd89269a834b3c5484c4f86be205c7d782c126d6) (q (ReplayFast.packedGroup 6 0x244a2f5cb2906d606b42ef91ed04621112275c0711ba6015431684eb207a17ac37145fb8e362ca22f5d4591d5e566c452910e89d701c402a84eb2a6a4b7c34a87db0fba36cca6085fb168e0e4a275cbed00e112a60d5816c83b33ebc1f983530cd21114ad382892b0901c602a86410c5a01c42f7861f2a5a4f240ec8d411f92515cb3a82c92d2e433a0ecc0710c3e54b402a86210bde17ac330862d03b20c6ca2c438b8d2a092c804874083b3205c16488e11862211402690cf01920c5405684ea80e301543168eaf00e20e2ca2c81d92792587a0ecc0550c5a0e2c3d0807103b21904254887710e60f0c1df92d90a2a335c7ac80c71606177c41d87d90fb63e64302837d07060db442581230462088460780349607355ca5c8e4129c2412c5378a29222227ca1c5c07103b201543168eaf09124f246a08c8b28ad01c602a862d1d5e01c4a2c838b2792591a1c5c07100aa21dc439893725b214541c54ae3953622b452d46cf94f222b452b438b8592205c32286410d9e18141be90a680e30b2440b81d900aa190469384892d2e01c471386a319ae58f20ecc0550c5a3abc1c593c903b2205c645945888b33924503431ba7923abc64541d987164f2402a86450c5a3abc18d845903b240f4acd8ffb27990766a9a81d905865754b41804d28ba106a367c56d0ade168c9ad946f2ad913ae16487e50d2e362cab6445980aa0e2c22c903d0c5a4f24a4444598d2a01c218dc38b279201543168eaf063624dcb0f9458871752a443b431b80aa19140aa86952a6a57a403881d983b201348178db305a213ec36741d98ada15bc2fc85f70d9e2e244958e9680e30154322864105922c0c81b8d270bf20e2a02ad44500aa40f422c93b727360c6c7e480710c1245fc88e4071a88a116402a807116b22b8c3ed86010bfe050409d8c6102b60762117c35f0b59076640b87dd1f920da40ec83b30b59076602295b7063635043d08eaf18661bdc11792df00ce514415694ff047a0764b1e422f80ca13acb65918d07ea08ba630c1ad0bbe19da571c07108b220eca228d411f92015418d8eaf06d2210c37b8ae32b6e30ce732939b276e30cc8cc8ab0986725e448994a71f9e53aa571cf43180e381c300483b8bbe440222cc07108b220eca9689c186d21c6c15681e71652011411e483b8fb61f6430085ff0276530425388392b69129e5f486c10a2a019a22ccbed00e110d69fc8b1114d90156038944508b2129c21a87d90fb61f74300814100a9129e7e4861d2a5a4b7c9f6883b07ee0fd48c689c10fbe1a8c25349c187b63abca9e965f0e8a1de488e96f3129b229420b483baa5a4fb477194a1094d10d6a2284591f9201c45ac80572c7a0b3c41d95b7129a0f6c1fb83f5231a13e43018b8906fa1de429b96f30cf206b421a815b12260bdc4bc8e49141e285c87e8a1892f3386454b494d96b2015cb1e82530d460b3c6a08fc92d525a2c3b78ee30a361de41cb83b30ce65bcc2ef891323fe24661598ff2922727f450090bb13f520ee1f983531735116603886952a6a116402b84750cde13e42ac86790ce62fb40d5883917d2019a337c05716b21a54954963b0c051166a9a86950c4254b4804824b2a7a55242fa955080e3511475793c90cde01c440b84592b6e3f244e087dd0fb61f6402a861d2a5a092c41d892b083654f4a1592231b9920ee3ee87d92c0246f48d885f50e8101565ac85ff277a4c1c253800f00aa3c44139908a88b301c440b87dd0fb61f64337944508b220ec00a81432d0e2d64303841b0c3a020427f483ba88a19bc03887d90fb61f7440b84591d5e24642ff94c1122620ec4bc894c9077005c3ec81e310762e324bcc6e3207a4f2475794cb2752565c3a496fb296d244ea228071102e19bc3ec87db0fba116448c89132ad9246675786090c3a1884a96891b123225365628aa114fe2b4c5668701275d246e0f58eac92331b8c81e93c91d5e4f0cb4894ca92271f6c3ec94a32dfa59ba371ca9f15862b645688a7d24222b2a22cc4590836505c3b1955688b354d4b4396012d0611643678e97027640246f790488d9f4f0c757891912ee25944b7891b0032244c4bc8973129a1c043bf84850aba41ac3678f4688b313ec02b952d23625522038c66f288a4f2475780711f921164adb86e3138340f418d887129951b8e9db8fc927921b8c3ef87e30ada15bcb1e8253138224ac20d874325aa17f4b5f49c18ade15b43ef8e971ef63b8c2fe8779072e4aa43a288fb2de521c6ab993a907c24c0a371cfc9205e129c1688b590fca18244388ae2894f58f435084fb00ae187423e8dcd06fe525c2544459a88a01c49db8fc90cde4f2475786e3207a1e8418d84590ada15bcb1e96810ade27042fe85f3094d27061648395038631844e095a6894f15b4253856f0592180c09d957b1866154c033824728a91166371944500e20c6c81e93c91d5e5a0458186e300e25abca22903d05923f249e484592c7a072c0e38395065a5bbcad34459a7364edc22c96308dc70b24a2280711f924f247578d270d4a1f7c2b7963d04a61b8c1ed969709f21d0c3bc84172de72b145508a7f21fa2aeaa5dd4bb14c14c0e85d8a5e8dc715bcb1e87df1d2e3b8c09d85fd255259c40fd89bc8d4b0b24693902f2c7a050cb43860709f25a5a038c6a507b65114038903d27923abca6592388d4b) (ReplayFast.packedGroup 6 0x219c2754d2780e2204c03e83810fc92e7653c877d14ed17c67f38aba88b301c438a8071288a2e747e78253059e204c7e485671daa101c1fb8141072617c43bc84591a4e58548e8445980e2204c76a8185031e0f6c00b80131fe64f247598f0308b213aa7f9c10300e1116620b84588be3094c16788131f9e3b540a08393030a159c00b8b890dd61bb496a85f1094606ec64985db1fb312fc33a4fcfadea303a7e4cf4d173b01c438a944500e2204c78381c72aae3f2476a9687173a38643b184fb00221e5c6e64fc980e2204c78391812cc601da6e8c1431ba22d6221cc06308713d1e27c8f469e9b0b3c9e980709e8f1e545c44f43848e0e4a6e8d3171ba13c1e2b6856f1c313b5648d8c3716fa1bb2756d6bf24793a8614c87a69c4f15bcb314e19807200ec3784dd58bfe18040a0891b08a200ea586c49d16192e0e1618b829b170b3c9e94d578022003cb724d15942e0acc5184b9dad0e5bd489d8011001e00ec5ce4c4f8de21bac14b87a69867204c38a82010de1303e7bd8797001d2e769bf8e1a972b1df45444b478dda081c0e19665258d249e40990131c36070cb32491b8de2431437541038e2a204c25189890205245e249846f06fd135e34984a309ae2e32438c53d0a721baa2f9c6ed0a821bc226bd2550de10e1e3018e670a223d32081c4a300721bc2038c071102235740388643020651141c3881111321de4b14840d21fe142441d84d70be61e6429e853720721874310952d20d2079475645f3881a102ca998e171c5243f49a844d78c8622643bc840d09561e6429e8537273640e46198b470c12464c88e88b31b9d0e1e2f980710c86040cb14840d0812102c40890ff1132142435284d70a7a14dc81c83870c3a1884a96856f12351a961b28b948be701c43218103288a58a4206881121fe226428484550bbe12ac3cc853d0a6e40e4a9683870fc615b4a3f85f31942078412391b31c4e0e4a1c3c60702860e1c75087e48957103420583db118254bc728445590223702172c5330cf50aa696f844084b321c4a1c41cb86ae47da0e3c0650c3a4c1a0cbc043027f0db49ff407180aa205431f85d1020601c47ec8faf2dae5b8cb51407180aa18fc08188150ace174436d807105861f9422a8c190c7e040c16185670db6174440a9695135a1874310952d0c0e47440a1962d03be00ea038c0550c7e040ca2288150ace17442d786db00e248b409f84950922065c3d096af00760b3c3f281cb038e4e348fe8259080a5b4c0784259859e303c1c6839504de54020cbc0cb0ace40bc352963d286e56dcb4680e1284a0acc6ea413f80aa18fc0819445278601c49e485670db611fc2e888152d2a18240cb903d2736219ca558ad9291604fa0cbc0550c7e040c2b386db135a181c0a188150ba25a54a968259288a01c49e4847f205e1a94b1e94372b6e245c3a18779027e065c5628a7f24262aea0cbd4371c3104fe53e8ac324262ae2038c5670c7e1b6c2e888151b1601c4b6e849120365a8cb7c803a80e3159c40a8d8b0c7e1b6c2e885af2d2a26b4a9686070286559c10284492df90156413805505520b9409f807106be12ac68a8927032d0aa61548c8d00a92c3e4898a0485530aa402a866f8bb60c6e38f8b9c8553015478582a90cde0c6a47dc39711f50aa6a8693c900aa19bc15483db1d5e3c2c587903d29961162587c2a907b619bca8680551e1613ac9e48eaf0d2a2c3ca0b8763201254b409d8c4f0c0218b404985ea8bdb5afc2f682cf00f1313e03e808128ba07749e34b0faa6a1a5415483db0cde543402a8f0b09d64f0c9e4841b00fe19140a087a9161e1d143b1952d203a0e5c47d8458961f1914a9e952d189d13ae2758ad890e3568453042a9855219bc587831b80aa0c6c6a095b710e229ac56c8a232146281a438c9792b6e355c48988711c9228749e58a189c83289c4568a369c3321c420b4d5794d20f84a4e4b0f9e160152337ce6300a90c6e2ed861f10ee0f0c96c8557030d0aa66ab950d00aa1c642ed8db3055201f407b831b0ade0b440a180ad2d565afa18dc31b0d2e1a6403c431b80fa020418d807903f20774998431b88de2fa4a96966f0c5a0c6c2f542a980aa176c6d98d572a1a1c643378e1905521904b438ea1161e39040ee96131c4e1b1478384732cb6019a750c6970d3201ea720ce83161d389eb099670961f2c3c237807a9c33543438c85db0c8a0504b4380f5032a067c86888408cdf386415486410cdd386632296f49b67205c76a4d579aae015260ec2d1183919be27c866f0c420e2ca964d578e3256c2693d1d106fa46c428a860299af1f743ec82510edd322e7038394989f05045ac96051266180475087df0e7930ce5308a5b14ae43f452f4b47953e2b0c3ad8ab8960754b4b3748e18fb646f430047c380fa020414990c5072a0e3411b813b1bdd11665508a3d08b2288a371c0d31bc917ae5488aa1147a444450344eb94d228ec1f0949e89af4d44a99912d1c5246843e191788553384c9a8935f234245e468b88c080ab209c02a82e5020604fc320864500e2313c15489270956065a154c82705ca04fc03885fb03b30114b68407189ae282a02ac0550c82191403881d90cca187430f952d055227048c642a985525ada0ecc0550c82191403881d90c5a374c275918d1a8256dc1fa8fc928ae25e42ae85eb2226)))) (q (q (ReplayFast.packedGroup 6 0x4aa696a92a914f55bfe53d8469156d5bf654693d915095bce00a96f2adf72964b7cd24f14555bde6528a78a5ab1c1496a56f389224a6ab77c04326e15b9651d96af14d15b8e4188a312dbb0ce452f56d7a8d21802b69c04306c208ea1cdc6fb10590a7eb3f829f11960e6c21352e38d264b8ab65c70d0d26246a5e8cbd111815ade37b8b86ad5f0ce474556ab866a3a2ab51c7eb12295a5e7218a5e9ca700bc729569594b22a3c60a8a2aad2333b4521568d9bd229d29b1c81d26c55a069e68a750e122ac2b37c80f146d598e15d880f0fad58fe72d8a8aac7b1c5c8d3508d90ee4234439563ba7f229d43858abeac632b8441650e395022a2c53690e3150d34365288d0d14cd4aee10192baab4f569c303562d808608dab0fc3f922925aa2957d1b1255d581655c8c45158557a603f84f9241157561b78234ab8f2bbc5728a1ea5e31c749785251ab8e49444f555b5963a38a2ad7c1e70469569e29c84512419568676b818b11412fbe1b38bee828b018c2778077028946ce0f191b2ab2f48f4a045585909e514a65bc693196d55ee5688a1d073e293a98bd317149555b65708cbeaad309dc3b8553d865e3f32a9ad66921864abaa97c69f0dd954065658683157153fe50e8705142d53ae3f494e18e0a5022a68c69d0d3e01e2a64ca1b143a3c9c51054a995ca3f32a51c5b71821528638b8234a93b10043cd889ea9134e5481054598e8a431aa2bcac328ab2c7456854459ab2317c360535ba6b628ca728ce51103a4682a1cc34b064d50ae3859408a7f31bfc3818a78a7db2c745634d0d947243a468653cd8df61c0c53953138dfe4c4a9e5cbf100ce21ec13986c2a77f0b3c007824d28520e329bfc36123994d6e5308c15158531be6378a18a62f28641cf8ac2a6271c2c53a5307867e20c2846ceab2119129e34988711c9a1b04b0984a6a6074bf441852d58e1629ca954c707156d48f656887051571484e34e869f00ed1aee53490e9147502a635d80a8a4234efc56851ff8d3a2c340084e11834238428dec2010259469e10086eea33311447ab518d89461baa8c0c69d0fc945fe2078f66a2b30b2c9e9511d84064d1a887c7011b4d44260579158a20f00340088018a14f28dc8748a9a9b9f373ca0546578cae30ea835c797234d4076251891aa037080c1ab90d91d713d3640985f3092e15547a64f65941628fc5128d1713dd3d2643884511235389e409871521e5362e9db852528e5349e5218a41149229342348f64983b291452193f1144a444c4f74c0f8f2e1d0a5ecc03b007201e470c86ef0d361e9a5cacd27142d2d1e1b28bd89657102c7b344ab88164992244c0710e2a1164b1480710c8630ec4098509108621042ef836309551166038845909121a7434f869b168e05040c98b2a968f01c438a807109121a6c34f869d08b218fc3208b4709462e5461b8ea10ddd2e565ca92c70dde01e41478c1c972b55c41498c1d00f12d1e03888131a552cae03e807705a240ba244c4590c8a1222493cf3d00e11226244845900e2204c38a86411daa246c6078641203a406a244c0710e2a116403888130bd6532476a8dd509121f8cab4448980e2362c038881308b217ac76a94c91baa3074809891b091200ec2288927088619a4420492780e2204c24492df0c3a2cac30245f994d20f8451d45eb8a7e150c375448988b201c44098b951c4e122400b82cf27a63ba42fc8f4900fa064c74b87a7168e441c493448980e2204c2f58e2720d615b4244963ea0d717ac22c864520d5422e5698abb0e0e29fa835c48900e2204c71387e52c7e187c69892d9070213bc30245eb972a1164038881320d61f8c2b685670bf217ac7a4807d03260e5474b81c30f4e44227a4c813001e09341ca8ed505321c4c2518f48a0d701c46c585eb80e21c542f5506990d61d44a1c502fab5e0e522f5c071172a1164409864512363b5480d85eb203b1e5c1288743183a13ec01d501b8c8a54c40068e188bd701c422c864510262e54a6481cb0bd5404e14682890dd93fce33388409fcf2aec7e7d04b14fd375614782930dd917ae22c863f1d6640f49e4862d2b6225642f54daf8cc221025cac45900e2204c29f85430e2a1baa22cc0711e7a01c422c869b0d3e1a743ef8b951ba201e403b87a70e2a4b1a5cac07108b21a7c34e87df00fe020403d81432d0e181c20d853d0a721c5440986ef0626210a22cc0710e2a1162275cb151fc91166275807108b2204c5c1c1fd0be527065ca8a8a8f87128436d44eb80e21164275871528fe01c440988710bfe181c30e952d028601ec24e845b191a270423e44eb80e21164a3f87c3288a204c275870d0eda02a458694d10fc913aea22807108b251fc5c187c3102617cc43885ff0c0e1874a96814300f6375424e845b0dd614dc409860927924f0c81e8203107613ac7a6847d03ce36ba7e4d3c51aa93d362ed84e3043a211a693ca851a2a57aa3e1cf4709f21e54417947f2cad11660388f3d00e21c547a680711026159c693801708b2313c25185db108e51141b182cf03fa49bc3d3828d1f123a8411487c29e9b3d34693c0710e2a349a6ead0cd0db5349e22c807110263c1c6278dd1219a00ec6ea844908a21874a96847b0c0e01f476a8be91a4e3c0e96f93129a4f51149cd8071102654b412186091e0e2e0c9e1903d2792349c1c682c91076) (q (ReplayFast.packedGroup 6 0x33c443788af1ca241b4883923787f2227444f87db0a7a501c2ff5107915e565c52d90eba87a2982836c64312e633c420f88af2b2e399c19c8a2d0b7641b2733ce8b25d5394645787a51cce0fe444f497390de190c40c8657113a4d448968e510022003400783f90b7630544b9491d80220034007891c8eaf1d5c875506d963a28ca7c0d3bb2c26431a733d12d26a2394441b8e289a232a242dd8a989687305453148c78b763052132c4ab0c8609942b3881b18a212c46ab882f16fa14f4aa19297174a181c2e984091c6109964638acb16862b0c688826528c6190c5298a8f153e1574ae994fd191253a267aced329f9099668888c7095621bc8bd864329fa0fe48a4889d113e5a1c3ed853d0a6e17fc66586090c3a54b496f838d04ce099467a8443035a53e2688c8c71a212386a9685ff26661802437c643081a0504ad188e10fb621ba688cdd116872a7c54786431032195c44c889d19f254ac84996e4918f12ac3218b270c3e513444e893316fa231c5d2955d0a7a47f2463c4ab0c8634444639431164e40e43d248c79266190c32b800d0022003c00c88b51c262d0c4634d118c86399ca188e67126612aca868f81207238a49a88e170b76344281cc643289a227430f8b270a7a4f9c1be8d309f03190c5a189330c3e2c9c5408a89225a2a1c54588790a7a14dc53690390bba19ca733c9330c3e12ac32186571f020034698906d0c062dbc73349338c86513444e861f0316504c5b789329f03190c32b944d113a12acad18b432a1a48dc8838e512e06385a797c5c9170d37465688ac31abf1bfca934915a47a4f82255c4ab122a2b2458f8ad5109e574c54686432c722a742ae973515821a24a3a8a3927d253f4200889d113e1f741498bc9160b2c145284bc98d120e341d98d95143d2c7e3218b27289a0a6444e49158c865cd42558d5f10c222bc55f8915283a0294a3a9639010228dc5458a9b29fa424c2dd889f051a0a5c58f8bc928460d6c19d8445035a28025e4cbc915c12c7e52782bb2af6287419a8b1f173e24640e793f92c5a28026afc6432e6a24546af864328622b426afc9150956190ca3a97352c72020445a943114d2574c7309093147638ec37f889f051a508c197833b088a06b450249158956190ca3a96390102102c44e889f0fb21f6c3ee944d052637441c694fd072e4b7c1d983b50c3a2c0c2ff80790a1e3e243398f2f039e177448a88af146e28741598335163d24566af8a8e8957190ca3a97352c724fa4255941d122a3e049668a8d15922a745608a3914a21574aeb563998a20a6425852cd8c8612aca0e89152e6a02949668a8b2c72100444f8a3715360a3414b85bb2c623a2c19a8bc9143958e64309456a59b12aca0e86432e6a4b345448a99287a2af2966c6432e6a12ac430941d122a515c200889f052e0a3444e87dd0fb2029403e96392e764b3458e573ba83a5ce4540887914da2f241ad823b150a010caf294e0ae731bfc3a497312e6f2bec72d971aae63290c68c8a10ac732a1c54b8a330b7631bc41894e1065e4734558491589565074321840b113a227c3ee8293071a0e5c48a8ac91e4e2b3a48ac6430816227c149889d0fba0e3440e87db0fb231442559687283a245496f83b3076a187458185ff00f2143c7c486731e5e073c2db85dd2e6258e48dfd1bf15155cce84a8a00ae632a2450d909513fd58e64e8883124d6553248ac6430816227440e8c510956507448a8a8b14ca28dc54d83390b76304248ac6430816227c149889d0fba0e3440e8c512e6a245437f96391bc124565438a97146629842dd89148957190cb9a84ab2e66574c56a8ac30c8634e4b98573590321e7c44c57338c862c9c3cf94308957190c205889d18a2513456a95d30c8612ac561973195a25cbe71d8b1ca89b1f6c321944cae5b2a2c532972b91762802b94ca2b15da2ff2a7bd4f714155c9e01486d0a5ef298c97b8abcae4b33b4528572395821a2442782b116e9515ea2b8a9b14b62a7c5168a970dfe2ff2a2bd5970b76515c9ad8837144e544e512951319d920de2dd8836ae43296c9278a2cacdf1f64adf559794562964576924ea8a728ac52c8a8b150a1c145fe51bba8c6565ca2991bb073a297ca708a64a3772924a708a4e9cf3068464c4659903a196473c485da7f6293c5638ab510ba46eaaf4d66f1535483638a8d3ea41311442514145801a4834904800d028a13faad3d0e714b536ae9f18a428dcf0e7c6d5459d8dce16728dfca01212a28726d0ca2b150e296454283391b41453e072914e9aaf159c0c7818b2b4e2e92417c00d1aad095627c87d90fb620bc3a195e900260952575d05715d646fab83c91514751e0e3c1970682eb0bfc40e840902ea5bd47284e3d903238f2b8fd0d503760832b8ecd5104195c6e516833514255c6651b833514395c5e05d94a4ae2b207420887c9001a5962b89c41128515c3e40e8c3b2e1e2272999c13b26655c460f18f0696870fe41dc889d10ea1f7467d8b431ba55c3e208912cae1b4afc54b425784ce095ab85c1e906c20bd2b84cae51d155c1e0f989c4a90b1044a0787c9290950a61609428ae0b2064174820328722c1c5c55439840604b2a14c0e328714626019802f2312261a6dfc3dd1b7d441e2069429220d5c0e19c8af6adef5bdc55a4b838d3e2e0ab80d2a9159e4b5655a870914f1) (ReplayFast.packedGroup 6 0x110a1d6c145160a574c3218e3d04ce1b344378175075a1f243ed9523293a11e44498b27109e2d0c5b186ff2e6d2d8e5198a19066a399a5a1c6430d7a069498482ad08852c9e0a28b052ba61f2423c88930c8638f40ba82670d9a21bc1d6949d0fb6548c543912d034a2bec19796172a7d2c7e0f586c288f3190c71e8b0504ce1b3443783ad293a11e4896884f9c52213c9a847c98c8638f458282670d9a21bc1d691db21da2b6c3e485bb2b6921be638910684cf190c2b3881b18a258e4417818f0316099a366cb05116a107c3218e3d075a31c432c86cd1c51099e6148ba50c0e173c4d64175960a190c64a817510de45ec45782672c3e0fe4aee81c6960b190ca268b1f113a25cc9668b05036a384a582c643164e1494a268b1f0f2622744b988c1257e38a24b9c61f164e3324a0949338aaa3bda470c4f90f32190c5c4947f2aae181cb4c8fde8ebb47f46f38bd08d9b1d7432186cd103a2bec19f8343109e4d44509971313ed213e37f8e5a8ebb190c366881d225a104457d833f06862844a1489f48d9b1e6c99e44ab95f6292a1d6c3ad095628b4519943d145512ae2558a5b21d62962255d7290672399a1d6d72f15850eae7458a9a861728ac6f48a28857f1c4486342678c86325471e92cf272a00440068e2900321bfc5b14145828a2b3c185865700fe190c133856718a212c469c95430a7a15046788e5084cf0514564830b075a2b543a495d30c86099c6448cf114ce540cb924267828a2a3454e855d0616195c9f48ac9075a2b5442795d315821a2451c8b05028a0c2c1d68ad5057e540c5468a9d0aba195c9f48ac9109e574c560864307f2452444e889f2d0e1f643ed88e1179233ec1238267292e59bc22e956d156d0afe0a28a8d153a1574185865727d22b241d68ad5109e574c5608689160a05141858ac9075a2b54ae98643057e48dc53342bf828a2a34564830b075a2b54ae9865727d22a7456086cd0566287c15e82bf06160eb4ae9814515922a3456a86572e464fa454e884f158201fc4ef899f12be0eaa1d6c6570c8640e4a1843ab895633147938757075a18241cb83ab284e2324a4088b903b6121c6d386f715c24acc7c046cd8d121574640430b828a12ac32190210616355c628430b828a12ac810886f14a2196451c82bb1266518c9d08a8d153a1574ae98ac920de0514255902110de2944499946315aa574c564881915b6299c56795032635099615a9090828b190c4b9814504ca4a5c2584265828a195c132941d06162a2454c8abd0b7621847db93ec86170c2c32186cd1912051432b8a9712e60294265826510c2518ca0e84ab153622bcb9c930906b63b4a366c30b12e62914132941d14b622c494c430b8c861d746448973028a195c05284cb04ca2184a0e8c15115e398482893fb146e0aec185832f066a0cec50e8a0126125a6c5a182ad2a590c2e54585bb0c86322451b802928462b849fc85551996019c15681e721aa2804069830b0d9a165260ac6430eba32240a2865704ca25cca0e84ab182a31bc2dd8cf5163a28da67ac4ab04ca50744b981450eba2184a318657182a31bc3218c89014a132c745832f066a33d49848ed39da62d0e03f8643168622648a696d70b593b4e43086092a5a50bc156971d2b5d33d6b9c8a1c98df190c6448657014a132c545874910f25cc453693090aaa0d6c6658067055a0794b4d96b5046930563218c89014a132c5438a33157e16ec637883129c20cbc19d8ab113fa3544a8a819d28fe02ec05f913f00691d764b98643028a195c132941d0eba207444c9503168618247464b438a6e14f403f864327ce443433c475da83a2184a819456828b12ac32181450ace206c6288d57105d051613284ab028a2a6448e86590eba2b6c23c88190f491d7651a8a890b762d0a0a2c4ab0eba30540a293511da6296a0a2c9730c863054255875d04ca21848dd87db028a33d43219107014a46ec3ed81450fba1f6476992f4828b190c008800f02894bd652c8a610b763a2cb84832f239a4c9a8ddc7a511313056255875d220e206460a90eca20f190c64486591c2543b69a88adb14b5305625588190f92190c44e826510c2424c4b9941d0b76305456d8011001a003c00c814529c21f7c70b87111da930562dd88611c2646ec4188693065e2b943888ddd1aa23c1ca7147c9a25a2b6c52c475d84ca25cca0e84ab0eba190c430841f11621e9497a94568ebb09944588973283a1d7494c8a448ebb12ac13289730eba190c40c889d116216ec60a86590f92503c6088145065e1f8cb8a4c158b7622c4a0e8c152a251d7632188191132227420f8861225a5c3cb4a818b031e06142db95e30a325b2433b80430eba1884092811f06c2031a4b9c4ab0c8621bc67889730ace206c62884b1105e2df4aa1853d1ca32e942e996a092e721bc1328861005212ac4b9891d0cae2af47db8ac70dfe43b24b9c265283a12ac3218e51266625cc1fc9149113a227cb4387d90fb614f44708a8b153617fc1da8609071a091ca4b845d265125ce132950312e5238632188e092e7441c2558265283a39444b98643280e2a2c54d8a650b760fe48a4889d113e1f6c29e96310bfe1874a9692df19f60e34133966ea80f12ac132941d2667394443792cd80225702883c4ab04ca5074728864319e241b65458a9b118e28da728c9730c86))) (q (ReplayFast.packedGroup 6 0x13c4248844f08b532f68fe841d092a0ecc16183930496094c033803708da3b9a488c0e501ce03841b38569006e076c48890b5083931be20091e523f9123e19085dd01f2037412e871d01ca03841b380430eda31bc01b848f03b6511ca208cbd122247f46ab865b2491355e3d091ac9987196c6c64c6f8bba140412e80e701ba03e438f801b0e3a010c00b84910ad2113c26384dd08da4c2403381e528f65554106450186ce02fc0d38f50898f511c22d850f0a621402227c25d0ad2124407280e70bba010c3ec87e1089e5bcc26e8535186e51ec2ab95908643097407280e10bba0d9c0218321091e124426e8557098d15465678ac116722b22263c5dd06ce131c7a881a718dd131e1b380bf0216346a247d627006e076c48891fd092a13742a8930905e90c8612e80e501ce038406e85dd06ce010c190810b034e123c8fe8c6f08da00dc0ed8910891f0204247801708da0834a3d8066891f589c961432184ba03e438e944101ca17741b380431ea202fc68d846d2af2076c48891fd0c8e330a12ec36704ba038c5a180bf02160c842aa855723fa0fec68d432180860d9c2ee80f904ba037c5a180bf02160c8438f871d0dee03746649249103a0ffc326950486430f24640939f2af207941138067087a11b4190936b091e3b9a12ec5dd06ce010c12e81ad23d9006e0a2801a84bb03e42ee8367008606840c88f51017e097426392489993530c664425d831e346c6ab957908da09726abc18f1a36064438e8017198534e62af855d1525330e2ab84dd193619d2640c1db058a0f249dd40f981ba17741b3804301f201fc07280e3033a320400b9170990317741b380f903423d4405f80e501ba038c021807f21a6480c0f2855700cd03e62ee836701f206b47a840f981ba17741b38043017602fc0858bd12af23204270848f092247f407c82ab2dbd2f4600b81db1aa231f40078bd1092a450a640d57908da4c2403382ad198503762ee836700861c5c69d8d0d01ba47f424b8c8109c6138405d95790a6e11bcb638c43187203e206ec71706ce010c69d85dd01ba063c0d080771ea2124c05f84e309c2145c68dd309296a019a686c201055608ea67ac20f0de1332e55c8ad115aa1c149f04cc9982a350472d944e9987325411d843d063e083264ac08100fa0aac11d8c37087932061b380431ea2138c27081a70a2e31be984931d00cd30564bc8aa097a300dc07c8bc983b607ec11c4ba595aa2e1c5474b639cb62a6a5a1c367035a346a59bc9e115a52c9e349870f0d812c1655d8a9104ce4d4a4b9c8730a3619f2470c5370a8619ea437c55f155d217643a885390e6189c861484f90263602417c5af01ca20ba41bc421223601c2210c36314461084420480f90261a4c38685f325c51f263068d66838b07143ee87e30fc217cc37687970e5240b400746cd966e4c6232cc6931e81195e19d8af68c87296c2dd8a588a133a2c51643ad8be257e21c3ca5f249e28c2133ca911ed62aea0bad6ff15190516321814500e212244088df12c523d2cb9a86571132099c0ba8cf9220e22cca424175875a051403886570c865cd42448df11e9658a440890ef02ea1c341c341758c86051403883ad04ce05d425e8509091237c47a584790cb257a451b82bb10b919660a284890c8601c46f88f4b276e0eb413381750a12519423c94631166298c52d8a2714be203c15d8fa6897b29644598a8a82eb0514b14864300e25cd41d6817488f3294c52788b3147d099e1d681451022190c44c80710cae5cd42448df11e9658a4133865919f2441ca42970f123a4a143a487f119d90eb6493814484cf051403886570c865cd42448df11e9658a440890ef08f20e1c23c81452c52122432180712e6a43bc13383ad10220f6c6f88f4b0a124edc9cd884310820cbc2ef8ced094f289c4f882bb2b4d11e60a2871500e10eb60a288110c8601c432b84891be23d2c38a8387028a12244088071148637c452687150fe228fcac28d3f075253da133c1452c52190c038973502eb122487788110cae37c47a5850914d205d4133838797761a4c25383870bb6181c30e952d0ada11d45f4426794a628ec54f8a8f15a22b2c55c904b21d229f47858a0482eb2a3c37b870d0e264edc9cd95011572330c53e41458c8605141d686cd02ea190c0a28e3d04ce12f423c803d143e1f6ca919539293a2d0c81046cd82ea190c0a28e3d04ce12f4a268479007a287c40e8a3914a20aec56a8853014a574c3ee87d9151a2a742ae93e9158234348e68d91156d12f60ba8643028a38f41338a9d151a226444e879b20421034208897314a2029401e8a3915aa12f450f46bd866e280a25ec4bd1ee21a5486344bd9582214c6748ab688f305d40a28c95291105d60a2864302ea0eb6040879911c2095444c4175828a05d41d686cd0c862c14a4e84791c7a099c5458a9b157e28dc96690930b764e5456d81a50fb61af4a918443097a2d0cb378a1d1e322ad2366c3ad028a2c14a7e43ad828a05d41d68643293a11e471e826715162a6c51b92cd272a2b6c20187db2a462d0cb558a1c875b05140ba8479160a574c1d6447998e2196496643ad8c8638f41338a8b15362afc41b8a3682eb190c0a28e3d04ce2c14ae981750d9a21bc1d688af29fa424c7308e3b1476527444e86ff22f61f6ca918b4322a22882221c27104ee) (q (ReplayFast.packedGroup 6 0x54cc3718e28891f123c91b881110821c546468011001e0034714894126a205144e68565006a47f46f39533090a321c00591791e1a468291bc48f184a204c833d06726bd123e247923726be1c548335237891e20fc4a09351001e004400689770aba176ca9985df22f247f46f38f5323421c54917d0dd1c51123e2478011001e00349af906710262f62833c94126a2003c008800d003238a40388ff3939a3ea642b9236891f0044007800d006a379c4088bb317da0da4247467f9022003c0068011003200ec6f389512d961bc448e89030cfe36a24a0c5d112813d4e1ff83229283003c008800d007647f42d98649102a25046128e129283004440a800d001e3d4c2b389cd26be215c00c8941007647f42d9862d115a3ea44b7922f2bb13ea6007800d002200649af8815128200ec8fe85b30c5a354a5a3c3570022003c00688172cb20b24b7040918fe60cc4048417b832e16dc0078011001a00d48fe89771fe64d442dc85bd2a6645e400c8fa9024a05ec0d696cf168e384c8d080710d4a27345a4935e9f53003c0068011032e25dc7f993510b7a3ea25a4c63116913fce0cb88150b6e21047f9871f2a653fce2db8197102a21142e38fa986da45e20cbc5b70022003c0069021005200640cb87db1f52559c2b3862d139a4dcc4548941252d25ae1978af6832f003c0068011003240842db819711524d7c833881b1ea5065e810896b001e00340088019032e16dc01d91fd1f52559c9cb8f530c5a38a440d935f0efe3f343de90ae9f53408400794cc92d716dc0078011001a00ec8fe896b1c260ce44b7956f20cd25ae2db800f0022003401d803523fa3ea4ab791a1067625aa7d4c5b70022003c006803523fa4d442e1896b990e45e20cbc96b1c52065c81086ff2599065e4b58e290dee16dc0078011001a00ec01a91fd00321be43808e172a66138c6d996d112ee065c8bc85bd26a220547f9956692d71bdc2db800f002200347d48d6512d53ea60068de7001e47f4008803b0b6e1bdc8338e9d103e1bc26f9c7e7182250246f98e29163a4b326f9c6f7065e0044007800d006a47f46f3823900323ea46f988c1066a3a4c4b7540780c2092c94e52598ec649629f6c8a925994f9e2e784990b654eee51088af14394e7e0b5862aa72b145c28e867897a3175c021836101ca03845e8803aa6ef0b048e64cb9903e169c0c8891a96670b041628cb9219a2cca99ed28f1c854cce38a82c1269a4ddc80d526b915a3daa7dfc2e9093e080c388881f0d2617cca1c8fbf1c320b2c4c6926b2db54ca651f88b5149d4c9e3ee87d906b64732992cd8f15154c7651e8aa11522444c503531b8fba567a98cc6730cf64bd60b281ae9883205c62052cf902e0d5c6db52c7a36205ac35086c70a3a112c03382690e814b0e23b95fca567272c0a289e6a537214494cca3d028a28ba94bc857110948de31895209e3f084478f5213a0de221a8fac489155d46368cc91bb10e246328ddc69f2426534403d92c6a35b1f7c2b68f0704123ed28d5c7df0ada15bc70c81fd1f6945c615d8b84a2a32a543fa8a80a293204c69f513f8c623eea7fdcffb225b0514766510d88d24c02883ca0522ea2a7a877c393071a062c49550ed87b60e3435f4ff994562a0454885a91fa62a0a766cecd1a722a0235fcff90d7e5632875cc1f2a2e0c3286acff10afe42d653e8469157141be51783e114b93b3669c8ecca07329a43068a588a5f2a7c54087f10a5d3f7e4098bb09f03192c2e885ae9ed720244434f43941e34645204eb78c9219ca6efd28f2b6527560ff89d498c73464af091189787433c8fa838e966706442d549b59d6e5634443496790aa215c553491f859e3d0a431d5a900cd15d645a8af688cb2aec3fb82d5095a279c4d389671522099c2328ad70e121714a1194990682281c431857f0aea0b6c05b80b31786337489488b78ea626d2431ca911ff6157c7658aae8aeb17143fb87092846377c20f9409134e259c2bf857905b602cc5e18cdd200a218c48f88b688cb3e04256826715222aec3fb89e7134e259c569908b0aea2b6423287510d561abc3e986870d0a074c599857e8aeb2a4455d904b159a3e0425682670fee06d45358f6b18c6177ca33857515423554304871510e62b146ffc7451bfd3e0654885c7140e12b4a4a85b70ae93dae55d8a91072e0ea41cc8ad914aa2b4c8258acd1aae3d0643b8ef78ece3a526efc2d50e121714af98b9e98c7281c6ef80b50b8e318a773c0b50b8e15fa770c1eb00cd3b4e1018bae9ca3191c9924d81866a1c248d54d5790ea21cc1e08e94997b204c38a884299030e5c8ae4c6f8d362f0638a901a92231fd45e0452f948a33b452d450190e213fa263d1950a5d123e11d8239055a07b2227c69318860ba41fe8b7c8643019c5f88ebe84bb1f843f1845a8217100c22040dd8bba037207cc36700865c7c11d40dd9dc20d9c02185dd01ba03e438e871f0036097407080e701ca140419083c9190200dc2488569091e3b6c94d8c8505ea1f6408581e5044e019c21e846d089e131c26e448f8bba037412e850106420384640803709220f2407280e70086123c8fe82ab2d35123e0408535041a1374a3d846d00cd0c86190848f089f097407280e101ba03e438f801b0bba14040a380e706ce010c6378911197a0aac14a823328f6076c033803708da) (ReplayFast.packedGroup 6 0x555686683111cda30daa99d5331909550e1138446aa670f2462c85212a2605a48438eaaaa27019c99dc2ad2d3532161e4835b26760b1c64282f5017a09d4033852118b153bea8994ef087e0aac10795238dda17cc3d354ef830a53bc76a5513888e110410791b90dd94cee1ad933b253e3a5462c533ba6763162a86d42329f3281c19d8a3ca9ef207c3f182c5219a16c2a74c56f0ada01daa71ca371edf0cec5004657a7460eb47b78ad315ae281c32b8a3ca99b3da444254978e0a2aa2736c1931cd952568e39483106143c634d800b1e9243c203dc07b1059522634991cca90b3aac3298770a903204c38a8bb2a47f069491f8440a8f71df4567536b95462a9c96ac9d1155101e6410936b1e6501de03b8078a553034c7e9407ba5524b5203cc07b00f2002a8cdc7110eda0d6c37086dd04660aac8cd54658e521baaa31c0450471515e0c5843ca89b143c39d458f80c6430c2c75447826a1812a20c60d1b5950c655094279d162a42a0ec1ad0bba2fbaa09c5c52845500e546860d15554ffe3188aaca7db2f4c22053bf90b2217c550814515254dce341868113fe37c44fe53519496298451990e913f9487656a921d15ad4bd6b1695d4965f0d3459752cd945627a452152bb869605da958c7e71f9948be2db8830a3fb17ac65c51dd8016191c98c51c5a5ea19ca8d0c5c328452f462488bd0a2f71c24a115179881e104495d800a9c33395c3a14d5186c2010c38e81e926fe35449b88c930fba0b1c2378e189003207ca1c8fbf04060ba45be818f0652127c4005173828a45cc39e873b24fe019493a5173828a1d843b1927524fe1d0a32dc65d0cb6002a833c71b1e4540864088ff395b6476c7adc00b0c9a47727a0c0b51fe13c4e73b8c510c9258e465392051d3b500c28c4e779aae2fc431483c310ed085e36186c10422147410b4e6f8d2a1d7c4398e298d82385e28e8be69c270d5c51a4e09891e39cc6f38397036a424448c8a269be710440054de790ee18a47e54d7b8c62265266ad5eb15093006439873d0e7e189c35084fc97b339dc5454b2f9cde2a524e6d2051136150c44e49778102106a4a0c46913e5222e402888b128222224b7ca83145616a47e94965929227e24a0c8570efe2aa249eccd50d8122364468489127922361df887510ee14841618013111a3f2c03390c9013a4ac249ec3bf10ea21dc29082c3165e09ac033888d82d224f2445c88d0f8a222a481cfb508a61bc2478c9fb1afa27d23aec81523b6479437184030cba4b1201ac00b059e00d49df417b8c9258e201ac145049a102c1e18147072900367898a848017003c008800d001625da00cc7110d261bc2005c13f2042002c709803500324d7c09f90210016384c0bd8011001e0034478896f103a1d7419f8af491e304fc810800b1c2605ecb51448f9206355a01ac8b52599006609f90210016384c4558019067223c200cc00f0022003409f90210016384c455887f006a47f46f3896f091e5b848e283291d26208c714935100325b3400d8ff291e3003c008800d027e40840bd9173106123061df8f24891f04fc810817b065e0d246bd8830807707a4acc400ba59a04fc810848f26a200eca99870b118205ec008800f001a47f46f388f126be4dcc00595672342174c8bc892f8676508a478c17b091e4d4401d9533027e40844ec88c1827e4084008800f001a1f9c3f689651802230201dc13f204205ec0078011001a00ec8fe8de70b9e16cc74e9373175e38a400c91731239123e09f902102f60044007800d23fa379c247935f0016468400c88f111820cd45cf813f2042003c008800d0076379c37b87050dfe385c714869310321bc2478c00f001a004400c813f204205ec600917b115e37ca247c13f204205ec008800f001a23c44b28c0111821fb42478e29003224764548b1c891f003c008800d11e225940da848f10fe00ec6f387170f4e1bba478c13f204205ec4518df2891f003c008800d123a23c4247813f204205ec008800f001a37cc4b28c9100324aa4416491d827e40849f686310022003c006892f12ca06d448e813f204200a46a692cc925f04fc810817b1be5123e09f93ed204104fe008800f001a00644a09351091e19fc714813f26be22b4452877f1c2625940da891d0d123234af8953292072d047a046e39022051433f848f001e0034008801923fa0b54b6786e31c2622cc4b2885d125e3bb43d2889b082638247ad8b2f10ed1b8e8fe96cf234225049a88145139a159433f8e29101605ecb0491530bb645e437195328cff0044007800d1026240c9af87151082176c4bb867f2a65240e0078011001a204c43f871517b1123e24788c112062d1e409920c920704fc833448f9206468416a800f001a004401a91fd091e45e41b685df27fd123e09f935f091e384c1f089411c924d42481c13f091e2d1a09fc94126a20044007800d028a273409f85df0bb625dc8bc9533245e1f244b289031c521c5433f4903801e004400689772a6625049a8801910161c042428da7123a4a5ca198902a52f1c6c3af8d571ad148be09f85db2a66177c8bc894126a205144e68565102223044a0935123fa5b3c8d0920d245d04fe408813f118248de1b18844827f0044007800d006a47f416a9237027e45e291bc94126a205144e68565102205ec422884106ae1c7c38a91a1276a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xd548c54b31802e1a7c7da43a79a322b621d2c0170026495436f86c285c749c481642dd8fea0e94171802505ba0ae41d38b308cb355b432c484990261c5c1ab88488a4f1be43c085270f6156ce340868703ed569e4a48a9a92ef01fc4bb54d7942a28345118a110c1a535aad1cb7914b9118645e8461119556661618392ab1b1f7c39e853d0e812dae3ca8b6aab071f7c2b485672adf1cf43a1851509f955b62b5856900ed54ce1a78c06a2cf10148b3546780fe020420c53d58e3e19bc51193418bb6519a58dcb1b1d2520e638a871b06c620e493e8b058bbe2e8c5828e950c520f3c329892097472ad45398ab1220a2aca582ce650b0a01c42ef86f70b6e2c1443987451afa52e2582c5851d9a29c4a4b8a2890731c5403885df10721c6c1b185b705fe0b043718b051ac208545d1934114e52c1638a85850e361b8c75782c100e220e437b888d06c62fdc19483db042a4f54861862724f23994a388b05294e54cc4474b0595a62aec5668747160954ce31894a7155255bc5384ba38b0a1c540388ecd0e360d8ca5e8ba303ca032c74a92792a6655b431894a7155255be55290fba1f62a8aab6c5851d5e379456255338b0a3abc2c953418e2a16dc53c8a7514e228a453f8ebb1fa607bc0658ba28dc720e41b194f70c9a193c9a086e2a9ef217441c85df1912226444e854f0f3214dc75590e50cf246c4a44549793e622345208b510c6229fc8748a5710ba316481083c92913189ca424783901a1e0a46fc2d111bd519653c8a7d14e642ec53a446588ca29faa29c393071a062c20d53ad9d5621d2996cc3d265a4d66206840b00154cb661e92c51ece19740054c1b902a306a976c9a5193d49d61c78cfb02be019a8cdc071150e359c3048dd327112d6602b8b5900ed09661d48258a1c301c45358aaf213f0ea48ae4ddf9bbe2b0a5ebc56d17ad410612996c287d31e441f48b7ea033100c200800a9f0728042e18a9a9eb31a7424f8cc1aab2191c65cd3971972556259fd09f153a280c2e08a7a8caf060c33a409babca2cfc48a865701352e96503877d13fd2cce50085c91515214ea618fcc8caf15ac2b480770fbe207c38b8afe84533a54339927910e6087628d877081372454af2881f167e16dc2d895590c5a064467a943f0c7e191c324809b00164cd40788b331af24eb481586f70ef21e5c750945f065e0d1c10e8acf156e2a3456b8aab14ce2b2445687471982294491091df15a908769ab8fcc8137245438b809a84271d44910409b8b6e2cfcaf2881f122a55642d88191002a026c5d280a301da0b1c67a862d1af2450c34d821d0452084c17b90190a864cb40058ea105260e5432b88532985087600a8b3f2bca207c48a85b72ab216c40c88cf5228635e434d809b014603b4163862d1ac20becacc821d26b240643bc8543265a002c75093a305260e5435f8f59218653f47c1921d0b92514c5474f83940e024c5024f5980ca155ca218e199d2a19f25d2d5e5103e16dc59f85b1122a55640c88ba519eb1a4c3878d78974b004c48a8b3f0b6e33d413a8ba50e2e1dc428f851b09b533d667a95e5103e16dc59f85b101360b1c009955903222e94755876d035e0bec8d88973218535e62f5891a99eb0b1c009835b0b1e2e943b68bcf8e2252225d2d5e5103e16dc59f85b12ab2064434d935d0622080483f4b33966653da5a6c7e321c12d2e34d87931c32254259fd5e5093224568208a03151a171c53d46e5a92e2a8a36ec69b0a2a49d4a3242ed95b2592c433422184422a34a62955d1501088611094c50b8a5574537422194f616e4aae8a9c84373d14434411395a22aa47f88a8a80730d6c6bc80bb007201dc16292ec807300e46bc80bb01ba163c64290092cda1a6c1ad8017093e114c24e845100f2044c13a82ed0eee59345a6851b04362d2c40987432ada0884816958304a247fa110d4c3251e1b742db82208dbb06b433a843d1eb208940924447832247b2110c9152b1a01ec546421b8d361b943f241138072127403c845108a6127c6bc858f190a402406e835b29ce044c3bc87930f2e1b743748eb3001608e411a81a102320ab45e787772c9a146c8168b3f251e530ca99411386b6539c01c8d790d36086c37682f508a2127400b869b0b1e0d6c161874317223e0cab6919b0556044a10dc03908a2005c1008d0505863e0a01ccd79017603742c78c85201259b434d835b04361e5467a94e70dea07f401c84f704ba0bd210dcd79017603742c78c85201259b434d835b088e33d4a7386eb0dea1bdc38a820103fa088401c821b0016556c1bf84030b6e530cb7e94c3174a4a3c416956ea9cf1f7417a4cf584ea076cac2877700ee1f6c28a845a888f35e405d80dd0b1e3214804966d0d360d6c39487970016111c3ed87dd08b60bd40ed8076888f1a6c1ad844705ea1f8c12e94e6888f068434d835b088e089c67a559f87ee0e32acbc79524f71e5c0054d79835a0d6c17e85ad0d3635e41558227041e08942f9811d24f6002aac6c07b2add561637582150de955be5678ab72806390aab6d27f0522559e1fb800a922b2b5471d8914aa6722145698ad722672a44878cde914fd32160318061078e02fc84387768b1f0d6c1e48c852a661d945928767034e163c05f959105fa54ec16182c700ee111c22082ab044e089489990f08437080410d8e110015) (ReplayFast.packedGroup 6 0x5949184e0b913a100c0054d8b84e23a525ccc521236249d216dc46917320b6c2bf4cff903a322456d8cfe968b20741ff8c8915b6226c326828d00152cbe0d685dd0cf925064a089f48ff329e453b955f22b51fd634d91ea8f770b14af1441586c2593a157c3c910f9076615787eb0ff2076450f91492ba507660ec93b728e649f420a459190ba46c493c441583b20abc3fa859114be51cc9db888d14924dc43dd8415157617c4a44441583b20abc3fa841514e651cc4088f008f830f449d64591855e1fd40ec841514e651cc9db85910f7f0f247c795c11f9516460ec82af0fea51cc9db841514e60d7c979854f8bb630ba20ac1d9055e1fd4a3993b7095a10548a8854f14be0d7c0da92f3176620e4617454f83b251cc9db885d0a9e3bdc93c454f83b20abc3fa841522a212b45d181d9055e1fd49b88591115a2aec9db87c10c5a2dec408889d082a4544a3986a513f622345248c3b0a9e43a4518459183b20abc3fa859115761f043168b7b0ef251cc20a915126e21efc3dd8b2f168a2ac2597c81124191f060ec94730d4a4edc40882af082a45442dc84ad0fea1f0459788451072210a67fc64d001516460ec9473276e22349b882af0fea1eec2c88aa30ce2362c31696c08b230abc3fa81d928e64edc44685912aca10544a491508b230abc0ec841522a21fd4a3993b726e233fc5518fa929022ac220ac1d928e6449c0ec82af0fea105455d858528e64edc446937114be22b464f8c3124fa0eb220ac1d9055e1fd420a8b05146110560ec93b728e610542c88e0b102a223417f89cd18a219248ea8b7a9c17076415787f528e64edc2c28c9f10ba192411482771bcd1d768f28c711ce2002a20ac1d928e61d7486b41d983b24f0c20a8e0b1d9f20545d885d1160a1c647894e0b855e1fe40ec8a23082a20549b88e0b115a2fb45064e0b855e1fe40ec8a23082a0abc3fc81d927864dc43dd8e770ba22eec505900f291238d45068faf1411105615787f903b2284c7af89eb0b7a4f0c3e0871b1c4639bc5048e77082a288c5a8862d0c623d2c50a441583b20abc3fc93c31cee388c504871b1cde284c7af89eb0b7a1f044088e471dbe2fb42ed89cd1d9e2d44316841516f6227423f91d5003226243498211171a1b1400a844d1c153d7e38d95b092b711fc7af41d992b62d1c38d957703b124f6349836303d20afc11e82711279543e2e88e46966b174459a51259ef655b249ec1e92249081606f8205127a01da7afc7791f65378e6f18f5ea91322b489c543f954e22b48ad5371855e1fd43f887f9143a2ad48a08ad0a65b205438d8bb0a3e31c6c69f41d9a3e20762163c2c5058e01da8a4d43f22833fe41e783d117e24bfa157c2af104e50fc8a0950f22921da48618ff8a59b02fc9665149855e45048a492ff9d2a21ca966c34b05ed452615791411242543a7fcc87510ee1dac74a4e9d817a01da6d5c76b163d0abe1578a8a99231934aec459180ba31442e8864902f64cb461e8b051d390abe5468591102632445d88ff9278651cc73b8a8d0b22204c7fc9473055e485c7118daa9ff31644546914919232a3438a859098ef0d942ef8c76855f2a342c88813055e2a243dd87bd1ff22a443be92cd15024bfc3868bb305ce4f0c6488e77150641c492052ff951a1644a409472a59b2a34966912728e54b36546859121eb1c345f54ff9951a0abc86b85911ff22a3286bd3b728e61a941af83c918b252245d04ff990261c345d98ca727852ef60658fd28b2316445464b05902e31442e886490822211444c83150bdb2df42d94591855e2a1c5ec8bbd145616449db9473111a290c5828a9106c638d454588ad14b24bcc6178bb30bb617b2582c363102234fc78088450bdb2c142f64bbd902e1644a398f0118622a1c5428a8b0df229b41578a8717b2575c2f6c5d11501164671185908b533ea454045918b2217b450893c3191e296451583310e36176c73b95b10b51164638d8a8714da16445de95d513ea29b486b8a2a977b27d45368a2b150e205486b8a808b231c6c1b6884b0e360db45de8a8100e22a0c5438485242e204454886310f821eec2db85909dc3177c6db45ed8e360d8c9b885ed12b7256c75ec7d91dc1256e1b1895a8bdb1c6c02296d529720abe2f695e127864edc34a82af23a23af487a836319a6576c0f4871b25fe36dc8d8827720121f8c3628b8d02ba530422486051ff2177c26a4ff98b6e2d2c2e885df1ff143d6af093b70d2a4f0c770c7dd2bb53af6af093c3276e1a541b195db0fba256a157d5e1276e4f0c75e82af0bb60d8c0f494e71b6d16a64208a2b0f7620542d492cc9d7b57849db93c30bda0d9487a8ebd1dc20bd287ac5df06ca43d2157d5e1276e1a549e180452bd21f7416095eb0e1a0d8c66981e9290241ac11e8763055d57ae9db96d1278557a6af093b72c6a4f0aaf1c2c3058e4a1c22580769d7b0d9475e44d58e364dc46db86c509aa0112af0c5ed209251cc8618de6ab830d7c8f38f00a0931a543af8bb910e605ac0338273258e41222f6d5e12b8217b494b94728bdb17b4ae055e1abc21f6434a8f0128e55786ae0876500ca018caf0885d28e5578638c8320ab834edc9e186952b815766327800aabaf1efc58855d597622a02ae0c76119a556d62e8925592922a022f6c76510b907262f696bf03920b461688076a317)) (q (ReplayFast.packedGroup 6 0x124c783856d089247fc78d80c327363fbc29784eb21162c360d28c3321f21112275cfef01864e6c03888130e2a03cc78d81450206005c3768671133249bc01a84591eae124c78382012a6214bc022856d201a2c3411e84eb18670ab4b2b4b0da01a1c544098035257a2c54a778fe48a5f05147598459018600d41b486bf0a5e3d944438d19201926660a2807101e6040c3768eb308b219c40618715102600d43bc8999186608048098493008a3c1c11d8369279226d24ccc07110261c5478d856d0ce2051422c95310f4e01fc5868f4d29e6512430146ed9c4e01c2081c0170ce21c5440990cd1e9230cc3788203133103ce038867101861c544098145006a01dc5c181fd0dda1e9c1468ea100fa01c403b81fd0ce21c5440980f30ba22ebc614804501e20d5c11d40f380e21c54409867100ee07f437687791706051422c810301e632342ed898d279220dc845c6bf1d66221a78dc14509de3c6a7f7cb4700e13f9e2ed80448187187c0614f75a3fe01da061c0711026051422c80c30bbe2eec4228bcd06d642327a5cad303b2422c55d826720c9386e70d8a649e0f2a44774cacd1fce2b4a4c4c8132381188e1ab911a8187030c00a8071102621cc774870d0d26188c5f8850113113ba60388813028a249c22c920d2119386e5698a4f153628048ba8a3689af412c52040c380e23cf403886711eea204c0a2845901861c3426b8bf12c564f2c43d86c30fca5c4474d44d780e2030c38686711026051422c84d70bd63d2a26bc0711eea030c70d801700e21c34409955d00ba135a70dc70d0ce2204c70d498980e21c3440981451312386e783860502ba3fba4c4c70d1026005c41481dd170607f44c492f124de13143d39013046d030e0a2845901864232338c69d0d3e01da061c0c301d3018c755966881873dd40388813028a1164b1580c300ee15b48c040c3818601c47ba814508b258ac9e992e500ce204c34f8ee92c06156c00b803522621c4c338862d0c82191425196cf1c363acc35f80e9263944c6038814508b258ac409869f1dd2005c439851b1026017433895ff0c8240727bac87300e2204c0a285151e361c343b8827710ed3c6e78d9199237614027a4c49f1ead3c6e29e87a72a3201f4a688f489aff18b4a3b4035806a05142449470806b4524afe88df006a30d46bf8f039ece324272cc36d197935fe8a495fd11be00d4b048c35a58a30ecb9a840d0015237e7ba95d3159500d68a48e7711be57f44089149014628d46bf888d1436355c41d8eab006a27fc1ed840d081606bc005936111c217447248a9891bf4524afe885b150639dc40880a3145e35fc6ab883b1d5627e446f92c518a218b48888a9291bf27e44468a1510220f6c206840b035e002c9b088e11c9209762e88a92806b4524afe8abd11be575c3e687c5258a226c2a187791dae002c01a829300ee396496b887715663aac96c86f9028e2dbc28f8395186a097272cd1b12262051c1c84d7f9ba63c6c1fc85211e05237e46f95d7154e2a943bd934091bf4524446896710b62af450d8e771afe2acc46f8a992c2e1de487e8e5914ed585e8a495fd16f6226cb04c40b19214d068a4888d10b6285455289671cee35fc55188df152643f45388e598e3e4d02051c2c9081233c444d85431dae1e9495682931cb20e541e180a3028d57f64b38acd10b62aba9e3ca0d05664f1a232c4651445578e8918240abc3002c07285b2ab830904ab687e3102a0d6463d53c79d22298a95bc80d2c654a56ab689890b32446a870c71b1051090640a85d1184a0902841c07f034a192c28c4d89951622945484d43940228742c68a4e84b3594c5614241902a2ec46c486470c96002c2d185d12ada1f8c3ef88150e2a1c6c0fc8d4304b2211411581cd278e4ba41208e95211915ae2b3856b2ada55c495c8e97256e3b8a6c4cd89210617442b585692bc216cc94a80f084b357049e48d41245a09648708ad884b356dc7dc93c90ace4a3c12c95f907c2578aafcd4bb14d1578ea1b956d0fc61f7ca65888704a61de4ac189770edd09666a08b0f245a4f2494781d9216e57e412c95e310d557e6a768ac29b1317446c451c591c214dc8e255e9abd257ae0c2851897831f8c3ef8bc0961f2c3c50355e98a3239c40d755e38c1a28549128a46abc31294299807f263157062b4956d0bda35d4ae085d10c9205ec25895e3281e1504af055e38c924a8c90592052c45578640a85b3062a2112aecc6811af9575e554885b158d57564f98d7d13f5574e42d8aacab83192496250b794b227c485b8a0caae355b49749582a5cf1e643cd800a9dbf503c2508d349aeb55b440a87151aea26224e4ca1d1dbe285a2f6c56b2ada205456d8c510ba2192497389c90bd950964b3888490531a644144fb99f7250945064ff583fa2eba4cccff50f4e01fc4cc4ff59fea55c2aafc69b052240ac9048c0e9dcf11a477353ad90e64dc63138bd2a5f3174461852799546157c5425071a0e22a4293ac0ad00ed48c63fb87d6a3d7324444e44a7894e28fa86bc85b21ad40468088a16a337226c0c98898a2a3292c52089a5148503a63bc888e806f03a401b5149a5f2293442f8aa690df21bc54850d783b21f5a84dd19b13f93f2e54b863115493c4e84d8aa29c2f385c4394ef7944627ac50a8a131c6e282276fca0f20962842738c51900c6) (q (ReplayFast.packedGroup 6 0x7640a5875720ae34647d68a1f1aee405454e4317a9862bec56a4221a986088418b84bf95f62b5a18bcafb1b8628e2110d4c3040f2bec528419fa79e3d7452940bd8ec654b480487610ace18fc9de860102b2498a02bc1dd2b71003e34a8057017a13e43988729033e003c103881f2379081e0078207002e4b8c3ee81dd0399067e05e872909f2015c00b87632a5a40243b08695033e191493887db0ace4b8c0dd8221171a324c3758255897e130433a42218e1e52c205ec0570ec654b40e486952aba02f411087431cae0c5c320825502590c5e00b800f2c1e4b8a110c0570f2a3dc400740bd849e303a056c4cf001d015e0e287632a5a402405680770ada015c27d9531122e18b43028797044205740ac80bd050f2084a1c40bd83921d8c34a84fb181e49fc0a2875f2986562c14381d901ee37543ee80bc81ef076479d40bd9b9620c2056c7632a5a15bc9de90090272071430287290ebe07243b0869523c204e4a96856f0c02191400581450c7e18b418b87dd1042130c05e80ad26fe03da261d4c3234e11fc2618a2115aa2a7c51d96ab151d130ea3584c30cfe19c42dd8fba8ce32b5c5288671147119fe54890710125130e5508a2d0ce2291218bd1bd001507163b1952d20121a540e280150ade04e430093bd0c7e191403888130e1a017480e41c58ec654b434a81c500ee015c27d953100e2204c3868dd5181d071618b87632a5a07248048695026a01c4409870d038a1f942fe867f0f2a4c142f943178ec654b4804869509861f6c2b380710e1a203c30184f90e5246346fc8fb3062e176c0dd800f1926067c7ec480f8c8a19042fb867f8cfe133e9748c0e89871d8ca9686050c024ef493887290c7e002c0388317802e081c40741c98912130c18b9009027605143b1875f298618fca9686450c82002c75684fb05a2459c0e48ad715425264a1341c989861914320900902761d8ca96800b1d5a13ec168876103924b7c8b381450c7e51ac18b875f298618b42678a2115aa2bbca594ead98ca51743024c659d2e4ae45c444cf89f61cc41688c650729130e804813b098641040b5860309f21d840b18bd70d2a542c33b8559099e4bc2261d00902762f5c168876316b2402c03b91b102d215bc7564317a01204ec3b1876123a2130c8208731062e181c5eb856f00ed0c5e3b1900902761d848e8904105865afc623800b1d860c5a261c69524b65a4a18bc69505860514a3f9185009a1d8480491d12d06130c0b485ad062e25da805cb5928fe13e4303815f0286019c7c580769fdf18fc2b3955d0c024e6433c85310a1e498a168c2cf05a13e860d685dd0ce9320e0058795190539462e78e509e9b3e8450e83c910ee0ac47d08f4d14393e8615a82b3149e28dc7bac3f30772374c0b288749e9b0f247a1c2f503ca3a5278dc81d064a0a2467f41658a42110421f816504e2019a5a5c69b17222d2a76cc3c90b1e21d2713cc590a4221d206fc0e301be3dd2605cc0b15a5347e2ef8e5900e22aa468f8ad315163c2c53c8abf220220546bd8a9a9ae33b8cab64d1f90224402619c6770cfa19342ac4c2995a221449458c0b828a2aa23dfc7bf25e52c36327864d218926663068a8a81c3038499a47c386da176488d435990260d62370c029159e1fec5698805100e202455f8a9b146e1b841acc35901ce1f0c3f18c0b2ad91f0e1ac85d91f822bf4250899903261f0c3f0965c93331e8c4cc47c38bb22bf42508fc1032659745be82cb059a5552370cad3101228dc4038a9b100a2afc3e18029159e1fec3708b0d048230cc349870d185203bc7c04c299daa17cc2f5831f26552c365698809146e201c54d802925f22b3a370cad3100e2a6c0148acf0ba21b845698809146e201c54d8805157e1f0c0148acf0ff630c41208c332ab24e5c349870d23f91b865698809146e201455f8029159e2c346148c410dc226f2614cb0d15a630a4619c029159e2b4c4038a9b0f8609044048a37100a07b455f4c29900a2afc0148bbb159d2c365698807153600a42e88ace933343342d3898c9093064c76a47c380522b3c3e18ad3100e2a6c2ea88488f87266455f880b0f862a6a4ccc029159e176c0148acf0e26391a424c029159e20246d98a368f8700a460d8ace8ddb073c855467187ce024a081c71506ae040a297cfb913da282419e8a2688b328341f08a2281e703cc1b680710bbe446a0f6c71506ae3b648ac8045020742ac65a826d03d903ce7f780710e2a051422c80c3006a040c49380f30a5e212433885db106d19c69cd86710dda294c54f8a6922ea28ea376cc630f8519c650086ed140914be07989270206030c9cd8fef028a116401a852f0f86266458686710dda2802586ca591522290c7d189c11ae1266655d8a5f0be23e849298a488ddb281c5d289ef13ee1bb44f846719e8611a433847c3941a40345118a0b14261bb640392528ce342c468c8a448a5f4e6c55c9501151e2b4453e90b509d71c1c9a940f381e615bc03888130ba218fc61487c31a3d040e038814501863cf49e440f380e21c5440980c3028a19c4079856d1e3626647ab926f089208048ff953102064f241b48b0c820700d40a2845900e203cc08186ed10261c544cc8f5709263c1c75980c309d62b2c568956b201513ae0a2845901e601c4338899924de08040819531006a1bb440987151eae) (ReplayFast.packedGroup 6 0x4336ab6937880f7209c03d50a3831a5682845c8b1182d421615995448cbb15a432e4b4b8f262d2a83dc01721c120a600b882887d321641f45063900e00aa41bc145106d415e403913ea06f159c8d650218ace46aa3abc7f10ead40762b496f298f70b2c63d4fd185824b327acc5691eb13bbe4038eee8f071be43c1478d901a1e3202ac14500a93eb60a293829f4b0b248b34bcb85824aea0aac15501851ff65e580c4859b05143fe4149828a3e9209bcfd10185031616580c480ef04dc03b413d827a01da076c0ed00ed02e605c8076817702ec03b4143828601da04fc09f00ed02860508076813b027403b40c5859a01da04ac09500ed005600a80c4818f00540634147802a051a009c01302913b46009814681e3004c078459b8c920b04411859b1f5a0c9c0778ed09f5b104461b459b9f5a0b041e9859aa02727d44fc915d1409402e81c8a5c8b373eb403f82c10b36208c1938c490b6a102429994a524c20b040f482f5028a4504a21939f0cf13eb616092bb01ce358c208840f259607ecb8b80768b371f8c411859b065207ecab645a383b220c22cdc0ef01ce168c2cd8823113a55b441183ff1f5a503a7ecd2931f993eb68e288989eb70cfc54381d915163b8645a8afa9bbf42544fe4dd183ba08cc11a871d008912f610d90090ebe2b4456a8ac30dfe12f49498a6903b22de47e64d89a51e3d6c56c4d6f8aaa125426d4d5f83c655b25bcc34306720cfc5028a3b144202fca5249658b6e2e1a25ec75f04362b5425e8965001e2de48044ced8b9250225bcca8f03b22b44561802916f24a3c6768b1d0b9228145bc81ab0ba6357c33b862d1bbd357e1ed91b106ce1102676d3ab16fe2b625bccc5123ca54aa4b2d4c323ca424c62844bd8ebe2b4410d8ad515861bfc54f84bd140a170c4b29293137228ec19d81d9284525963af821b15a22b0c6af8ad4897b1d7c54f800f155a2b0c10d8ad515a2402425e8e3b12ca28ec4dc8fa912de2b624dcd4c312df31c467f496583b22b4456186ff2846549c19a8c85277512f69498dd0855318cc06b8d6e8437003c80487610ebe1d14261932d055212f4757821b15862ab454f8ad927563bba10dc1d90e36086c59494d7251e07644b28b1514ba40e47224965955e2a44a208a6a84374a3c0ec821b191a535c4b28b1513e2297452d90391acd25965488b7914b1086e711928f04362a4454089f514da17044b7421b9b12259410d92211525086e1ed81d913720da40d58441072e4b7c10d49659b123abc4b28cec9b132abc306906292cb36244b289f69b1348845498e49145d33b66768a22897b0aa43a2875f001e130c99681d90e36391c810867f0e62177c71183db1dc2527a154c75f2012003c261932d0e361d8471195b10552408433f87310a5e0f6c85b949f1166350c25e42a9a7920da40d58f9505523eb46c442a995b2527c1ed82a92ad53eb6ae2860d20c62294b208a1c9f2b2aa455688a5155d3dc6547885115053d6e51d93ab17b629a2770d511043526e64dc86312b4628524dcd3b5137105660b1815920813b6e68f8a009d5b02bc7f84dcb9b9629e26eacaaf0e4e2a426e5c0b51aef171c7f84ceda01e221a641c1ab210917e62fc8ad888b311645044bff95a2347c50e8a01146e29948518a8a922f29742af8a588cbb3e542d5413f9022476c07a91e50cba04fa07ac81123b6226444e8799080604fa053c0a701e9203e9da91cf2bbe164c66c80d313e51e8e63884111eb51cc6408867f081a102c7ad467f90224b1444d86718f3632422b7ca6109ab296c4f88a2721ba295a267c631145a0f8452d44bf897e2b4a261cebd0d2a130c160836303d23b8426a44c38d2a576a260d389150d12fead38aa885c7208481b903100ed081e8358c82838b208c3d18b9b00ed02f6a9682e2801f07140a2800f00361d7ca6181c920121d1434a803d017a2b445678a4f29260cbc9bb8a3706720cec5328c85140102f60ec80bd038a0514007943b0ebe530c0e4819f040e2b544cf8ad714a22a345608a9d2a4241dc25f4207807a0cbc05e81c5028a003ca1d875f298607248048745040e292c5438ac3152e16ec9ed91c91a322bc2103c1452986067c2f286ff040e051418bca910443396c55042078dfe549c37f954f0e8a0764433877f0dfe494c82b8d19040e141c3d842078efe1bfc0a5820717fe41ec72d8618840f07645408a5b14262c746429506807b076405e81c5028a003c3af94c30442081c01e92eb1539081e0ec94c31d8a2a3201ec75f028a07240e2800f017a081c018822103b250eca61819f0ec23a2c56a8ad714a22b0401e877f143e494c5338317110a12fe4ef895f028a2b5c31d863911a62baa18bc1f3147207a49fa4221a9862a2c1d58ace840f07640e28145001e1d7ca6181c9033e1d8c3b08745040e2b445678abf149e21a4676957b0442299209cc13900ed0886545814515a607644188e8b12fa16dc5998a9b27f2564431f8eda840f07641038145001e2b143af8ac30392292c0e28ac12986067c3a2886919da4c5c530897d06b64722103c1d90ebe05140e294c3040e2bec546420783b207140a2875f29860724103875f028a07140ec94c3097e1d7c0a281c9033e0714007943b29861dfc44381c5028a003ca1d87450ebe07240cf81d9062e402411094c30d2a2bec4ef895f133e)))) (q (q (ReplayFast.packedGroup 6 0x292452786f91486157c340912706be0f249798a45122230bc2ed949689af171c26b45e180e21efc52181d91496178435b47bf8f7e230e4088d5c8f7f01c45238a43149229043df920714a645544f788c30c1221cc21d8c712352382450548c39cfe290a3dfca41102216dc2e3910113dd1786523855f06d629547b485e1148235ec77e8a448bc329544028a490d020dac2f0930b14a621143df88c325a124865d695be8d6f28fc5258ae5149e455452a880508c21dfc49b89b48a9f171c05a8ba689570314026443b828a291c0c384ab234605ec2008a4b148a159421d8a5122a64b144f7862d236e135e6468a408877061c255817b080201f404084d70a9e28945a2881d26c643142f693690cca21dc21d89531ea517b60d683510889153e0c384ab234605ec5228a4f194e100435b89ef055612c226bc187194e12ac8d1817b148a293c2008c89113e28941468b05096306b464c44ab830e329c5268a4f19fe324451284ab1496135c3bd854f14a224845228c510bda12c2490ca4d1496293c3bd880d194e29243a386b713de24842ee90429243329c52492490aaa45422f6ca4900fe28945268b7d0a6e224c2f68a4512424924582c9ef0d6f170c35b4921949229343a385b70d6e27bc2ee91508d6f29243f48a4b0df224ba2f6c5ed0b9e29048258a428bdb49242d592a10b65153e6538a4922a6204496289ef19460f6c2a78a450ba217b4661454fa1fa3924520854f1415135e2558c9120321ada255cc91103230ec56d9284830f28fc0c38a5100521a9452788b50956324426b85470aaa155c942892122822dec525870f0d262f9c3b58e951d62507a490cc9114a2293c45a8a4d14921c143a389211032385444c4921a50a29443d28b0518d20ce451244d7895632440c386a5149e294451f8d2709ae292c5bd8b05065e0d0c19c89ef144a177416086730452189cb5e892089af29245278a510e0a1fa451f88b509ae493c5124d27992228fc8a08b7b1496206438784d70d26227420981850cf218a43138c1d97e22f9a5bdd2bf141512ae0c38a51147e293c45a84ab28ea5cd45128a4b06722c148a08ee5141512ae0c38a51147e293c45a84ab14922dec207970314492dee5288b0506720cfc5128a0b103a4cfa582ca4f160a2942255c8b52282282c19f84ab1ece4afc52544ab94161fb444b8895237a12aa582c8b5005239f24b0c5c915e9248e3858fcc8d4b29040c38a5114864ca46f48a4e89af20648bf8c9118763f7444e4187947e0514523887f030e29248a08ecf1416291449185651482135c439887717e21da41cb81631866177c4f786a5149646dc3168b7b258a19e429b91d48d4b282c4f78a4321221c3434982b1203639ca26bc187149245045058ecf148a20443048a43242e48520c3ca4f102229340c38b7b0d4a36bc521871f09ad1a960c38f3916f6324420786490c5a1a9c84686a51839061e35388110ef2349c7558961211a21dc86186a50a36061c2ed85d121ca2904522867921fa324444b8f671495258669386a70a4246c44b08a0b0d4a0d8ca424961949e29343a386a705aa2c14512920f12c12c1652186091609349e439885d0c12282c5218d27144a2c1649b8b0513de359c5224d2790ba282c5278a4d0e8e1a9c159896192c2017452087071a4d25860a28a471486157c0ec8a4d12c22b966008ae51cb3469c8a44c0194a6067c0a28f4495cb396452a8c7124fa282c5728a5110224b0a572ce5914aa05140da8c011df63a543138fef14921a545dc8ae504d209cc3cc8741258e13f27f7ce5914aa06d45278a3f24fa282c6388a25066215d277dcc0110e5396660095091ed130060da87671d2a1d7c5248c0118e229547b48e5914a224dc93e89ef1fde290c0388a0b148a017477d90b09cb328fc6008c7114aa11847b4875f1492293c3b28b252576290c72c8a0b21863f449454e59867e3a2c6c1961b148931c640e8c7098031d7c5248c0114a2289493f8a4f0aea28fa600cc010ebe49f4505929d0cfe29547b48a4300e2382472c89eea53b28fc19588112539300651f87671d2a293c3b28b25115a22d452a8a51102219fc6f38ae5139a225c0b186770cf2176c2ac4ae5828a3d145298a4f24fa282c51f8c010ebe2b94638929d116a4b2a94ec1451e8a294c6388a251492293c93e8a0b253a4b2e52892c3907627bc7048a42a53b0cc457b4ae59492293c51f8811103a294457285749803379c0a2887325fe18a41348c01253a1f649b052bb8e0a293a955c5bb14894a2e4f7834315ed49fe19c81b5147d49c610188210ffa0cb2930c5c500f5496eab68d63263e07fc83f525387fe0d3c21f51ff83ce3a5259dcb1316763fd4ab651fd8c9603949f351cf8e0a396a46ad1c911aa3a961f28ea4a3931e1c1f18886a3830cfc2ba51bb916a396a8d6c7112357113c62551a7828a51c2638c7a318e247aa230c8ad149d07de47b81f683a31fdc80286ad0d560744230519994621c1451b4d598d3a1a7cabc46d98db235628c6c19126b912be25784b30af146160ec857d10da2a3a46ec8a511b9349e0ec8d2691e72034479518190fe59d26c4d3c91b11028e0a280a2a2cf0764a6b513faca64aaa407c585101d149e34085268ff31b3c3fc513190fe591a87cc14525852bae3f88aeaa1c35064b03427d828a09f206fd4e901bd) (ReplayFast.packedGroup 6 0x322c6e749bd950e2a24536870121c519fe2ed8b2b0ba219841fc840b1022324444c8731296e05142ef887f1ff610243bc81d91bca19a433f89bd157937962ed8b2b0ba219841fc8731296e22cc01a81d9028a29dc9a18a7099172a5c8f88df88cff22cc662466990c2130430687011526533c553466190fe17447fd85db0bbe16dc408867f1bca1984595889b258a3b5c3168c910c9a0a4c40782c919164ab2330cde50cfe00d443f85d11ff607642ed85df0b6e05140888efb0cc221843348e371b7a3b3c26093171c4639f2767d40510163c7c4308035073e3b3c53b8a6d13e61d2430680b523093b3e4058f39090a369c7a98e231d9d3c7e5388f391e3d3d4e6d38a889e731c1c3808e2315613c7e55293af154d36f643f8ffb1022203c316889c907f218408881d910220514197883f1cc63cf4a8890b7116653241ee88b310c239248094bf7941e29b42c689f28cd32fdc2db85d10cd219844088145241a21840ec8a87098244348f88ab097ef19a42ed8811241a29d2334cefb0222379433f803510fe17447fd85db0bbe20443658669137a44145368a2923e233a45d149bd94ee27fc86e8a348cd3177c4de9577069a0b045fb82151ac1198633f85d10bb638dc9e88de51c6e19fc43f85d11ff6176c2ef85b71e724b143168c910cc219a41468297101e26f46de8e2321193bee77d8e37157d350e54581d91a862aa43068a79221a2ad277ed57b10d9350e5458223065e48346a14efb8bb629e45458de5258a18b44ca4ecf9ce22aca73ecf5510d939c67aa89a49cc728ec4f68a2b0b1a34fc5044de58ba219fc2ed8a6f1502379471b8a971bf2177c4fb85b71022398c8f88a129cc705147a08a929bcb19fc2e88a991c6e2a5c34485df13ee2a042ed8a6f10222a7c9628a9b0cc21c046f2887710e6284c1cb8745123228b405196ad1afa327c653909114b538de7b38c912589385659581110bbe17444fb8a811022088c197858d241a284a6f2c5d11bca2a6a6fccf5525d93796408920d0cfe174454c8a810bb629bc54b8de5153e45048258c9e9bcb17442ed8a6f0cfe2a6454088110e92269461ad1f1193d06be4088845107639c428c8369035d2cae61a8b2b192137064a48a149b5f37a45074c7d8e2a310a5e8c69d01d9065e2488495008616dc5e88123024a02ec0d181db18fa065a6b2c8230c9642e2141c6d505061b420b9c3e502e5349e64890fe99cb171c6b54ce18b86200a647c3330b1931a62df942298b703bc6724c559a6a2084076831f0d3a1bd2620c69d29aa4d325f3c6550ca2002a59ac81f149216c257fc64b0015038640f8a49272e16ac07280e11af1292640f87df15fe55b2039c63b00e50ff61fd83fd001528fe160901e92a741f417e48d59922227a3c7c78f03123b423c7d6110312051a366ca8924422a9a35bc7d91f55074e46488b703a61aba296cc550f1e14b2286c7ed2811074686c8324807f0144286850703a200fa352c711003511862e98afc830f18dc1f2888882231adc2308111144a061c2e8862283db4ccc0f6459186ae20020c3ca43148229142dc93f103b2061c2c88d5b149116460888e23144911e600782e30d9a1b0a19bc71520362f347cf82cb05820114081411188c21c54230881302222ecc5218be713de2fac522818712a504462c88a53180211e408886a5066e2cd4230869314aa202417f8813136a1de478f8df88d4b293c52181871c86292219bd50f0223164423c8a5303b2061c23081111be23a32088ca4317ce27bc52285bd2a2e0bfc2c88479180228fc19b8a550d7e04422c8cbe713de0bfc52184611026235452295170b7a21042ed86a514aa31046f38e090b22282a620c0c31fa6291a5f3c461102606c2171c69b05c51a962308df10d49061e0c38a42979b1ff46374111944a20242308813136a1de40884b7b8d064972582c5d1131123567ef8460830f11845a381868f7f201c93688d48ddb177c5e6418788c21c545bd8187147e3cf423041878f7e177c4f786b7148216e42ae8a0b08c2204c20f833d0dda294c4218357144a483c88583971bce34c40c38a471c6e2952376c9ef083e01143068a47028a29547b28a0b08c21bb467047bf9aca118235bc05d08c1135e24c85670c7e5562230c4d7148601c452387bf0e321adc3068a530bb6323c7238841147e295440b881508c21afc4a48a448d6f2c1451f8a4f09ae1efc38c8a4b15ca176c7238a55100a1dfc23086b7188226d235bc4d70f7e1c6435b89ef1486282c6b38b7b97d62912582cc8d0f7d1ade26b87bf0e322ca435b47bf8f7e388c26b49539ace282a3dfc7bf0d6e254c40a85d11b82135a4a9ca2513de290452185c7149620340388a470abe2914a8b8de48f7f135c4a985fb144a292c52087bf148a12145218071148e157c78689ee92a7292c52087bf148a121452185b900e2291c82b899514aa18b464447bf89ae20545f647a3902e1e8c33f45e1915a308226bc4d7144a205c03887bf14aa292c5238a431cc629046bd8a450ba230fa26bc5e113de290c26b85b70b8e16f45208c5b1489135e5258071148e1efc52a8f690bc229240ec8a43160a135c17f8a55100a293c985877f14a6254c4da4b0585fe292c402855f0d024b4226bc2ff13de29544028a431492118451f930b14a606d452684d712a6483c5c24953836a)) (q (ReplayFast.packedGroup 6 0x30c659836b1fca22b43be94a7102630fc01a88431a862a64318893b1c25350ea538d15902630fc5d8436b818632cc3be94a7102630fc42182e710820dac2db89c11a2a2fac54c4d158abe18c48e14cb395521df45534b9386d62e4a64bc7471af930fe38a8b64986b183488f4bf787de25225cac8a517292f7e4038ea497b351b45624b6597b2529c5b2801d28d92f66a538ba3803a2b4a5cac01d15992d9600e8ac496b72b0c568877b1595016e0a280c300b52d569d58ac296572b7c429d3df104e214a4c0c5d10ad2205436d85b10c9644f22c8c70d1f6107b62c881ec927f24fcb5f86010c0a14ec005493f82822d6a478c08103f24cc246dc7171969230e2569260907f20648d191ea901f53f43fbc8610fdf00749e447ab8e2e310a3d1ce971ef63d1c0a0927a8eb71924931467f903e3e1c2eb80e519ea55622e0c5c9284515be40c87310f3a1e7c6489581001513ae63d925a88ab18b46c743799eb21a6caa341af87320b844f491090849007600e8455035d0b963248d8d05ca14620d7c01d102248dc46181af003a0de43cf879d1c6e324400584a780fe57aa1bcc379258a204400e8845118606bc8aa83692bd201fc8e2437991860de40d7862d1922225c3cd9155225a129c5078a19142627ac2e0916c894f204400e88451c8e230c1ab91551cca00d437b8379094e52e42b781110eb613ac33f475b88d2250453785bd1b7919fe3fb86aa8cc3051c168456f83b24ed4732837125a113ae3a28d572735121e14c953686f3230c00e8811108a19241b195e306f106be24381ae89ab1fbc71041af8ade19fc4088731003a230c26a866109d62a5c32495e317be227c0c79205035d13ae33f84d50cc2230c53a856f14660514552801d10221cc42b2883b0f4627f43168f7889ab204400e884506d213544618a0f0ade28240a28a1510221cc400e883b13d61e8c3168649142615947bc44d5894e230c408801d0ade1d6c33f8731028a20ec3d1862d0c923b349da87f70d0204440a284d5145e13ac3eb44d589aa204400e8845065e0f743d58a6f21ce27ca3d5c7f70d021eac9df8e7a8f570514918885f1ef227e23d1c89f240a57a23adc8110e6215bc90747319136582444c46e3a6c2466c9b1800a8cff007438a8e46894f129c330c01d10223092253c4a70adf00744088c3e894f07640a28aa3094e13ae01a885f0e622b92253c4a71462121c68a84eb16561cc45588e651cf513ae2438a1714be00744088111073244042438b94894f051493c4487803a204491b4217a1d2044200ec811003a483400e8661042e102e2078411192230ec0054217842e102c00e866107b617442ed85df090e129c5168a2b14522824a198a30894f483c0888f3d1f72129c87380b11501121e2ef8a01003a37c42ed85df13e627ec9b989ff0e0e1d1c478443588d21a0c2754217803a37c4205866107b617442ed85df0b6e20440a28223042e527c70a883f1a85085e00e86930e1a088c20586610bb6204465392051daa21240c280f50cf23a543b5821681eb32cc2ac401d8816044443f85d11ff607642ed85df0b6e00745378a8113ee03d4516843514260ccc2c680b5153e34a464f8ca70162296a21ac5d1003a2a5c54081451526176c537887f1ff6204421a8a9f2282217454d8c9f192e1d14aec44358b6e18346b58c3481eb174400e8a971502176c53787a301ea2a7c7118df881eb1744330840b0222007454085df13ee0ffc52d80b12aee450437140b194265ab446d401d881619842ed85df102200741ff87a3081e324405888990ef2388c1ab884329ee1bdc84680f50c1210d47328b11157a2afc6d48ab0886b27cc6b38a0e81eb10d454340b18cc200743d183ff081617442ed80350222388c0ec8145296e4f441ce80b1098239f2058c39d016229e45398a7711662602058c0b121fa39c45ec40b19566441455a401d8816044433083db10fe17447fd81d90bb6177c2db8811028a02c4407862d090e15bc15d91f117da3ee4a4f935127c603d400e8bf7135627e4317860d2726117e22f85788adf20448f8871b17da14bc7314487881619842ed88111132329c4e6929723a90c3e3068e3e81eb43a42b740b18ba221fc7fd85db0bbe02c45398ab1146243744fd40b18ba2102c33083db10fe3fec0ec85db0bbe16dc408867f016229d454389fd14661c1c23493511c92203c50c862d176603d441c94868163102c08881450b6e17442ef85db10fe3fec9da81d90cfe48043ad82bb101e18b4340866107b6204470f8bb70f5624fc5368a7113e618cc0698e4921ce16541878a0f065e121ca4b8b65016243523d5cd4521f91d6e3408a2b145211a424284b70cd343f43d58d7c8817198443f85d11ff6176c2ef8b2b081219fc3988b2b1bca399433486610816204464888990ef210241ed85db0bbe05146e78ba30eb622346ab874523262d5454395f114d92d565aa89f31c9228a23adc75b15853796334866108122cac43f85d11ff6176c2ef8e771e11373e2e893b515262a0454c8a2d153e223473b8a13193e322e1598b848cff579c54d46698cc2102c4088c9111321de4204873116560f6c2ed85df0ba219a454d8abf140229e451b8e4921fa502c8f88ab48cd3176c59585d10cc20fe420588111922226439894b70ef2051445989bd0cfe29bc54c86690e92) (q (ReplayFast.packedGroup 6 0x52fc02185b703ca0d840cb9203002e450a102c145007a2aec054839b15ad07ae0a2803d157602a456b86fb0c3e530c06fce5b152102a60a2803d00e21c5440988370152281c06f8a91191a17445d98267154242c451140df828a2a44569803d1576182430f8ad91a8a4f2472140a980e21c542ef8836814b1724608403d828a00f430f8ad8807b051401e8ac500e205145698861014a2b5c7cb94c315f500f60a280a914d6187c01e80df1446467ca96860903ce051456c86932b7e003c81e8dac807b1a4c05281452a5a079c02d803d2b7d02a605480df8d2618240a2952d0c3e07ac56c81d92b7e1d14007903d00b6367a054c1450152281c5118ad3028a037c79e8ad681bf051454882cd2129030689d800a81531c4405491952a5902a6054814514fe051438886932d4a2a440a28ad715b22b4c9b38de881531c4459440a5828a26a451180a5147a5264199833115ae281c2fd8a6a814b26a41028169063e051419780a9014a0e9c34982e90a820304af98ad7018e1d3a060c20305d2200438883fd23562e6c00487fd01820434a488d0d01bd0e9e05480a5135208140b4831f065e05145af80711cba0e9c56b92692be6440c1fe40a9828a1f6440b80a915ad02961028169028a26a4197943916be01c41d38ad72be60ff44d48145287201c456b95f3065e08140b48b5f074e0c7c32080a4874f032406394d5018a0c9a18fcb5f29d10296102807f07e651a40a289a9144650e40b4832f0c0e029428984f90a72019c15681e72b5e0c7c2da805b15ae0d04b769460840b051419782051cc62b5a102c2050e8a05144d48a23104e57cca4c8341140e02a43ec87df0fc21a5c34c94d524ea4c3c09c8a5517e2530c1d340a9aa5a05144d48a23104e1a94b528ad917d24d9c0544205840a391cadf4e63844601c2102c1450d2608140388ad6840b1a6434b86930fc21f7c3ec81451352288c41395f329320d0400d8a07040a49d409c8e470d92131c6504e4783ce54b24d4c32f135259e48d282fd236256fa4d4c32f028a26a456b871b1d7a210a4d4d67902d20cbc30481451c8e0bd43f095bf001e2fc45668ad913522b4a723c827028a46c4adf86930d2e1a6400d80bb0d92281c28e8343261229aa054c32f028a0b541a095f32932281c54880a9028a54b476581e7232a0ab4550823514fe396c101870315892d5e0a08b569c7f0b1c3f24e3787ea572427996a89c431b045f487729c37080c11a4e15a9d205ac0b3944709f649d26fcc82128be58641934df18ba655b46b24de5802e1a8c4074dcf84e6059c033474f818a1d3a25fc4bf0912386a65accb5110936f678989fb1462444454a4da9891226d26bbcc151e263f2c31890bb155935169478489033d350e76d8a8b15521f2454d4d159402429c5324cb5910e133e267906e897f4ea425f42f18d2a0bc474e90090d85323e2ab847309c930fe79a8a80972b0b443f246e78222067c3734b6584d21cfa0c5c18b1da1219659e9040885f10bc7ae480f8e7a1d0429e84fc8fef3e243d446cd871a101c202800a8b7b020403e865e885f1224947436b901238b20d8c3e11ed5016e02d8a9081a30d8c6db40cd81a20334585405b80b62b640d8871b159a1c7c7a541b1959a2b4c08993d514fe2fac5508ee90362204cafb8ac4836339dc088836b17d62a8453581b1140e388c822436b82260dac5f58aa1194e2aec6468a7f1e7a43f4562436b8226329c55d8f2115421c5438f8ac521fa29fa117c5d11849016e0ec8acd15a600d43a4842f0fee016c436839706d61b3438d886f17d62ca45038aa10b7a0764b21857d144602bc1178bb28d9b1fdc5668ad3157632347e7436b80e212244098111073e0dac511405b8fee18344328aaf00e21224409805b0e1a088c1738b2917660cbc9078a072216288a02dc60d155e01c402e805a885f2b34569874910c2076401a88670c1a2abc0388489102648a4217836b976601743868f06822700d4089836b003a2b3410b88610e922d9440781d915221b341764b65822600745668b65191a204c5f68f4a8d9b48a430691f4842f044c00e8b65102630fc3bc81b100ba011479e8217172a28f210bc01d02262b645b28813187e06c450386cd154229ac647888d042d323e089801d14d630fc5b2881315b206c45038843065e01745488acd201a0acc8858f4b073239dc0884c7da2f23cca5d1ca9f1502390c54a4b9d817649d25cac813215631f41018357196a1f84192826d23051b3668a8b6486d72e8c089c87f06d63b6c370811315a2030c65986cd146e2e546a18a9b01a6437a5cad4a7102630fc2db88408d9b529c4098c3f21e5044e4e0836b1db621fc366900d016a529c0898a37172a1224659860d1ace2a6c7f68d7717392e5676d8c8f0221044e4e0836b1db621fc366900d016a2184a5388130ef2188ca1c85b701e6044a582cbb328411b361b58edb0d9a28dc5828a9b01a627042de94a7102630fc5ca84891fa632ca5cacd1f10fe2ecc70d4b05960a529a366cc3f2aed0dae6a2877d06d62b2c5ca94a7102636a4b78939b01e61b326d4c5df1a8b529c5a389c10efa21fc5d2836b15962e54a538813201a35143068aa709120444b4f82651fca2fb49cd8d189a8b07643be836b15962e54a5380351a8a2eeca174d458efa21fc5d2900d138217446b38a9886d7) (ReplayFast.packedGroup 6 0x13826dcc71d26ed34be0ec89c71a5e273c79d93769b5b0764a0489db0dfe1c144e98e2b139d36164e18cfb138e01b403580690096011c02494a5129e396c69ec70513b534be0ec89bf0e123132676c32f19da26ec1a18339067e26ac4d989af19f6341611089c699f7208c2754ced85da33b44d98335067626bc06e89aa99db08844e38b0b135632960218d8499330bac4f14b7185820f249f94b57903a0b046e24b1f8efe1ee2585c5c913851ed63a387b4885b0ea42164adf83b23f324b5c8af116a278c65389ba832f22b40cb4777879255fa39cc8b513b51cbe74589c28e5b3cfc3c744a98fda3a8a232c19713bd0fde077935c85db071c4df42238d36127c37a85ab231a16c2110c5bb1385071e2e289c281bf09fc15140bd81be281c02d8ad7017a1a5455d83c50fce33b454840df80b62b5c05e869515760f1435181c705da11dc54880df02e20fdc02d8ca515ad02f60e3805b15ae1f9c05e8a230442119455d83c5044511960ee95be844302f451181c700b62b5c3f3822108ca281c1a084a91f99119617681c729d2461c05e847700b62b5c3f3846515421cb455d83c5297e03141fe92b48e5b071c11095be88cb088405e81c705da11dc02d8ad70fce1194254c3c516162aea232c05b15ae52fc62694d507ef507453f43c58e0a2b4a110c2ed038e53a48c38221017a288c23b805b15ae2eb42798ad308ca4d7ca0b82ab078a019c09c81ab0c0218fc55083f71932281a1fbc3411b710f16511805b15ae079c1398abb15ee52641a08d3d140d02f60e382ed08ee088405e83c503ca2eb4279930907ed0f1617681c7017a53a48c3835b08ee11949af95c909e64c2417e82451d3a019a05ec1c705da08840ed8477058e02f4254872c817b076c23b82c706b6016c56b8b57078a2a4405e8567169a56fc55080dd0b765c045c3472dab123e249af44cb839e375a254c477058e13e49de86410c061f7c2659469175a52ba232d5ad0c8a18021fbc0671d3a04e425443898d2a2c7a1bec2c123c50bb601e8abb00b62b5c56989e1152216ec1be41c7838e016c56b87e70e8a56f4176437d8b8a2a8453f84d700350bb60078abb00b62b5c569870505da0df4300863f01bf2a8402d80df15ad0df602d837d15ad0bb602d8ad7001e2aec569870510c20bb43bb84f32aba0c5a176c22105da016c56b800f15762b4c4b58271078a4a7ca3481a528ad0df63828567062d0bb602d8ad7001e2aec56987050fce288c111cfcd297e0d045038ecb062d088602d8ad70442003c55d822305920b0ca4c827d95ee2b4a111c22104461f7c35086a30e5a1cbc0a1905f0c09088e1108745038e016c56b87e7044609441fa8e0d0719088e110822329d209f45cc96a916b213cc3029531028509f611194e904421d140e3886107ee4d7c27c827d0e860dec1c4893f0c120bb213ec4f907ee53a411092690c0e555c67d8142844708840078abb00b62b5c3f3825304fa2e2439c935f1e8e150c5698ac515be1a0411183f30036180c1be846516af076c68242238442003c55d81c700b62b5c5cc838d2aba0ecc51182231bad1ce61fb966484fb1ca427c95671ef5088611082cf0d465a2c7828e3707ee13e49af422184fa53a4437952d05a2050c70d9689127d071e4308f5d27824a3c69781c710de0b4439c8f051c3609f4a9641c790c23d749e08d2f251e2d5c54887cd00b62b5c0078abb15a61c140e38b710ace08825b8c05b15ae003c55d8ad30e0a2dc477183f526be4ef47a3801a96e3094c351874523622cf49de90c525124cc20e3c05b15ae218494793c1001e2aec7ae8ad30e0a4a445b892df038e3eb49f04b7190c24a4402d8ad7251e4f040078abb1eba2b4c3828b570fce2dc46d682c9058652fa6d6ccfb2aae54c412883f5071933ee27d969919f60fd4934935f0bfe1e5400d4b7185a2050c1c9826b16e134be947862102760edc82092911b5909f61da827c96af19141fb96f490df1a8427d84772a9254b239cc4f30e724b7c0338e3716ae3bfc13e483786b631aa39cc6a10d46050c3f0873909e64b7c1c94669855a019a232c05b297d0e6e37f8f2e84472a4402d8ad70fce2a847fd80290fae0b5c745405ba7aa119438d883714fe0e6cad88e230ba2281c51e8aa100b6088c86e8ac480b711947118a3d0e3656c4503805b15b22a44197836306d2288c53582b31a5d016e38d8e6f00b511963348464906f21bc7fd85d1106d19a672386692419391e3348abb14fe2b1437e86811c8e2a842e88ad300b621145488a7f06c60db41ab8a23140e35f4704875115b1391e5628a7f152216e4038886f0cd22aec0ec8ad300b6267456c927d1076288c5038d29816a34a2334c26715762a4453f881510262a8456286fd0d022b4c334904e9c373c1487c4dad8c0a24fc27d82d089af173c26b4d9f869e386a5f4c0ed24e92c2e34a95be8e9f1924a4e874e9353206441f84210f3a54e2424c8190f2610823a7c81b23ca1b8e56d800a8d4b2a2c3a88a848bf705ac9f545eb950a18345514539933e257c5854421913622642008c90874f2074371439b8842212a19bc5eb10910c7e1b48db6859b2294ad542059516424476d41eb914a065e00e89e681531a6c19b401b828a2b140f58aa1007a2aec0548ad70df6006cac7952d0c3e530c54882050b9217145038a7f1d96))))) (q (q (q (ReplayFast.packedGroup 6 0x22e034806b009201b4023804b01123f0c04289df0116278c4ed81971376041c4f38c8d137e04dc4e58d7b1385041e04289df13b6065c4dd83691e461c7c4df806900d601240368047009602247e19067129e1a0493b85b70dee041c09f89c3192e255a083c0891c3d022e04289df03d6276a044c089011602144ef8f3d13b622b44dd4089810a277c65e808b010a277c0448087065e0da41ab89bb0f6a26ca045c465010b0124025806900d601b4023808b129e34f404285a113b622a445788b513ce278c4dd810707f20b2c44e8b0d1135041e39c872f137e16844ed88b5137622bc4f188a913ce02144db8107097626ac1b381ad12d611040858555186d25ae59786292a2512ee4e18049009601a4035806d008e022c4a787e909761702083c5a113b622a4959810713660aec39c89c30abe1cbc4df88b5137622bc4f18049009601a4035806d008e022c4a784bb1c4e155c31389af165e26ac481c5c9016a24e239cc9c30e5e26fc2d089db116a26ec45789e3020e26cc1cb8bd30792155c31389af165e24644d5472f8092012c034806b00da011c04589028b430124025806900d601b4023808b129e1fa42d0408b897601b403580690096011c02489db12d6022c7e181c783b22bea045c08b13b625ac25d8693057e26bc3f681c7124626fa0e3c69301160afc4d789db12d6270c0e390951355071e04281fd13b625ac3e5872e8117276c4b584bb011626bc3f6883113b61ce438589bf010a071c4e981fd161626ac68287cbaada19fe24c867e8e73022c4d787ed13b625ac2d0c4bb1f99071e04589af0fda276c4b587388117276c4b5882700da01ac034804b008e012404589bb03b216840e389bf01ba026c39c8fc28b43276c4b585a0811702140f78107136612ec014808b1d0a26da045c1e913b625ac25d808b13ae1d8480491d1082a270c4b089aa81170b0c3a289db12d6022c4e187cb13a61c44349937f117626aa3e5c6ff1b0d04263ef956d03761b0a042c9c30f9602144df81091791240e4a789c302131fa42e281088f9702144df84bb03b2270c2e288308f6b0f8421544e18fbe240a042c0850f6a274c4ed84e1139e1a4c5d7872e8dc7385c59340858f6a274c0428cfd13ce1f2c4ed88b51376468c37147b5810a0224036806b00d2012c023808b00922c7c67e89e713b622d44b586ff1376253c210877918fe476c3da4c7f93ce10843bc8adb011201b403580690096011c045804900161e643dac7b512ad2c7e25d81d91b591ce625d8afa84431c740f482f50fc231fc1634085810a088439c89e710361cbe4e384bb0e5d1ce6034806b009201b4023804b010a3f0c58f822199fa279c40d89c704421ce258fc9db0112022c37f8b1e810b206440f89e7138e276c4548221010a32644d54e0d9156493a6d6cafb13b533f645489da993312ec036806b00d2012c0238049106232643f4894e99db01dc0334c998fba1f6425d8831106a1fb437b937f135d1ce639c8bc99792273a39cc06900d60124036804700961ce47e14bc992d6276a042c107136612ec042808719f91ce625d88028df70d9c84b42cb8fba0ee46ab8b9910ed041e25d8107135e1fb416588310df63412165c2cb0e7226ea37dcced10460b2c4dd84bb06aa039c63d956d1be24c7c324864713ce002c45582f307b659fa2d0c4bb10610b2e1658c98863b06b41a785dd0e3a50740218f51232a038c647806702ce05a464a800b0aaa3e4c7d042cb9a0a041c4d787ed09760c744f182cb0af6279c176c8a310610b2e034806b009201b4023804b05da0d3c4008fc30b420b2c70d45a1820e26bc3f684bb07fe38344f3431d994e0bb608389af097601b403580690096011c024894f17920b2c5cf87090df626fc3fe89d2859733b4165831d283a0bb2165cced0b6e0b2c11089c7069e039c63c85a11d0241fa5e4c049009601a4035806d008e253c1a78c991b5a276c70d89c70b8626ac0d68bc909c1386e95a8cec9c1b276c6ebc8a915f536b61ff89e7020e26bc3f684bb13b636b47514c99820e26bc25d8b9f1b5a276a270c4bb15ed041e1a48c9909c2041a697cd610b56076cab64109897645ea083c9ab193212ec0428087020e273c08494a4820f26ac64c84bb010a021c0838c99097601b403580690096011c024934d10063f0a64ccc9919db2c2c4d54c999a0a24b61a48cfa897733b425d89b3066a0cec19c89af135624b44dd40938c5a024a496c0dd13b624b4457896b13c60f240da8e270f82544a496c9bf0e164f644e78ca7193112ee676832f1a5e26ac1a08343135e26ec25d89db058201b403580690096011c024892d040646b45ab894f13ce371645494ea925b276c6d682c100da01ac034804b008e01247e18dc513ce25bc1ff8957125a3c6c929492d81160f244f188af125937164ed8089011622a43dc44bb93b60b043bc8dc513ce36b425d4dc587fe275446a4d2f99da0cbc27089af067e1fb44dd8d2f13b636b4a0444bb8ef20214045877d0efe275c4e9820310421a6c37a8c4308fe1c5c25d89be980b1a6c10188210dea009c6258b9b180a03126d6c70b0e0a1bfc4df89cf13a636163fe91ac9a5f0cbc67684e1135e0cfc69744e189c21ce4697c9bb035a276c5e4c8a913ce2d1466844e199f636b43ef81d91b0a34bc2ee8f3b00862f2405d844d08a6) (ReplayFast.packedGroup 6 0x1b3c5498ae314b6215c5ed46cf9a3e204402d89ab0efe011c3678a59150622b477746cf9a3e204402d89ab0efe011c4d98a710d9e3bba4d9c9ab0b72121468f881100b61dfc0238f5f20ae43ea4d7d28f27920154a9049ab9a3e2054023881100b6205c4098a97154a2984ab989a7915a252229ccf0d13f1015660a86311aee2aa2023c8151026015201fc0470a7100b60168047007d033601680470199074e02381d2934700b402391368f7f00b402387be87e300b402383f0916f011c45b42dd808e00b416e429f805a0a7a4cfc04715d5266e02393929333011c72948bf808e22fa30dc0470c350086023802d004118f6023802d0c791416023802d0a0904ae01680470255265e01691289327011c016901692bb00b44ae498f808e43024c5c02d200918660238618917b00b445e4005805a001245cc02d1171261e01680471611235e016804711ad234e023802d11a5233e0168047119d01be016804700dd014e0238052919b011c46648cb808e232a464c047119125b640980711022016c8238817102a28b4517896d1c8228ac6bd8c8d145125b640b8815145a204402d8a2f0c62261c088881312d9261e40b89871476411c408805b146e1dfc40a8a2d0ff6262c72082cb09120f6c51788572481262e40b8a37102a411c408805b091228b47d48a2e930f204402d8817102a28b4823881300e228bc4c38fa9146d261e4528a369307150c32f497f9e0a144c6f24975ab9629424b8c7430a7655ba4b6c85921c1259e89294e4840f1c5c34d820692af207c5b5927a89770d6c11041a189763002090c1a101ca04824a6d05d1535141e283854c901749f44b3437393322aa20a6c017250d025e1b98377029a025a400c84d25351f0e1ed894c8b2f155c59740498c9219da018c64715fd00be3858ea2805b00c44c9802d131e1c44024402d933600b44c18597133e00bc4b685c929d50e9624c8717069e3b4c58d8d3317a101260168048820b0d3c40040498062264c34989830b2e267c017896d0b92076484a883112e20cbc19d8048805b165c4cf802d020a269a017c02d134e165c4cf802f020b22a44cd402f9306165c4cf80311326266c6f4897f12f600ba024d37712e900ce1d286f0805f165c4cf80291366261a016c80b130e260c2cb899f0062264c01680330c922cec4bf85c5005e1bdc3889007131d00be2cb899f130600c44c9880b130e192459d897f0b8a255c4b8802d006600bcab691f3131e5c04803402f8062264c017849f0c922cec4bf8597133e01244b683410209012632488190ba616bc02481710f3e0804a9741058b2e267c2e287c2805f165c4cf80311326192459d897f0b8a00b40178a491b1a174c4b683410209255e40589870062264c4ab84990e2e29243248b1292f71c5c24c85d701c1255e4c1880b130e25ec0a2898b0abe07642cb899f12fe17144ab857892f705144c580311326182430689a30c9231444399735187a5a3c005851b030a19e2405c9830b2e267c014880a92af00c44c9845d08d237744c745978062264c2cb805d12fd165e2cb8987130600744d3880712ad1f0e016802f0209165e3e1859712da00c44c98fed12fe204c016802f241a35d40f689710a5e44544c147c380623cf44c9459780621f0c4c94031806226ac0188597130e25ec4cb898f0dfa306c4bf49978b2e261c018897b0dee260c40a802d005e210c420832f0b6e17644b691f1020a25c24bdc597130e00c4ab08681265a263a018c1d9133e26bc4d38597130e266c018896d137625ec62886ff0b2e261c01983ff203225d48f292a7132d26ee1a18ee0806326bc4d3899b0b2e261c018897f0bae26ec37f8597130e26bc4d389c70ffe25d24e3cfcd249e0cd44bd80dd12e126ee2cb8987103622d44bd864918a222640d688e1203100c64cd86ff135e269c2cb89870ffe25d401889bb284500c64cd86ff0b2e261c4d789a7103600a40188033067225ec6d386d7132e1de48f290191135270eab689bf90460d5463d49bb8b8a260a4d7c99b005226ba4dbcb3d04a657424d5c805003a269a405c5851365001e0f480070d91165e4d5898b0aca202c0178033136e267c2cb8631003a016a4d5c9ab133e26de4058585130626ce2dd9188935f00c401986ff2c6d26ae365807092af16142dc918883771c3c349881f093230e437884db192606ec29b956d1971253e71d94228f6b28ac2dd8a2c8e7339645608ac929f62942397d4b315a917aea3384190532557a2d0c2c104063ccc1a4934d21b2356417b44bb9e8a217c5564465a98a29bc2e28a80885b094c125813d026613c403341eb80fa01fc3669452832f0f84b4b85f8827f06849198bee821722946a14107a7fe2a7a045c69b0dd6597c9048dcc81130f9c20b404b809628ea043ceb300d50216036900b132217aa036d0691c8901ae6d48cb480d31b142248b8c8097390c51840498cb64b72023c08513be022403889cb010e276c4e3808b00d201ac024806d008e012c7e1801d1f52279a043c08b00d201ac024806d008e012c0448fc3010a277c04381071376042c1b18357135e26cc40682b3027e278c996894f138601c44e58ceb136e123c5c28956827f02144ef810b06c626bc19781071376022c216410b810a3c744ef4107810a3c844ef408b810a277c4ed819713760da40458f1d138d)) (q (ReplayFast.packedGroup 6 0x9f613e8aba927b0d54a6a832890831c147e6483b83020624092426d847209b411d472d9d162a4a332c6a3136d0d4e0238353180e0fcc396937a8bc3016c01a928f091e3da2217c785130d040e8ac810284bb097438a8a830bc22a8c02388412b6201742e88d3f13f229c441d8a9284bb2aa42f08047154a097400e88410bb6174402d893d14e10976552894b04ba29742178aa9008e0074332805b108a2014456877f06ae484a4a5c71f14e22aa42f0801d0ba2016c49eca930efe43ea12ec42f15522a0c12e86090bc22a8c023836910863e3c38f8aa70f7f412c538442f927a2a9479e8aad0bc22a8c554825d003a3e5449e8aa5085e016c54186170c2a252c52e8991142a26242e88a93181a1efa4c8ca5d155217845518aad003a10bc4c8493d803a016c55685e1154642ec554483ba866285212ec25d1505209e719805a84bb09744fc8739808e20ea12ec0470e7228541b18827155a210c780884510720972413caa910c2209c00e8f94904f21842f08aa3003a4cf239cc0b50bc22a8c39c8d9714e11ce66b38c1b1525130e1f69058847b114458f4119808e1c6c83d836303d2034411e8045023231dc69091a505fa0b1c66986c504ee11c42618772851320248bb423d83d21c6c1b18239047a0a2449e90751a46480a2f0c8271352297400e805b166220241f08b4b154a2d4c55487390bc12d4e554801d00b626a452e8aad114e4a3c5a58aa5256e2cc25a5cf5f13f22cc400e805b1352297402390f515262d2c556920d138d2d2e59889a914ba007402d870d07c220245548e6f287d2cc67118a2e9353209c4d44b1f893659124d4c9e715551ce65558665806a00742478f6900b519861618e24888726a40da887710ea110c1fc83ff1472051455581d9151a157c39c444395922b040a28aab10b6148474a8629194e31441358443156e2a3454e86610cca10ec6448ce9147119860a284cf2aa20e3485186608a7f38f48cb83f92a7214ec29f8b4a91eb05a41e882f683eb235c47a81f49637011c4224b0d96ca4a02162c2c516d12c2e0ed951a96130f242c7887a95ff1a6c575c7950e852b8e4f987071db5279e0238bec93c707f45984319818a0c6493a49df881e37ca4edc6a30e81275e50a91df148d141e37f87890d121dfc40287e71e9e141a3c4c8550efe20145a988848a0f1f9c42a86ff0efe1e2443385070f611e2637f89d710aa1dfc4028909110a2014469817f0f11275e42a877f100a09fca0048138226204a4e9c6970d3202ea4d5c3490b76172454c8cfb13fd269e3bc8287294d25b6040834f07fa31b2479c9fd0b862a5a30cc9fb0b862a520abc1570c31223e5648a1b066a28d240bc14100fa433c1c7902f1c2a0f6240acad715764e145624813a8f62b22408c80523de0ca23fdd4e902861812367c8f511ad14e60b885ae899f0fe416544c19de6263c62242598fe623ca023c4cf191a204c2678259194e06d47328035102a011c76681d912da1fec3ee84c11d2a0f2c43a874504ea1ddc6ca91928983204c2678259194e06d47328113006a2054023896d1022016c3fd887710e6374c62c83970e8a04441f3888f0c5a3f2c61f8f132816318490089192ba9096636784cf102a011c4b6881100b6096461f8a8f142202ac088810b1bb1096612c86cf099e20540238ecd12da204402d84c115262ab46468a71090a205c38d8b290a71205e50a8aa32176350a260c4cf191a09643678811102a016c2608a131af6283a260c4cf1022205440984c1153e0da460a871b10962ca42db8f4113ed1306267881100b6204c2608a7d0c1a359c4f98b290e365192260c81100b618c44ca82598d9e2044023928f099e20544098a97150e2b0c2608a191ace27f4594871b1a8609647218ab0901730d455846cf8d9e133c6468815008e076440987dd0fb2576c4058a9714ea130471c8ab090171f643ee95db0d9e20442678c8d008e205402d8813182a519402a89948d9f20442678047251e205476681d912da204c3ee87d9150e2a04aed80ab150a04443409662899f204402d8047099e2a0c42b896d14b2205461f9324899f1b3c023896d1022016c40a84cf14ba2a4c4058a1505663c2c47789f89017204402d804714ba26ac55488ad134e1dfc40b87fb111a202c4da49ab9022016c0238a5d134e205476681d912da1f743ec8aad11e6285455490bb2bb62a8a267c9a7008e25b4408805b102a205c40988571356133c35f89d713a617e24ebc3e11d9a0764446848f278d26ae408805b10ae205440987fb1356296c3188fe9111d274e9e49180939722e446449ab9022016c40a80471d9a25b44d58a9b1db618c488949ab9022016c42b89a70ff617824d3c81100b6205c4098a612ae6204402d8813102a2a5c0238aa5150e26ac4fe89a71a3d26ae40a80471026204402d8fcb152e44444b646cf902a011c4b6881100b6204c36789ab152e3f2c543911113f926ae3678815008e3b344b6881100b626ac4e589f5187e3de453649cb9022016c02389cb13f235ec4f949cba78a272a4e7d0fb14e1272e4b68815008e3b34408805b2552437453849c7914e0f8468b8dc0937727d468b8a109367016c1f093c51dee39244fc89a71db526ae40a804712da204402d87fb14b60f84549885715362b8c61046cf902a011c4b6881100b61fec68f89ab0efe) (q (ReplayFast.packedGroup 6 0x18b412e861f20423aa21a9c2b1003a016c456841f0e722a041a980a927c50d4e00e805b00e22a1c7d4825c8563007402d80471762174442282b106ae28ac40487151dea5222158c0470ba2211419782d50e72090400e805b115a0e6415a83df10b242441ab912b13d908be0468035022208161cc82b5040905569208a9a806b023408381ed003a016c446848f1aae122473b8035022607643a2825d045e05541ac82b1156a3b6c53c8a8b08d2153a158c3e124d508be00e81070912097473b848f011a07b402d82c9026e0ac4117801d09120974023805b151622b41ab8cbd108a2a1c2e885a88563044c0238a7306ae32f44228a750b6e176464e422f803a041c244825d1cee04dc046805b045e2ad4456804706ae32f44228ab11f52327a117c2ff1aae1d142478e771afa1a0c7328e13197904de02386f721e5023608381ed011a123c6ab8e770e8a04dc1178a5714ca298c52f870709ad08be24483b906a504de6ab8745091e39dc4468155026e0acc1ac4155946e28d45188a29086a28aa09bc01d00b62024244825d091e39dc4468155026e286c5c28a16826f39dc023848f02aa007402d8809091209746ab87450e7204dc1178a5713e6374c30483691ace3274422422f808e08bc37b870710860da453241379cee1ce40238a5f026e327c612422f9afa2e147328f3d14c505562968a58826f297c4fd8d6d1ba5023608381ed008e0554117810703da055409b8ecd020e07b4088815505620d7c00e873900b602344f38a1713f62a543d98a30811b041c0f681550562011c5f681071f5e16dc0f6801d026e097402d8a73152a0234292cf3d15610d7e0238c2f1766449c4f3883915290ac609b825d036a044402386a70a4a30bc5d9912706be0f2437b8ecd0db6175415882bb0eee28ac51496b118e51b6e023912717661bdc61783c906be06d416088390d4e29bc7f1925d1501175637b85b70d4e17545378fe312222a022eac01d1d6616dc0ec805b0222216439c86311f4e470a292c1110a4a14b60da8a8b008e0da479e88450ba226f2292c1d9036a1ce429289ff1402250457190648a4b007409b825d03b206d402d8525141e29dc15a86830abe216479e8a75100a1f5a292c13704ba157c0ec81b508d2171c82d86a706b3272450d41558e7227c41ac815500e2030c2928a59141a02a47044359808e0d6429691f114bd14b693e85d514c50d6639c8a6514ae0d64531852d0222283415a801d04ba27c402d804714be076448b8a59016a171c36d8beb1086296c1978631236e3ef453046db8e36297a2eaca6514ae14b6383874709af1a0c6be8a5886b328344f88de71d360764824891714b23b9c52f4025816a009218fc7451aad07b60238d5c820f07b408385d51b660c7a012c6f90d0214b475d91c9030e00940fa431f83da041c646871f003a135c6a28ad9147617e44048b691586126459d835917a9041e0838a9f063e2c6c244801d15b255ac51d81ed0bb6011c60c8b772935041e0f68c8d020d17665de8810842f3aec5614107803a2b640838a9f0fde29a400e825d15b207b46a2893b1dde28ec5aa8bcd042d13ae09e838e86b3011c3bc8bc5042d07b62758a9f06b207b400e8ba7109e0c7c56c8ad10152177c5618faf135d13ae8918359951e2e9c12e855f063e42d453e81d9140a171c1ac905b14410d660f6884f058231bc00e8ba704ba2b6453e8a8f140a171c561884f1df22f220f6cba7151e29f400e8ad9008e07b454f810706b24834475435994fa2a3c0f68a9f0b72007456c8ba7020e0c7c12e855f109e42d4abe8bf90bbe188a0f6c01d109e29f418f8ab915b213ac51095c103da0d642ec8afd29562b0ca45847f0dfa58120f6c84f063e2a3c85a8a7d140a07b42e3890a89d7213c00e831f14fa2ae456c933329562b0ca4586fd09d62f440ed956d188a11fc74486db0fde18b48984bd185820d5c023951b1a46059c5a696b323ae340a275c84f06ae011c2754bc9a5f22a7a5d3c31f109e2c6e03880a901e5213e58d8ba7109e16dc51d801d15b217445e48aad091204448838f3d14d12f265028a3b153e034c00e8fd315b12c6e5d3884f147601c42e88b1b153d2e9e2ef884e91d72654561480d901a066a427c84f11d62e9a485c0b512152e9e00e807115862da656c8a3b1012362258dca8f003a097453e8a050b8e4aa456c495b8f0e3daa485ca8f03b201c45d3825c91d70da458d48bd89f2002a406c8cf11d5014e2a6805312151aee6168fc088f3064c61b431f917a1a4c38689e7003a2b6418f8a9f100e1c6402387ef101a256c24486bb206e11e45658b65822638b235dcf5f140a256c2448111063e2a7c4f386ba92b720344f387ef063e2a7c00e92c8901b279c3f7871914fa0c7c54f8a8f0b7222f400e8ad9100e558c244825d020e20347dd48bd9586279c18f8a9f003a2b64038825d15a21fbc7d4480d92b63bba18fd0f50ba2007402394ab158601c4967831f1b11135e26b80708e331c640238d2a8a4f11fcb02448b901a1be46228ef30a4e22f42454b53893a2d2e40c8ff695d71a5c22586c09243003c490447b8d362e5427d8aeb181e11ea598c15d0f1d272e05980b713952c7e031939109e6352c982902c8d6712142ca83050d6526de2018e789353299419c8a3693233e747b48a5492970d3c3fe820326e9) (ReplayFast.packedGroup 6 0x174035808d04ba183400e805b0096229c3868bbb0bbe174404289e727610216025801d00b6011c582408390e24822035c01d00b6012c0358f3d284101ae038825d0c1a157c00e805b0096229402e8d1f140229e46728ab480ab007402d804b114a0174023886106c648344228a79156a594c2e892192d89012e023805500961f8404285df2c5e0d9468f9123108e022c04186a30d421a6c05d8071234a01ac10a893c81073d54079801d0106016a042c04b0116021434d80ad0116012c042869b1eaa0074910805a810b01541b1801d00b6022c02e886128ca244c2e3807104ba157c02a804b0fc21fc48ae8397010a0bda045c04b0d2601c412e8c8100961f84b1a80548097012c4f3804b0116249c02a9127152a2ad400e805b04ba3ea4292408b808e0154025805d224e58bc00e805b01160974766860d27ca1fc491087511ab629e2045c9270097015402585d1011609744c480708117183402a804b0186218400e8d450fe2011c8ae94f5072e53949eb956c8097030c00e805b00962a6c54a81030ea2020e910825c8097030c02e87f10096347c55a8a7927ca11a408183732601012e02a804b069a0b04061804701160f6c19380cb0106007402d805d0fe2042c2dc8c3514e5042e00e8fd300b5040e02580c31635022e00e805b0096030c4a4808396360972035c25d0c1a00744308d4500b6390c041404b8206007475980c310c2351402d806b04ba18345d1804b0c62065c444406b818603cc244801d0d7e01c475980c300ba21846a2805b00d61de4444862d008e1c549378b1f011501ae00e8eb310c23514035805a8207007468f84be8187218402a805d0231021e3ef937c810b02bc86a40839e262dca036c0c702e1015602e806d008a0154041801d00b61fc44308b1b010e09744899465245a157c05a85c721a901b649b8055808e01545c980550106007402d804710c20da479e884500e248b42e8825d1a8625e430686e71f52426a02ac0c30106218400e8d4500b61fc45ff80550912021202ac08300da030c08191230bbe218400e8d4500b60db488d8f7300e20152081c861003a2ffc6a2805b0a5e042c03884890d36044490786bf0226202418381031c69044e518875118c5042e430801d1a8a016c3f8808482071de40f7926e8187020c50b8861003a2ffc3a887f122ce12245e3811080db020c036860d015b03cc12e406d90c200745ff8d4500da016a041c861003a1fc402380ad04ba18340818bed17fe044c061810300ba020c023912317da578c056825d0c1a00743f8810b2c41030e43080470106174400e810317da2ffc6db805d20f61c6caf180ad04ba1a4c7ac8cc101861ba409b895701d63e0209bc60d0fe2044e66295948217011c00e869504362e5411e89808107040c056825d003a016c0238bed242e020a081c71b17d60b9c7cf80ad04ba18342af805d003a016c3f88103141e284c4f585c70c623f24722845d0e8a164490d410384ba183484f936c815b01c4056801d1c462eec2e88eb281871a4c3868047025a3ecc1088068815b12240238bed00ba0234430801d1a8a016c0898e231369017638c805c810717940418a0d142627ac4e38a088107020c8b089f08107183484f8d6714b501762ed831b00ba04446468083142e287426a8a0c8107176c18d805d191a544408880472322020c00e805b28421fc405689fb249627c2056c083244a007402d942110c235149a78a5e8107347c500922514c901762ed801d00b6218424480c30636040c056805d0106042c09b405d803a01749164137803a097402d8d43042636f2056c10310c20074061848904ba016c5948d1f0e2622944bc8fa90159040e00e805b10c250842ed831b091209743068d45026e28740818a6480db1fc403641378fe218340364103803a209a061c8610cde122412e860d003a016c6468fed245a38ccafc40b18b4a196a046c0710d260232056c7f1101502a61108ddd08e64c22046c489001e2484a608590810f2f040814035820e07b40468035015202c400e805b115a04441ef8087141e49f453b8b471ffe29d2043c01d00b622b408883df0e72021c4f58a110b8e04dc509855d015a252412e40ad8e7227ac20f861f00e2030c69888731d362c940ae816302aa02b433c93150c0502b6a74869b0c8219142fb80ac82ab3aa4302862d09f62d441718a08826f011c2e88845065e1ce41208bb1003a016c456811107be216438a8357286e483c5f18a08810f0444043927d1862174400e811300b6011ca44920d1d5d021e00e927d0226016c456811110b2107c0238363108a174404340b18152007404680350222041c0238a1d24fa02c42e892368163030c12e81130dc2016c1ef885902a902a601a8111011a041c0f680a9040a007402d811105aa1ce4996871b1ad2044ca4488071f4602c44fb40a9811a00d408381ed045e04441cc82b5083e1ce466a8111003a016c054811305623994a448805286e29d45438abd026e325a158c01d0186097402d88ad07be252402382b115021c545d842b18e2a2fac5378707153229bc7f18c968153076400e805b115a0444158835306b202a400e805b07be1ce4023807104ba34e41ab88450b6e25245378d2913ed0d6608882d50e72007470489ed13ee15741ac807113650d6600e805b10b2011c38a8d8f1692)))) (q (q (ReplayFast.packedGroup 6 0x2ab451789f907fe0fcc1fd83fd035a2abc4c88aa9115210dc1b585350aaa19dc53885b7285510de3148e950c4e0f2ca89436b84ba2aac45481ad0a5e19e2183c30706d62ab4557825d155602a450a87ed1552375c219caa51552097455588a312fa1c2c3728a71204e13321b5caa906d60c1c557843704ba2aac0548a150fda22a4219825d155622a40548a150fda375c5528ea310621c2c3728a71204e5a6caf2443380522f4c219862717c219f21b5c307155e0f6c33783fd145e0dac55446e787ea559a1b5c25d155622a4373877d06d51b9e12e8aab20e62bdc551466f84ba2aac0548a150fda1554554802f805e29c2183c3db015228541ff83f908061004739800b060e329c0da8e750b8e2a9c5498aa515521dec3378555139d19be2e38aa51cea2a4c6538aa307fe28bc1ed80a9142a19bc74a862721fa39241e58a7112d627e2337c401192219e42198876860f28bc12e8aab015228543f68029155a0c1c0f7865784ba2aac55488af15f63f3455286e5103204b221bc25d155602a450a87ed051610c421b866f0806002c2aa8aa914e21c2c32b8aad0db722bc7e6466f955e09745558aa9115219bc0548a150fda375c5528287145e12a43858a71204e2a4cb558a828cdf097455580a9142a1fb412e8aab15521b947514437886209745558aa9086e2a8c32b8f171559195e43b8d8b10e910de21b8ca7155910de55484370516097455588af0cde324432b466f9552218421b83db155e4a3c12e8aab115e00a4444862d0caf528c33d40a981522aa22edd1a113f117663f383651f99175669a8c55219917460ad937a8b8f20648d18adb06d21082056c819015a468c56d83698f3a002a054c3690b8e2a8c12e8aab115e0d943f385d1154a3f3412e8aab0e1629c41ad80a88ba322bc61145c784ba2aac1b488af06ca2bda1b4caad036a2a9c6538aa30b8e2dc45548a830f7e2a0c1b4825d15561c1451787e901ba24bc4fc45c7955a329c0e78aa3036a2a9c12e92d5155516a60da877517410d962d48365150516a612e8aab115e2aa21b2caa904ba2aac1b28a2f067627e4292833914ba03741b7cde914e10d96292825d15561f9c160836506d20dbc55191ad154a2c7455445a5a0ee234c4cf436f955209744f08aaa86cb1494197825d155629741a189f906de2a4c2dd859115460d94554459183d2040cb5b93768a4b149450a454f8e163132297c25d155600a43168c91155e2214444877907b62aa4659877f180a2a92292c25d15560d044fc8335145e0cfc52e85250a5b26fc073956d1d0200c498f4525950609745558a930b760d044fc8335145e0cfc52e87e70a4a2aa4a048b1d1bd21b945528d8514e114960d6825d1556228c9b48cff155d135e38e81e902064ddc6a844cd84ba2aac21ac435152513261b0871d2ddd12fe1c6839507861e3a234c81d18e21cc4051889d0f3e3242225caa904ba2aac19f87ed257e20c47e68aa50e1629c454185bb212a2a4c4bd89f8886b3a2c5414373950642544fc436f84ba2aac197833919f628ba1b6cb3b14e10da612e8aab0b8a172453880dd13f10d9612e8aab116a1c1472d8a9286bf097455582e7a8123f34927832f067e0d0c1738a2e86b3051412e8aab0fce22d45fe8a2f28123f34197833f06860b9e50a89f919f62a0c2dd8a9285c72a8c0a28aba823b0d9c05c811c823f0b3ca6f40198e1e1a4c0a28819066e0b8c1738e0f031e100c206835300322bcc0f490c71bc611cc23782c70fca028417d90c304ee584c1ea40198d262064387833705ce383c0c78353081a100c0c2829907b6047c00e836f06b20d7c0f78019268e1334264867a86b32a6c54e8a811426296c1ac89f686bf0d7c5008a371c9228721afd3a10a5e43ac51c8a2b141227b45138359916a42521a9cff509320d36ab685b4823f0b9c40c870f0d26383c0a28337031e0614021870f0d263ac42ee8c8f023e05a460e862a85cf1c3c3498819066e2262171c8190e1e1a4c3c98207025a1bac20681fd22e5042e1ad810a85631d0439e81bf0a7a4312153c1dd0e2248aa117c1910cad08864308034842728ac102c04b006907b656a8a3b180628120cec2c10fe9065e34d94e482ab217ca1a82a6826f0764434886d233a0514a014119865e4ddc97e4113a0662332024c5d3035a0122085cec303d24c9c8639377239a1b143a2851f0fc60b1ca8a846f23ae112c224815b008a47640ce860516123d5c0d096130ef21e4ca4094c30226042c8388a2b1ed62a42089ca3b14a62c6456c410b83b237549108a2f1632291a081c9d3234903ce02a803481871e6c32d40ad8fba1082046d2d9204a47fc801408586ce3b22035c8bd0e7d01560258a5900e22a1c02a808500d5022e1f08288810b012c00e805b06e61dfc0428e231455021640288a72ca901ae00e804b10c2350202ec805030e3e444694055803a016c0258e3314b1012e00e805b009650840358085003a016c02588a500ba03cc02a8d431439017602e85d100d602147aa801d00b6012c452808b06d2446a045c5d11cca0da44258a79156a1bdc6be4085803a016c02589e7284101ae00e805b0096229402e804700d6023412e808501161bb405693e514f2594c77c95c4815b022c025801d00b6449ca10408b80ba01ac046825d003a016c02588a5143a347c6e58a00810b) (ReplayFast.packedGroup 6 0x40740b842e783b2502212ec34705820c92054d56d04a65632017c0a904ba2aac0178a5d155222d454187eb05cd0d9641182c10d36065cab6820904a62dac366435f839e07945968e950e8a31721acc5490f021ec2054c359155202a412e8aab0dfe1c2c1b68aa486b309745558a83152616ec0178a5d155222d43f583590dca50221acc35f142a09745558a83152616ec0178a5d155222d41ac832f06720d0c517859113f10d7e12e8aab15062a4c0178a5d155222d4a56435995060974555802f14ba2aa445a872c86a3270c98f42cb91a637f4282429599ee4e12147c3bf0b41082e12886950edd02a60548aa504162a4c0178a831552097455586ff23762972054c02f14ba02a414a828f15510a5612e8aab06720cfc5178f3314290a3e105825d155600bc52e88b50869082e0178a5d04ba2aac0188649155e22ac1058aad15520d9412e8aab0fce25f457d852506a10a3616486cd16620e52105c02f14ba09745558649155e22ac316802906be2aa40178a5d04ba2aac3248aaf115600c4054862d00520a3451788230592082c19684bf04a23534553420b86e2297412e8aab04160a3c55292bf13ad0a361b8802f14ba09745558649155e00c4054802907c20a340f7828f22ee275a146caa906a20974555802f14ba0ce43248433155d02a6054862d005e29741ed81930596020414a8291051a2abc32f837306b228ba219c1d91d450d6612e8aab155222d46a9888b19662a9434d881f270255ba146c25d155600bc52e8aa9059602a444a840f145e0ce4219825d155600bc52e88b5237a0a345528aad0dfe0d62219c57515450dce0178a5d04ba2aac4558029080a0d7e4828a468597064c0178c911d32106c55481d90592097455580a906be0b2c37286ff050e2a921afc02f14ba0974555832f06ca0cfc1a18aad142a27e41df82f5039e07a40f28e9517e64daa165c25d099a2aaa054c02f14ba097455580a9155e32443cf8aa9154a22d437f82cb0bb22ab2165caa904ba2aac37f802f14ba22d41468aa30fd20d7a146c02f14ba45042258a14815300bc52e825d155622ac3bc862d005202a4a66414987520a2415988d0815300bc52e825d155622ac3bc862d00520a34247802f14ba097455588ab0ef218b40149424805f00bc0a4842101510a36946888481532aa412e8aab05962abc454802f0292150c3168779005202a42de87a7110a2644247928e81530dcc554825d15560b2c55788a9029200bc0548a150fda00c414b828d06a254f422243739552097455582cb155e22a401781490a8602a450a87ed035a06944fc8983218a0d047e6835195520974555870b0dfe1b945388aa50d262eba165c149155200bc12e8aab015228543f6864919222a4c3cf8aa50dfe0b2c2ed802f02923244146889709610b2e017814919220a3444b80a9142a0974555832f06820b2c22241498152285412e8aab06a22abc0a48335191228ba0a4c37306a22abc554802f04ba2aac25488af155a10cc9738437005e0d44557837304ba2aac55484a9115e2ab46538aa3029202a450a8c89145e2a943bc82b304ba2aac37f8029188a11fc12e8aab0fda00a43eb8b9f0ab616dc2c38d8d152512a6554825d15560dcc55280a91dca285221bce59099e43fa219c1b51dad0dce1a885c7155d0dbeae6880e86a30d442198aac86a3097455580a9142a0dbc0d689f9155222a41a8436f9552097455588a9015228541b7843706e50dbe1b78aa904ba2aac45480a9142a1fb4917867686df0dbc43f802f0152285412e8aab066a0d0451789f926d210dc9fb86790aa6002c1fe87a90406462a1b7caa904ba2aac45480a9142a10cc55684a9068227e40d684370cee2a0c2ee836e895310cc5568aa904ba2aac45480a9142a1fb475188310dca16dc6548bf088672aa412e8aab115202a450a836508661c2c37f8a71154a2cec21a443386ca09742548aaa88430a641b5c1930a86002a183c8a312610b2e0d689f8805f2aa4183825d155610cc556852f06d60b2c653842115462abcafe88a9005e2bda1b5c52f154e10cc556830704ba2aac5238e59005e14d44548aaf074e329c628883f1cca2a4c517825d155602a450a87ed1d9a3402017c433155a00bc0548a1504ba2aac1978335068228bc4fc83a7035a10dc557936906d514d62198aad0152285412e8aab194e1b9460b452f886606d4556442d84a2092c216800b09da49cc676443384ba2aac0548a150fda10cc12e8aab060e02a450a87ed0a5e2aba017c25d155602a450a87ed005e2ab429a8433155d160628d944c8867097455588af06ca2bec219453584ba2aac0178aad060e02a450a87ed0a5f235412e8aab115e0d9457d86570a4b0804552402f860e00bc653889f036a198c333866b10e621dc4b99568805f02a450a825d15562abc454802f06e50d4684a8a82805f0d4412e8aab015228545178335060e1fb41b3843f0aae00ba266cea3155d0d461a889f9060e02a41a7843f0aae011429288d5099a2aba292c34f087e019415581ff194e489c119443f97a64fb421f81ab0cd1133612e8aab115202a450a83410aae16045384351860e09745558351035a17b422093ed07720f2c2a985570a36143c53882ab00164c448c58aa7040607ec5528df110f22a4a183c25d155602a450a87ed060e0cbc29283350682)) (q (ReplayFast.packedGroup 6 0x884007880115760f144b44071828a067c0cb806b043610e403882d101fa2d64b2882411f4a002c0c98191102d0906b288b5929d205144268a2314d60b443e288010482019c0b39275019606440058251072a0f6c6794241828a21345118a6b0962092c13b873d0d2a2aec1e2908a81fb00740a2806b109a067c0cb821b233e095c038c14500d621342588197033e01c4a4c95f304420ed4a9680fc80e305140cb819f0766085a035c01d032e05140cf82d115aa0904534806b06860cfc19c8a05144228ec110807129d22e72035c01d028a09048cf8197033e01ac10bc3bb23a20ef42798665042d09060cb8145033e086e1da92df09e62e2410b406b832e05140cf82d104363e9411094e900e249d40b38bc32ce20dec203806a80e300740a2819f032e08847d28ad529aa00dc0768a0500162a7cb2885c300e108865c48e9709f251ba10dca6914420e5c0cb8145033e0b443de85f91476086c110866502d63bac0a2819f1d2e1a8ca168c1304821802110c145033e0b443e294e91d8e49d210dc01d0872288456a81671b9e2f0c60b80672ce219941bd86f704de1cf434d86952b762b0c97a93cc832f00740a2819f05a21f443de8779032e13cc27c87330e6e1ca41ca8393282e1b9c2438421072e4744005919f080e571c120860102d608846f7821b24ea02bc12b884d05c2288212bc145096200f45118abb078a305a10dc01d048205140cf965b03de095c426821b007a205440f847a84af00740f795c70fa22b6453489471475090600e95c7028a467c2b3872f0437213440084b115222a844638a6a832f05140cf81970c0e180ca74825313b646c48204197828a067c168819718ca085ea9687fa84270d0c50341978496433c1c9829904ee1d043ef836b0c0d041e0a2819f09f615b45eb86052a5a5a642a186a10496552413b8391226a0a6400840d1828a067c2fa80d102861a840889541003a05140cf80d10286044435085f502822b643de8ad515a248f408380110532572429091b12c025a0c75182c91b49041e00e8145033e03440a1811115aa48f455c86a10bea04ec3e687bd0a820dfc22e851d00ce3674aa440d18bea05140cf814102762b6416782530d46276c29091b1001e2b440339601157209d4b2d81ef186e3d1c10b4071820e05140cf8071028617d45c440718c4205140cf807104a61a8c4324071a9d201c400e80d114d20514a61819f0f7a2b540058fa52e0d041e00e8145033e065c0888106832f2f5c0a2819f032e5a64a964197aa5a54c4437824b04ee0a641c84111828204ec2b684fb0d4207241c595c900ce3e2c0054107a986332a07fc01d028a067c0a18ad508ee003ca61923d27c205140cf814309f603ce00e8ad52aba38ea068c145033e03cc06880fda9d2594430286e709e613ec16896a881a32a3ca748145033e03f406880710dcd034600e8145033e0b4406894e915aa2c841ca96a91442094428990950c0e28145f394d5020e2a7a07ec145033e1a8427d8bd701fe06443738111002103ce07e80f3015e18243e787bd0afa2a3a079d4e9028a067c07980fd028a067c35084fb17ae03fc373953102230944ae485212aa1041eb558a3a81ff19045eb40d1803a05140cf919f2a5a034437390ce81fb0074a748145033e1ef456a860509e613ec168893f25be4744534919f260e2882079c2d124e9034656c93dd251e53a4038c4f90c82181a02ac01d14d63fa45338b8114d1012e10188210ffa1a4c0e840478d2a40241b7401d80aa3cf400e403581fe10da00ec03510c2007402a804717da041c0258d4080b705140174055806a012c02a819714b1015601a804b003a016c02a811114b20f7c0798a1106c632f401a804b003a016c038802f2b6a00d40258861003a011c0688d4081e700d40258a59003a016c02380f3151603f44fa85df2de2445c54240fd806a0154088801d00b61c541ce83df01f60cf42138429053a03f410986231fce353a07ec33d121e03f404842058ef23a1a0e5c1bd04ad065e00e8035114e016a02ac205006a007402d81cb042602ac52c83e1114e202402a8b651511015601a804b0156065c02a80350096007402d8489005e072c109804714b2086c120831b1fc226ec7f68a808483072c1098489005e086c0cb80550e1a1a5414491231eb20de45c68d5f04810a260e58213091200bc00e805b07c200d4453804b24a9086e00e805b07c200d4453804b2b6901560cb821b0d2a00d402580ab19a601520cbc0350096123c00e8d410396084c00e805b006a012c0558a5907c2229c40484890bc21a6c0cb8a11051207bc700926e832f00d402580ab0396084c00e805b14b20f844538489005e011c0cb8363252a4952282c69b04a244ec36e8c0e899f150c29b8674899b0b4439a8b9487b3094c8d8897e86af4b9c495422182d60f6208fc6a3023d015602a8a10839708847118107009602ac02381cb06ae00746a086230e2a44747cf8fe6897f044452844b180b62b5a18ccf110e821cf4a29853d0d9905de3518bb48237039c08d956d131a4d2469a411b81ce0b2440f8fc10b6a127c9a48177065a263408d8319027a3e6a254c2c121863f44431444b8572001207fd1a30cb5025e07f8096886f468c40c8c3b1c1510d640f869b04062dac1fe8c4b00120314077935d27010dce14083f086db) (q (ReplayFast.packedGroup 6 0x4a3c008879301e6006c017885115862b5461486ff03424b9c20687bd01a201ac088819103064e3405e873702b1044600e80f300360344007802f10a22b54614815f02220074007802f10a24a3c40d8a9f002222443c986a70e424b9c0d083b314420694a0e84d9140a35b47b8415f81e6006c007928f00224b9c56d801d01a2003c017885115aa30a4088c57514d10346007928f00220684973840d005e21440618a3b05922074692818901a1030e00e80c315a903ce00e86a7001e00bc428928f00221e4c5618ad518521bfc3bc87c50a4d01ae00e800f005e214494780110f262b0c56a8c2925ce06843ee82c314424afc56d8a688037003c94781a100224b9c206801b05a201ac77184ea80d7007400d80bd001e0684168802f10a24a3c008879315864b9c2068ad500d6041c51d80c386720cd453483b3144101ae00e801b017a003c0d082d1005e214494780110f262b0c3cc92e715aa0444035818d027a04cc782836f215a143c0af80f32cf6030c26d415f803a003c9478011005e21443c98ac315aa16cc061c5b7100501ae05e800f03424a3c00892e7081a3a5c04a806b1036030c1a6406b803a003c0178851251e00443c98ac315aa30a437f92e702de1de44b187c500d62a7a05ec01d001e0684168802f10a24a3c008879315862b54973938d0312094c068923301d628146708a9e80d71e0c260401b803a003c0178851251e00443c98ac315aa30a437f81a125ce10343de801b0e82552403580ff0706034405e8191030605667e69293113a4b7c3ed939508b502f600e800f251e068400892e7081a00bc4288ad502b2065405e81a5252502f600e800f005e214494780110f262b0c56a8c290dfe02f20acc00f251e19c40084111801e00bc428928f00221e4c56181a125ce103451d8107001e4a3c0178851147600449738799032233e2068c01d001e00bc428928f00221e4c5618ad518521bfc0d087790f8a0cbc0688a3b23de35ca068c01d01a22b5207fc00f251e00440d092e7081a1e6c1c78c47031204cc9908067001e00bc428928f00221e4c56181a125ce103407f4107803a1de456a881d052903fe079967b08da577422d40f3803a003c01788510d4e4a3c008879315862b5461486ff0ef21f14b02406b803a1a9c007802f10a24a3c008879315862b5461486ff0ef206843e287dd05860b24079806b2c0903ce00781a10fba4a3c00892e7081a01c6061889c80d70074353800f251e00443c9802f10a21e6c00b820d130a2b0c973967b15b6249497a401b801e4a3c00881a125ce103439b801b071a44d4b3b401b803a13c4008800f005e2144947879315862b5461481a125be47448d74011801e4a3c0d0807100360044350806a80230044038800f03424a3c16891631921004600781a10022006c07e87d901e503f639e842d0e7503ce00781a10e624a3a038c00f251e331c03840d186720cd45348be5144101c60078071113e4a3a038c01d00361cf400781a100221cec2168251005e21449478d2d14762b541ed840d07f20e140058a6909ee13b419c836f01a21f6c40d8a9f0fa21f1418490e7019601c450240d1801e22649474071817249d2035c73d04a2324200dc00f005e2144947801b097a171c007928f005e214400d84bd18520684068801d103201c456a86f70e16141453e801900d5034600e800f005e214400d900915aa29a45bc94fd017b1ef47e6407185921024105806a8037003c0d0928f12aa003c01788511476006c038800f11aa4a3a038c00f005e214451d801b03424a3c66b889a80d73244450403d99224c8a00dc01d001e00bc4288ad5247a068494787bd07f229a4a7e924e8023003c0d0801704a61a8c5c489712ade14c4008904107b259f459e4011801e06847bd8b89002e094c351956f12e214c400781a10316057c0ac8678801f05140cf806b02820044168814304a61a8c00787430ede05dc91184f90dce51bc20d400f828a067c03580110286094c00d85f5001e276a00dc145033e01ac0a08c2901a2179400882d10286213401e8071003602f435187cd277a002c2658f88807b050409d803d01e503460358145033e00440a182d1028204ec06880fd01e7072478285fd01e503f603580d1028a067c0a08c29017a00440a186a305a204ec2f287cd00e2006c07987450e5217fc95c85430f461fdc0e78b2c81e71a8cb0a918700ce002cb338f888037051400d80bd803a12c44268ad4803700742b385e500e2051461494c30e0a006c4269526803700742f28071028a30a4382856729860c5a007c01d001e05140cf806b0282530c3bc8011028603448d8964d109a3b8c13a80bd06ae047c0f78209102900460a2819f00d61794088807101e612c41e2801100364f8400e81452985004600e814501e612c42f2819f00d6044403883c515b21ef42f78477298602f453594091f9a493c00895f3147a09dc35c40f3909a01ac068801701fd01c655c884d05c5006e0a2806b09f615b42ff80d1109a12c454885c50b7629fc5508b13003500460a2819f160600740a2819f00d604ec03381110ada13ec35081410bde11dc28f8f7d00220944607944f1f5a2134079406b820e05140cf82d100d60e4c820824b29d254b449f406b832e05140cf821b042e00740a2819f032e01ac426821b233e12c4511807102ee) (ReplayFast.packedGroup 6 0x622297caf10305051623790a8826f1364506834113e2299409b81ff14b60da40a28f768a432074997446194ca051637f8e5b14b104de09b847f06d23ddc37f80291b4e298a09bc3691eee298c37f80291b4e0da47bb81d9163a1364506834113e2103c52d8a6306d23ddc09b81452be5103e4df956d08c105162c49000826f103c09b864281470da47bb8a0d068227c40ec802909b24a4c9ab8c71028a20743ff8a630146396421d8ecd1a910da6506834113e2136419784eb14ae14842979357074e45fc1b4452f865e1364506834113e213ac52b8521040646d49ab4521865e1364506834113e2108452d81d90a9e2992210c0e7137e55b421044eb8086148223cd2b508f213aa293c603005d148638b85208843208c1018e9306461f84062849f270210842da45258c0e00ba290c2030ffa236c13691831d710bce2a78a0e85231c7491641ff81ce26fcab6931f08c200c40ff82f309d60a4414c87e1018a11443a14505941a1414458834313d600a426c832f0a42149441189bf2ada4c7c3168649006257cc59191f729991496290916b0a49148650d8a0d0a0a22c47bb81450a4257ca292ca13141a141445884d9005e3bbc511801b2a2222c49e194c88a43287492f85068a0b28840cf833f14d113ae41180e706aa0ca226fc6970d3203b209bc0e705e5007600e813682ab00740aa41ed803a07b226dc01d111d136600e95c68887007422144cd803a59aa265c01d0a7d130600e8974807f007401f4489803a4e9223dc01d206911de00e89b88873007490e4437803a5c02216c01d167d109e00e89148137007404d441b803a15421ecc01d29190f1600e8cc882eb00740ba43bd803a5bfa1c8c01d21950e1600e9684870700745ba437f803a54e21bdc01d27650de600e8c6686eb00745a7436f803a53f21b5c01d1c5d0d8e00e93a2863700745774309803a530a171c01d28750b3e00e944e852b0074a35428d803a0dd2144c01d2bc9095e00e9502848300749d04221803a4fa210fc01d274d086e00e939c842f00746f64211803a32aa105c01d12bd07ce00e8a668393007456441a5803a28e20d0c01d159d067e00e8ad4832f007453d418d803a2a720c5c01d0bc5062600e8a8c8307007450f4181803a280a0bcc01d104905be00e8ac082bf00743904159803a2ada09ec01d15c104460ed95b88133179c2f481790131020e04186ea820f051434d8e3d0326324461b829112a2303c228956e81ff159463485bf0d6503ce00e92fd14721af453340c3803a29ec54689a5156d02f6007886a8037006c03e808108120b240a28955255a0a4c1464095a47a00749dc40718aae137a035c01d2bca3042023c697089a1b1a00dcc9119e1004600e952715a9003e00788df028a40f2007c01d0f9a1f14007802f251e06844288ad500221de49738793081a2b0c61486ff00e20b2440e918f003a003c0178851251e068400892e70f261034035801b1572011c0388ad515861f3c06580ef153e0254960846f14f90256007802f10a24a3c0d0801125ce1e4c206806b00362ae425e86c7001e00bc428928f034200449738793081a01ac00d8ab9097a01c43608215045635ca038c047001e00bc428928f00221e4c0d092e7081a01ac00d8ab9097a025403882c31b620e34099824b00ce11c4b394071801e00bc4288a3b251e00440d08071001e00bc42880bd144101c6973840d103601c205ec01d001e00bc4288ad5066a00449478793158630a437f87bd129d025600e800f005e214451d8047002e4a3c008879303422b0c56a8c290dfe1ef406180952ada253a04ac00f005e214451d80950342030c05e8011251e4b9c56d801d001e00bc4288a21251e00443c98a3b15862b5461486ff29fa25a205ec01d072e011c007802f10a20684008928f25ce1034035801b15721e4c5618ad518521bfc40d80bd08e23dc471d92df29fa2e1a05ec01d001e00bc428928f144200443c981a125ce1034035801b157212f456a87d11b321b1a04ac01d008e003c01788510342004494792e7081a01ac00d8ab90f262b0c56a8c290dfe1de43e691d108e213c481f9726808f003c0178851251e00443c981a125ce1034035801b157212f405e80f3012a28ec0388046812b0b441968327043e08443614047803a003c0178851153e0684947801125ce10340238e97012a1e4c5618ad518521bfc0b7877912c61f343e286d30da23bcc0f9898e81e702f400781a1251e0044973840d008e3a5c035923301d600dc05340bd803a003c0d0928f00224b9c20680471d2e0b441c7802f10a21e4c5618ad518521bfc3de881b103a2a7c51d80c3017a48cc8d08a04817b007400781a1005e2144168928f00224b9c2068047071e224440d879315862b5461486ff032a058c05e8a2117ca53f47b88e3b170d02f616a81a521a1011e00781a1005e214494780110f264b9c206806b00362ae425e818d0266060409e804704a625fc782850f0cf101ae3ec87df0d461a8409e84cc80370074353800f005e214494780110f262b0c56a8c290dfe0684973840d0f7a006c39596e900d60e349c68395236209dc0c08067020e146c51d80c3284616dc33e401b801e0684947801125ce103400d8ee3017a034616884ea817b006c007928f002203cc0d092e7081a01ac1c6824b0e6e03fa00dc01d001e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a4c387881f0f96409c24c80328fab0acc25f801b03491f46acc96bf03951e7e1df8c0902b64b82398c6550ca2002a146c12905191bae7ff816e8dd317fcaba802e8dbf1a7caa346dd89821f5a315c21b0dba18ac9cd46dd8e8a217233ec9df18a10d364ef879d103a02c42508edf18aa0d3232ec1c903421d1c0ac45bf95321d1c54a400d801a2a2a205c40b0f25167634f8c4085a7207405890b3114249942ce800a852f07243a481a084371eec14b8a0d03060b4c3cf879d0016086c37485bf09b20d0c58389ea8b7f060c33e87bb0436124c507849f142616fc50e870b0dba20d210dc1d9052e1eec40c867d0d3a086c378820309b228740c18a0d05a615d450b879f0dba3f34418870b0b6e283c0a2865d0511086e3dd82d30f3e1e7400586dd052e28340c186f70e2e1b7c507821b160e27744f5421b8f761c4436e829704350b4e36e87bb0cfa1a7440c829703060b4c37a86eb1fee080c37b947329510b4e0c1867d0f76124c507849f1426287436e82d30e2251cc2a742d38f762064398867d08a61a7462182d30fc91b7614b8a0d030622d450e467d8dba287201ec8190cfa00f23c9c8190fa11b7636e8a170f7620643c980190fa33c0c44e479383060a5c5088a0d116a36ba371c70f0d261b8a36ec183052e283445a879315ee1eec14b8a0d03060cbc26c8343018a3ae44f586dd084249323c9c183052e283445a94ea820f1e4c40c9361020e465a3e7c8d3116d1e2e344878b177d1f363818c688f7728742978a1903060a5c50688b503b228443dd8ee1068627ac3ff87c59cb6284a3dec71d0d911eee26c8afa8f6b09a439e45c38e3a1b0214bc7b507fe0a5c32185c3015a312a14bc7b5194e0a5a2e1c7b50f76192450985c30a5e0764a0481828f7732243dac7bb143a1ef462887b48f7b287402d852f0c4621246538a1b1442190c9aa8a108f77060c200840324861ef492887bb143a14bc311870b10321e746fb8a0e8f7b490c2008c910f7a283c0d68183143a1c2c3da85d311c2453417247b58f761ed450981830f7f396c50847bd8aaa177492447bb8f7a28740ec81830f763f323decc510c92100c92187bd141e173c7288555092a547c9508cc28f7b060c65d81d92846060a3ddca1303b2060c3218ca70c461ed4a1185bb14211ed632181b51436171c8b58a19194e404487b8a170c46284c0ec8183005249443da92430d562c446d3845d141e11fc2ee80430aaa13723dac18324a206b419786430b8e06d421f87770bba502a3d9c40105560da214bc62303b2060c1ff881d0af6284c2e19423065e0e9c5a28cff15b617b414b8adc8b87060c2e189eb0dab06b49b48cfe86d30cbc78792508507196c07780ed1b1a126c00541af8b9e00c400584951a5d04de0d486210ce9000e36a828303ea000c4cc40a3941a0d044f884d906d2028c09b81af14b611860188350835f1184530404f856606ba016c04f00590a9642688dc81ff00a407f40df81be0a9204cc7d5013108f624f823c8ca7018432947a980ca54d207ec17701f9129e3a484a68ebb1e745a94223903e088a234c40908d11c6640f87188dcb207c372462b90361d721c5c061071517962f2862a8027179400946058bca3b420a3c5e5028d140e2f2850289fb179427e402f8c0a00ba2ffc5ff005d1806300802e8287050c0174139827200ba27ac4f5005d1896312802e8beb17d40174135826a00ba09dc13b005d05060a0802e8bfb17f401745f78bee00ba277c4ef005d195632a802e8c8b191401746418c8200ba31fc63f005d1886310802e8c3f187c017461d8c3a00ba27cc4f9005d1946328802e89f713ec01744f389e600ba37ed4e9005d159e2b3802e8a1722cc430800f162d02f63f983a910c202f2198c861001e33320d7c331035d00b6285802c81ff1bf407f47a3a8aa067a04cc7d101310b761f6895a847b1a8411e4073900e01ca011c02305b90f1609e83c48f1f0b8c89f478386d6256202ec85700b91e060318c828eef189c4b9465384ee194a3bac36b13691dbe6d081888e7f4d6c0b74739a422067a39bc36f29d91cd6ad281588ad3095c746450786d63ad21acc70106b1129e4578506803f007c4e5430f818a24f2111c569044507aeacf81ea819b1fc41874001800203320c9c193094d061e42b81868e6722b48e444c78e3a131a397c35b1a351cb62ee8932825f0fec09744a9869612a200cc6dd00311c8638b8c7c8e3f1c5c4a5471b869236e238cc69d27011c564048dc289c31f6c27046cd85921b32389c07d11e11c361a38a3e8e0f0f247134165a362059232ec81b0cb9015e34c80568df3173c6b746ed8fc21eea372c69b16d51b7638b91788da70d249bb46bd8e3a4652227c711089d1ace34c92f08cfb1a6c8354671a1260c22210c3550841135e1b084d68c3318640ac466f93520682335c8f302dd19a63da81a487131d8c1c446678d3e3fd2332c81f1e91198e8cc81a488ef11dc1b7465f9666068232bcec103110afe34982be8c874eec0c14623a9fe060a303d71b0319180e32181f28bf348f40cf45ef9c76067a2f4d051097d179e730816e8bc750340e445e19f6e07222efd5ed032d176eaa681588bb354fc0c445bd9a1212fa2c8d4990961161ea2581c88adb59240b74551abe612c2058c8190161152697d81c88a7f2ba40d2453595da) (ReplayFast.packedGroup 6 0x289211cc1a52e3207042ed9251141213641978861035a11041fc8239073e2892117c4f30bfd070651b81c1027e057c2ef81a50bb61c2450487ed09b20a6c1178bd307960ee49b885c7144a16441c08311189a181a188c4d9034a49440d6813f0ba6386484186770aa6002c31682ab06d20f6c62b422f89b2070409f815f053606941cb85db14121fb418841c1872e06942ed8a090fda0704b8c822f09b20ee49078a2526e204fc2ef81a5247608ee1c08a330d02111c11d8606888f069450487ed00525aec3eb438190be216494c423b834a494426c8a090fda012448e8590838304fc0d284d9065e08ec1558201046a4af40e0801706d201f404082991daa1bbc40f84a2864748ec0d2423b827e069492884d9047616dc29f80e121064d9211dc4d9034a5c6414d813f0bbe08ec2ed4311801e3b7451d429b834a22a42e38a3c84771c242868a08824b049422386768473069450487ed045f003c51d88af1db908361e6832080db2d7c036413f834a494402181a509b20cbc0d685dd027e049c11d8557087e0da422082ad02ce4b7c1eb413fa4a208ec26c85dd035a0cbc14d8591045e04fc1558444827f010c2ee8c87035a04fc0c8803123d904fe2ee8043035a049c1888fa102d204fc5af820c827f17740d6804312f607f4249813f23d908be2ee8043035a049c643823914661c5c4bd826d09ca47b470c822f02d214742f2883e8537494426c87b31922492211cc5dd008606b40938445055a3864702871d191e138c11c84e500ce077422480b884771774197804309b206b40938c87031e47b414d832309ba0c443238031186e0aac9b7823a8647136419785570aaa002c1558c37047708ec1198dcf2a850c462ee80431f42138c26e81690e3a031c64d429b8086177419784d9035a321c0c791ed092a169c0058c3705564a9411d411d808611bc08e84c6845750242978931045627f2132c18d068227da115c341163a28020f3cbd915a504ae1a08afa822706243a2865d052e067c0e481a103ce06342ae8113044204ac653848903e612c40b7822b0c3e21ec13284bf25b20a6c88281968537215423985570a4613bc2e187df0d3235fc432426582de1dec110948884571d1432e8297033e07240d081e7031a157408982210256329c24484b102de1dec777412b839205bc34481d900b6355c21d914110b6212a089c7450226197414b819f03ce04ac371869305d21c44a4886c0842b187c12d802f0fca21ec322838082570a5c0cf812b0e8a355c25f412b825612c440981e7052a068414b819f04ca1972095c21503ce07640e481a10e961d3432e8297033e044c105874500b620746ab864d0876450444e86e310b6060c1ed8221025508563a281130cba02040d081e704560852132cca7291207ca12dc61f101108ae349880b0e22201a10ac18d032e0724882816e83cf197414b819f0342044c0e4874510460854323822b28b60ba4207816f03021dec2d8825b011e16ac2da84bf053612c417187a104ca530436381dd03ce03b474a84e927ee07cc24491388537208c6fa8c5084cb0a5c0cf87450f4215142a9866d10fa4fdc1cb90c310a207ca12dd56d002e07743638ca110e508ae23f84a10a8212541d381a1032e05bc3808862842b197408987450cfa0c441328801108e1b647df87a1094a317c00b84530d8e08ac113821503ce023c191825b01de0a6c00548479f7e5112375c82328be1baa400c67d104607242e78491018a211c40087df09be3594b53832c908f12640b7847f108e12c2400c0c510461f943fb956c84cb1d14089865d04ca16c62e785b084cb0c440898297033e19740d081c90cfa12c42078265194e07ca375d6db064d09960cb82e902de1c040c088231a2607bc43c818304ca12fc164832d01de137c0058057011d099640082648623044c33e84b1039219741ed83fd1d42122443783110dd521e60f4834929790c4641186930622315469a902b219916c6411871d0fee55b42d884df121a03b2437c67d07fa12241ed84b110de1264375486f88fe19f425881a1032e30ac143816e90d7173c0cb486582861802431c935096121460c184bf056a42440c4424da2ba062202bc7e32ada093402b45998c96166433a484fa8e61f5a426d0910301212e72f8182908f1bdc49a48459ace0602095c2b50255210e00b869d093e55b422d483f8c3a1884033483989c6150486948278b1a0622412c203001120560a3809c8e4b0504322838f0fc618020f8c68f03e11a4630f8c5c8227044c14b819f1cee19722bec4270af91146199818086ef114481d41138226197414b8ca7033d07c6348801e8257157c7eb87d70d221c940958376822707243a281f3102a136432e82970342067c3a6874b104a1a9c25f8183073206941ee818903b2082c3f7816f1a3a307c05b81f10226364a412c37b0fdf1fbc97f481782de0dec74748158cba0a5c8a0819e902339a40c6480f83d20bea169c34d05a5202e34988190e221fdc143820305d21b043ce84491716277c06280370659140629286010a26140208ec1a70239202637e85fe900f20841019522900b0d8c1bc8e2c811707bc0454801872e0e6479281828ff738d40d247f78d323a0a3f9cfc703491fc6882818c8fdf1a4c3888f288fd744e425f47e997ea12fa1b6d56d1f8216bc8a7836c8067)) (q (ReplayFast.packedGroup 6 0x30c2c88061046210dc042813f0306176ca39874509b206340ab84531d2a05d43558f8f08f500fe06b80d5007d055e21b819704161d140078309033e0c0c85f8e4510d20b643578cdd08ce055a181c19f001e068410583030c22184c85f886911920b6435783330d5a03544cb433391960ccc3c3878517ee261a199cef1096a3f4a181c19f001e219a061c4d90606090402d80610462021409f81830566176c3a285d9170a072426580c302dd0c0e02d8061010a04fc0c182b30bb613642ec803506f62e143a781c88463018426c832f0462010c0d685dd08a6083c3a781b52c9a0492118c08500c2136419785dd041e06d411882ce841f06b4107876c828b12b4105855d0ac615840c6897b091605ba042c061027e13641978335043602140a2922d046325ec02181ad0bba50748f6955b032219dc8d894b52c990516042806109b205140d685dd041f114c3b8851b1c3105160da84d8825b04ec820816d0dfa02e4093c4fb005d043674a8e190f02146c0334085827e0cd4b8c821b1446177c4548de90bb1018609f810d066a086c5118061024e403cb8c875f0612494480485d9025a1774042412d89b249440d3832f025a04d60218f5117de0a9cabc8493028904b609f833504360c240429718824f04fc086833504364034030c5d9027e043419a821b1446494403084d9065e049c3b090090ebe5c640d3800f061208c42ef80430e3a048450985bb026a0f6c18183e71fa6282c96f8c95025a002a09ac21b16fe288a093c1350bbe1c740934135821a04fc19a821b144608c4b8c4127821a136492886bd008617746478ca70ee504862eb8043098e138c093800b00da059c64a410d879a128c184800f03420d8c2c8813f03060ccc0c0806109b20cbc0d6810d00160aac09a843d07b6456c0909009039104d625183cd06124f0c2c8874511f6067a090c889110e18b43bc877f02de1c441b491bd1a1a08040c687db00861bbc31890890c4217fa086c3cd033e128c18493c30b221d1447d84d9027e01840c183330302128c2c8836303420f34184819f09de06b419794b5021a402403384db2dce146c7e38d4d097e18b4392867520c6174c0c6410d89b20cbc09f8183066606040d68061094616441b181a1079a003c184819f09de10f403e9613021a174c01884e326720482086c18d021a38d477784bf025b1884392410d8efe05bc3888779031a1a5408683e7110612fc0999121071e03443ee8f57025a124ca48820f0d89043644489490c5a188409a860102da065437e810d054d13be3a286e709d3346425f43cd827e060c199818100c213641978bf10ed20f3427486292d360aac005923f031e50742ac44e989b21da4197843e89c70394263c5d717dd128e26c806106fe04fc0c1833303020cbc0d6844502ca0aac0058c911d6219e4223c51b0ab101863a2813f09b2018402d81d904360cd41998181088e003c0cf864d035a114c2ec860d0946227c1fc84a59b7612fa251c64d0f3214dcb73867888a70ab413b969a888f2fc41e6844281f3010c040897b092a175c07c84e3053a151c3db421998a605ba030c32f09b2018492881ad0b225c6445485d90432136c80480850797010c38e85550bba3d447c98f2a846322a46f442198bb2018426c8ca724a21644b8c88a906c61c8cb09921f0432019cb7385531f42021210cc5911152494426c86bd010b37a42ef406186c6164409f84d9065e06840c18333030206b40308bf120120c240cf84db102602143d0816f243e086403396e70aa614547d08545032e11fc887421986c6019415683cb082d02162c8900910262fc4184800f09b204fc0c18333030206b41b1832f010a019415683cb110d0216388900909b62fc418484d9027e060c1998181035a06841b1859100ce5b9c2a985150a3e1cb490f86750ba61c440d08363031a00ac2ff808390521bf2030c4d9027e060c1998181035a06841b1859100fe1d14197806300c2021465383090ee6067c229818d043247b42db822502de1c4404182a706063f4c19142259f520a94310864109f2111a10cc29d008608c41128219032e128c0b787012179128e34a879500d21bba229c4d9194e067c007813f03060ccc0c083630b22174c11d816f0efe221c1ed83e7097e4b7c77183232442176211dc71109420382042c13f03060ccc0c084d904760f34042423b865e136409f806303060ccc0c081ad0b220f2c03081a106c6003c184877304764784229423b865e136409f806303060ccc0c081ad0b220f2c1b184a308a6020e0c6808312921902041c795031a1a5409f81830666060411d85dd010508ee3ca818d0d2a136409f8183066606040d6807f065e47b402180839292188427c823b0105128e32384530f2a0da2229cc2102dd111e293813b097d0f2e1ed83e7087a4b7c25f413f827e28da11dc7db0bfd070627c873a827f07040d284d9027e22bc6538a3a827f04fc2ef823b03490e06033813b0c01020e04189e317221bf441f85fe86d31c442e98665103e04b40fe956d0a7108ee3858a090fda08eca044323907e1bf4188c4f9053719042ff423b834a04fc91d85de8473174c7ac41c1827e177c0d28a090fda5c640e08591064627620e0c4d9047228ec0d297190382176c09f85df24a20cbc0d685c72d3611042ec82ad07f2171474a920f0476) (q (ReplayFast.packedGroup 6 0x36c206ac3e718e9018627d86a10e7500ae03680d509b20cbc1188155005612c4024c05b008606b42ee8f51009204948f681690bca193c2ab9248809317740d68f5102420122015c06d031201b406a823102aa00ac030847b0bb6204c089819f034222941b593c3001e04fc0c182b3028a1f5a015c06d00c2204c08984db02aa067c0d080d5046204fc26c832f0e3a1af4452836b008603e40c6802b035a17746478135107e3d448f6806702de556c0b382a50e4a12fa07cc8a5035a03e2090c169079903e607c812080c3018430482190c5a035411884d9035a177433b406180da05540cf81a1114a4f0c030911f0bb501860aa823100da018406a84d9065e04d40cf81a1114a4f0c0c1832f02de1ad425f871d0d7a010c0d685dd191e0a9c0338fa9079604840c6421980da05540cf81a1114a0dac007823101aa10bc4bd8218885f0354118804309b20cbc0d685dd283a47b40c8842f0c123ac2217c23101aa0cbc26c806d02aa067c0d088a506d6003c217875102b204d410c442f80da05540cf81a1114a4f0c7224145828a06821c9c7e10d42050c1c943cd8bae010c8fd84c686ff04749b88b2f0aae2f4a19acfc7097d0c0e12595490dce17d4aa842d98d2637aa118c08302ab018426c80d5275a0472041c06d032e068426c80830462136c181823109b6035426c806d035a020c0cb81a1065e12fc0aa8441088a4e1c15682ab00ce2354648816b05b252c20aac06d0462136c06a84d90106065c0d0837f02aa0b66326879d0a6e05bca8f87f082ab01b404184d90462035416c808300da067c26c837f030608c426d80d500b6065c0d0813f056614cc0aa80490bb206341208b85220a05645a5816e82ab044c0aa805a85b30dfc326819f022606b402d867902ab18240aa423181aa136403681ad0106016c0cb81a100c20cbc2658ff302de39ac38085650382089c1bf9283112a224c29884f709da423c33d86090b6e176423a8d6b1fb60562113c441088a4e1c15682ab00ce2354648816b0f3252c20e0cff31cd61f64265816f07f207041188441088a32443bc92df16224e54340815905b2089c363430387f2171c62887f102dd0b6634a81c107f2324422092df272a1b02118c1c107f223520e0c2510f361cf2068c3f918a1020e036819f2786065c0d0813f0306018406a84d90b220c24041877910261dfc0b782310382176c18180d10ba6030c16c83218ba605dc89d956d017103460cb819f03421d440684303833e06843a8881f01a3063418180d109d10c062e980b883831a6c38881c084631a6c37b843703831ceca60869b0d81020e18483630b2201b40cb81a100c2070411886f70e0210dc0b7819f001e30b430480830c1a0622041c693010617fca6086c084630704184806d033e003c0d08183046241541b1859101aa1364036819f001e082c030813f065e130c71a84bf079a0c8418088cb0c2e1762190c3cd0416107c19a8320879b18540c443358c261ec41538112864322fc3dc423186120d8c2c8806d033e4f0c0d0813f0306176c3a887b1033e1d4400781970416152c11888690762232c180c4c3110a25744434231833e003c82a41c1861201b40cf93c3001e065c0d08231038236d42ed41c180da4f0c0cf8591061206840e087af1c89070603681a10b220d8c1848335027e060c9e1819f01aa1364030832f0382176419083cd0602105a1e6c55f095e1b5a190c16f0e220c820e0c06d033e4f0c0e081a0866b01b40c193c3033e1ad425f80d509b2018419782a7038108c6036813f03064f0c0cf85910612035426c8363001e065c0d08061065e08c437b8701086e0c840e0423583ba07f411a432182de067c35a84bf001e0a9c199832111090cce0ee81fd023d08e62e9803104710c863168631031a174c11cd56d0472207c29c42318d6a12fc20f886702261d440ac82a70986221431b8635046109e615683b5049609e2153c695035a0a4437382a7076a52d2153c1ad107e0a8c27992df025a019a151d5c91e0a002c37e86450bfd0a4627c838b1e0a0c8a118c8670eb201bc47e82a30f71083626189868383331426d40d1a2761a6c0bb873b09f213ec27986e700164b7c06841a78f0e10ba0abc69b0f2a0702086c10d0e7504d60d685dd02690476b4d887d055a3a52086c4f300cd02e6018882e80db04fc19a821b1446018406a84d9065e07642ec9719115204345108de90bbe02e4a048e5b0b6e181c0d6941d1ea201b40b4806327ed02e606a8043027e0cd410d8a2300c2136419786f7105614bc311815712f61a4c35e82a7041a069c5098b2708de047405c80cb27163f4c312816c82af5c6409f833501aa1364385852f0c46177c34986bd0641043609f83350436288cb8c88a90bb2043437b87c5021a176406a813f066a218410d8a232e3222a46f485df12f60a42086c86101aa13640d6813f066a086c5119719115217641978de90bbe17740868a131cb614bc09a8622821b06b42ee8f51283a086c4bd806d02420f2c91640d787960482030c06101ab04fc92884510305030e32384a10dca55640fe956c810b05d4355406181aa030c0308231010a176c26c81ad0ba6083c06b810d02ae062216cc2cd097d04363b3810c82af0684007819f059e390c40f86090c1a159c31f85ab0cea128422340d7835a0c24229810c81ab) (ReplayFast.packedGroup 6 0x20f4580402d80ae065c0c68159034212c42818057031a12c4244894900ae122407484b10342062421b83bd02b20a5412f802d0ea61d540ec8197031206340c185b90aba082c430857f016e186c2bc402d83b21aac09381d9032e12c40c4818d0b6a060c34d85b90aba15fc05b802d1042038c3f180c5206213ec10a412783a607640cb84b1031206342da861f0e8a2c94355814b02ba00b441080e30fc6049c06241d383b2065c2588189031a16d40f981d30c49038e0c18197031a16e42ae90b10afe060405b802d04060d5474980e30649074e30f8b250cf612fc0c18399030616e42ae90b1030206a42bf80af051a05b2016c6850d0e060c2dc820b034a00ac72490851172355401681d284bf06840c685b5097e1a6c0f9825f07a20f3c08687792911097e30f81d9032e06840c48437077a05640c685b50c4a3f543a2825f2b2606740ed86fc84bf19ec25f81f3034a1aac3438cdd039e179420a80f304bd179616a81d511b238d45ef81a68b6b2524255c69b0c3e16d432e86450c82501c086800b078604ec12896bf0e8613ec16840578912015c1b2ca9121e22b4a185c61f0bbe13ccb3442d98c7e16d207bc3bf06c9015e244805714b2295c6f48a6480af122407b82d907be015c5218de9148106fe41185670bbe13ec25540578cda03a42f286950ebe0b641ed80f709120c2c164808f015255b402b800b1ef61b040df430b87c20c2a336c0e90bca1a543af80f70912119433646df9d2a18fc2b385df0c0213cc36cc13b00cd1b0641187970f2a316c00546bd88ca01ea35ac2c9077e1e7c7e88fd48cbb1e5c3ca865d0d5b191400542d981ee00a407484890bca0b64350d489110e215c1238ae48cdb07644ec82e710621bdc19f90c7141d0b6634a875f0ef21dfc39d94c10cda0b64b46466d85b22a1a030c6950ebe018408686fd027218022dac61f0d361974a0385b48cbb1e5c3ca800b0282149c279872925b5179607b80e909121794336865c8d3353944b3956d12ee094cac1467b90b22b92336c43703b201ec6f4924f084e07fc51446658abe11ac830465d891203a407b85e50c9f10dca3c46178c762f7c4828ae48bd73ccc9a6818f0bd517962f28a2b0c2e01ec0ff84268c2f29b40ec846513b10436592810c8bcb10dc0ec924e8b6b187c2f284f309f64b64033854b0276410207bc0e9091229e454585c50b6a185c07b8d688c2f29e454585c5091201ea2daca8b14f203a42da8f3705920d0c19f8a01143a0efc254862717e517965c4825a8b6b2a2c2f28a78848f1a543af82910c3e189415184f325b103a60ec80e903922b3453b8ac70b0e2762074c0e90912091c30b85b5226612c2312c61f10f516d612385b50c4a0dac31782e28c4b03a412386170efa122431286188c5f1a4c38882871f7e0a6440346258ff21df46f490288b6b03a412386170efa122414a85b50c331fac0f945b5852a03a412386170b6a1c2c3fc461794f22a2c53284af15a61b8472c8489110e29940d089a70bcb19bc79b4247848e12242f286079522230c53f45e580f61194213843703b23f342f288c314ae383419f8a29125a283a2f2c1d91f9a2964706833f145624b450840e99cee03a412345df8c7e187c2b1c5670bfd03a624485df01d229dc6f48a8881d3177c24491330c0e177c2b1848910aa1df407486f72c761c2c414869314ae55b4aa581b1145103a62ef80e909121792303c4890bbe03a421b85e586520764303827d141d0ca60ec8a1104fb138c7e640e99cee03a41df8489086e0ca455d8a9114fe09f4341855f0b8a0cbc4884329886e177c2b1848903b217943038a571c1a28a456f892d0651181e2448de88beb2f2c3cf45e583b229647068a2b15be0d0c49689f481d30b0c1df85630c7e187c2b386910bfe180428a84f70ee21ea413a815b05ea174c98f80e88bbf12245458e772ded176e50e8a9b151617662718e8a8b6b119424482e68ac739dc2b14591999e060227bc4f70d21158e2448437048e158623282e68ab30d2c08a424782b207240cb81a12096062208ad6b302b64322074c0e9077e21ec1618561022a19d428d85590a621dc4040825b048e514a2b0d1d72d66152e37e88648a8f29842a0cafb14c9112e4918a40869b0adc22540b190320b4c058834d018a228424f8f630b6914fe12087d68a73207caac85af093e1b7c0b844f18d4213c439d453381460d0c4d0451386aa13aa286c55104f9140e897816e89ef04ec5f840e381c617aa277c4a3129213a66eb8a9689c70cfc05144db90be2b92265d303282a18643828f82898f00ac41844b5a2b60722158c7210279070e0e182b0895f2b4c1ef8a4e890312043178f2c8947569c569448b949e280451b8c27153510f6ae78a4e858b207c16241eb848e247c0f58604879710f41e58a5a88cf24147f2888488a3298c52d906314c9051e57c8a4480fb005c864814700fa3bb40f5429b89ea0a6a222cd15149d10f642b86310f050f2e54c8a2d07962a6a217d2d31b910f2e1f0915a84670b040ed8232865327cc1a18a56846707ec5cd83290466063c145841885af1fb401487d70d5a0b5c7e642a58312157c86b4231831208664d2819682ab21cc43b82770bfe18045b78dda828b13e42ff413f8a26140a092c4f30e81048675087a70526198207cc3b302ae44ec373800b0282)))) (q (q (ReplayFast.packedGroup 6 0xf84316863d06a200940c04129a5ee04a452f90a1156104a642a94a71c5a566c1ed862d15ee0cbc2998c790055049e09e81d90342043e13e8a1c81cb12642e78b3b0cce1c5c32580311eb22cd4b1e82d12c2203b4149892b0729008e18f8013001a043c17194a7027a008c24480e50392456c1ed805706f10396072811b951207641738fcd1356178a072c02903b2046c52f8e0d01ca28c208dc02922b60efc16181d907b6015cab98b9715f6073c573410f877e0b0c6ab8eab02363fac17a8115021e47f47288f872cc255b208dcd571d5609d403385570a3e1c5c2e640f78d062cb2011c31f158e299437081a1001a12240ec8023027a529c7068a3701cb554c02bc2c30be9008e1df8013001a173c24c8d5700461bdc147897b0cce2cd471890c880472b1c42a800d002612247558023156a2b1c34192890341008e1df82c31fd60bd408a810f06964f9c3168782801b004c02b8023001a16fc54d400d80ae004c01181132d72138c00684891d15008e14a848903b2008c732813d00e207cc258818902b206340c181c90aba068440988551b2a05bc3c4805f0e66106c83c81f480e301c452d8a9b27fa2a5a038c13d09120392011c2950912076403881c9096206240ac847b031a060c42a80f70aba07cc3eb82b3034a144c0c080b5067a42c4354802281ef06340c4855d10aa06840f981d91b2a0694289828917be4d4c23188550d9612b48ad8733181a0f6c46b9271120e032c246859480e312240ec807115362a54509870504f901c6244807101ee2a142ec8a1681ef122438280e59cb60ca2038ca8b0bb2287202bc48900e2015c08984b1102605640c6816f01ca3bbc34840e59d5604f40ec8dc7077e0b0c072405780e2122402b8c5d1d2a04f407b40fd8c06247453040f7877e0b0c56f832f2b5103a65b18a8a80af0efc1618eab00ae2b345698abb13a2073c072cfeb05ea0d8408a405780e204f4244961d027a39941df82c301ca015c54a8adf065e0d7c17a4057827a399472d83bf150a015c1af959281cb3aac3a2813d077e0b0c0ec8ab5157e383451b89e5039e3fac2ac82f480e3004c244807118ba1a4474a80e5039212c40d090630319039624480c90912114424483bf05861c5c0f2828f05ea015c573836105122bd2038c295091201c425881a1096a0f6c799837881932a445698abb239e2a8205fca6514be01f630194ea80ef0efc1618e950c3e4abc0f5807d01760452038c01309120efc0ec8717051e132c38b82c306c2395402182f51a761f4413a80bb0de6124c236807080af076432b8e0d1455004e02b81f30962068403b82e302de1dfc0438e770025021ea4484be80ef03a40098e770e2235a2016c949048d004e02b8189034212c40cb81f3041603a4244843702b200b400983db06f20f941ef83e3104612fc1648f311d2a1b7c35a885700ee0b8c0b7877f2bb21d1405f85b7084e039c35d8087065a070cab640bf8abe215c6298d6b0c6a183c3e74013805a015c0ac8189077a068425881f301d212240ec801305c605bc3bf80bf227212fc6ff801e817f1dfc131401f8c3e159c2ef86df0c7e18040a284fb0782092c0a0800b02860b441c682992b11004e016805702b206241de84b103e603a424481d90d36032433d84bf0026060c1cc80e5017e007c2db8427018607fc0d280fd0fc655b40fe8d93039e07341248e9501ee21ea07ec81f2db103de1cc82b50cf63a6c11f881f0d361d0439e84fd0f2e115c05c40bf8c3e02fa072c057019207cc00984b10cf600b40ac8189077a0684074848903b21d9c5928e9501ca007c2db8427018606a40ff8447034a115433a40e581d2015c0c184bf096219ec07281f2803f060c2af801f03fe416c0c040e58ece3a5405fc5670c7e180409490228027032401680e901ee03942db8427017e21d486183d1079e189c07e813300261e5c230832a81fb191c3ca84ed0aa63c52009c81f002502fe59283d1017e06a472a822d1eb20b1a072c0c9005a015c0c483bd01d2122407e80e5033a55b41048d6302360f44b598b0a823755b443d8e950c52077c5d440e581ee12fc258818903b213040d2811b10f60e5c33d8126802704cc3cb8031001602e40d180e52ada004c0ca4133903e1a6c39e84f10b02395c16386f50fca55c40d18598824f26c434d90808237157c8f440fd81d200b407b8057031207643b38b250eca59b474a83d10abe0ef440f869b01fa0b1c24f88430e52561441e895281fb207c34d87e52ada07f40ed86e5039a0bec8e584470e564ba40b08599107903de30f85670bbe18fc18582c50c0213ec09c8b24819303a4016805702b206241de84b103e612240ec82d901c601dc1b1801f0b6e109c06482d910ae207c0618e010641032659281a90ece3a5440f869b0186111c33a864b006215ac1008223172901de34d82c901ee01dc360913b02ee03f4018956d071e046c96c83c3019213c45f440f7903e10141c2879509421754372401f8306157c258885706c6069401582b30fae0acc34286870abe15fc3329169003d038e40f869b05860efc07b94e50d3255b412990ee805b015c0ac81a10962065c0f980e90912063401683db06f20f7c25f85030d36208425580771dde1de439d908901c501de410869b05922c945a08ee3071e0e3409980770e560944005849d01c7) (ReplayFast.packedGroup 6 0x2062ab8473024d00b61bc84b1001a1224016837900db06842588061891212d202bc489286201b433d832b0d7e003402b86950ebe004c24481d90eea141c3bc862d0e761cf403084ef0e1e400c7018aeb1c9e020427e40618d2a1d7c39e873b0c3e189427984f904d2019c03085c302c60574ac481bd0c02065480187db014e1344269813680db015c24481d9017e01b4064cac501472bec569406d80ae02fc0ec806d01fa2992036c057001a091c05f82950912076403680a31d1613a205fc00d0ebe004c3878b2708e60232051c4892752128a036c24710ae2a0451586311201015e24493ef0912015ca188e5909121dd435f8489052a01b41d5877d282101b6544915b1515015e244943100ae122414a94a700da076457d802480db2af4ab98e2c80af0a5424483cb0912015c42a94da80af004c006870f0d26015c012848900da028c6778508814706c4515406d891227043be900d15325aac51a40578c3e0b0c1df8dab09ee1a446048f6d2d7e1da46098977002e13fc29340258912007e1d58a8a801b004c244800d004a015c0f984b10342007c036812905c605bc3bf808b030604e43f5408b83e60cf40ff818080db007c1978057034212c4012800d0026122401580f3026225ec592819d02dd007e02b81a1096207cc009800d004a1224036812905c605bc3bf87eb02b204a40b78681031206840ec801f10ae157c09c81830fae0bfc75d82b710ae061c7c8873303e901b602b81a1096207cc0098025001a12241bc81a500da12fc0458fc502dd022e258867b06c6221c25f81a506c61de46df815080db015c0d2837906c606842588013001a0094244801f10ae221c25881f30ef21dfc0b780e302a2022c0c1405780260034012807d091202fc02b8a5914d601b417385c903fe27c2036c0a3065e03cc673897b164a3fa40cd830a80af02fc0648013004a0034244834300da070c02b81ff140d015e09481a300521dfc02b9139039b07fc4f74057803e215c02b41c383fe14ca02bd30d00ad068e0ff89fc80db02fc19c800d004a0cbc0648013091228f403680f3026225ec5928a33033b0c2c3bf819b90ae1dd416183bf1e8631720bfc17f06e5053e2b3863f0b5504a6094814f0f2e00c20a8c4990ae1053e09483f727cd04a634d812882730b244118057080e10140058e5101ce0c540d74129893234d4815956d00622c4a064c02514ca02fc337833f068604a450e40bf80260034012807d09122b7a03ec5cf0dee04f424c869b0186292465c401f8dbe1d9c00f40258912032414a802500fa07cc0d084bf017e5222086c69b10421c5c10187fd03a102fe03e818d004a0a5400681a10efe05bc34d877903e612fc1ef80130912252430f80bf0272060c08687ab0263339c07940bf83421e1c3c2848903e6185c46988e7097e0f7c3bf877902b204c40d280bf0f5a10ac0a89175033504c6006816f0d361eac00940bf83421e1c3c2848903e6185c46984bf034e24140c481d9034a12fc1ef820b017e162c48740bf91b215740a788b7053e014423586ab0afe1abc343898b0166075203ec025052a122403e80bf0cf604c4ab28b7e826304c454d9489148904c68149139239e293a03ec00d0026122403e8a85152a1ac4558869b1562297c3bc87ab2d5e28c203ec489026201f453241318912067409e92ef1cb604c20cec779001a004c244869b033a2a6c57b83390f5628b20cec013091207640ce86570e0a16ec0118830833b1224009963f1cb60672086cb25021a0194b34419d95ee0d0c19c89f50a2628aa0b0c189031a1574144859082731eac18d412789e6148a038c7051cb615d419f8a12804b123c006c0130912003403885cf004a07cc0e484b1034212fc57c836b05c63b4c24c86670e2e046e34e80ed1669043e2b38b12804b1224087850d004a29aa087c48903b2046c0878ab5150a285c27190951bae27ec4bd8ab0821f043c32b8623027a1c144bd9732821f0764087812700523e342718af6824f1de4a5384992c7a00c459d411b8052122409c85cf02361bdc09e87051eb2126459d8667149e2cd431680ed2b85046e72c811b1fca298c53280290eea456c41182c107b62f2c57b832f064e4cfc07781ae82373964093811b0efa00a489c877522b60f6c5e5928a824f00a45278127227104a64968a00824f529c52780291cb2119c3168b3a81d327048144071801a004c244812701920a54244819d052a122403881610bb501c62448de1091203a414a812900e1049e2448127019303242584127852a00342448127294e18640d1813d2c39068e09e80e903b2068ca538e59299644e4b06943d1489068ea539028824f0a540068489024e06760f9813390261faa093c295001a004c244812702660586382813994be17c4a0d4133823604a63be81d91f9a58741a18e590eea44e428989ee824f004c2448a8b15363a2c011ca65065e19bc1a184eb1401003624481d9004612c45698abb0e0a00342a88fcc801b008c53584b1001a009624481d9004a0d0c19c8a07125a28f2012cad31576210425840238026003424481d90046039409e8025022609f4b5c40258026003401180e5027a0b8c2e78489024e04a40f9815903060094197833d0636060441191f708c100960c48489039205bc3c4885503e6529c17185851c5a3534399837907ca)) (q (ReplayFast.packedGroup 6 0x314473a817b0e8a02fc16082d30ffe19f4208816f0a6e47742e78218817f0284003927d0f8202fc0e480e91cea06840bd8c510c92056440d8189139a482c8ea93e70203412c0cb40e9800e03a42059141014206240ac885d0e8a05bc4d28197000e450493e87c108160e9c42e881d021251d43d2855502023a548d886b8821320743268c9113be4cfa074c2410142001c02d81890abe07648a0927d0f82072423d80bf10b61b72050c0a1021203a4091c5b7000e31443ff867d02f61044213855523b903a608480a10b6e001c232828924fa102c1d38ed72282217440e80430952019428d851f045203a441c4109a4fa450408480a10b6e001c40d885d0c92314473a817b0f8208a421780bf04ee09d44e68413175247548fe819282130284334860322820ce406285bb152a15d454d40c5950a15d454540a1a2820312023d4a503d2011c05040fd903a0d240f4859b1ac652f2065c2c106922f3a062c029000e076442e874524fa1f0406280db01ca032c40e83a70582102c76b813d01fa22d45318a61134a295ca11832f167207bc2908c91001615540808e950c4e5af2080c6730cf2177487240fd800e49f406280e50196102c09e83a71dae207406d885d0e8a07645328abf134a29e4a1183431402177402184a900ca146c28f822909ca03a626e864d16fa5412072ca5f116a2ad2065c00700b649f406280db0f8202fc21d8029019622d45319171144d032e003927d0f8202fc21d885d005207645328a370cde10f460f89e903de508c06586f7027a10dc3c980e50ee209c413a962d088a19249f340e580ca146c28f91830b9a5b4c22240db951622d452c40c5800e031406d80e51509036e06d80e580f60ac45c340dba9d62a2a062c1d92dc6076441894eb0cdd02fe42e805b077e0b0c43b8e9504d64abc8ef9599081a181440a4099900a12c2046c2c701760be2036c75f10e62ee40b586950e7a1cec1348b6f00cd01761df887480971d0427e8273258d010630f85670c7e0552016c5c522f500962328830802705043228600801b0ce451e40078912004c0068025005a07cc25881a1009602fc17180410ebe1a5400381bf0e3a02340724041817e05bc2e784ad000e060c02e8041097d01761ef84b48083072442a811305fe0624105858503b20dc407e8129030212d484e83e307ca1dfc7c8805d119e235c462890911ca238c02080b5067a0ae41a680db09ce040421181990f6e0264305854c809700b40d084b1009605bc3bf837906c607cc00684890d4200b41bc836300d9012e012800d0026012c09b8108817f173c3878f59018a02fa016c127005a009400680130e3a001c073875f0d2a06fc072d0030b6203945d68491092a3a6c27e40e781ce12240ec862f026603a409980e7028e04e2073c5cf065e14cc07389bf0086103c1a881231ca2124404f8478828f04cc0ec8dd68273529c0148a612912292a099c48915a629942578132824f004c00681270e3a39ba09bc6950ebe173c813870f0932207c0dd879520063d640a7847309fa2eb2093c02d0d7e0094006801309120764084812700560324099ce591efd049e009800d004a04240168e590d7e12240ec84d701e63dfc06441098b9e409c38784990d26207c3788cc1189e55b4084807f1ca203c43b58bf11d2a06a4267402d801a004c046800d004a004c01682c9017e230409485330912049c5488ad3158a0e6c5034127824e076457d8131950e377c50c4127958e049c55f412985924ad42028460824f0764800862d06a2197c41840fd9046159c31f808f09be16ba05fc70f093234cc32c402d802600942e7800d009602fc016802a817f012c24481d9017e0322074cafb1589038e6eb8a60817f038c02594a70912076457d8abd2ae602fa072ce2910f5038e02594a709122b1c9d480bf90aa2dfa025c01301ca0092016c2c3077e1c7426b81e9101e056c60495992d7e25dc6098925271e002c11b818f0b66131435990c90d910096006801309120a54016802501fa012c05f80e303e612c40d084bf02de19ec1ef8c2081c7004c006802d01fa009402580bf052a1224003855109c6403c7c6404b852a122402581f3026612c2025c2950912012c003855109c6529c7c640078e3a5294792816717e2001a025c32f0e1e012a030c4e3142628442978e5a804b00b414a800d0026122401281f30962068407e84bf00c202fcaf7816e80c312c40f984bf07be068414a8060804b12240129430817f04c4093408d8d2a1d7c38e8ebf0119014e0a98052804b00b414a800d002612240ec80e3017e009407481291cce04c634a875f0e1e2084593900308e611bc5d6887109f904a652c8a811252290a074c48914ca12bc2514025817e0034071802d002612240ec802501d2399c093c61f0ebe020431286950e1e2c9c80193cb08de2eb40b180c50fea1bf42fb82551a6503a63af81d90e3a1fdc6eb86fd150e1ff43fa40bf81c612240ec80bf003e029e73380a681c70a5424480fd01d2491407e8489052a03a40718127028e2a62093c0fd09120a5474580e881fb39dc00640e389120eaa053ca8b00af0764762402d801a004c016802b09ae03ca016c2950912015c25881a1031a0de40d2802d22b607244a4800d0d2a1d7c258867b03e6004c244861f0c4a020438e87f727961bf40ae91470c01) (q (ReplayFast.packedGroup 6 0x2b3487e8a7f01ca288c4018341024e281a072cad30e8e43f453f81d9000a03946e38b7081cb0374a86404b800e04f40ec804b01ca013ca538e65027a001455a93fb1536287455f80db068228045888a79024f177407ac20f06fd039602580c580ae0012025c007027a076402580778056508a025c007027a0764002806d024e013c51b804b06760374500406d800a187c62c4007800a001c0368077154206d45698abb0e0a288c54881d9159a1a0c3a38b9f065e0d041018a070d56099c07b80c50c12264a03bc005036a01b403b80e5000e03d44548137152a17c47774137800e01b403b8dc501eb001455a8a1d01ea0d049b88e9526762802091c94907b6312a06dc1d901b62a2a072c06d0142039403680770c3e001c0ec80f5022f22a4a7040f5865e076454593fb143a2b1c1a0868304062804062843705b629e2062c0050e2e165c021837f04da1dc203bc1d900ee0312072cab51152187c4108005005217c45598e2d1a9a0f6c316834f087e2e6c439851504b501de036800703b201dc0ec8a8b27f6036e50e800501d201c41a78f4c818b01dc55a40a1836a0012036c06d000e00ac0ec80a101ca2aea050c02b03b201de454883080db01b4003802b000a2a2c55a8a3727f628741598071927202bc05a8b43140101b6003802b03b203a2003c005000e015e2d48b70800f015c00281d900520374036805d000e01c455d94f90e0a20ca038c0071152525202bc005036a0f2421b807116e20d1c16081cf00ee015c5488acd157629fc3a38cdc80ef10dc5458ab5158e2dec53c4071800a06d41e481d900da182402e807100ae47e45484071886e2a2c55a8ac727f6001c53c868306ba244202ec629000a06d403b805c80db2c240024057915201ea027c8a92811012e5698a9b14f23be455f4007946e3dbc5698a37149e0f9c2454005800e016c02781890abe012c00280a104360764205846918e2048c26d843b02de07241108d4880a3144427e404f8142001c10d84e30096001420581230c06253445a80570b765c32025c0710142001c02d8ff9009e3a6c025806d009e01440b780070312028410d805b03b207243448139026d01b602780710142001c02d8ff91d36012c0278051000e0284015800502720312028c0a100e2001c7fc8e9b000a16dc40c86930f261fbc5f891b102c619dc619870f066d013e73b8070800b0014003805b009e06240f980710142086c0ec8e771ff2102c63884bf09b60e5c0b781c9056a1a240a387ff1099001603880a1000e016c73b8ff91d36012c02781a5000e01c473b805b09b6028410d82b30312157c0ec81c9102e013c0d281f3000e01c473b84bf1ff20e5c0508e9b00b6136c10d802b0342062410586a703b220643f789cd17e246c40a581630eb60634120800500a20f748428e850566364c0db8b8f0d1e22e447681d6800b082c1ee90851d0a342c72482b30abe0b840db87d70d1e07c400282a111d2045c212404f81ea0284003821b09c607640278a6114ca1bfca11404f800e013c07a80a1043600a4038805b03b239dc63884db08760ad406d855f02a222d455f8e8f158d013e07a80a1000e086c271807103b239dc7fc920f072e036c0a888b5146e293c21e804e80971d7c34a806d10e64bfc3cc82690095013e0148e85123207bc5008b9f05be1bdcb1d81cf2c5a1774021829d009d054600380a10436138c2d140db800e028410d84e301b503d6003879300e239dc0508ff91032102c4e686930436138c3f78bf12362058c5cf86f7066e19e400c80f481b7076406d8830817f06941bd8d94816302c43f182d280e3001c050821b03b201c40c48159017e11a4638840b097e396409e847b056a0e0c0038c710226102c1d38ed7031219243ff867d0a6e35f44359318828f0ad41c140bf800e016c03881890abe0564050821b03b2069415980bf020e123c0b7837b09b6364209bc1a50566157c1209156817f001c02d80710392216c23d80a10436069415981890abe076405f837b0fad02fe038847b02260284003805b0312056410d81d910321e4c2b789cd017e192473a848727ce065c21b8d7c817f072442d847b034a0acc2af853e80e3001c050821b09c601c4205813d173e048c0a34071800e028410d805b00e204dc2db80bf028e206c3248c511cea479421783572ada06143bb8de7002e19dc27e8e952362561a0a3c6031eb616ec54b92bf153502fe09b8071000e02fc0a381399036314409c8e74828f01c409b80a1000e086c27180c4817f16dc05080070436138c02d80c5103619246288e75017e4a8c21793592ada14dc4708d571d6e06a474a91b10c0a247a062c1d90c0603142dd8a971dc22a6a09cc9cd23a904de03880a1000e086c271812783b204f4a1140c583b22a1c06d8afb151501c600387930ade481403885b7018a192473a817b090e104c9f38192818b01c405080070ade03142dd81070876086c27181d90c060e6468e8577043d01c6003856f01421e4c902821b09c6076403886491cea121c9f380e9886e508a038c007018a041c2b780a10436138c0ec807114be2994072c705284501c610d84e300e22a540728e8a80e3016c90780e9116a01c2074c55f1cb200a40ec8fa7158d031652c80070142086c27180c48143450405040bf9dae2d72050c0a102b203a4003818910ba) (ReplayFast.packedGroup 6 0x1ff4101810d0d3e1a74625830f07b628145038a01174a2e02036c06d02d205ac78b80da82d70014184809482d30014036830915ee2532036c005061201b20b1c005276e288c50e8163141e05962e289d882c7287450b8163005605942e485bb13d632945094165800a27845104163800a285c093ca211e2e287208bc2b5056612fc8be81a4816700ac00d84a4804305bc0598020821f0ad43ea40f7800e0bba001c0052d02399402d855f005229f45618acb0b8a36042e58a3b140a1ffcabe878b153e59ec3198003258103d60038dbb13dd0286b40802908ca028407a868101ee228c5508ffb14fe12144ca85cb298e2edc78c817d000503deb408b8681eb2a5c56288a31cb502860028ad92a5229f45618a9f19b243f4440801080db4edc41840578c7e159c2d740418bfe13ec2a5403589f6210a016c63f021d003e0078f55060e27fc66d89f2801f00149db8a0514fa0d040164007801e00160028035000e0a542e38220800f00146538007006a00140208057096201761ff881d168a03d467f4057800e00d40c6818902b201740b780a1039221542ae81d9000a01041a786811eea12fc02b806d1095015e00282a5056a015c0c14041800e056402e816f0d0200d40c681a50142072402084b100b6159442d80f703060acc42740f7800e00141e484428083001c01a818d014205640d0805d02de07243bd90fd032e1a0409381c9034a00d40c681810512034c02090df00d901060ec81a50082060a02ec035000e063400285c7096203dc1a788211eea080c33d805d0e2e1c7c08687fd0d3e204c65683db07fa125c377853d0a86490412d405d800e0174a3984370142045a093c5dd024d045e089847b010b02140ac40f7800e069402e80050b8e12c4a398183006a02840e4847b008321540c682b31a6e062201ac04101ee045c0208005006a0d8c21a862e822f010401481590f8e001407b803506c610d41d28113086e065c6be818881ef0014171857b06f5012e3bf87fa80830014653804100ba001c002927d08f605640b783c9088612c40368857022607640c4804b0abe08c42e781170db901060028ca7000a06d40038163039205640d081890082412c0cb85cf01ed0106003818902c612c40e4885508f651cc0c181a505662e3c0204163800a060c02d8ca7014215ec0ac81c9034a322c0c440f19f8a12fa003c00501e21c1c5d0835b000e019c2298652800f001400380f118b22e841ad81650802100c00583f90792479c47a81690fc2421ca9d8eab1f0a4b9c44c40f1800a329c002800701e20ffc40e8cff168a15ec07acadb13aa3a042f684b881e300140038163014205ac2db80f518a2206c3248e750806328c21785b323aa2384ab681ad01e105ae003813d00562e7c10d4163800e171c00240eb8d3603ac38b8499103e19546bc415dac7650220aad63b05cd054e34a830309f20e2a0a8c3fd1bf1052e4fa83411421051e2b38731027105160ec82e7292a0514418409790b23f1438a890f05760f9c04b41459ede198a075c5670cce1a6c40f8353040e38c4075813f89f6149209cc1450c020504005413791ae06cc8b2407d8ace13ec11e845a800f0014653807d000e16dc54885c9140e171453f8127800a0dfc0da820e823b2a2c2e28a7880fb01f4653800480fb00140da807d000e16dc07a812701ee0d4421340f7824e208c08e8005069e0e943d080f70ce6189c21f83fd092a15142d58457027d049e4118005069e00c41fd812f1d02071421f87e10fc6169c7cc40f7800a0d3c2aa855701ed045e411800507920b0435c812f1d2a00c4157821d0ce503de1fe843e80fb0764050807d027a001c07b802b1d4616dc0028a8b0cbe1714107837f14f103de00385b7000a0f241ad80f7022e3a543298ba0822f3164002407d8142001c07a80e9115201f40158117024e17242e28af7026b27ec4bd8a72824f22a401480e4823b187c2ef863f029e19cc2878376822f22a42db8005077202ac2e480f715ee27ea07bc005041e047207ac5b7000a119407a828881d3253406dca8b0cbe17144bd8a7880fb00141e480e90135001e0028ca7000d01de45489d9163a20c453a831d045501c61b38134800f0284003404f80fa10da003c007000a013c0388ad315762b3403b8ac501b6288c40183410a5a281a06dc747000a2dc40e780f680ef01c455d8ad3159a1a0c3828a91009e001c0ec80771446508c062c3410842281a03bcabb000a0f241a382c124ba0e9453f407183b201c455a88a900ee013c0038005018a0e9421b40c580e22ad445482e680ef04f4a04407183b2045c027800703b200140148a8b158e21543418071157e01dc50e8803068214b45004077800a01b41a3855f1e9a1f5a038ca8b018a287403880db0ab6157c31f8b13086e2e7a038c34108422802027c04f15762b4c5668705147a076403b8a91005201b4025917114a9013e0ec8071027a013c0388e65027a2ad455f81270056200a093ca37151600141e4806d0abe200c1ad833b1222280406e8a7880e3076403888a9098e01c4454804b075a01c445491c681d3163c08e40e5951241c48ad4071800e07640028a8b146e01740158a1d056601c42ad855f0c7e2c4c0744071956a01c4074405d9db20012025c00500ba374a003c005036a001c09e800500962a8455d8ac503ce))))) (q (q (q (ReplayFast.packedGroup 6 0x6b41538763201220fc1db812c81af0d9c0d680d686ff18ec1f58c7486ef000c4a683738cbe0d9c0d6811d01af1c7406b83cc845f159c117436f842e2bea1b5c2171432375c50e435f827a20b21aec6d929b10d5e10b817d1bae06121aad63b1f990b5e11082d682271a5c37486012af214ec1fe8d468117022c08942df8746184cb1241c38056070c27182de86a707ec6e84351892212541fe95f4869b06241cf834b8c1a0312038c489061d0096001807100490cfe3498c4305d20d5474f8b00804b085c0124337a86212c2198c4bf0306209c0c0432d880e2512195c48905f50ca60f9909f0311044e089819a864f3fc40cd432582fa2a1c53083218c1a0cc218fc46505d90c6e14381a4859b085c1664315804228ca166c28910610a160a9883e83a30ad41f38e3503d60a1416640f583360e7c24481f301ee48941ef913901ea10a40e8879110190c3e0c3830b9d1605aa184c70328250c1e96f806704861b3217dc217106105fe7ff900102fe344a0eac63718e9044e08981d485f308043cb83f504a2452a17ac2c9104654cc09796da800f001c26142ef800e1c9a170c00718a50b5e0038810844f001c16b4005800a089a024c00500910b7e002850480ab001402a401d800e00720f6c00503d90b7600382dc85b70014b7442d9800a1332169c00719bd0b46002967a81bf001c06f42cf800a3882166c007134501ce0038072858b00145ad42bb800e2f7a15cc0070e650ade0028b0e8563001423b42af800a1e8a152c0052bf10a860028438853f0014a32429d800a321214cc0050c850a4e0029038851f001485a428d800a305213fc0070ee909f6002950084ef001c3ab4275800a25e2139c0050e7d09c6002873884db001c7b5426b800a17e2134c0052b6d099e002961284c70014b26425f800a350212dc0050bdd095600285e8849300142f34247800e0e0a120c0050e6d08fe00285e0846f00143384011800a0042118c00506dd08b60028b6c845300149db4223800a0c2210fc005059d0876002939a84330014ab54217800a4f0a10ac005270d084600390ae841f001ca90420d800e09fa0f8c007223107ae00390a483cf001c82a41df800e3a420ebc007181907560038b1483a7001c80a41d1800e160a0dfc0071c8506f600387d6836f001465741b5800e2dfa0d9c0070a5506c600388848347001c443419f800a2b2a0cec0051475066e002819e833300145344195800a28820c9c0051409061e0028a8e830b0014568417d800a2b0a0bdc00515b105ce0028a7c82d7001454f4169800a0f5a0b2c00507a9058e0028ab88293001c433411b800e21a2062c00710d903068be8a06817f102440e948f22c502de002884906dd02ce40c8717040e103401e409582ae0302010c3e10291000e0028007276e000c0cf8159030606240d08751012a0b3c09e805b0c1a02cc003818900b6157c0b78681030602fc002819f03421d44087801b097e0e7cace80b70041025604a802b018a046c09ac0ad024f0ffc625411b818a00ac007c00302b206840c1800f09610316002800302b2067c0d08127030502560028003033e025418485c704ad02560028007000605640cf81a10ea206249db80950e4e016a04ac6cb0006068404a86f7086e03141b18295042e08445d786670b9e046a062c0030342025421b84b10312060c0ac8005000e067c3a8820b05de142c1669221018a07cc25f802d004e06340d28ea7181a083204ac005000605640cf81a103060254093c50b03e503d60038172812b000c0ac81a10312060c00280070962067c10582ef001e03141b181a5056642942618094818b001c85f8757119502560038987034e14ac778400f800a067c1668027097d000e002800314222a145478a8b238222bc3a88a59015634645214003800a000c1b7800f1572285c2718095014304f49584095800a2ad41b780950e1604d204ac00525622ae2007c00500060dbc9db800f027a025413e821a812b001409e836f276e09f4916400f800a000c1b793b7001e138c04a80a1086e1c1453280c50a2625ec83640c58e0a197c60840a1800a138c7ec4095800a000c00784e306de0252007c00500060dbc311800f065e00ac29984eb084251e2007c005024d000e0028007276e003c02d800315722ad445785c7027a02840158c7127361c9a050c005228a2ae2001c005001e016c10d93b701420314197802b068231c400d83ff2736000c30680f5035a17b49b48441055a324446a83d7018f17ec3d24003800a0314015800f0436207419783ff173631c41a080a1140a000c0d6941d008653542ee84412132059c06340c5800a001c050800f00b6086c9db80c50c1a3c5c55f8803129a192440d874f21fe4e6c77e40c5800e001402d855f00524edc5618681018a365451d40c5800a2b0c041805b0abe11dc00d800314a60ad44818a05100632942f740a18b8e003a041c0050129003e00293b702ca03140028165001e058c050806d01060d042968b0e82cb0014007813d06124edc7e68005001e058c0158341161e32941e2406d800a2caa007c005276e01b400780c594e62ad40b28aba801f00140368163061205a4041864f018a10d42108427001d05a6002806d086e214a036c00502c60c2425680db00da04d684a8e8b026a2a5206dc005065e00ac1a088210e3e) (ReplayFast.packedGroup 6 0x4ec0b68015a08245bc00a809f2d7e0dda040c7610101036e0c6820b0336035e1bf81d70b49033e31f8695022e01941c5876309f613e43738302800f036c1b88585004a062425881a102de1dfc10f82230306066c20f821701ae06040dc82970392033c0cb870124421e240d881a302fe001c1f7863c819f1614258877f0416066c20f81710296069415980f7036e07c41d780cf036218f429488bf0c2a05220dcc189030202d40cd8033022e157c306857d029712c43bf820b033605c40d2814b0c6a18dc0ae81b787da09b20b8c71d05ea0fcc37c846f2be9045e2b3863f107e08bc1c040d781b616140128189096206840b7877f043e088c0c1819b0a5a035c08b81a5032e1c040b882a7052e07243c4878d03d618f40d84171833612c4105814b0c6a18dc0b4c00702bb079c4c3414b85c212c206dc025031212c40d0816f0efe088c0c1819b097e38d40d281b103460d3c411862d07b607145cd956d19c60f64304860d052e01de27d85fe80bb44140e440338ec609e2012c05d0b8e017410b8223004a06540c280330056036c0a581730a9e05aa019c0250446085c019825b106100ce012821700ba088c0c2800300ae248c0b94025804a00ac019822300ee284c50e805d000628446c28a0f0e16396a03bc025005600cc111805d01b601dc0d680b90005054e1f581d4804b009401982230599002638886931042080c6c2844f05d23ed400484e12112381c93386450a49031e1798a12804b00cc111802500b902e638886931042009c1018287089e0ba48c58fb50be61124acb800b059e08544b640338066052c01540338066031c111805d0006085c02b8fcd0e1627cc4b08a6c80af207c59d84990c9633d2019c05d000606b40198057018e052c11182170172248c53f40b980ba000c10b80b88067174c349881f006502e62e9802912f61c4411d80b902a6112c37380ab1f9a1c2c306897b22ba33141cb8a771dc60be411c41539c6a03543bc862d06d102e64bd8a291456171457a40578ba60174001881f0ace053c02b849f094205c405c83670e220aac11a40c78446031c111805d00061a4c40f8217035a174c418811d006747f43879027093219fc0dd80332b2e246c2398267036e133a0a5c05d0257041400140c79402258454540c18e1e20643e590270932175c658879d0cb6578203bc341042e0994500854f13e5017602e8077030a05f437f8217018200ac12d94228183017403b816b018e06140be86ff032a085c1a780c1035a064c1a091a080ef085c02e818502fa1bfc095802b018e088ca11800300ee064c2e4818680ef19240d685d301ae01dc172412b80ba05f40638223032a061437f87ff0326360c0c340c780ba06140be8195042e031c09581928263208c2e783510b55031e02e818502fa085c0988003018e05ac18e854f02e504c602e818502fa085c29680c780562bea03bc51911c2453202ec05d00ee031a06fc65f2845031e14c88af1402088c02d80c704aa034454d87c91515031e1a0858d151501de02e8223115e031c0d6821706ce0304015894d00ee01261b380488183088c15883ff003633449b480c10881031e02e82230ffe00ac00188af042e0d9c1b9804900ef58eca11405d82620cbc015805d14320d044fe81ad00ee2b144b783ff19a2006c37d936901830ab464888d5018e05a203bc05d026200ac50c834113fa14b40ae821700ee000a02ec05d02ba030450986ff0f7d030602e815d0f76288c2538a1b0dfe04c40158217281207fc92b89ea80bb057437f81310056085c1a0815300ba037c060801b154215940a581f51575052e37f86810ea2089a060c0d10181037e098802b00ba057437f821701be052c0dc831d039b1194a0441b9842e0a2448e414b82ba1bfc0a9805d01be1dfc777827481bf04c401583f3065e45f441182f52bea2e6c323849b029655b44b285aa80bb04c41a0815d0dfe00ac10b80df0372073402e81f5940e2a8418e8c4d14fd07360ae81310056037c0dc805d14aa56ac55d41b98a5a0d042bd8a0681bf054c098834102ba1bfc01582ff065e00a420f82170efe000c0dc940904223ea47c8863704ca291418e83e914de234c47c80df096607d206fc26101be1ee20dcc77f094e1bfc17f8029104606e4a04821117020fa47c885b70c5a18dc1ed8b9b2ada16ac23f81f483730734526415382620d04015805b0372054c503812900060a9c18e923882a704c401581b9068205742538153000609dc10b891d0b7602aa13bc265054e2a620a9c3f300b645f44ff8153056d06e602d81310682057437f802b0372281c18b822b8ace18fc98f41b980b604c40ae86ff00560bfc01482170efe08ac13b8307062218ec31c94090b121b5c3688b81050206e2188c77f005206c2183c02b04ca0c745378de9150109de3bf86ff00524c2c146882d04220fa41bf81d70b1207d636b86d1037306e40fa422b8056085c2b388230c7e4c7c11585b7029e0d442134153859209dc41f861d1732054a03bc36f00ed0c0e1da83031dc6152a13bc63f0ace180409d8147045e0c4418341e783ce09dc07b88ca826304c40ae8217014d0dbe2b6831d0cd504c6001815d042e0dbc7e6931301ae04c21bbc0130622002a0aec377143a085c1c1802b068228041c7831d02b90e3e1bb835e87070ddc17d42a786ce)) (q (ReplayFast.packedGroup 6 0x84514404980920004271800704620bec166851308c90126024800109c6001438580070162014a002c0010009017e14382e91d3e3efa024c049004a007a007c00109c6003a024c04900b6000427180070462085c19b805f0a260c7a02fc00109c608c4166404980b60024024870b00a7001c00084e300061a4c029800700061a4c00084211da6167c1954053800e3b4c536404980b62b4c019c00109c6001c10b80e905d9007e000823109c629649228001000e2994004870b14ae2964118897b212a27c2004c00109c60012003c0010462001c02d87bb00120ca40cd40158a160562004c0070f76002400f8014804b0c84545401f800e1eec000805b064a007c00387bb0012000402d8231213e2a2a00fc0070f764afc004c001000e1eec2718032800f000411882e3001206840b784b10efe001c004801f004a062200fc009030600040f9801f0462022a00fc009096205bc10f800103060b8c0c480f5097e007c012c009033600040f9816f034212c40c6877f0306082c171823103ce0ae402f81d7130d007e1648189033600041ba81f3030608c400e80bd213e0a5c304863f0ace01dc00f400980020094004804900a60124004800109b20d5c1b580030d4e08c410b92bf0629014e00084d9042e038a024c009000213641ab836b0462085c55f8a65151628dc12c80910ae620c2019c231042e151a012ca23158a2b4c95f8a6a803f1a5431f8117028e152c92c81e11f1100560be92bf0309002600082310012070c0304009800208c410b8009014e0004007c231003d002600780010462085c4188fcd15f6392c29a8a61001222ec4fe400f800208c410b88310cbe0474004c003000204a40ff80e6800f0de40d140058462085c7e64001800a00ac00081350002001401580250962001c0c68003001e113c6c28009104a10b45de400f8006001c0008005005606b46c280b8800f0004002812b00550006002802b004a060c10b816f0002016c4b781c9021e1a2416b8005005615ec000c003004a05bc0d084b104460b8c0038181001e06341448015032e3ea40008033097d000638081d30efe2c44345868d00ea41dc0004015804a001c1718005001e0624144818d02de0684258877f0446000c01582ff002a12fc02980810c620a8200ac16f031a15740e9820b033601cc2d2400f804a0014003818102de0684258877f05c6000c015832f0306208c007801507e60bd45cd81c50c8e126c0c484272ada16ac05a83270936191c067829b09ea1e84a924015804a000c171816f034212c43bf8005000e003c0cb822300560cbc0c1819b097e0e7c0c48427034641dc1ed83eb038a1a5c8ae81a109621dfc11181b10e0216140cd863d0366120c1ac84b70e8a0a5c22e807c801f0014015882304460094258832f03360a8420b862d07b604c45cd956c800f00940d080fb0446001401582ff0306082c0cd841f068a06240f388fe800b001c2e3802502de001c02d8183042e00540c68565000a006c0d282b3001e077c0e4400f804a001c002805b02de000c00a818303360624306800f031221140c6400f804a006c1fc81a1035a0d9c37d8049076e065c804870103810016003805b004a060c0cd8217097e0e7c0028297001d0016012816f0312009425f800712de060c15a819b002a063402d860d1ace06040d681a50aca082c10b804906ce065c00285b907b62eac22f899a812b0ab44db969b25ce1ed200ac05b004a060c0cd821701a21d3c25f82970699003e1a58188800f001c14a836305c6041400382e3001e0d8a003c223004a12c40d081830416066c0038015012a036c0c686310312048c0d280d50361048e01284b104460b2409140db804a00540018007044606840c180db0312066c258820b020a069416e81b10c6a18dc0ae40db804a12c41118007000606840c1820b0336062408281a501ab0acc0f581e7034d027e1778188812f48840c44095802a000c0038223004a12c425f8095031a18c477780d50ef20c6a04ac7110d26207c08281a51c6a2f7438a4015804a025c0c68007000612c400a8813012a072411181a10306009c0d281891a9a18ec31c820b02d2066a04bc0070006009425880151026025431f8567103e1a4c3888027012e01fc5c1887116ce050c29240978e22159c40f8693189e127c28081410286002c0ee8712812b088c01284b1097e38d40d281051b0a00240d680b8802b000c003809701ee4b7c00a8291012a1b9c1428724802b03dc96f8763201220fc0d5813b02da04b400a4097804a027c0c68003000e088c25881a1097e0dfc83b81d700de233c47b88e501b6025c0d240db850e113c10180092316565a04fc003000e088c01284b10306161406784bf020a07440d240078446009425881a102de001c0c68fa9004a068425882230312001c06d84bf031a05bc10f809f032e00ce019805c81ef187407b403383420634107862d03360a9c019818b107e03dc1ae8067034a06ac112933681ef1a543b084f305220a8a04fc217004a060c0d084b10446062400380db043e027c0e4805302de1a24159824680a700940cd8297095a06240c681a102de1dfc0c1820b083e085c0d2831d0512074c0b081a307e208343db82d907620ebc029409f804a068425882230312001c06d84bf043e02061538033107e020496f80670356) (q (ReplayFast.packedGroup 6 0xcbc08d80dd08e62d3414480250a2a46c417586e91fe214d208dc2232c761582087c00101ea07a4160822300420cbc411892d025e35845a680310b5e04c42db815481eb088c09e80f5056e3cbc12f4105827a088c5c340f5800201b611180dd0a5a1af201ac47d006a01b2076c26906760ada075c223055e05f2073c2231059038e0ce833b0325038633483390c05037eb4e833929a5036e0cc8339033900360068a6a81b327ec1a18a5e81ab084c53540c993fa0d0c53040c58c821ab2060c9fd067628ca045ca2b067627d2041c001035e3942031c00110465b6c386403d80020d6c5e740218042018c01e85c7046101c600087110215018e111803d80c60c3c031807102e60614385803d106901c60008021010601c4060809b0b4501c6031818500e205cc0bd870b0865011600088210692080c9a684210e32011411980ec80e3018c0bd80210106022c0ce8219018a01c4813877904d9031600081d901ba026c0f6408b8002008406580838106018e045825700c501fe03f81488117022c3f3802100c6088c457805b1516183406480d5072e031206ac001015a343a064c0010e8a0afa031c08b00c61f9c0648020819f109c03a8464819300043498fcd10621bdc2db842708ca031e07081e900d100e60009009078e1a4c3888039021502f608e87490b0d028615f80008117018c04584370169022e0508063086e022a05cc4d5150902de05b8222816317ac000406d8002159c34d881f1c7d00de0008347058200dc0ab815080c7000403680210162095c26b8062816301b412b80210162029a05ac257256102c6000897b00c5029e12b87e718223f34301894d0cae15d42dd8a94814b25ec07540a380020d24086406d80da02862e3802080db0004111806c80931c5c024409180021bf40ed8b4c8117088c958403780020d1c160882102ae0ff4386825d28be1bac703820900161bf401b8191027d02069558a4280ff0a4c306969080ef0e5c08d406d80420374031c09b182101262d080008043018c0108193030a05f437f81d90b82061a010c02100c605f40368231009101b6030807502e605ac0ec87cc80c71f9c036825700c60d52035c92d0001015e08e805680c701b412b807700d60004010805b00da01dc03e80630fce03f438e807f0c1a000412b856902921a54a2c407fae52296203ec2572e5901de00084d700c501b603b88af00da451437f8535014a27f203bc0010042018c03687e700b62a2c32f860d0abe508c37b81e906b6042c5b091a480db1f9c030963b0db601b203ac1ad0c92174c172951f01b21462036c0610fce2afc545830914f1018e3f3813d00c6095c7e6406380c6008402d806d00e72ad45458a79023a183473f406380c2018c036c8af0141018e09e87e701bd018606e800080b32fec0004057970e2a2a01ec5c5030d0086010803d02fa09040bd403d807a00043f38021091201b402b897d106258ec26b805e80af015c3f3802109120164030839d12fa341c29a40618fce375c52740598fce150202bc7e7004212240648001004201b402b86bf00aa01645198abf04e62ff4b1d84c900bf2a1c2e489fc80b3000401080570d7e01543f3848900da375c4be963b0a6a1324b9540578fce0084244806d00ae292c5308abf0f1e00cc7338a8680af1f9c01080571bae04ca02bc06d0d2a25f400086f70da5014e3bc827e804300840be82230093071c0c240338ace1a5400740218fce00840198ac4807b088c3f380c88067088c051400580020d1c1158d9b0c7e001441182c103d25294097887927ea35840ad90cd0c3a26b429340198c3a018c34a801909e600ac8049644805701fc32080590a4d009600081e90f790086000897d11461f9cb1d80dd1062002400fc6ff0cbd00660328695201213cc9434015a982053423a400f9c3a0002004c001150e392c2e480dd13f9001e0008a430b7a172406e89ee800b00042b388230b9e3594afd814e80070b54000c0050002060c004802b000e07cc19e81810342066c00197050029000e002818300020024015800703e60cf40c084210962003c0014009800a066c000837504620024258824d00b50026000800503e6066c004887f052a08c40c481a10306063410582bb03ae0ae40ae400f800e1a4c002818d10fe0a543888c430ef2003c25f833f03120a242ae8018801f000400281f3046244e2004c005000207cc0c1819b000e1b2c11882170012069400186a7004100260018007000a066c210805f0661001600380010462085c0048a1d000a00ac29985130842031a002c009000208c450892470012001c000821b00062874002870b141e1a4c51181951da6409c22c90528013000411884e3001e061c004830a80330b24410828704060ba474f847f1b45002600781850006001c004870b00ae05ca007c00109c6000c0038231042e007c1d48033001e009400486f7286220c42328019007a3c9c6884025804a302a007c0330092007c00084e30462085c0078009106219a41f08b810f5a457a019c01f0066014c03080090e1629fc536832100b50186003800109c6000c3498231042e1c3c24c88310b6e292466040538066012400f800109c6000c35380070d9608c410b806100a60022030c00700ae000a019c00109c6000c0038231042e00cc56991bf1062030408e40538e16) (ReplayFast.packedGroup 6 0x2036c2fd000101a617b800080cb0b0c000406387760002029c3b3000101260f18000808f0794000403d83d2000201bc1db000100a61ad800080470d24000402186c2000200ac63f0ac5003623282e700020d8400182c30dee5a0458082030b3a4362003c00100060b0c1d9970b0002000c1d9800d0002000c05580dd000e046c0b940078002000c1d98007001b0fe437d40078002037400180ab03b2088c0038065001a3d54177400d8002000c05580dd076616dc23285c5021e207c17c80c306021b9c6b840078002088c06e807b0002000c05580dd0b6e11942e2863f0ace14e408740038002008419780070006003407982c1103a008c00a87e703d25294792822d02ce0e5c0b2826f06a6011c026854904623c9c03e401580460084001800d04520364118807d0ea20052011c00d000600840cc834303250056001800700fe016a006c001001a000c26b8231002a061c0c28de902e5005600080030462003426b8021004619bc00a82e70e1628a419c8a56802b005400180210b8a5a7419c8a28804700040018231001a135c00380cb01fa58ec23282ea802b000ca3e8020801b0084001800d01b608a4003805b0462027433787350ea201fa006c001000624b40068465046201ea006c001000e24b40018721027a08c400880010006001c1188721027a08a4a048001000e24b4001805b0c06253404080cd0171000e00380210006076400680e30116005403680c129c622bc01184271639008e000805b190212ea00ac00700b60084001800d01c6022c30681d92906538c457875102910036000800700420cbc01480dd004607a40818037001a061403a803d000206b40f480dd02fa0b446d3819f097a1b1c04a94c1002a57246489394801b001c011800d007b02b401e400d8002001c02d80dd0006008c010832f03d2040c01b8075019e03ec014800d049222bc5458a3714f22a6c24282a9298e1204165830504f61e3436b823f0ef23fcc46a87dd29ce08dc7fe930909da2c32006c00101ba001c0118021065e07a4081800d006f00040f480dd0dee58ec9938af30d8601a45c6829d0a3e1d74984806712360ab42018e108047000406e81d90006001c02d84370046058c0c3819d051e05cc03a816b01fe05f4424821d04fa1aaa011c00101ba10dc003805b00e622bc006c0cf05cd000e000800700420cbc1608c49001a0f4c00080070582049c09e8b5703de27541ff80290006092415888d5040a08fa001c001001a000c14480070582049c1af40038002001c1608127027a2d5c0f7881d07fe2754014865b00c64d14001816302fa0b144e240038006000400382c113aa312440e8021065e0ffc5cd956d050616dc3158127027a173c1758249115e3d82006c6d5000f00040038223004200340798023019600dc2138154806f00040108007001a03cc011832f03d20b046b080d504461c6c34a86b7134e0f6c0da402380020084003800d01e600dc799934d28ce121c01180450091008e0008021000e003407980371e664d340c784190516080c06c832f021a52842a481cf13a2008a01bc0d5054a0d0c15b400d8002001c1118021065e00dc0068071011a07a426b8bcf0d261c4403487dd00a63fda046c021000e00dc06d8223011a0384175809d8cde198c38296dc811b01c40108007006e036c337822312f610dc39a80df238d01c60108007006e003435f866f0446015419c8a330efe09fa01bc001000e088c010832f058200dc2108bcf0a261af2024c0010446008419782c1179e1af201bc001044600dc26b963b125a158201bc00104be24b414685bb020900ae01b84f900120b6c131802b064500263ca84f91721001e000822300120124003809b028a01b63498070800f00040248009044603740d6806d0d7a000406e8009009206b40368223000e061c461817280db000406e8693007a1c4415f8ddd03d201a43ee8039053a147c7fb91b90e5d0196111807a800f000406e80090ba6001c3498711018d001e00080dd0446181c00080dd086e088c003882c806b18fc01a4007800200240748049000e0374111802900ca03942c385c51f8e28a2032c001044600240748049000e03740ec80650b8a29cc51487511bb218b4177803480cb0024014822301d2012400381d9128641c45428c75036a1d44316803502a6069c1d08e4505be184446540358002037401a861d045d012600080090446032c032809b00f6000479983db019601e410182230052028c0248717092e10c43778d9f0ef2073c1388417166e2aea032c0010012032c03640098446008407a80ed013a58ec0328009084e0b9a032c1d9030e05cc2e280ea8013008407a80ed013a58ec1118561004203d4076809d04460cbc03283652c76088c1738009023a129c2c340658002174c0f48103035a042c03287610d8e145c28e84710dda19d40468031049e0442085c0012612042c3f18d0e821700040f493091a1e1054a7382c72012019c397823d048a39b420e409d800207a4111832f0052037438e84bb29f2038c6cd8b4d0116042c98486970d2a46942398557013a529c05780250a2a46c40178ff1036216dc316867281db000407a802101da097c06e810f0237088c461410f853e29fa07ac22303b2043c07a817d04b60aba07ac001021e03d4a5280af1e4a4c240f482230042)))) (q (q (ReplayFast.packedGroup 6 0x682028c397003900ce0c685b9209900be0c4860d03b20522013ccbf000500960ec80238312157c0de401586f6004626081bc800f00041054003833600060018001000e1bdc008801504d6026c349808b046204642d140158022000400180650046005401e80a100fa32dc28f844d012a033c0138267022900560118011000e000421b809b005e00541188024802b00a400a402f802202cc00140238fce004400080030446008c04d808b01964c0a013c003007a0044050807d0a3e033c0328129000e1bdc19981048047088c00880010136008c012cc11000e000406c870500d62992011c0010022026c1118003004e051200fc2bd03ed005600180530002019403d806902b60502008c007002205f437f81848023007c02d8011000e000c04582310a6a0054012401f80220004001801f0326022c24481991176061a00fc011000e008c2448535002a007c012c7e700023fc498180af01d9007e00a8011000e58ec01184890fce0004001801f004a187404a813526050096001803d000e1bdc0008065004a0254067813502b65afc03f8057018a25dc3ef85271c9a1b12012c003000e1bdc239812d0d6600943ef869702861454017401f8022001c37b80030d2a042c07d811700a205e40954015800e000400f80148047019c008c13d000f00040088193030e17240ec800300c6001a008c003000e00040084017903655b407f40078002001c0c981870b92076401180070002064c0c3805500bd001e0038003002e022c2444017800e000c03292b1065e04a495880070002019c06a80c901e600cc0038695002e04742b040338a9200cc253806b86862802033c08b000500c60338065007a0284199876120121bf404a813b01be04acb5f803080cf020437e820901c9014603286fd01ca094c0fc805101160254a2940518d2a1d84092404d812a019403f838d02765732019ca6114c6129c5324017904600040018065002e01343b0956d012a02b407283131dc5005e34a8033011e55b40548017027e014478240558006014c00085d10245001e00080070326061c2e4822900060154031c01b0045017e0cc84891175015600380010326061c2e480e68047038ca11400d8d360034032805501f20ddc5cc883f00121b9a003c2290002000c00380230036171c11894148047088c00380010045015e03296bf018a180202ac0530dfa094c8208ee30bfa2bfc373404f8d36019401b81fd29bd00c609c802f182613cc07a4023813620b200ac00100bd001e0008003000e0046008801b01e602d2008c003000201940298029001703f40ad8068800f001c24480010022001c2448229000250540038489105a000c011882323ee0194196800b0002020c2134011851220b2003c223000d00361fa8251024d001e00180ab000220b42e48913140d000600180650002001c13581470061001e0008007001a036c1188ade801b0004003823100d60042000c001002a001c0018065004204a4006809d001a013c00382311cb600543f3800704625c82027c00d0fce001c11896fa801b00040018065004204a400a8007046213ac0064001806200043f3800704620154027806300aa015a027c0030036013c02ac03100a9015e02d804f806200540038231009d00c6018813c8003000402ac0150fce001c118810f0399013e1468e5b04bd000600a80070d4a0004027875114be2a544638a30809f0054003823116c500060018065043a00540278409103a02fc000934501d6002a027c6a5002a001c1188e5b051900c6087963a802b00c400180150fce001c118806500ee04c2018c0150e8a02840018007002a1d141188065004200f4087811102060374b1d86c708e2530405d8f05017a0b9a00ac0310fce001c1188149002a01544bd8437000e08c403587e70c1a5be4149403180aa01ac0018745043a013c89d8057006247f458980a90015015602a806b002a1f9c003823100c7052400382310c1a1dba02ac06b027a015c10e87450ba6000c02a864900c5015e3f380070462015c3a8838680c7206c010804306da05dc3cc92e726b220ec74b4055add601ac134813d0fce001c118924f297500562e980030c7e159c29c8003000e018c11882d30456016c134813d000e159c31f80030ba61f9c11880650c12005400986770ce606a42878531012a019c005824321da493c02a406380b601943a2821d022e092c03181090631027604e80a6828f008409440eb880e03aa084c6a30725000608480008197032c00041218242000208ac115000105063e88000827f46cc00040f981f2000201dc03b000104d67928000826706bc0004131ae160002081c1030001046608c8000825b2bcc000412b9bf60002094cbcf0001049e330800082470df4000411d8e36000208dcb57000104468e98000821f135c000410d906e0002085c38900010416178800081ff539400040fd97ca000205dc0bb000103ee36980008137026c000407980f2000207ad31b000103b6a52800081d750a400040e987220002072d60b000103862d6800081bf547400040dd9a420002067d4dd0001031e9fa800081874d3400040c1a612000205ccf33000102b66cd8000812b4744000408d9ac20002045cec300010206715800080ff36c4000407d9bba000203dcc6b000101d6624800080e70d1c00040718582) (q (ReplayFast.packedGroup 5 0x3cc03780d311de007c1864013800600140108043009e1bf438b8011016e0524304801306ee081c66b820121b5002e02a8003000200540f9800b02b10056002800d0002001405181a5014a018405b84bf098238d402a8001031a06242ae818101a6056411487870f0a06f491a81610d9e56ca008c0550006001400087450ea202840ac400f8d9600160008003001e06240ec80050462006a007c0030002004414b86950e8a003c0cb818903b200f4363845d2982005402d860d00323c1400b80328033000400181d9000a07cc11887e8801f0004001818903b200141188023052e006402a800102de07243bd800f000a08c404c402380060004008869503120764002823100b21d1400dc01500330bbc02d401580020154002800f06f608c40b784b106f21dfc0d1400f801e006c00180550002003c02d800503e6006425f400f8002000c0088005001e0a5c0288134801f000402a802309620044002823102de1a54012800f031a3ea410780150dfa18b480486210081003eab6800e804b01240fd811e8047015400084b102de00140f9877f05c6021a00cc0cd0311005600080f705220e1402640118002000c02a821f00b605643a88229000a08c404f400b89aa12fa002c00102de001400a800b00220dec00081c90d12016c000808b09820092008c00b000a01cc36a807500e200f4046400b802a001401180110052002c032805307f2049ca28815f0df64e3c0e5946280170004002801900460564114802900160044032805328a2349a008c0010046001402d8019031a1594110822902de00540e486890021008e00080050032088409e8015023607bc20d40198032000409e8159002a07240ba802680330004114816f002a0724344800500b600641bd80d10982008a00cc0610052206c0388075025e03bc09940158002000c002805b002a1a5402f8189032e1d3c0c685b91fe61f74756803a802b01540018001003200140b7822902b21d3c7f9802f00170004002805b031a15943ee802900c20054029800a802b00040b78681002900be0cb899d031100664b780058002087c0b7800500aa00040d284b10446022c07840058002001410f82230002000c09a8c8103110016000805502de00bc0cb8019039212c4111821f011612fc025818d000a1fca025c00100ba015200cc055000205bc258821f0446022c25f804b0002087c01e808b0032031a017c22300ae018c0008003052e00ba031c001043e1a5402fc001005203a202bc00102de12c410f822300ae069402f808b097d017e7e2805480af000410f8073011600f408780ed023a024406380ad02b6187408940558002) (ReplayFast.packedGroup 4 0x140008007052a12c440987c30171001e002800100aa000c003818902b2088c2b380c30172003c32884a118aa14f400685fe800f00040088003000e12c41118096800f00140658001097e0624005800100aa000c00384b10446063414a80d68017000402a80130312056400581008027002400081c8801b18240df400b805a0012004c005020e00140008003002202dc2588009014200e400580970061002e002800100060024050803903e612fc1ce8011003900260028001000612c400880b7012e001400084b10016013c0c4800d0012003c1b18379000a000402a8003009e056437e80b7037e18240498040801f0014000838501710026002869b00120c8a005c0050002000c00582290962004405b84bf002606941b18015001e53c40f940158112000a007c005000201540018029032e05640c48175086e08a400880b7001e063431f8035084e337435581cf0fa606fc2bf8609015e08bc060806c801f0154000800f0f0a1e1c0c48437032e056411480110b72157404286850d0e00fc2c992350c7604da009c0050016030c05c818f2b2e004c02280b08027001434d802b00f1002e0018005000212c405b80a306c600541bc8417000a0154000800f0452028c2588363002a0de400581f3014a06340d287790f0e1e1400981610302))) (q (ReplayFast.packedGroup 2 0x4c00381a50962088c19a400b8002002400980070962204c11188050002004c02a800b097e06240ac8101000a0024014805300ca0184048810d008e00dc0a0883f0286056c34e829b092603840909584801701540008013000e069425882231f8d001e00280cb0022000c00084b10446025c004800300aa) (q (ReplayFast.packedGroup 1 0x1a000c2310026000c02a8001001207649a581888013016c003c0010022000c2588223012e00240098001000e12c44098223100a002c045800100aa) (ReplayFast.packedGroup 0 0x280010b8e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477971 : (runProg 6 (evenMask 217) (s2477971,get4 s2477971 0) p2477971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h84 h106 h112 h120 h122 h125 h128 h181
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2477971 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z3002 57),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z931 84),(R Z4028 u120 120),(R u84 Z931 84),(R u84 Z931 84)⟩,Z1569,(R Z2325 u125 125)⟩,⟨⟨(R u71 Z313 71),Z3219,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1127 7),(R Z4113 u106 106),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1751,(R u57 Z2490 57)⟩,⟨⟨(R Z548 u140 140),Z3610,(R Z548 u140 140),(R Z548 u140 140)⟩,Z1327,(R Z1902 u69 69),Z2653⟩,⟨⟨(R u71 Z714 71),Z3956,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1460,(R Z2142 u170 170),Z2812⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 Z3040 121),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z987 84),Z4061,(R u84 Z987 84),(R u84 Z987 84)⟩,Z1590,(R u112 Z2359 112)⟩,⟨⟨(R u65 Z403 65),(R Z3263 u125 125),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1178,Z4131,Z1178,Z1178⟩,Z1789,(R u121 Z2531 121)⟩,⟨⟨Z576,Z3895,Z576,Z576⟩,Z1367,(R u70 Z1951 70),(R Z2694 u120 120)⟩,⟨⟨Z771,Z3974,Z771,Z771⟩,Z1490,Z2207,(R Z2853 u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z3099 u122 122) u128 128),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1031,Z4078,Z1031,Z1031⟩,(R Z1636 u128 128),(R u112 Z2410 112)⟩,⟨⟨Z468,Z3321,Z468,Z468⟩,⟨(R u121 Z1246 121),Z4155,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1827,(R Z2588 u122 122)⟩,⟨⟨Z622,Z3916,Z622,Z622⟩,Z1391,(R u71 Z2003 71),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z828 65),Z3992,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1516,Z2232,(R u57 Z2917 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3158,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1073 6),Z4096,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1699,(R u112 Z2462 112)⟩,⟨⟨Z504,Z3424,Z504,Z504⟩,(R Z1292 u154 154),Z1849,Z2630⟩,⟨⟨(R u70 Z670 70),Z3934,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u84 Z1415 84),(R u57 Z2072 57),Z2785⟩,⟨⟨Z878,Z4010,Z878,Z878⟩,Z1541,Z2269,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3012 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z939,Z4048,Z939,Z939⟩,Z1573,Z2329⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3234 u191 191),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1142 71),(R Z4118 u106 106),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1763,(R u57 Z2499 57)⟩,⟨⟨(R Z553 u140 140),Z3689,(R Z553 u140 140),(R Z553 u140 140)⟩,(R Z1345 u155 155),(R u6 Z1921 6),Z2661⟩,⟨⟨(R u71 Z723 71),Z3960,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1468,Z2175,Z2817⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3058,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z991 84),Z4065,(R u84 Z991 84),(R u84 Z991 84)⟩,(R Z1610 u160 160),(R u112 Z2371 112)⟩,⟨⟨(R u65 Z411 65),Z3269,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1191,(R Z4136 u120 120),Z1191,Z1191⟩,Z1797,Z2557⟩,⟨⟨Z580,Z3900,Z580,Z580⟩,Z1372,(R u7 Z1967 7),Z2729⟩,⟨⟨(R u112 Z778 112),Z3978,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1494,Z2215,(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3103 u128 128),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1037,Z4083,Z1037,Z1037⟩,(R u65 Z1670 65),(R u112 Z2414 112)⟩,⟨⟨(R Z473 u106 106),Z3372,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u121 Z1255 121),Z4159,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1832,(R Z2593 u122 122)⟩,⟨⟨(R Z631 u69 69),Z3920,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u84 Z1403 84),Z2017,Z2755⟩,⟨⟨(R u65 Z835 65),Z3996,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1520,Z2239,(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3180 u190 190),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1091 70),Z4100,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1707,(R u112 Z2468 112)⟩,⟨⟨Z512,Z3471,Z512,Z512⟩,Z1296,Z1879,Z2639⟩,⟨⟨(R u70 Z677 70),Z3938,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u84 Z1419 84),(R u121 Z2104 121),Z2796⟩,⟨⟨(R u84 Z886 84),Z4014,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1549,(R Z2301 u173 173),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 Z3026 121),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z979 84),(R Z4052 u106 106),(R u84 Z979 84),(R u84 Z979 84)⟩,Z1579,Z2337⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3254,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1150 71),(R Z4122 u106 106),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1774,(R u57 Z2506 57)⟩,⟨⟨Z559,Z3749,Z559,Z559⟩,Z1349,(R u70 Z1938 70),(R u84 Z2677 84)⟩,⟨⟨(R u71 Z730 71),Z3966,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1478 u125 125),(R Z2191 u171 171),Z2824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3075 u188 188),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z996 84),Z4070,(R u84 Z996 84),(R u84 Z996 84)⟩,Z1615,Z2394⟩,⟨⟨Z425,Z3277,Z425,Z425⟩,⟨Z1216,Z4147,Z1216,Z1216⟩,Z1802,(R Z2565 u178 178)⟩,⟨⟨(R Z602 u5 5),Z3907,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1376,(R u71 Z1988 71),Z2736⟩,⟨⟨Z792,Z3984,Z792,Z792⟩,Z1500,Z2220,(R Z2880 u184 184)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z3111 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1045,Z4087,Z1045,Z1045⟩,(R u65 Z1679 65),Z2419⟩,⟨⟨Z481,Z3380,Z481,Z481⟩,⟨(R u121 Z1261 121),(R Z4163 u120 120),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1837,(R Z2615 u179 179)⟩,⟨⟨(R u6 Z647 6),Z3926,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1407,Z2038,Z2764⟩,⟨⟨Z854,Z4002,Z854,Z854⟩,Z1526,(R u112 Z2255 112),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3204,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1099 70),Z4104,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1725,(R u112 Z2476 112)⟩,⟨⟨Z521,Z3491,Z521,Z521⟩,Z1309,Z1884,Z2644⟩,⟨⟨(R u7 Z691 7),Z3947,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1428,(R Z2112 u106 106),(R Z2802 u120 120)⟩,⟨⟨Z913,Z4019,Z913,Z913⟩,Z1555,Z2307,(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z3036 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z983 84),Z4057,(R u84 Z983 84),(R u84 Z983 84)⟩,Z1584,(R Z2351 u48 48)⟩,⟨⟨(R u1 Z385 1),(R (R Z3258 u125 125) u128 128),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1156 71),Z4127,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1780,(R u121 Z2523 121)⟩,⟨⟨Z568,Z3854,Z568,Z568⟩,Z1356,(R u70 Z1946 70),Z2687⟩,⟨⟨Z751,Z3970,Z751,Z751⟩,Z1482,Z2198,Z2846⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3086,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1001 84),Z4074,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1624,Z2399⟩,⟨⟨Z448,Z3317,Z448,Z448⟩,⟨(R u57 Z1226 57),Z4151,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1823 u164 164),Z2571⟩,⟨⟨Z613,Z3912,Z613,Z613⟩,Z1382,(R u71 Z1997 71),Z2745⟩,⟨⟨(R u1 Z808 1),Z3988,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1511,Z2225,(R Z2884 u184 184)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u57 Z3118 57),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1054 u69 69),(R Z4091 u106 106),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1685 65),Z2424⟩,⟨⟨Z495,Z3386,Z495,Z495⟩,⟨Z1280,Z4167,Z1280,Z1280⟩,Z1842,Z2623⟩,⟨⟨(R u70 Z661 70),Z3930,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1411,(R Z2060 u120 120),Z2768⟩,⟨⟨(R u84 Z872 84),Z4006,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1533,Z2259,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R Z3208 u125 125) u128 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1105,(R Z4109 u120 120),Z1105,Z1105⟩,(R Z1743 u106 106),(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z526,Z3545,Z526,Z526⟩,(R Z1319 u122 122),Z1892,Z2648⟩,⟨⟨(R u7 Z701 7),Z3952,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1455,(R Z2138 u170 170),Z2806⟩,⟨⟨(R u84 Z925 84),Z4023,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1564,Z2315,(R u57 Z2956 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3003 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z933 84),Z4029,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1570,(R Z2326 u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3231,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1129 7),(R Z4114 u106 106),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1752,(R u57 Z2493 57)⟩,⟨⟨(R Z550 u140 140),Z3613,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1328,(R Z1903 u69 69),Z2655⟩,⟨⟨(R u71 Z717 71),(R Z3957 u106 106),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1462,(R Z2143 u170 170),Z2813⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z3041 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z988 84),Z4062,(R u84 Z988 84),(R u84 Z988 84)⟩,Z1595,Z2363⟩,⟨⟨(R u65 Z405 65),Z3265,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1184 u20 20),Z4133,(R Z1184 u20 20),(R Z1184 u20 20)⟩,Z1794,(R u121 Z2532 121)⟩,⟨⟨Z577,Z3896,Z577,Z577⟩,Z1369,Z1952,Z2700⟩,⟨⟨(R u112 Z772 112),Z3975,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1491,Z2209,(R Z2854 u120 120)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z3100 u122 122) u128 128),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1032,(R Z4079 u106 106),Z1032,Z1032⟩,(R Z1637 u128 128),(R u112 Z2411 112)⟩,⟨⟨(R Z469 u106 106),Z3328,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u121 Z1249 121),Z4156,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1828,(R Z2589 u122 122)⟩,⟨⟨Z625,(R Z3917 u106 106),Z625,Z625⟩,Z1394,(R u71 Z2004 71),(R Z2752 u125 125)⟩,⟨⟨(R u65 Z830 65),(R Z3993 u106 106),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1517,Z2233,(R u57 Z2918 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3172,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1074 6),Z4097,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1701,(R u112 Z2463 112)⟩,⟨⟨Z506,Z3427,Z506,Z506⟩,(R Z1293 u154 154),Z1850,Z2636⟩,⟨⟨(R u70 Z673 70),Z3935,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u84 Z1416 84),(R u57 Z2074 57),Z2786⟩,⟨⟨Z880,Z4011,Z880,Z880⟩,Z1543,(R Z2273 u106 106),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z3013 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z942,Z4049,Z942,Z942⟩,Z1575,Z2334⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3235 u191 191),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1144 71),(R (R Z4119 u106 106) u120 120),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1768,(R u57 Z2502 57)⟩,⟨⟨Z554,Z3696,Z554,Z554⟩,(R Z1346 u155 155),(R u6 Z1923 6),Z2664⟩,⟨⟨(R u71 Z726 71),Z3961,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1471,Z2177,Z2818⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3072,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z992 84),(R Z4066 u106 106),(R u84 Z992 84),(R u84 Z992 84)⟩,(R Z1612 u160 160),(R Z2380 u106 106)⟩,⟨⟨(R u65 Z412 65),Z3271,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u84 Z1194 84),Z4137,(R u84 Z1194 84),(R u84 Z1194 84)⟩,Z1798,(R Z2562 u178 178)⟩,⟨⟨Z590,Z3902,Z590,Z590⟩,Z1373,(R u7 Z1968 7),Z2730⟩,⟨⟨(R u112 Z781 112),Z3979,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1496,Z2217,Z2862⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3104 u122 122) u128 128),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1039,Z4084,Z1039,Z1039⟩,(R u65 Z1673 65),(R u112 Z2415 112)⟩,⟨⟨Z474,Z3373,Z474,Z474⟩,⟨(R u121 Z1257 121),Z4160,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1833,Z2594⟩,⟨⟨Z633,Z3921,Z633,Z633⟩,Z1404,Z2023,Z2756⟩,⟨⟨(R u65 Z837 65),Z3997,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1522,Z2243,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3181 u190 190),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1093 70),Z4101,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1710,(R u112 Z2470 112)⟩,⟨⟨Z513,Z3472,Z513,Z513⟩,Z1297,Z1880,Z2641⟩,⟨⟨(R u70 Z679 70),Z3942,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1420,(R u121 Z2106 121),Z2797⟩,⟨⟨Z889,Z4016,Z889,Z889⟩,Z1550,Z2303,(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z3027 121),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z980 84),Z4053,(R u84 Z980 84),(R u84 Z980 84)⟩,Z1581,Z2339⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3255,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1152 71),Z4123,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1775,(R u121 Z2516 121)⟩,⟨⟨Z564,Z3756,Z564,Z564⟩,Z1353,(R u70 Z1940 70),Z2681⟩,⟨⟨(R u71 Z732 71),Z3967,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1479 u125 125),(R Z2193 u171 171),Z2843⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3076 u188 188),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z998 84),Z4071,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1616,Z2395⟩,⟨⟨Z431,Z3279,Z431,Z431⟩,⟨(R u57 Z1220 57),Z4148,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1804,(R Z2567 u178 178)⟩,⟨⟨Z609,Z3908,Z609,Z609⟩,Z1378,(R u71 Z1991 71),Z2738⟩,⟨⟨(R u1 Z795 1),Z3985,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1508,Z2221,(R Z2881 u184 184)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z3112 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1048,Z4088,Z1048,Z1048⟩,(R u65 Z1681 65),Z2420⟩,⟨⟨Z484,Z3382,Z484,Z484⟩,⟨Z1263,(R Z4164 u120 120),Z1263,Z1263⟩,Z1839,(R Z2616 u179 179)⟩,⟨⟨(R u6 Z648 6),Z3927,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1408,(R u112 Z2039 112),Z2765⟩,⟨⟨Z863,Z4003,Z863,Z863⟩,Z1528,(R u112 Z2256 112),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1100 70),Z4106,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1731,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z522,Z3498,Z522,Z522⟩,Z1312,Z1886,Z2645⟩,⟨⟨(R u7 Z694 7),Z3948,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1450 u157 157),Z2121,(R Z2803 u120 120)⟩,⟨⟨Z916,Z4020,Z916,Z916⟩,Z1561,Z2309,(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u121 Z3037 121),Z35,Z35⟩,⟨(R u84 Z984 84),Z4058,(R u84 Z984 84),(R u84 Z984 84)⟩,Z1585,(R Z2353 u48 48)⟩,⟨⟨(R u65 Z396 65),(R (R Z3259 u125 125) u128 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1158,(R Z4128 u120 120),Z1158,Z1158⟩,Z1783,(R u121 Z2525 121)⟩,⟨⟨Z569,Z3866,Z569,Z569⟩,Z1359,(R u70 Z1947 70),(R u84 Z2688 84)⟩,⟨⟨(R Z761 u48 48),(R Z3971 u120 120),(R Z761 u48 48),(R Z761 u48 48)⟩,Z1483,Z2200,Z2847⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3087,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1002 84),Z4075,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1625,Z2401⟩,⟨⟨Z450,Z3318,Z450,Z450⟩,⟨(R u57 Z1229 57),Z4152,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1824 u164 164),Z2579⟩,⟨⟨Z616,Z3913,Z616,Z616⟩,Z1385,(R u71 Z1999 71),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z821 65),Z3989,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1512,Z2226,(R u57 Z2914 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z3122 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1055 u69 69),Z4092,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1687,Z2425⟩,⟨⟨Z500,Z3388,Z500,Z500⟩,Z1283,Z1846,Z2625⟩,⟨⟨(R u70 Z664 70),(R Z3931 u120 120),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u84 Z1412 84),Z2064,Z2770⟩,⟨⟨(R u84 Z873 84),(R Z4007 u120 120),(R u84 Z873 84),(R u84 Z873 84)⟩,Z1534,(R u112 Z2266 112),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R (R Z3209 u122 122) u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1110,Z4110,Z1110,Z1110⟩,(R Z1744 u106 106),(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z527,Z3546,Z527,Z527⟩,(R Z1320 u122 122),Z1895,Z2649⟩,⟨⟨(R u7 Z703 7),Z3953,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1456,(R Z2139 u170 170),Z2807⟩,⟨⟨(R u84 Z926 84),Z4025,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1565,Z2317,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z3010 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z935,Z4030,Z935,Z935⟩,Z1571,(R Z2327 u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3232 u191 191),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1130 7),(R Z4116 u106 106),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1754,(R u57 Z2496 57)⟩,⟨⟨(R Z551 u140 140),Z3644,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1330,(R u6 Z1918 6),Z2658⟩,⟨⟨(R u71 Z720 71),(R Z3958 u106 106),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1465,Z2170,Z2814⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3050,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z989 84),Z4063,(R u84 Z989 84),(R u84 Z989 84)⟩,(R Z1608 u160 160),Z2365⟩,⟨⟨(R u65 Z408 65),Z3266,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1189 u20 20),Z4134,(R Z1189 u20 20),(R Z1189 u20 20)⟩,Z1795,Z2537⟩,⟨⟨Z578,Z3898,Z578,Z578⟩,Z1370,Z1958,Z2707⟩,⟨⟨(R u112 Z775 112),Z3976,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1492,Z2211,(R Z2855 u120 120)⟩⟩,⟨⟨⟨Z189,(R (R Z3101 u122 122) u128 128),Z189,Z189⟩,⟨Z1034,Z4080,Z1034,Z1034⟩,(R Z1638 u128 128),(R u112 Z2412 112)⟩,⟨⟨(R Z471 u106 106),Z3351,(R Z471 u106 106),(R Z471 u106 106)⟩,⟨(R u121 Z1251 121),Z4157,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1829,(R Z2591 u122 122)⟩,⟨⟨(R Z627 u69 69),(R Z3918 u106 106),(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1400 u20 20),Z2005,Z2753⟩,⟨⟨(R u65 Z832 65),(R Z3994 u106 106),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1518,Z2237,(R u57 Z2919 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3174,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1086 70),(R Z4098 u120 120),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1704,(R u112 Z2465 112)⟩,⟨⟨Z507,Z3446,Z507,Z507⟩,(R Z1294 u154 154),Z1851,Z2637⟩,⟨⟨(R u70 Z674 70),Z3936,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1417,(R u57 Z2076 57),Z2787⟩,⟨⟨(R u84 Z882 84),Z4012,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1544,Z2276,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3014 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z950,Z4050,Z950,Z950⟩,Z1576,Z2335⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3236 u191 191),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1146 71),(R Z4120 u106 106),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1769,(R u57 Z2503 57)⟩,⟨⟨Z555,Z3732,Z555,Z555⟩,(R Z1347 u155 155),(R u6 Z1925 6),Z2675⟩,⟨⟨(R u71 Z727 71),Z3962,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1476 u125 125),Z2179,Z2819⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3073 u188 188),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z993 84),Z4067,(R u84 Z993 84),(R u84 Z993 84)⟩,(R Z1613 u160 160),Z2382⟩,⟨⟨Z417,Z3273,Z417,Z417⟩,⟨(R u84 Z1200 84),Z4138,(R u84 Z1200 84),(R u84 Z1200 84)⟩,Z1799,(R Z2563 u178 178)⟩,⟨⟨Z599,Z3903,Z599,Z599⟩,Z1374,(R u7 Z1976 7),Z2732⟩,⟨⟨(R u112 Z784 112),Z3980,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1497,Z2218,Z2866⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u57 Z3106 57),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1041,Z4085,Z1041,Z1041⟩,(R u65 Z1675 65),(R u112 Z2416 112)⟩,⟨⟨Z478,Z3375,Z478,Z478⟩,⟨(R u121 Z1258 121),Z4161,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1834,Z2604⟩,⟨⟨(R u6 Z641 6),Z3922,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1405,(R Z2033 u48 48),Z2757⟩,⟨⟨Z840,Z3998,Z840,Z840⟩,Z1523,(R Z2245 u48 48),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3183 u190 190),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1095 70),(R Z4102 u106 106),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1720,(R u112 Z2472 112)⟩,⟨⟨Z516,Z3488,Z516,Z516⟩,Z1303,Z1881,Z2642⟩,⟨⟨Z682,Z3943,Z682,Z682⟩,(R u84 Z1421 84),(R u121 Z2107 121),(R Z2800 u120 120)⟩,⟨⟨Z896,Z4017,Z896,Z896⟩,Z1552,Z2304,(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z3028 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z981 84),Z4054,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1582,Z2346⟩,⟨⟨Z368,Z3256,Z368,Z368⟩,⟨(R u71 Z1153 71),Z4125,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1777,(R u121 Z2519 121)⟩,⟨⟨Z565,Z3757,Z565,Z565⟩,Z1354,(R u70 Z1941 70),(R u84 Z2682 84)⟩,⟨⟨Z735,Z3968,Z735,Z735⟩,(R Z1480 u125 125),(R Z2194 u171 171),Z2844⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3077 u188 188),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z999 84),Z4072,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1619,Z2396⟩,⟨⟨Z437,Z3282,Z437,Z437⟩,⟨(R u57 Z1223 57),(R Z4149 u120 120),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1810,Z2568⟩,⟨⟨Z610,Z3909,Z610,Z610⟩,Z1379,(R u71 Z1993 71),Z2739⟩,⟨⟨(R u1 Z804 1),Z3986,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1509,Z2222,(R Z2882 u184 184)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z3116 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1051 u69 69),Z4089,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1682 65),Z2421⟩,⟨⟨Z490,Z3384,Z490,Z490⟩,⟨Z1269,Z4165,Z1269,Z1269⟩,Z1840,(R Z2618 u179 179)⟩,⟨⟨(R u6 Z650 6),Z3928,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u84 Z1409 84),(R u112 Z2042 112),Z2766⟩,⟨⟨(R Z866 u20 20),Z4004,(R Z866 u20 20),(R Z866 u20 20)⟩,Z1531,Z2257,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1102 70),Z4107,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1741 u106 106),(R u112 Z2483 112)⟩,⟨⟨Z524,Z3501,Z524,Z524⟩,(R Z1317 u122 122),Z1889,Z2646⟩,⟨⟨(R u7 Z695 7),Z3949,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1451 u157 157),Z2130,Z2804⟩,⟨⟨(R Z919 u20 20),(R Z4021 u106 106),(R Z919 u20 20),(R Z919 u20 20)⟩,Z1562,Z2311,(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z3038 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z985 84),(R Z4059 u120 120),(R u84 Z985 84),(R u84 Z985 84)⟩,Z1586,(R u112 Z2357 112)⟩,⟨⟨(R u65 Z399 65),(R (R Z3260 u125 125) u128 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1163,Z4129,Z1163,Z1163⟩,Z1784,(R u121 Z2528 121)⟩,⟨⟨Z574,Z3868,Z574,Z574⟩,Z1360,(R u70 Z1949 70),(R u84 Z2689 84)⟩,⟨⟨(R Z763 u48 48),(R Z3972 u120 120),(R Z763 u48 48),(R Z763 u48 48)⟩,Z1485,Z2201,Z2849⟩⟩,⟨⟨⟨Z141,Z3088,Z141,Z141⟩,⟨(R u84 Z1003 84),Z4076,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1634,(R Z2404 u48 48)⟩,⟨⟨Z453,Z3319,Z453,Z453⟩,⟨(R u57 Z1231 57),Z4153,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1825 u164 164),Z2580⟩,⟨⟨Z618,Z3914,Z618,Z618⟩,Z1387,(R u71 Z2000 71),(R Z2748 u125 125)⟩,⟨⟨(R u65 Z824 65),Z3990,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1513,Z2227,(R u57 Z2915 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u57 Z3123 57),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1056 u69 69),Z4093,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1693,Z2427⟩,⟨⟨Z501,Z3390,Z501,Z501⟩,(R Z1290 u154 154),Z1847,Z2626⟩,⟨⟨(R u70 Z667 70),(R Z3932 u120 120),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1413,(R u57 Z2067 57),Z2771⟩,⟨⟨(R u84 Z875 84),(R Z4008 u120 120),(R u84 Z875 84),(R u84 Z875 84)⟩,Z1535,(R u112 Z2267 112),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z3210 u122 122) u128 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1116 7),Z4111,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1745 u106 106),(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z528,Z3550,Z528,Z528⟩,(R Z1321 u122 122),(R Z1900 u69 69),Z2650⟩,⟨⟨(R u7 Z704 7),Z3954,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1457,(R Z2140 u170 170),Z2808⟩,⟨⟨(R u84 Z928 84),Z4026,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1566,Z2320,(R u57 Z3000 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3011 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z937,Z4031,Z937,Z937⟩,Z1572,(R Z2328 u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3233 u191 191),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1139 71),(R Z4117 u106 106),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1760,(R u57 Z2497 57)⟩,⟨⟨(R Z552 u140 140),Z3645,(R Z552 u140 140),(R Z552 u140 140)⟩,(R Z1344 u155 155),(R u6 Z1920 6),Z2659⟩,⟨⟨(R u71 Z721 71),Z3959,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1466,Z2172,Z2815⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3052,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z990 84),Z4064,(R u84 Z990 84),(R u84 Z990 84)⟩,(R Z1609 u160 160),(R u112 Z2369 112)⟩,⟨⟨(R u65 Z409 65),Z3268,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u84 Z1190 84),Z4135,(R u84 Z1190 84),(R u84 Z1190 84)⟩,Z1796,Z2541⟩,⟨⟨Z579,Z3899,Z579,Z579⟩,Z1371,(R u7 Z1965 7),Z2727⟩,⟨⟨Z777,Z3977,Z777,Z777⟩,Z1493,Z2214,(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3102 u122 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1035,Z4081,Z1035,Z1035⟩,(R Z1639 u128 128),(R u112 Z2413 112)⟩,⟨⟨(R Z472 u106 106),Z3352,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u121 Z1252 121),(R Z4158 u120 120),(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1831,(R Z2592 u122 122)⟩,⟨⟨(R Z628 u69 69),Z3919,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1402,Z2011,Z2754⟩,⟨⟨(R u65 Z834 65),Z3995,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1519,Z2238,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3179 u190 190),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1089 70),Z4099,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1705,(R u112 Z2466 112)⟩,⟨⟨Z510,Z3469,Z510,Z510⟩,(R Z1295 u154 154),Z1869,Z2638⟩,⟨⟨(R u70 Z676 70),Z3937,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u84 Z1418 84),(R u121 Z2102 121),Z2788⟩,⟨⟨(R u84 Z884 84),Z4013,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1547,(R Z2297 u173 173),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z3015 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z978 84),Z4051,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1578,Z2336⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3237 u191 191),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1148 71),(R Z4121 u106 106),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1773,(R u57 Z2505 57)⟩,⟨⟨Z556,Z3746,Z556,Z556⟩,(R Z1348 u155 155),(R u70 Z1935 70),Z2676⟩,⟨⟨(R u71 Z729 71),Z3965,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1477 u125 125),Z2188,Z2823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3074 u188 188),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z995 84),Z4068,(R u84 Z995 84),(R u84 Z995 84)⟩,Z1614,Z2393⟩,⟨⟨Z421,Z3275,Z421,Z421⟩,⟨(R Z1213 u120 120),Z4139,(R Z1213 u120 120),(R Z1213 u120 120)⟩,Z1800,(R Z2564 u178 178)⟩,⟨⟨(R Z601 u5 5),Z3904,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1375,(R u7 Z1978 7),Z2733⟩,⟨⟨Z786,Z3983,Z786,Z786⟩,Z1499,Z2219,Z2871⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u57 Z3110 57),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1043,(R Z4086 u120 120),Z1043,Z1043⟩,(R u65 Z1676 65),(R u112 Z2418 112)⟩,⟨⟨Z480,Z3376,Z480,Z480⟩,⟨(R u121 Z1260 121),(R Z4162 u120 120),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1836,Z2607⟩,⟨⟨(R u6 Z644 6),Z3925,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u84 Z1406 84),(R Z2035 u48 48),Z2758⟩,⟨⟨Z845,Z4001,Z845,Z845⟩,Z1525,(R u112 Z2254 112),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3184 u190 190),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1097 70),Z4103,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1722,(R u112 Z2474 112)⟩,⟨⟨Z519,Z3489,Z519,Z519⟩,Z1306,Z1883,Z2643⟩,⟨⟨Z686,Z3944,Z686,Z686⟩,Z1424,(R u121 Z2109 121),(R Z2801 u120 120)⟩,⟨⟨Z898,Z4018,Z898,Z898⟩,Z1553,Z2306,(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z3029 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z982 84),Z4056,(R u84 Z982 84),(R u84 Z982 84)⟩,Z1583,Z2348⟩,⟨⟨(R u1 Z379 1),Z3257,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1155 71),Z4126,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1778,(R u121 Z2522 121)⟩,⟨⟨Z566,Z3823,Z566,Z566⟩,Z1355,(R u70 Z1944 70),(R u84 Z2683 84)⟩,⟨⟨Z739,Z3969,Z739,Z739⟩,Z1481,(R Z2196 u171 171),Z2845⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3078 u188 188),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1000 84),(R Z4073 u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1621,Z2398⟩,⟨⟨Z440,(R Z3288 u48 48),Z440,Z440⟩,⟨(R u57 Z1225 57),Z4150,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1820 u164 164),Z2570⟩,⟨⟨Z612,Z3910,Z612,Z612⟩,Z1381,(R u71 Z1994 71),Z2742⟩,⟨⟨(R u1 Z806 1),Z3987,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1510,Z2223,(R Z2883 u184 184)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u57 Z3117 57),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1053 u69 69),Z4090,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1684 65),Z2422⟩,⟨⟨Z493,Z3385,Z493,Z493⟩,⟨Z1271,Z4166,Z1271,Z1271⟩,Z1841,(R Z2619 u179 179)⟩,⟨⟨(R u6 Z653 6),Z3929,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u84 Z1410 84),(R u112 Z2048 112),Z2767⟩,⟨⟨(R Z868 u20 20),Z4005,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1532,Z2258,(R (R u57 Z2929 57) u185 185)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1103 70),Z4108,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1742,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨Z525,Z3505,Z525,Z525⟩,(R Z1318 u122 122),Z1890,Z2647⟩,⟨⟨(R u7 Z697 7),Z3950,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1454 u157 157),Z2132,(R Z2805 u120 120)⟩,⟨⟨(R Z921 u20 20),Z4022,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1563,Z2313,(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z3039 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z986 84),Z4060,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1587,(R u112 Z2358 112)⟩,⟨⟨(R u65 Z402 65),(R (R Z3261 u125 125) u128 128),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1172,Z4130,Z1172,Z1172⟩,Z1786,(R u121 Z2529 121)⟩,⟨⟨Z575,Z3888,Z575,Z575⟩,Z1365,(R u70 Z1950 70),(R u84 Z2693 84)⟩,⟨⟨(R u112 Z769 112),Z3973,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1488,Z2205,Z2850⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3098,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1004,Z4077,Z1004,Z1004⟩,(R Z1635 u128 128),(R u112 Z2409 112)⟩,⟨⟨Z459,Z3320,Z459,Z459⟩,⟨(R u57 Z1232 57),(R Z4154 u120 120),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1826,Z2583⟩,⟨⟨Z619,Z3915,Z619,Z619⟩,Z1388,(R u71 Z2002 71),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z826 65),Z3991,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1514,Z2231,(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u57 Z3124 57),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1069 6),Z4095,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1695,Z2434⟩,⟨⟨Z503,Z3422,Z503,Z503⟩,(R Z1291 u154 154),Z1848,Z2627⟩,⟨⟨(R u70 Z668 70),Z3933,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1414,(R u57 Z2070 57),Z2784⟩,⟨⟨Z876,Z4009,Z876,Z876⟩,Z1538,(R u112 Z2268 112),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3211,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1118 7),Z4112,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1746,Z2488⟩,⟨⟨Z534,Z3582,Z534,Z534⟩,Z1322,(R Z1901 u69 69),Z2652⟩,⟨⟨(R u7 Z706 7),Z3955,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1459,(R Z2141 u170 170),Z2811⟩,⟨⟨(R u84 Z929 84),Z4027,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1567,(R Z2323 u125 125),(R u57 Z3001 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477971 ok2477971)
