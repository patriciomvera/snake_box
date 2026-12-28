import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2223612 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 136901614280873) (lf 139103053766861) (lf 3514795)) (node (lf 10330428896601853558792) (lf 11953868503918762827842) (lf 1117024664621449416) (lf 125357211287616)) (node (lf 15235080355) (lf 14027432133) (lf 811059) (lf 15235080355)) (node (lf 11745452199) (lf 121510330671253) (lf 3514795) (lf 11745452199))) (node (node (lf 13691617436) (lf 68723839311917) (lf 122610245099679) (lf 3375481)) (node (lf 120407194820755) (lf 47834058006599) (lf 8389501029) (lf 136353669906516)) (node (lf 125906229502117) (lf 16040730831) (lf 140754200363192) (lf 125906229502117)) (node (lf 864788446912544936) (lf 972895731106496662) (lf 3211543) (lf 864788446912544936))) (node (node (lf 29138736029715) (lf 139100905971869) (lf 6778806307) (lf 3383707)) (node (lf 14832345243) (lf 128106595147973) (lf 1080994217999302828) (lf 1966192)) (node (lf 128104447402121) (lf 114912791199944) (lf 141304224653501) (lf 128104447402121)) (node (lf 103366442524820) (lf 1117012018828214424) (lf 3309887) (lf 103366442524820))) (node (node (lf 954862087519248530) (lf 5033730115) (lf 130307497435301) (lf 131952670539816)) (node (lf 10671579287) (lf 120410416455883) (lf 141303419363561) (lf 10671579287)) (node (lf 11879686315) (lf 14698602707) (lf 17249018097) (lf 11879686315)) (node (lf 66524816023593) (lf 999919527894007962) (lf 3391829) (lf 66524816023593)))) (node (node (node (lf 13020446866) (lf 136901614182553) (lf 1135028616763703500) (lf 3506533)) (node (lf 119309428007063) (lf 125907840311491) (lf 1117024664621220008) (lf 138551351017536)) (node (lf 55528894275619) (lf 15906480325) (lf 1851602) (lf 55528894275619)) (node (lf 62126769446959) (lf 972894631594852500) (lf 3178765) (lf 62126769446959))) (node (node (lf 1695919) (lf 12953559221) (lf 14967038111) (lf 3473785)) (node (lf 1286173) (lf 118210990497987) (lf 68727060930661) (lf 1753174)) (node (lf 1368103) (lf 16040714439) (lf 1024123) (lf 1368103)) (node (lf 3557187603) (lf 119311441764505) (lf 3162395) (lf 3557187603))) (node (node (lf 46732801155093) (lf 11806208975238779568176) (lf 15369789603) (lf 109961363914776)) (node (lf 12684861589) (lf 128107668906181) (lf 7584210991) (lf 138554572243056)) (node (lf 8560081976655523119240) (lf 5839167571) (lf 140754468700348) (lf 8560081976655523119240)) (node (lf 1507494) (lf 104576584825608357357961242) (lf 3522881) (lf 1507494))) (node (node (lf 1252017190694215698) (lf 15235326147) (lf 1062975421309026468) (lf 109963242962996)) (node (lf 1318945) (lf 119860593516738) (lf 9445818464107210014928) (lf 1318945)) (node (lf 12685025453) (lf 14698569875) (lf 141303956250817) (lf 12685025453)) (node (lf 12416622761) (lf 8389369947) (lf 3539285) (lf 12416622761)))) (node (node (node (lf 110512261243017) (lf 1540250) (lf 1135028616360984732) (lf 3408241)) (node (lf 119309428072601) (lf 125908377215173) (lf 13355938164704931299370) (lf 131954818023496)) (node (lf 99517145063587) (lf 5436465223) (lf 206716307161144) (lf 99517145063587)) (node (lf 11215908654132681343016) (lf 12618104422856248672326) (lf 3293453) (lf 11215908654132681343016))) (node (node (lf 3422773267) (lf 12685058221) (lf 6241787937) (lf 3219847)) (node (lf 4093911069) (lf 117661570236615) (lf 132507057823949) (lf 1785946)) (node (lf 11745419427) (lf 5436465225) (lf 68726792364093) (lf 11745419427)) (node (lf 11363464596172608782372) (lf 136903762026697) (lf 3309867) (lf 11363464596172608782372))) (node (node (lf 117108525670547) (lf 106115557171377) (lf 1603340847750594596) (lf 1245208)) (node (lf 2214846491) (lf 8560226109437932765320) (lf 1974385) (lf 2214846491)) (node (lf 11745468587) (lf 6107619411) (lf 2097390) (lf 11745468587)) (node (lf 1515577) (lf 121510733373595) (lf 3342661) (lf 1515577))) (node (node (lf 118208171548823) (lf 8338874188302428700867) (lf 132506789388457) (lf 1474612)) (node (lf 4362346521) (lf 7315529805) (lf 9445818463007429755056) (lf 4362346521)) (node (lf 15906349229) (lf 1531274456545771540) (lf 3195139) (lf 15906349229)) (node (lf 12953526425) (lf 8389369941) (lf 3359067) (lf 12953526425)))) (node (node (node (lf 147339658756124) (lf 1548349) (lf 6376087583) (lf 3506545)) (node (lf 1269787) (lf 1026937276696404162) (lf 7584194661) (lf 119860995244116)) (node (lf 125906229436579) (lf 7449862223) (lf 141303956185273) (lf 125906229436579)) (node (lf 106114751783081) (lf 122609976631447) (lf 3244303) (lf 106114751783081))) (node (node (lf 14161207443) (lf 16980091037) (lf 193520355377184) (lf 3441021)) (node (lf 6241624093) (lf 1477224663142154248) (lf 139104127590605) (lf 1867876)) (node (lf 10920724719606218129416) (lf 7583965261) (lf 14020088513050138345532) (lf 10920724719606218129416)) (node (lf 103916265447589) (lf 1117012018962530504) (lf 3424565) (lf 103916265447589))) (node (node (lf 117110136316053) (lf 1153027620096835744) (lf 130307497681093) (lf 98967321215016)) (node (lf 6375858207) (lf 1663051) (lf 1657386792662171696) (lf 6375858207)) (node (lf 3288703013) (lf 14430150867) (lf 1949918) (lf 3288703013)) (node (lf 31339638497305) (lf 999920078253867210) (lf 3162443) (lf 31339638497305))) (node (node (lf 963857191877664914) (lf 46734412161093) (lf 136905372803273) (lf 109964048269376)) (node (lf 11208532131) (lf 14027432139) (lf 974899) (lf 11208532131)) (node (lf 7449600047) (lf 121510330785941) (lf 3326211) (lf 7449600047)) (node (lf 16711622809) (lf 68725718556749) (lf 3375457) (lf 16711622809))))) (node (node (node (node (lf 1335443) (lf 136901614280857) (lf 139103053766813) (lf 3391845)) (node (lf 10330428900450345582600) (lf 11953940561512800755778) (lf 1117024664621449384) (lf 1572928)) (node (lf 15235113123) (lf 14832771277) (lf 679987) (lf 15235113123)) (node (lf 16040452267) (lf 990910679573217476) (lf 3547567) (lf 16040452267))) (node (node (lf 148439304618014) (lf 68723839311901) (lf 14967070927) (lf 3408249)) (node (lf 14698143899) (lf 1468216364308684866) (lf 7315693645) (lf 138552693194836)) (node (lf 810742502202319010) (lf 14966972619) (lf 140754200232120) (lf 810742502202319010)) (node (lf 1080969475564880044) (lf 999917328870719638) (lf 3424537) (lf 1080969475564880044))) (node (node (lf 46732801122323) (lf 9298023808193998979228) (lf 811075) (lf 92369177608216)) (node (lf 10805813397) (lf 110514274869385) (lf 1135039063399170220) (lf 2031736)) (node (lf 101716705222821) (lf 131955422773452) (lf 141304224522429) (lf 101716705222821)) (node (lf 101167217803412) (lf 1794139) (lf 3350935) (lf 101167217803412))) (node (node (lf 1237015) (lf 6644359235) (lf 1062977070778040516) (lf 136350717116456)) (node (lf 14966579355) (lf 120410282221763) (lf 141303419347177) (lf 14966579355)) (node (lf 11611234469) (lf 14430134467) (lf 17249018049) (lf 11611234469)) (node (lf 66524816023577) (lf 1810525) (lf 3424597) (lf 66524816023577)))) (node (node (node (lf 1122313) (lf 9150449853405299277976) (lf 995415378645057692) (lf 3359083)) (node (lf 119307817394325) (lf 125908377182403) (lf 7315677259) (lf 117661166649416)) (node (lf 29140078370853) (lf 15906611405) (lf 8121147479) (lf 29140078370853)) (node (lf 62125695672361) (lf 990909030104334484) (lf 3195149) (lf 62125695672361))) (node (node (lf 13825851550) (lf 12953559213) (lf 1004422578034032798) (lf 3506553)) (node (lf 2214830107) (lf 118211393167559) (lf 62129722662989) (lf 131955757547606)) (node (lf 96218610196643) (lf 16040845519) (lf 8389615707) (lf 96218610196643)) (node (lf 1482805) (lf 136903762043081) (lf 3244315) (lf 1482805))) (node (node (lf 46732801187861) (lf 11806208975238779568160) (lf 125359560868002) (lf 116558433779736)) (node (lf 14832345237) (lf 128106595131529) (lf 16175194319) (lf 138555109113976)) (node (lf 8560118009301034107016) (lf 6107603027) (lf 139104060407996) (lf 8560118009301034107016)) (node (lf 1507478) (lf 122610379350219) (lf 3547567) (lf 1507478))) (node (node (lf 1252047977422446610) (lf 15235342531) (lf 1062977070777794724) (lf 116560312827956)) (node (lf 4362346527) (lf 5167996997) (lf 9445818464107210014896) (lf 4362346527)) (node (lf 15906250925) (lf 8043744303020015894674) (lf 1157563659344281792) (lf 15906250925)) (node (lf 12416622745) (lf 6241869853) (lf 3359063) (lf 12416622745)))) (node (node (node (lf 11275534473) (lf 12617859226) (lf 1826911) (lf 3441009)) (node (lf 7969822186296669536392) (lf 125908377247941) (lf 13355992209000642461738) (lf 136352864600136)) (node (lf 125905424130211) (lf 6376005711) (lf 206716307161144) (lf 125905424130211)) (node (lf 97318524526761) (lf 12618104422856248672278) (lf 3326221) (lf 97318524526761))) (node (node (lf 10134659219) (lf 12685058205) (lf 193520355475536) (lf 3375485)) (node (lf 6241394717) (lf 117661570228418) (lf 132507057823917) (lf 131956025983066)) (node (lf 95668787273890) (lf 7583965263) (lf 1711436586065690716) (lf 95668787273890)) (node (lf 11363464596172608782356) (lf 119311307448473) (lf 3178801) (lf 11363464596172608782356))) (node (node (lf 117110136283283) (lf 141300197728441) (lf 1603336999258325028) (lf 131951596797976)) (node (lf 2214846487) (lf 8560262138234951729288) (lf 62129856716849) (lf 2214846487)) (node (lf 11611234467) (lf 5839151171) (lf 2097374) (lf 11611234467)) (node (lf 35737953542185) (lf 122610245066955) (lf 3162439) (lf 35737953542185))) (node (node (lf 14429659287) (lf 1613893) (lf 136904835899593) (lf 131953475846196)) (node (lf 88521290514584) (lf 6241755205) (lf 1007735) (lf 88521290514584)) (node (lf 1433647) (lf 1531270608053633044) (lf 3219847) (lf 1433647)) (node (lf 16711688377) (lf 6241820701) (lf 3391835) (lf 16711688377)))) (node (node (node (lf 1417373) (lf 35738221977645) (lf 6376054863) (lf 3359091)) (node (lf 1270031589472165906) (lf 1026937276964839618) (lf 8389533805) (lf 125358553464916)) (node (lf 99517413531813) (lf 14027448523) (lf 141303956054201) (lf 99517413531813)) (node (lf 132503030849705) (lf 122609976533143) (lf 3293455) (lf 132503030849705))) (node (node (lf 14161240211) (lf 139101174472877) (lf 193520221159456) (lf 3473789)) (node (lf 10805813403) (lf 1477224663142137864) (lf 139104127590573) (lf 131956697071716)) (node (lf 101716168335525) (lf 7583965257) (lf 14020088513050138345532) (lf 101716168335525)) (node (lf 103916265447573) (lf 977398781112287384) (lf 3473717) (lf 103916265447573))) (node (node (lf 117110136348821) (lf 1153027619828400288) (lf 125909316706469) (lf 105564391079976)) (node (lf 10805829787) (lf 6107537483) (lf 13577312605488510795824) (lf 10805829787)) (node (lf 7315267629) (lf 14698586323) (lf 17249050873) (lf 7315267629)) (node (lf 66524279119913) (lf 999920078253867162) (lf 3178833) (lf 66524279119913))) (node (node (lf 1253401) (lf 55530505183301) (lf 136905372803241) (lf 116561118134336)) (node (lf 11476967587) (lf 13758980293) (lf 1007715) (lf 11476967587)) (node (lf 11879702699) (lf 121510599237829) (lf 3416479) (lf 11879702699)) (node (lf 106115288703129) (lf 121510733455565) (lf 3408225) (lf 106115288703129))))) (node (node (node (node (lf 1597587) (lf 136902151184553) (lf 139103053717709) (lf 3424613)) (node (lf 101715094462613) (lf 117111478853827) (lf 1080992018976014504) (lf 131954281152576)) (node (lf 1017906985415508131) (lf 15906513101) (lf 13651140118577370775602) (lf 1017906985415508131)) (node (lf 16040452263) (lf 8117540287063797563540) (lf 3178761) (lf 16040452263))) (node (node (lf 1433759) (lf 11658630518499183001628) (lf 14967070879) (lf 3424633)) (node (lf 14698111123) (lf 1468220762757849154) (lf 7315693613) (lf 119861129461846)) (node (lf 1026915284316102818) (lf 16040714443) (lf 136904768684216) (lf 1026915284316102818)) (node (lf 1080969475564863656) (lf 119311441764553) (lf 3490073) (lf 1080969475564863656))) (node (node (lf 29139004497941) (lf 174826577051678) (lf 811043) (lf 98966247473176)) (node (lf 12684894365) (lf 119311039013061) (lf 1957999) (lf 2064508)) (node (lf 128105521160357) (lf 131955422773448) (lf 140754468831452) (lf 128105521160357)) (node (lf 103366241058964) (lf 52233044189259) (lf 3408193) (lf 103366241058964))) (node (node (lf 47830836387863) (lf 13356277955) (lf 1062977070778040484) (lf 138549740404776)) (node (lf 14966579351) (lf 120410416439491) (lf 141303419314385) (lf 14966579351)) (node (lf 12684992683) (lf 14430134419) (lf 17248952513) (lf 12684992683)) (node (lf 66524279021593) (lf 6241869909) (lf 3473749) (lf 66524279021593)))) (node (node (node (lf 40134926082057) (lf 12684976283) (lf 1135028616763703452) (lf 3391851)) (node (lf 119307280490633) (lf 117111747322053) (lf 13355992209000642658378) (lf 125357748158536)) (node (lf 55528894308389) (lf 8707854109071898132676) (lf 2039929) (lf 55528894308389)) (node (lf 62126769446957) (lf 990910679573102740) (lf 3244301) (lf 62126769446957))) (node (node (lf 1204243) (lf 12953559197) (lf 6376104017) (lf 3539321)) (node (lf 1946378261) (lf 118211393151171) (lf 62129722662957) (lf 136353804124246)) (node (lf 11342766243) (lf 8781650092566125297862) (lf 1007707) (lf 11342766243)) (node (lf 33538661834773) (lf 119311441666201) (lf 3457321) (lf 33538661834773))) (node (node (lf 10182836931263069331474) (lf 11806208975238511067168) (lf 1876069) (lf 117657945423896)) (node (lf 14832607389) (lf 8560262142083443769540) (lf 16175194287) (lf 14832607389)) (node (lf 1400875) (lf 5704933443) (lf 17248936159) (lf 1400875)) (node (lf 12349390998) (lf 122610379350171) (lf 3178821) (lf 12349390998))) (node (node (lf 10268893331) (lf 14161633475) (lf 136905372803301) (lf 117659824472116)) (node (lf 35736342732825) (lf 5436448837) (lf 8892402629997261095088) (lf 35736342732825)) (node (lf 12684992677) (lf 1744981) (lf 3162371) (lf 12684992677)) (node (lf 16711622837) (lf 68725718605909) (lf 3408215) (lf 16711622837)))) (node (node (node (lf 13423018121) (lf 12617859226) (lf 6376087639) (lf 3457393)) (node (lf 7969822190145161576584) (lf 954875284611965122) (lf 13355992207900459745322) (lf 138551887888456)) (node (lf 99517413499043) (lf 5302214727) (lf 206716307161144) (lf 99517413499043)) (node (lf 106114751783085) (lf 12618104419007622332438) (lf 3162383) (lf 106114751783085))) (node (node (lf 10403094675) (lf 16980091061) (lf 193520355475488) (lf 3391869)) (node (lf 4093878293) (lf 1646665) (lf 139104396091597) (lf 136354072559706)) (node (lf 1384489) (lf 5436448841) (lf 1711436586065690684) (lf 1384489)) (node (lf 11363446580124630417428) (lf 136903762026649) (lf 3211569) (lf 11363446580124630417428))) (node (node (lf 99516339658901) (lf 869298094524989600) (lf 128108474425541) (lf 136349643374616)) (node (lf 4228128799) (lf 8560262142083443769480) (lf 62129722499121) (lf 4228128799)) (node (lf 11745452195) (lf 6107586627) (lf 17181819102) (lf 11745452195)) (node (lf 35737953542169) (lf 122610245066907) (lf 3227975) (lf 35737953542169))) (node (node (lf 14429642899) (lf 46734412128323) (lf 136904835899561) (lf 136351522422836)) (node (lf 105563922088092) (lf 7315497029) (lf 974947) (lf 105563922088092)) (node (lf 7449485359) (lf 1531274456545656852) (lf 3227907) (lf 7449485359)) (node (lf 12416524441) (lf 8389369933) (lf 3490139) (lf 12416524441)))) (node (node (node (lf 1679517) (lf 35738221977629) (lf 6376054815) (lf 3391859)) (node (lf 14698127515) (lf 1026937276964864197) (lf 7584194637) (lf 1736788)) (node (lf 125905692598437) (lf 14027448519) (lf 136904835801273) (lf 125905692598437)) (node (lf 132504104607919) (lf 999917878962176198) (lf 3178773) (lf 132504104607919))) (node (node (lf 945840594210685075) (lf 139101174472861) (lf 1859683) (lf 3506557)) (node (lf 10537361557) (lf 114912455614661) (lf 1135039063399366860) (lf 136354743648356)) (node (lf 128104447402149) (lf 12396716465226540220488) (lf 1711436585126035516) (lf 128104447402149)) (node (lf 846777897163456660) (lf 1117012018962530456) (lf 3506485) (lf 846777897163456660))) (node (node (lf 810733705035423890) (lf 1597507) (lf 130307766132933) (lf 125355600674856)) (node (lf 10805829783) (lf 6107521091) (lf 1657386792661942320) (lf 10805829783)) (node (lf 4094009381) (lf 14295916739) (lf 17249050865) (lf 4094009381)) (node (lf 66524279119897) (lf 999920078253801626) (lf 3342673) (lf 66524279119897))) (node (node (lf 18143619768341) (lf 55531042054213) (lf 132506789159081) (lf 117660629778496)) (node (lf 15235063971) (lf 14832738507) (lf 1007699) (lf 15235063971)) (node (lf 11879702695) (lf 121510599237781) (lf 3449251) (lf 11879702695)) (node (lf 136902151184565) (lf 139103053766869) (lf 3440993) (lf 136902151184565))))) (node (node (node (node (lf 1597603) (lf 136902151184537) (lf 139103053717661) (lf 3457381)) (node (lf 119307280507029) (lf 117111747289283) (lf 1117020815994978472) (lf 136352327729216)) (node (lf 1351717) (lf 14832738501) (lf 1859795) (lf 1351717)) (node (lf 1071953480082866342) (lf 990910679573217428) (lf 3211529) (lf 1071953480082866342))) (node (node (lf 1695903) (lf 11658900734476825231388) (lf 14967038159) (lf 3449251)) (node (lf 981871590655615122) (lf 113812943986883) (lf 8389500973) (lf 125358687682646)) (node (lf 1026919682631073957) (lf 14966972615) (lf 1153058409375531192) (lf 1026919682631073957)) (node (lf 3557187619) (lf 136903762043093) (lf 3522841) (lf 3557187619))) (node (node (lf 46731190542357) (lf 1581121) (lf 15369789635) (lf 105563317338136)) (node (lf 14832378013) (lf 128107132035269) (lf 7584211023) (lf 136355548954736)) (node (lf 6789194545579406164104) (lf 1728595) (lf 140754468831420) (lf 6789194545579406164104)) (node (lf 12416508055) (lf 104576584825608357357961290) (lf 3440961) (lf 12416508055))) (node (node (lf 47830836371475) (lf 13624713411) (lf 1044961022799544484) (lf 105565196386356)) (node (lf 999887088878043286) (lf 113263389532354) (lf 141303419314353) (lf 999887088878043286)) (node (lf 15906218155) (lf 14698569923) (lf 141304224751857) (lf 15906218155)) (node (lf 12953526453) (lf 6241869901) (lf 3490133) (lf 12953526453)))) (node (node (node (lf 145140367032329) (lf 1540266) (lf 1135028616763637916) (lf 3285391)) (node (lf 119309428007061) (lf 125907840344261) (lf 13355992209000642658346) (lf 1638472)) (node (lf 55528894341157) (lf 1695823) (lf 25233924214) (lf 55528894341157)) (node (lf 62126769446953) (lf 1761367) (lf 3260685) (lf 62126769446953))) (node (node (lf 1812111379) (lf 16980123837) (lf 6376005665) (lf 3187075)) (node (lf 2214830101) (lf 113263121064130) (lf 139104396091621) (lf 138552827412566)) (node (lf 11745435815) (lf 1712209) (lf 2072701) (lf 11745435815)) (node (lf 33538661720085) (lf 136903762043033) (lf 3162411) (lf 33538661720085))) (node (node (lf 117108257235091) (lf 11806208974138999439392) (lf 1603340847750594628) (lf 125354526933016)) (node (lf 1302559) (lf 7969930299079227113608) (lf 131957436039342) (lf 1302559)) (node (lf 1342097980676988962) (lf 5704933395) (lf 17181819102) (lf 1342097980676988962)) (node (lf 1360022) (lf 121510733439131) (lf 3227973) (lf 1360022))) (node (node (lf 10671562903) (lf 15235375299) (lf 132506789388489) (lf 125356405981236)) (node (lf 4362346525) (lf 6241787981) (lf 9445818464107209818288) (lf 4362346525)) (node (lf 15906218149) (lf 1531274456545771588) (lf 3187075) (lf 15906218149)) (node (lf 12953526441) (lf 6241820749) (lf 3424599) (lf 12953526441)))) (node (node (node (lf 13423149193) (lf 1392794) (lf 6376087631) (lf 3482023)) (node (lf 7969822190145161560200) (lf 1026932878649893058) (lf 1941613) (lf 117661971955796)) (node (lf 125905692565667) (lf 7449731147) (lf 25233924152) (lf 125905692565667)) (node (lf 132503030849709) (lf 122610110881943) (lf 3211535) (lf 132503030849709))) (node (node (lf 10403111059) (lf 16980091053) (lf 1585318752055590944) (lf 3416479)) (node (lf 6241361941) (lf 44535120453701) (lf 139104396091565) (lf 138553095848026)) (node (lf 10920724719606218145828) (lf 62127843418185) (lf 1711436586065559612) (lf 10920724719606218145828)) (node (lf 11363464596172608667668) (lf 136903761928345) (lf 3391797) (lf 11363464596172608667668))) (node (node (lf 117108525703317) (lf 1153027620096901280) (lf 128108474425509) (lf 138548666662936)) (node (lf 4228112407) (lf 8560262142083443753096) (lf 1657386792662171728) (lf 4228112407)) (node (lf 95669055742114) (lf 6107586579) (lf 17181819102) (lf 95669055742114)) (node (lf 66524816023605) (lf 122610245001371) (lf 3424585) (lf 66524816023605))) (node (node (lf 14429708439) (lf 55531042021443) (lf 128108474212521) (lf 138550545711156)) (node (lf 1335331) (lf 7315628109) (lf 974931) (lf 1335331)) (node (lf 4228243495) (lf 121510330785989) (lf 3285391) (lf 4228243495)) (node (lf 16711622825) (lf 8389369885) (lf 3318163) (lf 16711622825)))) (node (node (node (lf 1679533) (lf 68723839311925) (lf 14967070935) (lf 3252619)) (node (lf 10671579283) (lf 1630279) (lf 7584194605) (lf 131955623329876)) (node (lf 125906229469349) (lf 14966989007) (lf 140754200363224) (lf 125906229469349)) (node (lf 106114751766697) (lf 999917878962176150) (lf 3162391) (lf 106114751766697))) (node (node (lf 1220629) (lf 139100905971885) (lf 827491) (lf 3539325)) (node (lf 12684861595) (lf 119310502125765) (lf 1135039063399366828) (lf 138553766936676)) (node (lf 128105521160359) (lf 132505178579145) (lf 141304224653533) (lf 128105521160359)) (node (lf 103366442524836) (lf 1117012018962432152) (lf 3277117) (lf 103366442524836))) (node (node (lf 954848893111279762) (lf 4765294659) (lf 128108474179749) (lf 1376296)) (node (lf 14966595743) (lf 12175256455500821782594) (lf 1657386792527724592) (lf 14966595743)) (node (lf 7315365933) (lf 14295916691) (lf 17249050817) (lf 7315365933)) (node (lf 35737953443865) (lf 990912328639266970) (lf 3375445) (lf 35737953443865))) (node (node (lf 10330428900450345598996) (lf 55531042086981) (lf 136904835670185) (lf 119859653066816)) (node (lf 11476983971) (lf 15906480331) (lf 811091) (lf 11476983971)) (node (lf 16040468655) (lf 119311307415701) (lf 3482023) (lf 16040468655)) (node (lf 101716973658265) (lf 121510733455517) (lf 3490145) (lf 101716973658265))))))
set_option maxRecDepth 524288 in
private def p2223612 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x180603a81ca8b8703ec2e145f7838607040b681248beb074c08681b08be711cc29245f181e2077c12745c382c6048a00cc5c3003100062e18000804717dc01145798c1e15e22bac61f0ae916be31785ae8b3f18bc2cf45cb8c6e18722d3c6370be5141632085048b3719042f845938b96169a2c7c6010be9141630d85048047166c01140198b2600622c6c58d003115e62c78018800315e400045758aea00023f0c4a90fc11e3e1b4878e808b075402245278412149a2abc5650aad1db6239876c8fdb0bec3f6482f88ea1492416c1110236055a415c0cd082218d600f824289d713ac19084f08c4f18d428945b98c4e16e2306c6370c1918d631a86229053038c10845958b2a008a413c16702ad209619784388b2300642fb8590904714a4410c49b0a69207e1f48698903b14dc2dac7210bd915c62b880008ae7064400c85730b69173e30f85ce8a4f11fc1db8526903700d405e8060903303fc10748178a5620561f485328c6b18dc31a85348bb7058c10740db8bb6008a05dc0db017603ca073c0a301cd204e23a8520902315442a9832b101f0394015480d86a21a623a2c7210c2112fe1478462896712cc3a244bd897a007c25f480b80761eb22e9c62f0ba5202600e801b09811be61ec8171017e1be401043f78c7217f41fb8537016210d2403c18302ad201620384050041200e20d843906220e42400c25303911ffe2b0851e8ffb070c0df80c900bd187630e85048ff711ec3fcc1f70a411fd63fa85610fde1fde26685508feb109c37947a386961e8a3f9c46d08d51fc61ac83a7070d1fbe01584290aa509b61ed83dd04da0b9a2cac62f0b291fb613382e68fd7032439d47e98a52128429947e7831e137a3f2c4a904fa1f8e299874306dd178e31385e28fc315f429946058c4e18122d1c6270b451f7e2b185228baf189c2eb47dd8aba154a3edc4470a111f661b085088faf00dc10847238e6e145a30bc7230a2d185630b86148eb3143c3ac836e8fab0d6428447d386b20e723e8c4990f9d0dae001800706d51f3e21f84508b331664011457b8af61f0a3e6c5370e831d041e447cb813208423e4c1dd0a251f1e07884350c4b189428b47c58abe154a2ffc6010bfd1f0e294849b0a651f061ad85088f7f182c247478f800a02943c747bd82ae083a2bdc6350af6188c28747bb886a14dc3dcc7210bf51ede0fc80948f6b1864312850e8b0316042ff47b38ee613623d8c235041d1ebe039871a8f5b1eac28445d58baa008a3b6c3ab0a49186619d84328a2b1db428a45818aee160430c47ab8006001422545e18bc215ec2fd84348e7f09ac13482d08c4b1cfc31247a981e210d23d3c5eb0c411e960c784d88f4709f41b747a186920dba3cfc33b0f3b1054219479b8ac2154a3ccc2690a111e5e1a483708f2b1d7c22847938dde11423c8c0f10ea11e3e17383e08f1b15742a2478b8b6e06da2e4c44b0a11160e2c185c88afb18e42be860508a114ee1a483f106e21d0c29d478981e201fa367c6cf0c091e1e0f681be8f0b0cec26b45778676137a113c0190b1e15dc2df82268f0314a43c047838a5212841f885328f03128429a477f846a07123bec43f094609fc227477b83da070a3bcc2350a911dde2ad85448c6310fc24c844e808b03b4022807e8ae318c42b845978b2e008a3bac41f0ab11dce26285508b13162400c477186921dbe02483708adf09f4227456d8ade15b23b6c62b0bce0dc23b5c21f0a6d176631785d88ed3099c17d829a838f03e40e381c28ecf0d6c1ed4727896a1c9a3b2c5490a8e101c39d423b847a08ea182c3050602118a3b1c1ef03911d86183829a8dcb100c3724557899a155a38dc3a90e351d7e377850e8ebb125c231475b882a10d23acc7150c451d5e0fc85228eab115428445ef8c4e17ba2f5c6410bd504e60c781388b6f16dc2bd87538c46145a3a8c33b08711d3e2f086370bf51d3628183728e970994157474983da14923a3c0a5042d1d1625880208e7712d439d45a58b4a160431585168e871b3c2f1474181321cd239fc57d0bf91cf631b85b68c0718dc301473b896e008239cc6010b491cde2be86248b5318bc2d4473584320842399c099045e0842398c56f0b52026a397c23504211cb628585128b5b07b40e5457f8afe16b2395c4bb00411ca60f781ca8e4f10142a247258a6e1c8e31187218c6e18d238fc3a70a491c760f981ca8e370d641d0460783ce072a11dc23b0041179e2c085e68bcb0dcc30386170bc91c660da87178bce18042de47158c6e1782389c6250c4e184a388c41f07451c3e0f985208e1b018c0e7470b8abe1512384c1f30a4517562cc861f0ba91bb637685b68e0f09f422946f985fa1be2382c359074e0e7a381c46708ca0c2425980208e03119c23283090529182e31986410c151bfe2b0854e8dfb0bfc0b380208df7055410b46f985fe151237bc15104251bd622485088de7132c378c55d0a9d1bbe30186ed8c6e188a375c4290ab11ba605283da8dcf15fc30346df8002043c36f46e588020082371c55b0aa5165e2cb858b803215ce2b9858a8adb15b400046e180021b7e00c856d0c5e162236ec153041d176e2ed85948db7156c2a845db8c5e176a36cc167041d1b5e0a98237041d1b5611482108da712a410f8534854f0a9c17282708da3165c01146cf8afa18e2366c0590711) (ReplayFast.packedGroup 6 0x2f401044098812007420647e38a521f8a3c9c1db0f2520fe1ae883e923b078c3e348d5887e235227ec1d509f9042e0e9810a86ab14b41aa456f887e15ba48dc50b10c124660f7889c911709844454847888e211a462c45911890c76169831d05ad179601b85e48faf08440e780e10fae01e248bc1f910f92456148838a8e27135c389851692270ebc10185249223000c02e490f8e9a072a486c24310320722484c4751211242e0f481be92130ed4483c2090a4917462b185d0824b03ec092471186c21c42482c12d03911e9e3d388b49207078428b49018e6a06ca47fc2350a9523f613e83f111bd23ee21f84990f290bde002805c82b7056c0af824e85e30bdc178843a916f075445b48f9895a16223acc3490eb10d360c4834c91ef03fc10b46e986d21ba23aec119038904e600681df02710e5612f8394863314cc139875c86270c4c18c84d68ffb063c12744d589aa10e23a6c1c300661ff2376c1dd0dda01243a648f584d60aba479c26b056523c60e7813f039523be28786ef08a523b6209861891d7029410a48e989421142473c6170a65006600c833c91bf12a446f844e8ebf1d7c22747e389361f8a472c3f10f85238e134829a91c302941ef4223867609f426b8223089d237e373863b0a6523762ff861891b709a414b48c584d2231246cc059070d235e46b80bd0da9235e0f381c091ab126424648d3800a017a468c1bf119f08c41198020861311240e181bf08ca119c064830902e20082466c20f042e02fc41a456f893215ba465c35911951086224846881430da421080a107b5232e1d3838291930c2c0668020866b08dc2a343318a92151411c873a81630cd42198435066202c42cb48c780b207023b3c7210a521daa191c35b06461d9a01cc0390c3522fe07783f30869161e064805c86a7154c30d81ce869b06342cb41b584be0d4a041c54b0432093a007c04901e206d445f8083069a161c00748c586120a5a395c72b0c51230e1d9805c8dbf031c07940d98626036213fc21f0a7909de13f82770dbd06d608481a703690dce0248372918315742a845e581c201e21b9c27d0bca0dca45fc21b021e06da1c8c351082a0e4245ec04906960f941b8470780ee073a280c50b11690dce08683730a021c1a45dc4cd0ab122de1f888b69173062441b48b789fa140c3b748b586a210541c948b387e21e82458c32505cd22be2ac84e10aa522b60e58133004a01e2455c1850265171639085c4915318a430a8784914f14a429b48a58aca1542451c1e90385135626a824e87db0fb4295853690bf0d2c1f683708217086c08581b08b7b087442f44fd843e01241f881b30b7a16e42f3863906e213f43b54373821a0dca450c18102ad227e1fe85bf86b60e2a2bcc43b01060cec0074317862e0b7e13082de844b15e42df822485df0bb417787a0913b04bc0e64793821a1e4c288437384fa1c1c0da84ff06e5037604b809301ba03d243ac2d310ea0b5a44dc5630aa5220e4418618913311fc292432386460f7a3e7c10f0f9d225e11f82410041225611b8239100a00841848544912708440b282169123063c26e4611843e074c086888e8447180c30840ed844603b4127488f8c0a16e4446c4510a0206c2445c2eb05011b7e08486de888311040d385ca911307b40e442078ac6081a06cc0d90da1010602081a90365221e1a583c88f9300cc02e46ed80921f2437681b2910b18cc2cd83c68fa30b0413282968e2f04343e843738e2e0dca395c61509ad177625c872a803300642ee418b8316137a03ec5ef0bc6218403e879691071ee4299488183be03c4126433984ce0bec14b42f586720bd426b40b781de02dc21a487f86b20e941c1487d876e17ca43dc46508d211cc14a435386a60e4243cc3af0a4921de1a483908f6f01cc1d787b68bf3166c2fc4875863a0d0a439c3b110b521c63f888670ecd21b643683d890df0da428440b3867618640598438866f0cdc24e84d690db038c1ef486b88720bbc21a486982620722433c0bd006a017240fc3f1103d0fd60f88850866b0fd419a4865852211aa42dc291070515c61b083af08850d3e1a7804306e1144e2a4854709761b921a6c85b0ede0d341a7857084eb144c311871504e90dd62ca86d10b12216c13f837484eb16542cc86d10b12216c13a85750a470d3c021851484eb0d3413a836e840f081c291486387560b5a430c3490725217e02581b28577003415d46f98a92151437c83da90bb0c8c3f64523875e148a42dc3f307de162a38cc0490e321dba15bc2b7086521661ac88578752110e039839e86ab110c1aa85ca90ab0ea41c143e787ce0cd619a843290a70c141a0485180e6072a427c18f0be12136236884906761b02425c74f06dd102e066840a909311cc347484786ba0a2c13845d3876a1d5a2e8c3b50ba50a8e141800180021742131c26306220dbc15b82ed0545174e103852285470a0c2e685d30545211613f836e8d331a6420a869690870d441c94841908207840eb86589083196c0ed8666907f0e2413283a0907b0fa435a483b884e10a40154839863e0c9c16a483786720ccc2cb42c5858a0b24276483581c6029a419c0df01e520c614984688c83060c0c28104868b0c7c1a246378ca61f9c321462f887e1284227461f887e113a30ec49b09421aea30dc0e500f1183e1c480cb0705)) (q (ReplayFast.packedGroup 6 0x1aa4005869d10b20ad400a802d12ce143406782af0056089c09780090ec603cc3ee85090dea156407e848102fe0522079c50b0d52002c34e89670a1a13f2067c029016a19c428586a900161a7442c865103ba00b44b38559098a0ca426587230d82002419d85170c52185437a84d7008b126435c4041874a24ea016c50b0d52002c34e80cf00821a0c0f7802d0d8a157c3e28045085220ec11e819901e6096a016c50b0d520104341802d107604bc3b140bb802a051a016c50b0d5202d4338800b0d3a010434180bb019e19440ee802d12ce13cc1d1855900ee25d436085170c461c8441040bb83de033c00382190392083c108812f017609540cf8156808b157c3e2854904ae10a436f4041816a19c428586a900161a74067865103ba00b44b3857901e206c41d185590fa61f7403184c5074a1b04347833b0a2e188c314862b0e7a185439c85ff09ba135c022843b031a125c17883e30b12152c10c80408363002c34e80050a16259c35480b50ce210a420f81b10e6a219c0538509080e09a41c541b18ca20774312850b0d52107c358841301e207744b384f910d610d41f183eb0b261d4c39e81b3036200fc08785850715164e0ee85890b6e01060ee825d0a16259c27c81b3008206c401f856d071604242c2c28b0d7115e6123850b0d52002c34e80cf0ca200b44b380b50ce2143427986c5043e13f4209841f0d6203c44af44fd874615642a9807712ea15aa016c50b00161a74135802c87eb0e24307805c819f01cc42c81f50103227441d40498716021c1c1402d92ce1422005c0b50ce2002c0ee81d70a161aa434183f50ca1002e28584f90d5200b4031807300ee1944005806b0d8a13f434189970d82012427b83f106e2178c31c87c28017012427c84f7084e107c01586b1025e0f941b887190bd2041c2c9892b01021a0c00581ef0332051a035c50b0d5201cc32880630f8a1694341402d8a161aa4016806b000a240406782ad844e10a439140cf855e109c4c9406b805a142c354836d0a1a01ac214807f00120d8c1cf895d078101fe096870680d701ac28586a900fe028609781ce80ff00ac1568986805b20cc016806b801204b40e7402d8a161aa448089410a161aa421480cf005a04d427c84f712ba180432881ef0d0603c427e86c50fba1b0403583e307ca0284358406b80921dbc2f487150b2617ec03f857900d6167c2c2494180560aac3914901825e2502419c50b0d5213dc1b182a907420e8c4c38711075a104c48c86b10ca21a0c1f285e08b4b1694495482d8a2e188c39e89008e47254c113425990660962113c07506ca0e8a05ac0b5131601dc30384290a1a1c8c4a58077039607a40e78429044d1c8e05a898b08521f7403b81cb03d207440e7802502661b14080881901fe086410b87d50146185c4c745f9930e0e8c1b28008816b02d40e78607130a142c2fc84130ca21aa43418427083e00ac358818101e2266c10745f9816a072c0f481cf0c0e143411385530ab215ac265891e844f15640c2813301fe1ec205ac98503561434031898b00ea19444cc868303c603c441681e90cbe17e42a98559098a25d4360856b031e14bc28b87230c56171c2fe86130e72093c26c807f016a0bc40ad82268bf3104c1cb8399083e1ac44cd82110132029c05e80c10bf20f941c3869c8bf313dc27984350bf20f224cdc4f3043208d4362895f87d21eea416c075039220b4213841f0056060410b895f041d20b60e485530ab225d40c2856b0f6208d40df80fb105a04ca4ccc1e70daa08a40e480bb041e206412a818102c2055a4cbc5650aaa25d62668974932b247c2ac4993865215624c8c1e91259263e279881f0a6d263634687810d29262e28586a8931304640e1498790760d8c1d149858a1607ac42886a89307030410849818fee25d42a8497f83f207dc009497d874e1f4a4bdc47f076207dc29244b58eca12d42a38545080a225a425c3e504fa212c3ce49798226119a4bbc5490a8a12d625a889692eb132c0154973822a08fc0e2483192e608fc120883092e725cc2ee837692e7016c0e2422d845a08ac01043778a0e11a4149837712e3152c4b7c239046e00824b6c5490a8a08e42ee48318a0e00842ee883092d715744b58765046e20124b5c55d066125a60e48559039e07d430d496786b21aa23dfc43f0f0212843df46d78dae0082112c5510aa6060c195802a82bf057c112496587fe0fec010496386b20ea41c440c5818a231a474c43f11d117d627c85f492c3085c4afc0bf014d25760fa885092b7111c224800892b305bc0e2495788462556212802a92a7109c01541bd82e205bc0de40b7886602dc00c49518ad6253e2a8891f039d25363a284d6929715ac2a94949841e060c2ac494787f60f7a4a2c6a7082a24724a1c29110b6118c233860f061605bc010494180ea073a49fc1130c8124f6002807892770aac1ce4939831a09222a7c4cb0a9d24de0b6820e926b07cc0e449338ce21a0c45b865092630bf4173431b82aa083a17cc2f907c20f64060830308210be618d82f9068524be3b483e107b2030418384108bc303c42f0876e925b04bc0e4492b809207543c449298192090a493c1f7042e03fc099492581ca247a491c2d305aa0c0414d49218392247e0c2802a8f9f207c299426389fe098a3e3c1e10f8d129625287ce881b) (ReplayFast.packedGroup 6 0x1f8a124c6c50d3a0924360483f8b5a07b441f8700896b12d401541ff83fe13de41484550a12142c457842307aa1bec01541ff8b0a164c47f89010912117c14a801d03fe08641a786c30a1e188c39086c50a5213da480c45f051e233c108809d0be9161617d8769119e117c10782110b4a029420681530b0923d639a81ca91c3230434e47cb8f961aba466c3f10d9123061f886c4913b07140df820300bd21ae1d6877506520aba434c6a30eb21aba042c1c9010a073a419c3691065210601b8008907f039407083dc839b247c0e6483587b60f7c21187ec906700ac3e68008905b156438c83dc8ffb1a0c3fe865e9053109445747cd8262073a3e5c3f10d2d12de25b865c8e6b00cc0044733805604bc0e481cf03ea15e2398c5590e320f62391c44304e6143412d861d0a1e188c30180950c3e0cb238dc11b037d1c6619287ec8e0f073c0e481eb00711c060e48009026200aa36fc339052e0c1c1ec44ef833a13ba273c44b020600ac08084cd0aa2139c0c3462587c20304208461d8b6e187434d86310d3d18762db82570b761d6431886c68c2f10fc35343ad883e0eb2304c6e5046e144a2fcc7c30ce517d60e281bf0bcf07ac02f45c1819603340e245bb8d361d6435e45b78c121b9c2f386290a1e1a843d086ac8b4b233c0e2459f8dd216141ec459386d2238227bc53707e2208434f426785f6099c14a425b89ee002c12d86ca8b0b099c0044579806e01e2298c4230a160f62286c6a10d961ab41a4825a8a170d9c27ec369001113e630e853484cb0b04132829889e71a0410f866e896f063c34044438c3a110c35f44b582aa0412221c4990d91025635f86310d91024e049809501860182214c69f06921aaa1d6c36107390d3e00586c2865b0fc434d432388460f720fdc1fb118d0b664208516848b108c2658244858710fc35c425b8d8e092435041ff837e07140ff805e84af1a9c31886aa849b1a5c355824987e21f8a122c3d906b60a6c14c830105820cb211ec96710b5089e070821683df025c417801683bb141c1d0839f064e23d20edc23f096e151a0cfc35b06461fb41ef416582261c02085c5c10489035602c8962816b157425a40ab89321a9a041c7cb079101ae0718217105200b60b28156801702ac36080830d8a01ac016850b0d52002c05a850d0ab2154c26684cb0aca0fc4015869d00ee216410581ca8157020c362806b07c600b405a86710016197c0ed850b0d5213d427983e90a2e1ac4311836107b21dd4390860d05b213140558531091902ae2798820810700b43e286830016197c3ee86c1031e01ac1f180b50ce2076c2ac84c50a2e18a431686150b06224426c8431092e020a035c02d033e1b1403587dd0d8101ae035802d033e1b143e286830a161aa405586b106c202d4338800b0cbe076c0c785170c5618b42ff85830be20924127865101aa110c08583ad0c321a3a035c02d033e1b1428586a901561ac41b080b50ce2002c32f81db04321cd42ac8949014600ac194832507460f6403583fd0d39067e01680b50ce2002c32f81db033e1a0c2a9856503671b0428b8623035f1c843e140ab816a19c4005865f03b61d4c01680ab0832042c0cf86830e42154c2b287c30d81067e05a86710016197c0ed84f302ef185c3b5410b805a02d4338800b0cbe076c27c86c50f8a1a0c0bb81730fba156436084c5031e145c31186290c5a1cf430a85830216224441b842f043a093a0bbc02d0d8a1f1434180b50ce2002c32f87dd0ab213e40ed86c10a2e188c39e810b0c5a160c314857f0c2a1c540c7850b0d5213dc2628891085e0cec127824d0d1e087441b8177026e06bc1b8869d099e259c02040ab805a02d4338800b0cbe076c0cf86510156145a0d8c5650aa502ae311862b015617fc36284350f8a03c4341419f8a161aa401680b50ce2002c32f81db09f213dc27988590d3a145c311862b0e2a1cf42d380ab0bfe0dc41a7836f07921b1421a8433015a0bb406887c50d06042c3988588805b02d4338800b0cbe076c28586a90826107c358802d0d8a0fa43a980ab89ee13cc39085a70f9900b628586a9084e10a4015841f0d62104c05a86710016197c0ed80cf0d8200b42af85170c46180c2d387170d7202ac1f180f38e16152411e85dc815713dc2798733079101fe1f2876e805b002c32f850b0d52109c214802b083e1ac405a867103b613d4341802d0ca201cc0cf80ab07c60f9434e896707521c6c03f8383055e09cc14880f30d7216ec08686e708a502ae05a86710a161aa4213842900561a0c005865f019e1b040b9841f0d62104c055419f8432083c0a4c181039d03ce27c81b30bea00fc35c829112c502ae0ed84f909ee13cc28b86230c561cf42d385ff02160f2421a84330156034441b40cf899a230203fc0050a161aa4016865100e6107c05a86710016197c0ed84f9075220fc01f8057106a20b2016c6830826002c05a850d00f6082c48e850b0d52109c214802b0c0221a4004841f0d620f8c1f2869d12ce072c284839704d20e0a005c50b00161aa434e8967005a01fc2148427083e00ac48080090a12040c466407f805a142c005869d12ce1aa405a885900fe1a3c1d28041073a0e7c03b80750056265400485090ab20fd407e817f05860b040a4407f805a142c35482b5019e009c012807700fe0abc2fc40cf8a16))) (q (q (ReplayFast.packedGroup 6 0x1d4154800883c307840f1864288e3014c2df445f8c52185422ec68f0f0a1b0222bc3b3082101b6036800888ab11a40e18447089223d2208c35b0d990a9e1ad805b054d0ffe22e806086f708b4108432d915e11bc20f834f08260dec22b8449088e141c19682490796104410c8455042e055c0c081cf00c60ffc36586a10d5a14a41f8881d10c10ffe28786210bd60ffc3e588610d39115605280088823051410843cb8036224c11880a50be90cb6457841f069e104c1f1832d079a0f2c10c88cf0462085c4a381570302073c03183ff0d961a8435688a70b6a21821ffc50f0c461c8445386c486f722bc211837b0aca0f4e3fb895686f7111c4ad80a511260844121801d019a0c6e1738592833b027412140bb80c211a41bd80ba82471fdc01540bb80c211a423885c30636083c09185650176027410b41238246170c07c8217013a028c05d819d077200aa0cec4cd033a061a1dcc4230a9d0cb6196821086f7046419cc50b0a110cb61e688ae863711c42e1893685cb18242a242cb846e1b92164c217030e0b06051802a854f25941c5429d86ce0f6c1ec809d05c6008214dc0a50dd2224c10883e112ca033417e841085330d6c4b2838b11860e0a14ac2a70011041611588190209099e49b812284930e0c1c58059077d05b6172802a828b02944ad40bb82da090a030c14504ce1b8c12480bb00c20c1c0a2829d05921f441f18273075a0d3c457861c84cf0184183824901760a6c1b38145125d096e343821f0ce902ee22f8455049205140308307017611cc43d855304ce0d9c2ad86248177018405d86e50eaa0f3c44940bb85320924030827304b60b2416083ad07c602ea12dc249028a01841838267052a0d9c312424986360514030830704921f444be85530ac614644b2838107fe0dec1ad825b0596224c05180f5012e15e40e5431b80c20ff44b28145060e0c6c14c8481050a224c052800902a6083c116894a863701841fe896507c60a2c1a786c511261b0c052850f0c461c840048153041e08644534299828a22ba12dc8db0a11051603081450dca0f342118425005607fe11b86f68177143412d88690af602ea0a2c061060e051420880cd079a08420a2c061024f0f34449896481fb054c10b406180c20d9c3cc40bb8d3e0f4c3ac86aa80c301840ff814501761ba41ec859f0eaa1b7c3b482c9070e14242c38101010902ee0938777028a018442e83df013a21b42c9812703fe0cb4211802b0eaa142407e8101058e02ec14d8299003e0b2412182978ac61c2205dc0bb05920e1c042858681770a5c242801f048617440cc820501750b1e2b087f6828b0184163859f0dba0512163c85d0b2621b421182458012066e18d802a825704ac0c341278772049c03088350146139c163847d0672091401584cd02aa04ac0cd8186858f139c030883501460ee409381ff090e0b1c27b842309fa033c01544fd906a02744ab84cd02aa083c2778243032e04c40c344ef899a159427744f780c21cc2273c061024e120c24082c905820eb441a80a30e62108c39944538d96099435e43b980c2167c196c85d0647164c004414587b20f6c17d809d004104160a98104824f1d54030c06106b60c8c14c847f08f20a6c00f801d03fe1ddc09383690a0e0514004432380c21ddc283806106b6117c43d801f003a07fc27e846d08be141c0a2c1450a32158c48641458aa615442118641099d0186196878d06d2018419680090906152c1ad87690a0e0c8c1dc8105028a07221dcc12d09050cb61968369115e00241ea86fb12ad0cb6030827305860d841a7835b0a1a110c3af832c80c30184164835b06c20ee21e9c8cd0d3d0936306848e828314a434186c1027f087c410406186c20d6c030834704e613dc1a786c30d8a093434e850f0c461c54459406186d200241e9845f0f1a0d6c133854b045e08640ff8369052a0074030834f0a0e09cc2448453064603d4082813f0282025c361850f0c461c54338869d0dda19421e9c28f12e20a3c23783690012139c1e983d504220c8c10b44e78aa615642b5871907ba0274010822b0db907fe0ff84e7060e0e044b2851d919e176c2d244e783fe0d6c27387550b0a0b241bf851d0672070c284859301fa00222c2c1ff06b60e1c27387550b0a0ce436f835b070e014c211883e8b0b016c3aa828d119e0084107850902a6112a273c1ff09ce0b241bf85850672164c2db41fb845207ea2dbc4870b6e044400445b79146121a2c2c45f05261692273c1ff06b60e1c029800903fe0d6c46c838700b6014c124858505f60a3400a848710da16dc12284e68b6f0d6c3aa8481051a161600488cf0dba0082273c11100560554095819b041e06ec0a3424986b61d520ffc1ff060e1d84467845f042207140df85c1014a179a0ffc1ff05920a6422a87d908be0ee41dd851d0386021c2d641ff8b0a164c47f827303fe0a6c14c801d049211e400484e704320b0c22186b9089e1b9c31d87810d89139e10780fb1139114e05184251059099631786cf0f0109260ff858504e623fc2c9824900120b0c132824510520eb41a78453020e139c2dd4453865a114c47785b70d420fc436545bb805604c425a432d8d7e1a9c19685ba849307fc47f8265075a1c8a0ffc45503fe11b447f82730a120d1c1244323841a0554416832312a92306360869d1182) (ReplayFast.packedGroup 6 0x8942118552844b16e42a885d304490d4e2c38212844b009448f81830e8e154c20f8352839b07343738563044a1d1a0e6c1cd0846226a0e6c5d10dce158c44d81f3083e154430d81cc8dcf158c29346cd8146171a31ac71b09d90c6e197882b063518960c087468b8f00941dc43dd824a08521dcc5c7042d0dce35d86530cc20dcc3484259814a0964374426d905609b4197c01d0c69096612c878e85f71a0421f83b8851f0bec04e85dd08c6152c147896e85f70f7413682fb065d15f622182c30a7a15f435c45f78bca072a2f3c1f712590676164820f042e05a40ce45bd919e1b64261458585c60c320a0c1410ce114660e785e5042d143e2bd802089e31ba40aa815108cf0a7400442ab8a120be422380a50556164a22ac6cd0d710aae173889305550eb60b7846305fe008217cc6f509e214220b7c46702de118a155c01d0485012e0258361083e11541d583ad05560aa42a9855b0ac20be428787750536247c00486f5125e0eac0e384e30392004c28c886288ab012c20f879b08a9143e17e86ea88ab012c20f8559098a115402583610dea143c20f8509053613c6223800889d30eac44c41a189e213a40bf81a08ad3159c3fd42d5841221e2169c2d505a60c041a144e383ee226226dc1f7102512fe1f0893107b5115616186ec801f1a0c328800f0ce10f3e360865f09321e921e5c54b061a25ba1dcc6850dce1a0219cc2e312dd0b2e20186e50bba0474232422382e2090a0e3c1f910a1012e02582230ad2071a111c04b0ac6138c2a985510846247c49a404b8d521ed402541c78772149c3ce404b80961a72043c5c50be1012e19c804b08aa12f40f681c90b5a088c001800701fe03e408081c70bce142410b88d1121e108c17083cf010e156429283210b09088e02581ed0392088c19c8455088617dc099803f0302083c10c82ca8447012c100869d120a012c19c89910446055c0b183ca844716b422a84430586085c11387330bca108c2ac84c50fa21b0435c82230d1d115611a855b0a8e152440486e50c4a059c475889c86cf12c425f4339809607b40e485ad0672111c224895b0e6a029428e88a1042d0ce602581ed0392143c284886f06720d9c2de8309131220641ff803f0432115424b869d05971b14294853a81cf006c09087028123233c2cf802080971aa4165869d0d0619c428786c511c2087c45386390c7a178c2ff893301221b0402584c5122e1564476868e812311b43ff82c70ac214841dc8089012200ac21280e680970b2c34e84d10d0619c428786c5043e23841a488c1027e14a424d86390c7618f429d85e30c2a17fc0258933122e1a3c37c8619067609e420d834d09b51c5e48b86508b8f224c0ab44d5843e213a218c4970bfa171c1f184310a96086426a46df83ee20ba289c33b069a1372287c55b0a26143c4b745b98056149e212855285971ae433887e50ab60b2c24b87b50a4e1a0a2d1c7ab10dd149e34e82c30ab6149c30986c10b46197c0c787b28b47156c2d1868f0ee61b7a2d1c55b0f3115be0c484d88a4f156c30285e30b4616e436087170ade197c347800f0a4e1942165c5450596151a3f2c6710d8a1ae43da869d0d521a0c47086c1043e12a429e86390bc622cc499827d0d1e0edc0fc852508fe1846308865e8fa30edc23f89068f7f072c49381ce8f6b0b1c2b083b912aa1e6a18cc3f10e2a1c8418c88b283b715740ed86e512ed02de18880b68f3b0b1c015479988fe1fe21f9c04b07e60dc213ac00b04e91e5603b89948f2708cc46b400f83aa003a3c6c34910950cb61fe832c827f14a409f406b804a01aa0f7c87d03dd1e0600587948c4f002c313451580161452291c00b0a450a5628582948a3b007c28e475980161d623bcc36710651dde29487be8ed30f943ce4761801623ea3afc00b0f251d5e00587b48e6307ac428439180160e42391c35900811446224893e8a1b002c288436988920da2175c3fd0a190b7e17582de80730e6401c471b82e2232217ac2f505051c2602583f30f2d1be620e86f781d610d2376c6b90d3a1b0436f868e88fb0eac1cf847d07391b9e33c86df8932088a275c4f109d60d02197c2ff08c50c2608c8308853f0a7c19782cc8d9b1aa4338865f0ca21a3c1a4837383b20dca27fc8fd09fe1f92320c035017a017a185c30b060613c2312c4010dca225c0b785468c3b0edc3ab41fd83fa1f7a304c94d0a65179e0f685ad11121c0407c806f121d16f607c80088aab0d6c1fe86f88a1f12e4200854489cf1bcc01544e385fa1552247c04b0b790da625d811708d10cb6273850c862f07ac03c42fd804e009426742e5899e156205dc317115e10944c082e507fe138c19680ba85cb12bc172429b86d20a6a172c55d05c9096617e83e083f708a40fd8258862f0c5c36143d38aca1fda18bc31707a622ba18bc2c300160f0c2ae850f0173188c30187210c1a1b1435c85290fd218bc3c084a111d20bcc10c80b902ba083c2c4814d0bb2123c18b84948bb7002c28742a780360a9a2aac4250aa916f602182768b770ff43bc45038a0616f22dbc68303ae19c20dec1bd12c913f627e89648b6b0ecc46c459f813a08422c2c061061915ee0a8820e8af30ff43b285450e761fac05f819f0b7d14361ad838289fb08c438d44f7912e152a092c1630249139e2df83b310cd121e08688e888fb)) (q (ReplayFast.packedGroup 6 0x1041ad83b3071202142ac84cf06520c840cb4085806615640c2808482ff00cc02b835b07b20f6c0518559064a1c6448f817f10ce0e141d281bc82ff0d6c01983db014615641ec8325123e1c6402b83b304190256294848d0c1613e2019c127012a0d6c0198057052211c417c41718bba23fa08bc1830aa100ce04a8057052216fc1ad885b0766219c37a83b900ae02541488117030216fc0b88033039d05c604a8057052204120a3c4910925045e3a38170812b01043618425084600ac02b842508460d6c04a8117050a0a3442e8147024e0f7a0a3c80b027f0024467819a822f049c04a841f0082015c08b854d028e1094153845702fe108c238861b03f6254204ac127022e060c3a381170586015c2a68147084a108c20f821304e60a14146819f0012066c10c822d012a188c39982d8812b110c3018721089e02540cc86bb027e1a02111c31505bd084e08b818302e2015a106c085070905c61ad83830b7e0ecc4338352828f0ff42dd85450a92051c0b884c0822f049c08b41ff85e60bb421941a5887e1afa0cbc2cd059e00442414195887a14220a8c48300260b4208bc425084600ac0ca8117119e083c0a88090822f010420f835b00ae16d408b842508460a34238861b0c0e25420cac195032e08b42cf850e820b16fc0828192832f065c02b41998ce6208c33b4197851a007c00e835b0f5a0a620cac041022e15ac2a8419386b60e0c46185be822f064c02b88ff0a9625bc11b8239051a0a6408b889f00061d1c39a81488327107c02b835b097a20240c985b50f621cbc2f28148832710942118057022e051c173896f0b2609120a3c35b051a0bfc19683de822f00141428299065a07fa045c1eb0395015e02080570d8501761ad83fd07b20f6c04e808b0ab21ec438c8867113d015e02b805d12ca0fec08b81b107fa0a6c11583e30d8a1564107837b1292133c0a983d10652002442384430bb6188c39085290a65045e02e8965022e015c095c5591126048e26684cb0581045e020805d07fa045a02ec05d06b6015c1ec83db014600ac19285588117083437e854a80bb015c014802500ba022c3ba8553123e060c047c801041d022e1ad805707b200a43f68041049201742ab83db04b20274278812312b616fc1c183ad10ce1224047808b0332065414e80090a2204aa091c05700ba048c2ab84430bb61564262845e8247157c2aa405d80ba015c45d405d8082017408bc56b00ae154a02ec02906b6015c1ec87ed07b6227c17580bd006a13c43d8805d011e009401489210ab10236075834c80af015c02080bb011a255c21184cd0425023602b8425084602342b28122811b0d6c28c885d033e164c046828b0dea0022046c41f084a108c1ad808d0a1209a422581010e02073c0f5861a811b027402b8041017611742128423130200ac2a68117068202340104117850e0cbc122408d832e0232082c09d01920842046c4ed04461b6202bc127034a1094211832300ae0ffc42e828b0526067c2c9809d0042002408b802b02aa11240828465041e16f41114057834a0c8c4ab835b0dea16fc20f804107060efc027808d00ae023c21182b1084a00244ad833904e20b8c1d6856b004212242a8811d0326247c0a343398b7e0d6c1c183bf009e00244ad83d6864706941a2841f00820d6c37a833910ba0a2c191433986b616fc1c183bf00ae013c19c8008834b010420981a507c60ff41fa82c98a521b120d2c0410f82255c28c827304d2112c0aa820f0432069436284530bb6188c390852909f106963e089570a3209a42258155041e040446d801f118a067c20f842508462254385854d05921ccc0d245198082107c1ad85bf07060efc024808f039513f60c081c887af0d6c13883d705c60dea27dc6bf0cee1d7c332449189f6124222ec55d0af10fd622183f50d261b1c44186ca87eb176c31187210a661b243ab86948797126439585da84ab014c07a41958456065412a43398bba152c19c83ca863b1af425086ca842725941fd83cd02a2065c1a086350425089636386bb0ce6198421f875e842b043433a414181de092a07ac5a50462058c10a406186b60bac1c183f5024e0a6a020c35b044a156c2b08061083e15c41d3870500ea01dc07a804108fa1e5401586f50eea22240c1844310e20fd410786c507c609cc10c86b90a7a18e4302862e81eb018420f897d074e0d6c284826b10d501861128561028201841d885f308e60a444bf831d0b0d01860a0835b00c207e407a82850a12112c08181010a3106f62f281ce80c308942b0855b097a05044bd83b106b614940308383024e06f207ac5a302820ec41ad80f507e906f62ac8509039204044554141844a156c36281bd02810aae0e98642839b0cec06341bd844a156c0e6835b05f2029414d82110846049c155819f08e105060e682250ac21a0c2ad835b088612f40a083b5037a07e42928671090a01841c183e304fe18ec30a84110ab2131422e4141839a08942b086830ab60d6c07a8671028207dc20885590f5a0bf403c81ca8823108c212892d0055050622186b90282184431c40f586b607b428487ab11120404004826f115a04bc4ab84fd07b1031e36087e70cbd030e07a80c3018e0e1a0dec3b506b6236402c8203037a0ed4101841100c214922c3c35b076221cc148894307f623cc1a182cc844b) (ReplayFast.packedGroup 6 0x1b0c019806700c2015c2ac85530ad61384265802b0d9a028c0348007042e12fc10c826d04660acc07d80ff02060d1c045870303920ef434e81d103d21434009862312461c5439086c507e226341b7827d0d7101a6051821080cf015c3e286c300ce018402b80e680cf1aa4019806109a2015c2ac82fd00ce0d3c034409d8a1205141f0406989a2018402b8559099e0c3c19284c500661a7434185b70ce2035c0344067846a1ec4397809d014a019c2fa80ff011f058c0ab40698e5a188c38a87090c4217ac31486150e6e0d2406d80bb019e023c24e858b0b1a0d342d085cf09ba041429187710eb201a41ca82f4820b10b421840d78e5a18b42c1862b0bfe18842f5841d01d61be448d83e300c6035c29881cf0496086440c40e78d82157429384e681b7063424f84d88177136426b82ef0699022e037808a811f12641e588b909b10186019804b0d86015c05d8061004a00a435487750aa6133448f8183011e15aa05dc10500ae02ec3e28061004a00a435486830ce216dc3ba850d123e18ac39c81cf00c601cc495865080c31b0c02b88bb00c202e605b810481631c0c08e802080c3015c05880610f8a1a0a033c1c9062e073a030c6c300c2015c2ac81830e8e256c3d884c5020a176c31186290e2a1854033817300521b04338841d08361c24067868f0172197c3d28891093e20da067c3370a25019e1a781050692176c31085eb00c20e4c031802500521de40334061820a0d3c01981730786176c31186030e2a036c0c187b100c21ae43be80ce81b7015c2ac40cf8d7219c420e841b094a1c242cb4061871e018205dc235032e15ec37240b988ee0b2c14740b1899a1bc202bc9570066012c361805707a6041405880b78d82176c311872111ca1b12058c0570abe08bc08b820e80cb02c431c405780ae0b1c361841f00ca1aa2048c1d702ed01960198057019e019405d80b70122176c05c869c8123049c4ad836701ce024205bc0b705b21cb40e88410816f00cc209805709a20d3c34e8065056a05cc31186210c561c542f585ff10ee246c05b83f1116610cc21a81ff06220cf406980da816f015c06786c481631cdc2ed40658d8600cc02b806503b6107c0b98413016e19f434587cb0d5e14a42ed86230c561c842ff8537086a088407580b0816f0414032805703b606ac1a780bb09a2108c2098129016e1cb40e8830909fa1d1c107821712b6002446783cd10a612c41448584816f188c310862b0e6e1c5439085eb0bfe21dc36283f1116614a41fb88a70a6610cc3cb81ff056e129c05b815e8253176c05cc6230e421b143c186b880cb1b0c0198057019e107c211812900ca02e2094c66d0cfa04bc0eb87528173015c20f84cd017204a416c40b98846015c05c81370066033c34e80bb0256188a09bc06512b504be336867d0f961d9c357412b8d8a14a418c40b98d86015c06782c3083e13341e185a3025202e416c4129825e25a2093c4cd014a1d1c108817b119e0cfc276871b05fe164a032c00500660294067831b0421015e019804b0d86107c354841f069e015c01984250846104c03284290bb618842f5839300c6049a032c34f00ae104c08283490bb618842f5839300c618b42c1862b0bfe18a42bf81730396073c05081d103d604a434186510cbe22fc48e80f100ca063c09b83ef10061ff40ae8596824f253c0e7856b03021ec2091c33b054215dc046843880af015c36140678a12256c31281ce80af107c3548033083e0f0c2098067020a176c31085eb0826246c02b870d03021d1c17c410580661a72033c34f00c305cc36086710d3a1ae435487610212176c311860309321df425286310c4217ac306871510ee246c247870904ee162403385af0bb20dd40a784c7028e088c30f405787aa1bec285403380c2259402b812b006501861ad805707b600cc091855900af041403080570522168a030c1050066015c09f846f024e11c4029896500c2066209fc5a30209049e0938423084a041401580050066117402b80a50b260844173833f05fe13bc197410580ae064c1468285020a1094211813e8327064c4ab4199824211aa0c9c127020a16fc02b8457083e186c0e581cf037606041074105884a108c0158033099a22940828057050a002401984cd084611740aa8131033905fe4338210820b049c082805682e312a433940f58d76193c32e84b70be21a02030c71b12b1017623b897880830bf42ac40338066015c030804105220a9c02e8192810b0464210405d87fa05c2020c0610066015c0208285051a01744b2838101ea169405281150011017602b828d050a0d6c0cc83d88083018402e896507f6021402080a504a9021611886dc8083018402e8965046215ec04280410066015c22b802b052a00241358559064205440b6c11b1215017602e803300c20d6c1ec83db014605fc00f8231032e05b40ccc8b10ab1065e278820e82ff0d6c1ed80a307b216fc2388041081a0b84233819b0452252a02ec03300c2015c22b805c80c300cc02b8061052205fc1fe819386b6142414d895a82ff0d6c1ed86e9013a064a042c0a3112501860bf83fd12ca00cc02b804106b6018414285090aa6112c080856b02a6023a030c17f07fa0fec4b2803300ae010404285590b46154c17e80610ad60e9411680791292083c0e7872902a604ca042c03300ae)))) (q (q (q (ReplayFast.packedGroup 6 0x20633886c107d21f0c31c863d0c7e178c2ff8583117a02bc040867a815f075405740818ce21b043e1863f0b060202057c4c5043e03c412784d30ab2104c21b408180ae1c7c36081f70d06135432f405987ca066202bc4c50db6015a006c00d06760fa43e186390c7a175c2ff82b905761e7c30c825f054a10642ea405782ea088c36286c10d1e020423a8017001e08cc19d865f0d621a0c24d84c709920fa40c7820d018e02bc32883b50406015c02c40af8d620fa424d81a10d3a1f3c31c863b0c7a1f8c2f186150bfe09e442f81170c3210ec20c80af0b2d02060ba86c10d8a110c242800f026a0204102824705861a3c11186b90d6209641f4812f11be1f843ef827b01660e9c35440818d8a1a3c221818b0586088c35886510412096440b83e90c7a17fc3cf86a900e6020442c418b8d621a0c40b83e904e105d6360847308861b14161847f0446131c26486b90cbe003c35883e9025e237c31c8605090e23a43388107001e1ac423986b9025e18fc2c1863d0bfe11fc32f8787043205d435483ab03fa1a0c0c785f10e6219420bac1ed038600fc3c38219001e1ac41f482b5082a0d4429d818b0d3a222c1d885cd03fa165437c868282c7219c05c4159882a058a059c33b0c7618f430a85ff09ae137c0ac81750ae6064405985b3083a09aa073c1c303a21dec34386890a5208641f180e6833f067c090c805047e048213bc44904ed04864028121038a201409084070bba0e04234836904ed067e08c88ff0bba12e402d85a5033e142214cc0bd04fd00ee01d85c8852b0cac045406580ca14da147c1eb118d05a611481690116038c3df4229858e08a43f7428989421ae20f3c79303ce072c36a827f84fe0384001427f908203840024115822a071213ec21f07d9024e1d7809284ef111c00442718f7204aa136c3b50a4909ae19d878509be0c4c0ba85948437176c377861e823320c408c8052821f12b410d810f1119096635c868f0d8a23f434e425580a61422128c52f0af900de00780368083038c0204165800e059204fc09f0b8d029e0ce847c80a70d74053400980a6002204fc09f001101d603a8008809f013c004403b80760022053c35f001100d601a8008800b001405340038006029a03cc00300f104e632f86510d1e1b0409c86828497091430082f8848b072c0ce8365001e01dc0e480ff12c22062120c3e50ded031e3388683109a09fc3a280c68147152c2358219014508c620a823084671314109410d83f221e2049c07303f2005c300810d012508c600786b281bb09040e0405980b20372117c0ef087108b600e880909ed088e007822d0a52088a116c04b0ab600da115c96d100a12ec19a40378aa6154419582fd099e253c0c1820f042e08e401b80a683a7074c369821f013a18e20b2c47502c9051e3b7836f028e193a0ecc1d90c8e0aac32241d9845607640ea865a8457199c0ef86588453109c2a742238a5a1ada0fdc6c90d12195c095869482bb14ac0ae407f8d06194435886c10d3a0684347807f07ca064a0b2c44902c9064e3a7812a80ff1944358807f0ce1012e02581930d39050e03c8185000604ca062c89b114a1c74265808a809707ec3fa804b08f211ec0a180c508a907ee2b3855303f2072c072898083431ac41a5869c8327159c0c987648097159c0258330807b00f40044169805601a426686fe8097012c39d80c10e360842025c5670a8a151c4b785670a42007c18584050606094402581a08287159c23684af03f614842a28547019a05a41288021060e0c0c3f98143034107ee257856708da147c2a2830b001e13ac1d881fa8427158c2a84147828e192a106c581025505260a4815683f71514205854680ab01540f581c083cb084432081c083b7154c2a882fd037b0cac03441bb825603c41e28438836f0c9c407419f88b60e2a0cec36506c600220c9c96f0ace1c9a025c04b0812156c0c941998d221e8c35d4193809610242b481930bce065e41d855283271e6434e804b0d621b04354868f06761e3426d86b882570cec095405180a200220c6c81b0171017e2f1805f0d39062e1f48885102d05ee1af835d0012141c02ec29100b905de2b1870e82e71dac2e284d482c7003c33f415f8432163c31e83ec82bb0cec1f4860882a320141bc8972828f09f4324414583da070209fc6510d821e44347413790720b4a097c4a9102d04ae078843a82531264346412789321a6a08bc49f031504361018850820b259c1c340e78e4a143206dc01b081d035e35783e90d4903162b38331046a151c39d85c101820f72033c00f018a019c34b40c580ce203205dc64d0f5219f205cc8931252084205bc96f0421029625588f88147041c0db409d821a12a44474097903e1adc1f286a281170394034c00f0855017e033805f06e1019e1a583490d49018635988b50d55017e40f83e50d6d015e484801700b6080c1da80c5012d00ce32d81e50c8d003e019804b0d8600cc007806900ae1564265808a801f01a40338057001e0d842ac83250139003e02b87c500d2019c379803306c201842ac832506520c841ec8711073a0ab43728403080201cc1e0805f0fb214742ed82b511c6188c31581510e2a1cf439c81350d3a003c35c406980ce0d8403080570056028c3668007097d019e361806900ae154c2b280670171022e05b869c80d3) (ReplayFast.packedGroup 6 0x8640088221001e1ac4295834b07e201342fd802f0bbe166c041404d8432003c358852b04d500be10c8221001e1ac41a583f10d82186401788bd043e191c48b8678805f00bc3d48371015e199a017c0870f2e00fc0a28669122e191200bc0dd0a5e00340088221001e1ac4295834b07e20db41f686390c6618f42f185ef0b3617fc1e486c10c32005c0178505006201fc02681ed0be6017c33c87bb007e1ea407481ef0c9101fe2268221001e1ac445e81a7010e22cc0da81ff054500be00b844d01ba003400786b107da18f42ff822107e21b0430c86390bde178c017804d117a01fc043c64d122e1a2a03fc87704c61da2026c66d0cd211cc063402f801e1ac41f8800d044203741f6863d0bfe1b0430c88490e91005e00786b1001a088400880170a560d2c1f883ed0c66166c1e486390bc61eec1b880d10d0600bc2ce803d8b52026a00bc00f0d62003406e80110356005c0e5806307da18e42f788b50d51005e0fc81f7007900460f985630281003606e800d052e071c00b800f07e20db400884e3007a07b4026890e807b1a0c0ec800f0d6214ac1a583f1007a18e431d863d0c7e178c30a85ff0b061b0403f821f116e03d404e864280ff0fc432286590cde03c40c784a9034210ec04384d8807b14ac40b85370ed605c42794011801a0a5c0e38017001e1ac4295834b07e20db401e801100fe064c0a3874304f901fe0fb8525001e1ac41a583f104760fb431c85e306e200fc451813d111100460068297038e005c242874900210136083823b04a100f61f886850d0213fc33c4011801e1ac41b680110326199a008c00f0d620d2c1f8836d028e00f41b985e90952160c27980f4801b013428d85630ac20eac0e38017001e1ac429583f106da14bc0e582c30512080c006803d002218e431e82fb0ce2016430285ff04761d3408380950ca206ec474868c809b08a400b828905860eac0e3800f0d6214ac1a583f10a5e003401e804d002201641b882030ce200fc31c863b03da070c3028615020e1e14228868c809b0eac0bb889b090a20ec1cb8918807b003c358852b06960fc41b6852f028e084c0084017807a081c00b403d81ba003c358803d009a11cc3b6817703da1a143238667117a178c31c88e4809b0374006800f0d621b04347849b02b900f6125824701ba003c358852b06960fc41b6852f031a0134009807f08e60eac01e8507012609cc1b785e30c721dac2fc403d801e1ac429583f10dea14240538447082620ec03a803d039e02640c0888702be083a03fc24701ba003c1b6807e809b07dc2748165048a0a12017c34b0c7218cc31e85e30b3617fc1b883c90f5222fc017804c813700bc056809a8427084c2b181f30aa607240e5832b1249092e0f6824a832719cc32286690cd619bc1f281930f450a7e46985c8818b084c2b180c4853b01a42ac4299888e0d8c2844295817e09fa11dc219028a084414c85ac84431aa420a8143801e1ac2062c61d03e61e6406281c903960bf40a141df847600fc283837908d2152c08382190f1505e6066898282df101436b41418aa6072c14a855081db09fc0e540d98a0e0e1a043c1df0f52021c07688810442162c0bc80d8810f021c29a40dd8ac203742a940c3828220da049c16f08c60b5c18284c2802f245c1d786df002e030c04942678b86099a0b4c0f10f7503762a8832b058e05a2034c029004a01a2065c0cb01b90a6e10b818107710a163ed827980ea072a138c4990d01033e07780eb019d06de23b84070bba06da0ddc33b037505460a8805284db17ec135c5a70105097e213872281b7007c06d42598222228a120c009070d08c611886aa84770e341c4880506d2014a08fc11f08ee2192119c1e10a2d023630985fd0ea202342bb42238f52193a10ec20f042217940e788190302209a106c28d10fd082623b81b7040b05ec48a4203851214ca100c6f5013d07f63568415001e1ad20a0c21d028107ee2028805047612ec2a3415982b219f20eac8e90d79074e1a583e50a2907361448816836f219408e880483430fe442241998a0e067407c8464832304841c58293112e07120c5c4990e25037e482805281870d641da88590f6e037c0614175850a0e0a0b9c28505ee0e2206ac333082e10ca059c053074a035443f83890c1e004c0048021055202ca0a7c419048104d619984c70795045e21f85910b1a16c42ba826111aa1254264814e821b013c1c440c78f4209cc219829f10ed02ce18182ce815f00fc0a240818936205202bc12b0c9d004638a85e30bf618e429981fa801b131400686db0d89003626282130d061b0400780af04461ac424d80110ca2003407886a9082a0d4421a85fb0e42169c3a0853880231a0c00780af00ae131411180b30ed6020431e82090bfe031c34783b70022179c2ac81cb036e04da063c6c100ae003c35880af0f3e21e435440b38d82126c00786b1015e015c11186710406244c13685250d521f3c1db84150c7a237434740818cbe1b0424d8683001e02bc111876b03a618ec35c8615122e0734347400d8d061b0424d800f015e015c111800d05aa194404082010e3e13a43e782710d1d020602b82d50ca2003c04086b0801b015c08686c10cbe1a0c00780af0446194400681ed02e619c2006c6c10cbe003c35884c70992015c29283ab001a1a3a057c3e90d61)) (q (ReplayFast.packedGroup 6 0x16940138559082620ec01c836b069e07c4044838d04e6019428689670c4217ac4214065801a1b2c35e825b04c9009e0068011001e1ac416484c50996110c1128027058614341268622805b0194016821080cb24140fa80390ab213140e8800f0122053400882c9043200c401a86c4805f110c01740358512189a018c00d0d961ddc35e402f859214343138623034a0932016c00d120a07d401c85530ab2003c04387630122040c07d80e1096a132c2b54027801a0b2436586bd0cc619d404086cf090d005e00681cb03a2004400786b10d8614343118721039a1b12008c031039e004440c820f030204cc01881cf002220641078181104e055c00f801b02c2009c0e581d10d8a07a439480170d06087c3384027839e04cc47880b10a0e111c100802b0996156418f84ec802300c40e7801101fe060401640118022086401881cb03a21b1400bc00d0d861434311872110461b02008c217017e00c40e786c5001e12cc0178067002204cc41d800701f2023c457846b004e06641d1839f057e0aba008c00d0022029c3628031005e02fc25980990432072c0e7800f059200a401287cd030a05f4002819d0ab200d41748413019a02ec23784e50eaa0abc00b81eb119e0c341f180e700ca05a432a4017801a003c35882c904161ebc40f853700ca18cc00b86a0817713b4235830101760d0415e83a0819b06e413340bb86020b141a04067839e019c04ac133030a0a72033c217039e003c22480f9011e038c4578464805f003405f84b3013208640e581cf001e0b2405081e911e207d4394812d027611ac1218273012a019c029803d077e00ba033c00f0d62207c03385370c7218cc2f1859b06de1a641e44095907606741cf855907460afc265874a8063003c0458031001e02540c1855900d201d41cc87da812b0ee40ab801b04fd00c6007809102aa00c2048c227011d01e610886410eb900c600780870392074422486c500f2156401880770056132c03087d5001e207c0d94061801a1b0a018c00d0d8a01e42ac834f001e021c0e481d101ee018c16480310a1a188c31087210bd6024406b80608123018c00788b50d610186031800f0a6e1f0c10c80610422132c070802a8063003400786b10d5a20f40fe8351108617b42f785a702160f241e384a70916172c1fb803101d901e6006800f010e07240e880630d620b2420980e5107601e40f881eb069e0244356883d0d0e19d43b586390bde210a048c00f0d620b2428686210bd6210c33e866d01ae0242047c20f012a085a035c1290d21012e07d808e801b003c0064049877209fc00d80bf0f7900360068049009602ec36d86e3100a0cac03582370af600aa05dc04b0092084c06d80bb019a027c44485ad04fe0a6a05dc20f0422030413f81488097012406e8213001a027406d804b013e084402080c10005027e06682428097222404385ac8093003409782550096012403a826911950126029809f108217941348048813f02ec10b404b801a0954029804b042616b40e581f902c600bc3f8838b0a3609a42a98551013e06f2097c0dd025e073c3e688190f7e02fc0208002825f012c06e8213001a021c0e4888903f2058c08e87f100f1047617e80e50ab1021e07f80871031042e3908816801b012c362800d0d39012e025855b006d03ce13b80d081db0b7416d86e081d313242b740d187160644149846109ed031e14c884080ab07ac02a80ed042103160ff82808177224c1dc8807053901ee2ae87dd002201ec2a840af835215d2056c55f03f6157c07940838766020a053c5650362028e3fb883a812f0f8c1c18096813b101c0b74095817e000a041c05302ea020a01ec4770079013e0278009041501fe029817500fd024e0f5872f0c821dfa045c20f010f0a5410b405d88920172041c05307060e1c1468051004101fe029824080fb1324368407b899606f404580e300d623dc0e7403383c200ca011c0230215017e1c5803f014501361d2823c805f058c1c3802f071100f608e8864805f0c1c0bc840e802f166c44340118fee065a006c3f1001a0884017803d0022005c31c863d0bfe10d405d807d0ca1005e00b804d0a36003401e800f0d620fb410c85f70421013600680dd03b500f600b83b70d1e003411083f101ba1b0430c81af0bf500be00b800f0d6214ac27a802f0d7201341db803d0d1d01360268017001a088400786b10a560fc41b683bb018a1a0c3dd80f10ca101360268671043e084c341403d91fa00f2017c017001a088400786b10a560d2c1f8836d089a00f4017821900fe0eec03d805f04da186203fc00f0d620034110844d007a00bc1a583f1056a11cc02f81770d0608ec2f08670807b0374360402f8a560d2c1f883ed0f7618e4319863d0bc6166c2ff837106de0f1c1e481ff0c3209840688283007a173200bc00d0442003c35883f101ba004401783ed0c7a17fc3608619002e017c3d4868280bf1c5c347401781ba003c358802f07da1b0431c8605002e13d435c84a908a2020c006802f0d7214bc00786b107da19c431c85e300fe0db4247805e8107003406e852f001e1ac401783ed0d82005c35c84a90c72181427a836d03da114408381c3007e017a03fc8b30d5100be006801101ba088400786b10a560fc410c802f009a13cc1088099110e166c3608633025d0136007823a805f) (ReplayFast.packedGroup 6 0x113c026801b014900764b586c0802700142db896b0ce2050c20981590462105420c84170d4e1434311873d0c06015431685830c52185405580e90046030c009401780c21a0c002896b0b6e005c35486c10d1e050c286862b0bfe006c31085eb0a020e4431486150031006e07783eb0eb500660a183e70ea20a8409180d300f9005e00285b712d608c40a184150d160cec353841300271564262818a80130fac21a4005846a0a3c0cf80b5028600140308009003a0714083801707c6201420281510a12065400d87810c9e25143404009833e001400b8805080a0e041be80b502da004c0044017833e02d400c80048013005c43a4005851e001409080b502a20f8c03080090a2e18ac2ff8021003a06540e281070f02193c340868d02561aea010c0610012001409080b502a220141f1803f06fa008400e816d0d06145c31587390c52185401286370c920cec3294025923a1e242098063073d0086002880502da007e402809d0fae15ec0994005816a067c2a5822d051e007c3ea81430422083c00280410006209a00fc061001202d428b862b0bfe050c00f89670d06105409f401f8a12231401a4005828600a4012821103360014225401b851e05b400983a504be0d0c00b88750e7e0e0408a844a803315242a5821d00721f541d284c101b201fc0b3816b003604042a681871075005612f857b10760b92004c1d100c20084202803b0066037c05a8015005a241400481cb023a24f200ac021080a0744030803b0066037c28480f3087a02d400f81ab003200e44c881a3002a041c013878103c6193a016c05d005a0e1a013c6850ec21a02010c06103a2225c14781c1037e016c010811b0065005600a8027029501760e0838b051a225a028c469020e1e2a027c6c10d72126410d404d8d0201dc227403d898200f200dc3a506b20e7c1ce82a90e6a00e400d87d5112e040c107401b874a0d641cf839d05521cd400d81430f9201c400180fc807b008440283870192152a018c8a90bb5001e003817b0a11001e00881b700ba081422380510bba0a440038477023e00f402e81b7041201cc235808310ce1cd4050804b042d001e14880ad009a015c0188007088e0952018c0ad0062046402c4031815a1bd4006804f071600c420281cb0bca02da006c00d11e90136148814306b20e9403386f50c1e0134018806504f101361d287af0552013201bc55f006d01ce223828b08c501be1ac885480db0ea4284807303b901ae0cf823503c9019e1ac83a5052221fc042860f024202cc00f806680b3014c1bb80f9022600c40e440578286015c284805306ee027407c80fb0a96073c10b823900de000a02bc447089201b40e581cf03ea0252023c49f093a1622022c2350f621cbc32081c1038a07a4092403b846a0a3a017c0ef01d6165a00ec0450d81006601786710032110c00e81830f610076221801d0e62264400980170ab21544209855f00ee078401d81cf072e0e6c09b85170c5617fc09f403b88261cc4098819d0a12112c1378269003a01dc0f084970a2e18ac31685ff0b0600ec2a583e30446022421a403b80ee125c10c88970a8603d41868089104900660178671088620ec24b81430f8a01dc00e808f098a133c187832906420c9439880190faa1c8c3e9803b100a13dc2a5830d04320a1c1bf844b04b208cc314862d0c2a160c1e780f48077007403b8497003e08fc27b808d06fa08cc0e28629020e15fc09c4019810e007403b85db0c4618ac31687150bfe160c01d82b50d720224045815b0932194c25183e50876074c02380188077021c035803b00b20f9402b408f90761562046c1e90a96242c0e080cb0222046c0ce8805053d022e0f184990ca5022624c80f10ca501de1388684805f01dc008401d805e126400e4087824e1a7a040c33b045e0234263878480fb127c24e80ef019e162c03e40778aba028c3ee407588760bc41f5834c809f046402740678786103a001c3c3000500161e1800480cb0d740b9405583ae043a027c12101a1003e0078054809b014c0864049871e013201dc3e50f4500e6202820c801b00340274035801a0922018c00d041500be00686c6805b00341df402b801a1222013c00d0901007600686bc802f003424140118022003c00b8025003a073c3e68181041e085c01d80bf0009007600b801d0022003c164808b0302060c0aa81c90ab20744209802700ea01cc0ce8509072e09a41618061012e00ac016828911cd00b60088657123a1a242b28763088613ea015c1d10592079c0f4850d0c461c8410186650d121f1c32b4027802e003c0458183053900760128029001e15444a781830115005e00b8811001a00741088219002e003c024809102061424016814d010e004416480270d961af418e8663006214d426286390ab2181441d81d50e0e0852013c00f002e012404381c9003a0844129821903a202440818509005a053403180110d620b24005802703d600e42ac802f005601dc1b58967006a199434487a7120500be26284cb005d009e006800b001e005c024808703920074108825303a202440818509005a0d1c0a680fb02a6018c05c809f041601bc0398089096a0dac082850d004e18842ac85eb08260e4a00ec00d001e005c02480870392074404881030a1200b40a680fb00c6004435880e104fe030425a801d017a))) (q (q (ReplayFast.packedGroup 4 0x4e3478001000a16dc33880170a1a188c39e801907c625ac31486150c4217ac31585ff00261aa4286862b0bfe1b043ab812b0826215c328401992d6152c10c896f05260e2c02f803f0056014422384490e6a23c2009c1430036004a00bc96b0bba02a434780170a1a259c31486210c5618542f585ff0025005e2ee80a90456150429f896b0a1a18a4310862b0c2a17ac2ff80130d52005c1c5806f02fd005e22c87d48027050c0058415116a0e4400c86c08013069c057400180c2000400580050b6e143431085eb12ce050c4b58053000722d40318143039e03fc40c821704720104001400180c20004004803912de0e944b580150079002635c8683000201b4347896b000a16dc027801d04f6143431585ff0c52185439b81430676004c2098419082e00242ac401389320202004c4c50062137404480748003018400b82b512d60014338814306da16dc28686230c5218ac30a85ff0026008433e86ab0d4e1cf430180550c1a095c055852d0ec204d40ff80e90002042401781a90012045a000c6ab0d4e180c005861704ae172c3b08355018a0d5c08480008043050c29686b9003a005c00982b502860d4400580050ce216dc2868623088225ac30186210bd61404031862b0bfe0db416185cb035214240e78101089609742b685cd018a) (ReplayFast.packedGroup 3 0x6000869c801300240008235001e083c108807900d6024c0258949030201a406381ce8013000411a800f0089001e074814f0b3100162d3852d06960f1c00282dd001216aa002c34b0e2a169c1b8809b110d000e28183f280030184341800100260a4400286710b6e000c00381df07660162003c0030002004c003822b001a20142a1801500ae007a00ac96b002900360008291000a152c42d838b04720ecc48882f70019000e000896b002608ac00281430b6e002c29f85410092143431085eb002e014c0018966802f216c1d9821c802725ac00285b70002005c009850700a60ddc04e81130a9600ac4b7829308c5)) (q (ReplayFast.packedGroup 2 0x19c42db850d0c5617fc0a1800107ca002c311800506961b0406a81d300861c5439e80030c52185429683550b9611142ba856d008e001a002c0090ce2050c2db850d0c4618a430a862b0bfe00040e981ad029e1c541f2873d0006069c3168583000a105c360800d03121324127842f09b9003613a80231271) (ReplayFast.packedGroup 0 0x8807b006e018403d86830012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223612 : (runProg 6 (evenMask 217) (s2223612,get4 s2223612 0) p2223612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h48 h51 h52 h58 h64 h91 h93 h115 h117 h122 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u29 := (R u93 Z1428 93)
  have u95 := (R u127 (R u93 (R u91 Z1573 91) 93) 127)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u125 := (R u127 (R u121 (R u93 Z3144 93) 121) 127)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u53 := (R (R (R Z4153 u51 51) u115 115) u117 117)
  have u89 := (R u121 (R u93 (R u91 Z1255 91) 93) 121)
  have good : Claims4 f s2223612 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1416,Z2363,Z3763⟩,⟨(R Z551 u44 44),(R Z1715 u2 2),(R Z2694 u115 115),Z4095⟩,⟨(R u65 Z834 65),(R u70 Z1944 70),(R u57 Z2927 57),(R u65 Z834 65)⟩,⟨(R u71 Z1148 71),Z2161,Z3337,(R u71 Z1148 71)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1496,Z2421,Z3858⟩,⟨Z619,Z1751,(R u53 Z2758 53),Z4120⟩,⟨Z889,(R u71 Z1994 71),(R (R Z3100 u122 122) u123 123),Z889⟩,⟨(R Z1210 u72 72),(R Z2220 u123 123),Z3424,(R Z1210 u72 72)⟩⟩,⟨⟨Z424,Z1526,(R u57 Z2497 57),Z3881⟩,⟨(R u70 Z668 70),Z1828,(R Z2802 u117 117),(R (R Z4154 u51 51) u115 115)⟩,⟨Z987,(R (R Z2059 u72 72) u112 112),Z3199,Z987⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z2275 u112 112),Z3611,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨(R Z472 u66 66),(R u1 Z1647 1),Z2586,Z4044⟩,⟨(R u71 Z723 71),Z1880,Z2890,(R u71 Z723 71)⟩,⟨(R u70 Z1086 70),(R u121 Z2102 121),(R u127 Z3295 127),(R u70 Z1086 70)⟩,⟨Z1393,(R Z2328 u125 125),Z3708,Z1393⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1421,(R Z2376 u112 112),Z3782⟩,⟨Z563,Z1725,(R Z2698 u115 115),Z4100⟩,⟨Z854,(R u70 Z1950 70),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125),Z854⟩,⟨Z1172,(R Z2167 u122 122),Z3372,Z1172⟩⟩,⟨⟨(R u71 Z313 71),(R u93 Z1508 93),(R u127 Z2427 127),Z3862⟩,⟨Z633,Z1774,Z2764,(R (R Z4126 u51 51) u115 115)⟩,⟨Z898,(R u71 Z2003 71),(R u57 (R u53 Z3110 53) 57),Z898⟩,⟨(R u57 Z1226 57),Z2253,Z3441,(R u57 Z1226 57)⟩⟩,⟨⟨Z437,(R Z1609 u64 64),(R u121 Z2523 121),Z4020⟩,⟨(R u70 Z676 70),Z1839,(R u53 Z2810 53),Z4163⟩,⟨Z1000,(R u57 Z2067 57),(R (R Z3207 u122 122) u125 125),Z1000⟩,⟨(R (R (R u91 (R Z1370 u89 89) 91) u95 95) u123 123),Z2299,Z3619,(R (R (R u91 (R Z1370 u89 89) 91) u95 95) u123 123)⟩⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R u65 Z1676 65),(R Z2592 u122 122),Z4051⟩,⟨Z739,(R (R Z1904 u69 69) u117 117),Z2906,Z739⟩,⟨(R u70 Z1097 70),(R u121 Z2109 121),Z3308,(R u70 Z1097 70)⟩,⟨(R u91 Z1403 91),(R u48 Z2332 48),Z3715,(R u91 Z1403 91)⟩⟩⟩,⟨⟨⟨Z187,(R (R (R u93 (R Z1477 u89 89) 93) u95 95) u125 125),(R Z2381 u112 112),Z3827⟩,⟨Z572,Z1733,(R u53 Z2723 53),Z4109⟩,⟨Z873,(R u7 Z1965 7),(R (R (R Z3074 u52 52) u58 58) u64 64),Z873⟩,⟨(R Z1184 u8 8),(R Z2191 u44 44),Z3378,(R Z1184 u8 8)⟩⟩,⟨⟨(R u1 Z385 1),(R u93 Z1512 93),(R u48 Z2450 48),Z3868⟩,⟨(R u6 Z647 6),(R (R Z1797 u67 67) u115 115),Z2791,(R (R Z4134 u51 51) u115 115)⟩,⟨(R u91 Z935 91),(R u48 Z2016 48),Z3178,(R u91 Z935 91)⟩,⟨(R Z1291 u58 58),Z2263,Z3524,(R Z1291 u58 58)⟩⟩,⟨⟨Z454,Z1624,(R (R Z2563 u52 52) u58 58),(R (R Z4026 u51 51) u115 115)⟩,⟨(R u7 Z688 7),Z1848,Z2859,(R u7 Z688 7)⟩,⟨(R u93 Z1032 93),(R u57 Z2076 57),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),(R u93 Z1032 93)⟩,⟨Z1375,Z2311,Z3641,Z1375⟩⟩,⟨⟨Z507,Z1687,Z2686,(R (R Z4057 u51 51) u115 115)⟩,⟨(R u48 Z758 48),(R u6 Z1921 6),Z2911,(R u48 Z758 48)⟩,⟨(R u70 Z1103 70),(R (R Z2140 u44 44) u58 58),Z3319,(R u70 Z1103 70)⟩,⟨(R u91 Z1407 91),(R u48 Z2341 48),Z3733,(R u91 Z1407 91)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1481,(R u48 Z2386 48),Z3831⟩,⟨Z580,(R Z1743 u66 66),(R u53 Z2754 53),Z4114⟩,⟨Z880,(R u7 Z1978 7),Z3096,Z880⟩,⟨Z1194,Z2209,Z3385,Z1194⟩⟩,⟨⟨(R u65 Z409 65),(R u93 Z1517 93),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3876⟩,⟨(R u6 Z653 6),(R (R Z1824 u44 44) u52 52),Z2796,(R (R Z4147 u51 51) u115 115)⟩,⟨(R Z977 u52 52),(R u48 Z2025 48),(R Z3182 u64 64),(R Z977 u52 52)⟩,⟨Z1306,(R Z2270 u112 112),Z3566,Z1306⟩⟩,⟨⟨Z463,(R Z1637 u95 95),Z2573,Z4032⟩,⟨(R u7 Z706 7),Z1852,(R (R Z2881 u52 52) u64 64),(R u7 Z706 7)⟩,⟨(R u6 Z1069 6),(R u121 Z2093 121),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),(R u6 Z1069 6)⟩,⟨Z1389,(R Z2323 u125 125),Z3661,Z1389⟩⟩,⟨⟨(R Z522 u67 67),Z1704,Z2690,Z4090⟩,⟨(R u65 Z821 65),(R u70 Z1935 70),(R u57 Z2922 57),(R u65 Z821 65)⟩,⟨(R u7 Z1130 7),Z2150,Z3327,(R u7 Z1130 7)⟩,⟨(R u91 Z1411 91),Z2346,Z3758,(R u91 Z1411 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1417,Z2365,Z3776⟩,⟨(R Z553 u44 44),(R Z1716 u2 2),(R Z2695 u115 115),(R (R Z4096 u51 51) u115 115)⟩,⟨(R u65 Z837 65),(R u70 Z1946 70),(R u57 Z2928 57),(R u65 Z837 65)⟩,⟨(R u71 Z1152 71),(R Z2164 u122 122),Z3339,(R u71 Z1152 71)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1497,(R u127 Z2422 127),Z3859⟩,⟨(R u93 Z622 93),(R (R Z1769 u3 3) u51 51),(R u53 Z2759 53),Z4121⟩,⟨(R Z892 u66 66),(R u71 Z1999 71),(R (R Z3101 u122 122) u123 123),(R Z892 u66 66)⟩,⟨(R Z1213 u72 72),(R Z2222 u123 123),Z3434,(R Z1213 u72 72)⟩⟩,⟨⟨Z431,Z1533,(R u57 (R u53 Z2505 53) 57),Z4015⟩,⟨(R u70 Z670 70),Z1829,(R Z2803 u117 117),(R (R Z4155 u51 51) u115 115)⟩,⟨Z988,(R (R Z2061 u72 72) u112 112),Z3200,Z988⟩,⟨(R (R Z1319 u89 89) u122 122),Z2276,Z3613,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨Z474,(R u1 Z1656 1),(R Z2588 u122 122),Z4045⟩,⟨(R u71 Z727 71),Z1883,Z2896,(R u71 Z727 71)⟩,⟨(R u70 Z1089 70),(R u121 Z2104 121),(R u127 Z3297 127),(R u70 Z1089 70)⟩,⟨Z1394,Z2329,Z3710,Z1394⟩⟩⟩,⟨⟨⟨Z141,Z1427,(R Z2377 u112 112),Z3801⟩,⟨Z566,Z1727,(R u53 Z2706 53),Z4103⟩,⟨Z856,(R u70 Z1951 70),(R u57 Z3002 57),Z856⟩,⟨Z1176,(R Z2168 u122 122),Z3373,Z1176⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u93 Z1509 93),(R Z2430 u112 112),Z3863⟩,⟨(R u6 Z635 6),Z1777,Z2765,Z4128⟩,⟨Z925,(R u71 Z2004 71),(R u57 Z3111 57),Z925⟩,⟨Z1269,Z2257,Z3445,Z1269⟩⟩,⟨⟨Z440,(R Z1610 u64 64),(R (R Z2537 u115 115) u117 117),Z4021⟩,⟨(R u70 Z677 70),Z1841,(R u127 Z2840 127),Z4165⟩,⟨Z1003,(R u57 Z2070 57),(R (R Z3209 u122 122) u125 125),Z1003⟩,⟨(R (R (R u91 (R Z1371 u89 89) 91) u95 95) u123 123),Z2304,Z3620,(R (R (R u91 (R Z1371 u89 89) 91) u95 95) u123 123)⟩⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R u65 Z1682 65),(R Z2593 u122 122),Z4052⟩,⟨(R u48 Z749 48),(R u6 Z1912 6),Z2907,(R u48 Z749 48)⟩,⟨(R u70 Z1099 70),Z2112,(R Z3316 u112 112),(R u70 Z1099 70)⟩,⟨(R u91 Z1404 91),(R u48 Z2333 48),Z3716,(R u91 Z1404 91)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R u93 Z1478 93) u95 95) u125 125),Z2382,Z3828⟩,⟨Z577,Z1736,(R u53 Z2724 53),Z4110⟩,⟨Z875,(R u7 Z1967 7),(R (R (R Z3075 u44 44) u58 58) u64 64),Z875⟩,⟨Z1190,(R Z2193 u44 44),Z3380,Z1190⟩⟩,⟨⟨(R u65 Z396 65),(R u93 Z1513 93),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3873⟩,⟨(R u6 Z648 6),(R (R Z1798 u67 67) u115 115),Z2792,Z4136⟩,⟨(R (R Z947 u67 67) u115 115),(R u48 Z2019 48),(R (R Z3179 u58 58) u64 64),(R (R Z947 u67 67) u115 115)⟩,⟨(R Z1292 u58 58),Z2264,Z3545,(R Z1292 u58 58)⟩⟩,⟨⟨Z457,Z1626,(R (R Z2565 u52 52) u58 58),Z4028⟩,⟨(R u7 Z691 7),Z1849,Z2869,(R u7 Z691 7)⟩,⟨(R u93 Z1035 93),(R u57 Z2078 57),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),(R u93 Z1035 93)⟩,⟨Z1386,Z2313,Z3642,Z1386⟩⟩,⟨⟨(R u91 Z510 91),Z1693,Z2687,Z4059⟩,⟨(R (R Z787 u72 72) u112 112),(R u6 Z1923 6),(R u57 Z2919 57),(R (R Z787 u72 72) u112 112)⟩,⟨Z1110,(R (R Z2141 u44 44) u58 58),Z3320,Z1110⟩,⟨(R u91 Z1408 91),(R u48 Z2342 48),Z3735,(R u91 Z1408 91)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1492,(R u48 Z2387 48),Z3833⟩,⟨(R (R Z601 u5 5) u29 29),(R Z1744 u66 66),(R u53 Z2755 53),Z4116⟩,⟨Z882,(R u71 Z1988 71),Z3097,Z882⟩,⟨Z1196,Z2214,Z3388,Z1196⟩⟩,⟨⟨(R u65 Z412 65),Z1522,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3877⟩,⟨(R u70 Z661 70),(R (R Z1825 u44 44) u52 52),Z2797,Z4149⟩,⟨Z979,(R u48 Z2028 48),(R Z3183 u58 58),Z979⟩,⟨Z1307,(R Z2271 u112 112),Z3568,Z1307⟩⟩,⟨⟨Z466,(R Z1638 u95 95),Z2577,Z4035⟩,⟨(R u71 Z714 71),(R u53 Z1860 53),(R Z2883 u64 64),(R u71 Z714 71)⟩,⟨(R u6 Z1073 6),(R u121 Z2096 121),(R u127 Z3291 127),(R u6 Z1073 6)⟩,⟨Z1390,(R Z2325 u125 125),Z3689,Z1390⟩⟩,⟨⟨Z527,Z1705,Z2691,Z4091⟩,⟨(R u65 Z824 65),(R u70 Z1938 70),(R u57 Z2923 57),(R u65 Z824 65)⟩,⟨(R u71 Z1139 71),Z2154,Z3331,(R u71 Z1139 71)⟩,⟨Z1413,Z2360,Z3759,Z1413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1419,Z2372,Z3778⟩,⟨Z556,Z1721,(R Z2696 u115 115),Z4098⟩,⟨(R Z840 u89 89),(R u70 Z1947 70),(R (R u57 Z2929 57) u58 58),(R Z840 u89 89)⟩,⟨(R u71 Z1155 71),Z2165,Z3351,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 Z311 71),(R Z1502 u29 29),(R u127 Z2424 127),Z3860⟩,⟨(R u93 Z625 93),(R (R Z1772 u3 3) u51 51),(R u53 Z2760 53),Z4123⟩,⟨(R Z894 u66 66),(R u71 Z2000 71),(R (R Z3102 u122 122) u123 123),(R Z894 u66 66)⟩,⟨(R Z1215 u72 72),Z2251,Z3437,(R Z1215 u72 72)⟩⟩,⟨⟨Z433,(R (R (R Z1560 u27 27) u29 29) u63 63),(R u57 (R u53 Z2506 53) 57),Z4016⟩,⟨(R u70 Z673 70),Z1836,Z2806,(R (R Z4156 u51 51) u115 115)⟩,⟨Z992,(R (R Z2062 u72 72) u112 112),(R (R Z3205 u122 122) u125 125),Z992⟩,⟨(R (R Z1320 u89 89) u122 122),Z2278,Z3615,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨Z481,(R u65 Z1670 65),(R Z2589 u122 122),Z4046⟩,⟨(R u71 Z730 71),Z1889,Z2902,(R u71 Z730 71)⟩,⟨(R u70 Z1091 70),(R u121 Z2106 121),(R u127 Z3299 127),(R u70 Z1091 70)⟩,⟨Z1395,(R u48 Z2330 48),Z3712,Z1395⟩⟩⟩,⟨⟨⟨Z161,(R u93 Z1462 93),(R Z2378 u112 112),Z3803⟩,⟨Z568,Z1730,(R u53 Z2721 53),Z4106⟩,⟨Z860,Z1952,Z3052,Z860⟩,⟨Z1178,(R Z2169 u122 122),Z3375,Z1178⟩⟩,⟨⟨Z368,(R u93 Z1510 93),(R u48 Z2437 48),Z3864⟩,⟨(R u6 Z638 6),Z1783,Z2766,Z4129⟩,⟨(R u91 Z926 91),Z2005,(R u57 (R u53 Z3122 53) 57),(R u91 Z926 91)⟩,⟨Z1275,Z2258,Z3512,Z1275⟩⟩,⟨⟨(R Z442 u2 2),(R Z1612 u64 64),Z2541,Z4022⟩,⟨(R u70 Z679 70),Z1846,(R u127 Z2841 127),(R u70 Z679 70)⟩,⟨Z1004,(R u57 Z2072 57),(R u127 Z3245 127),Z1004⟩,⟨(R (R (R u91 Z1373 91) u95 95) u123 123),Z2306,Z3632,(R (R (R u91 Z1373 91) u95 95) u123 123)⟩⟩,⟨⟨(R u91 Z503 91),(R u65 Z1684 65),Z2684,Z4053⟩,⟨Z751,(R u6 Z1918 6),Z2908,Z751⟩,⟨(R u70 Z1100 70),Z2117,Z3317,(R u70 Z1100 70)⟩,⟨(R u91 Z1405 91),Z2335,Z3718,(R u91 Z1405 91)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R u93 (R Z1479 u89 89) 93) u125 125),(R u48 Z2383 48),Z3829⟩,⟨Z578,(R Z1741 u66 66),(R u53 Z2725 53),Z4111⟩,⟨Z876,(R u7 Z1971 7),(R (R (R Z3076 u44 44) u52 52) u58 58),Z876⟩,⟨Z1191,(R Z2194 u44 44),Z3382,Z1191⟩⟩,⟨⟨(R u65 Z399 65),(R u93 Z1514 93),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3874⟩,⟨(R u6 Z650 6),Z1799,Z2793,Z4137⟩,⟨Z951,(R u48 Z2022 48),(R (R Z3180 u58 58) u64 64),Z951⟩,⟨(R Z1293 u58 58),Z2265,Z3546,(R Z1293 u58 58)⟩⟩,⟨⟨Z459,(R Z1634 u95 95),Z2570,Z4029⟩,⟨(R u7 Z694 7),Z1850,Z2875,(R u7 Z694 7)⟩,⟨(R u93 Z1041 93),(R u57 Z2081 57),(R u127 (R (R Z3261 u95 95) u125 125) 127),(R u93 Z1041 93)⟩,⟨Z1387,Z2315,Z3645,Z1387⟩⟩,⟨⟨(R u91 Z516 91),Z1698,Z2688,Z4060⟩,⟨(R (R Z789 u72 72) u112 112),(R u6 Z1924 6),(R u57 Z2920 57),(R (R Z789 u72 72) u112 112)⟩,⟨(R u7 Z1120 7),(R (R Z2143 u44 44) u58 58),Z3321,(R u7 Z1120 7)⟩,⟨(R u91 Z1409 91),(R u48 Z2343 48),Z3739,(R u91 Z1409 91)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1493,(R u48 Z2389 48),Z3835⟩,⟨(R u93 Z616 93),(R Z1745 u66 66),(R u53 Z2756 53),(R (R Z4117 u51 51) u115 115)⟩,⟨Z884,(R u71 Z1991 71),Z3098,Z884⟩,⟨Z1198,(R Z2217 u123 123),Z3412,Z1198⟩⟩,⟨⟨(R Z417 u89 89),Z1523,Z2488,Z3878⟩,⟨(R u70 Z664 70),Z1826,(R Z2800 u117 117),Z4150⟩,⟨Z981,(R Z2034 u8 8),(R (R Z3184 u58 58) u64 64),Z981⟩,⟨(R Z1316 u89 89),(R Z2272 u112 112),Z3569,(R Z1316 u89 89)⟩⟩,⟨⟨(R Z468 u66 66),Z1640,Z2579,Z4041⟩,⟨(R u71 Z717 71),(R u53 Z1869 53),(R (R Z2884 u52 52) u64 64),(R u71 Z717 71)⟩,⟨(R u6 Z1074 6),(R u121 Z2098 121),(R u127 Z3292 127),(R u6 Z1074 6)⟩,⟨Z1391,(R Z2326 u125 125),Z3696,Z1391⟩⟩,⟨⟨Z528,Z1707,Z2692,Z4092⟩,⟨(R u65 Z828 65),(R u70 Z1940 70),(R u57 Z2924 57),(R u65 Z828 65)⟩,⟨(R u71 Z1142 71),Z2156,Z3333,(R u71 Z1142 71)⟩,⟨Z1414,Z2361,Z3760,Z1414⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1420,Z2374,Z3780⟩,⟨Z557,Z1724,(R Z2697 u115 115),Z4099⟩,⟨Z845,(R u70 Z1949 70),(R u121 Z2942 121),Z845⟩,⟨(R Z1158 u95 95),(R Z2166 u122 122),Z3352,(R Z1158 u95 95)⟩⟩,⟨⟨(R u71 Z312 71),(R Z1506 u29 29),(R u127 Z2425 127),Z3861⟩,⟨(R Z628 u69 69),Z1773,(R u53 Z2762 53),Z4125⟩,⟨(R Z897 u66 66),(R u71 Z2002 71),(R Z3103 u123 123),(R Z897 u66 66)⟩,⟨(R u57 Z1225 57),Z2252,Z3439,(R u57 Z1225 57)⟩⟩,⟨⟨Z434,Z1587,(R u121 Z2522 121),Z4019⟩,⟨(R u70 Z674 70),Z1837,(R u53 Z2809 53),Z4162⟩,⟨Z998,Z2064,(R (R Z3206 u122 122) u125 125),Z998⟩,⟨(R u91 Z1356 91),Z2297,Z3616,(R u91 Z1356 91)⟩⟩,⟨⟨Z487,(R u65 Z1673 65),(R Z2591 u122 122),Z4050⟩,⟨(R Z735 u95 95),(R (R Z1901 u69 69) u117 117),Z2903,(R Z735 u95 95)⟩,⟨(R u70 Z1093 70),(R u121 Z2107 121),Z3301,(R u70 Z1093 70)⟩,⟨(R u91 Z1402 91),(R u48 Z2331 48),Z3713,(R u91 Z1402 91)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R u93 (R Z1476 u89 89) 93) u95 95) u125 125),(R Z2379 u112 112),Z3823⟩,⟨Z569,Z1731,(R u53 Z2722 53),(R (R Z4107 u51 51) u115 115)⟩,⟨Z863,Z1958,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),Z863⟩,⟨Z1181,Z2170,Z3376,Z1181⟩⟩,⟨⟨(R u1 Z373 1),(R u93 Z1511 93),(R u48 Z2444 48),Z3866⟩,⟨(R u6 Z644 6),(R (R Z1795 u67 67) u115 115),Z2790,Z4130⟩,⟨(R u91 Z929 91),Z2011,Z3158,(R u91 Z929 91)⟩,⟨Z1286,Z2259,Z3517,Z1286⟩⟩,⟨⟨Z451,(R Z1613 u64 64),(R (R Z2562 u52 52) u58 58),Z4025⟩,⟨Z686,Z1847,(R (R Z2855 u115 115) u117 117),Z686⟩,⟨(R (R Z1025 u5 5) u29 29),(R u57 Z2074 57),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R (R Z1025 u5 5) u29 29)⟩,⟨(R (R (R u91 (R Z1374 u89 89) 91) u95 95) u123 123),Z2309,Z3635,(R (R (R u91 (R Z1374 u89 89) 91) u95 95) u123 123)⟩⟩,⟨⟨(R u91 Z506 91),(R u65 Z1685 65),Z2685,Z4056⟩,⟨(R u48 Z755 48),(R u6 Z1920 6),Z2909,(R u48 Z755 48)⟩,⟨(R u70 Z1102 70),(R (R Z2138 u44 44) u58 58),Z3318,(R u70 Z1102 70)⟩,⟨(R u91 Z1406 91),(R u48 Z2340 48),Z3719,(R u91 Z1406 91)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R u93 (R Z1480 u89 89) 93) u95 95) u125 125),(R u48 Z2384 48),Z3830⟩,⟨Z579,(R Z1742 u66 66),Z2753,Z4113⟩,⟨Z878,(R u7 Z1974 7),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z878⟩,⟨Z1193,Z2203,Z3384,Z1193⟩⟩,⟨⟨(R u65 Z405 65),(R u93 Z1516 93),(R (R u48 Z2459 48) u64 64),Z3875⟩,⟨(R u6 Z651 6),Z1800,Z2794,Z4138⟩,⟨(R Z973 u52 52),Z2023,(R (R Z3181 u58 58) u64 64),(R Z973 u52 52)⟩,⟨(R Z1295 u58 58),Z2269,Z3564,(R Z1295 u58 58)⟩⟩,⟨⟨Z460,(R Z1636 u95 95),Z2571,Z4030⟩,⟨(R u7 Z703 7),Z1851,(R (R Z2880 u52 52) u64 64),(R u7 Z703 7)⟩,⟨(R (R Z1053 u69 69) u117 117),(R u57 Z2083 57),(R u127 (R (R Z3262 u95 95) u123 123) 127),(R (R Z1053 u69 69) u117 117)⟩,⟨Z1388,Z2317,Z3654,Z1388⟩⟩,⟨⟨(R u91 Z519 91),Z1701,Z2689,Z4061⟩,⟨Z792,(R u6 Z1925 6),(R u57 Z2921 57),Z792⟩,⟨(R u7 Z1127 7),Z2148,Z3324,(R u7 Z1127 7)⟩,⟨(R u91 Z1410 91),(R u48 Z2345 48),Z3756,(R u91 Z1410 91)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1494,(R u127 Z2420 127),Z3854⟩,⟨(R u93 Z618 93),Z1746,(R u53 Z2757 53),Z4119⟩,⟨Z886,(R u71 Z1993 71),(R (R Z3099 u122 122) u123 123),Z886⟩,⟨Z1200,(R Z2219 u123 123),Z3422,Z1200⟩⟩,⟨⟨Z421,Z1525,(R u57 (R u53 Z2493 53) 57),Z3879⟩,⟨(R u70 Z667 70),Z1827,(R Z2801 u117 117),Z4151⟩,⟨Z986,Z2049,Z3198,Z986⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z2274 u112 112),Z3602,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨(R Z469 u66 66),(R u1 Z1644 1),Z2583,(R (R Z4042 u51 51) u115 115)⟩,⟨(R u71 Z721 71),(R Z1874 u5 5),(R (R Z2885 u52 52) u64 64),(R u71 Z721 71)⟩,⟨(R u6 Z1077 6),(R u121 Z2100 121),(R u127 Z3294 127),(R u6 Z1077 6)⟩,⟨Z1392,(R Z2327 u125 125),Z3707,Z1392⟩⟩,⟨⟨(R Z550 u44 44),Z1710,Z2693,Z4093⟩,⟨(R u65 Z830 65),(R u70 Z1941 70),(R u57 Z2926 57),(R u65 Z830 65)⟩,⟨(R u71 Z1146 71),Z2158,Z3335,(R u71 Z1146 71)⟩,⟨Z1415,Z2362,Z3762,Z1415⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223612 ok2223612)
