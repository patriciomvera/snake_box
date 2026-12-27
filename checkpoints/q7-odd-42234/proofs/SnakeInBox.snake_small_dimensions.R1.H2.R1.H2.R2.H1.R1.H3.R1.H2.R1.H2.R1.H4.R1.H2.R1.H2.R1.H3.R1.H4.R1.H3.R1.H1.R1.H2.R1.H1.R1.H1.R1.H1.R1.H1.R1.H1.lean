import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1835048 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 3277079) (lf 141841429446674) (lf 141841429446674)) (lf 129204227498147) (lf 14161600707) (lf 122610245099679)) (node (node (lf 47832446984211) (lf 3211591) (lf 47832446984211) (lf 47832446984211)) (lf 3691421747) (lf 14027432139) (lf 1908841)) (node (node (lf 6241624093) (lf 3539315) (lf 6241624093) (lf 6241624093)) (lf 106115288719513) (lf 51132995624981) (lf 140203773485263)) (node (node (lf 29140078370853) (lf 116560715481146) (lf 29140078370853) (lf 29140078370853)) (lf 35738356211759) (lf 122610379350171) (lf 1900728))) (node (node (node (lf 148439304618014) (lf 3277089) (lf 148439304618014) (lf 148439304618014)) (lf 11879686315) (lf 6912794691) (lf 106390194929471084095537184)) (node (node (lf 963870386419851410) (lf 3473749) (lf 963870386419851410) (lf 963870386419851410)) (lf 6863008549520194945170) (lf 5302214727) (lf 61030076801067)) (node (node (lf 6375596055) (lf 102264782405656) (lf 6375596055) (lf 6375596055)) (lf 1531963) (lf 52232641372183) (lf 111225898279995991999184944)) (node (node (lf 56628003282983) (lf 131954281152576) (lf 56628003282983) (lf 56628003282983)) (lf 106115691372703) (lf 51133398294605) (lf 2089087))) (node (node (node (lf 14161207443) (lf 3260715) (lf 14161207443) (lf 14161207443)) (lf 7449468967) (lf 7047012421) (lf 6913024067)) (node (node (lf 119307280490633) (lf 3375457) (lf 119307280490633) (lf 119307280490633)) (lf 846776247694688404) (lf 7583965263) (lf 62129722712109)) (node (node (lf 53330676293663) (lf 117659019165736) (lf 53330676293663) (lf 53330676293663)) (lf 846779546229620890) (lf 972895731106496662) (lf 1085498367919390896)) (node (node (lf 1035923583082487970) (lf 139652339056726) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 9371806279240076607646) (lf 14832804045) (lf 70926084087873))) (node (node (node (lf 117108525670547) (lf 3522871) (lf 117108525670547) (lf 117108525670547)) (lf 62126769446959) (lf 129206509461699) (lf 108203214782563847118798918)) (node (node (lf 10404368998033204142098) (lf 3441003) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1515577) (lf 6107619411) (lf 62129856897103)) (node (node (lf 2617548835) (lf 126455917625396) (lf 2617548835) (lf 2617548835)) (lf 12685107381) (lf 119311441764505) (lf 811059)) (node (node (lf 128104984289417) (lf 128658296356966) (lf 128104984289417) (lf 128104984289417)) (lf 869299194305118368) (lf 69825364451407) (lf 3244301)))) (node (node (node (node (lf 13020446866) (lf 3424537) (lf 13020446866) (lf 13020446866)) (lf 129205167055019) (lf 8338874188302428700867) (lf 140202699579551)) (node (node (lf 10256777044239291965458) (lf 3408201) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 3959873587) (lf 14027432133) (lf 7584161833)) (node (node (lf 14832345243) (lf 3219847) (lf 14832345243) (lf 14832345243)) (lf 12416639129) (lf 102762974708232082422267924) (lf 9372026984762366017742)) (node (node (lf 99517145063587) (lf 1523770) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956063) (lf 122610245066907) (lf 8523833451))) (node (node (node (lf 13825851550) (lf 3211559) (lf 13825851550) (lf 13825851550)) (lf 11879686309) (lf 47834057990211) (lf 123710025179345)) (node (node (lf 84628054144109948558278664) (lf 3408215) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 93091568025198314593337380) (lf 14027448523) (lf 109412288176133265261412394)) (node (node (lf 12819112095) (lf 119856968712216) (lf 12819112095) (lf 12819112095)) (lf 94905178115550791936065562) (lf 103367511432038939215052822) (lf 111225898279994892218925104)) (node (node (lf 10847144907794660253730) (lf 123159530176596) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 105015911309487) (lf 12839366271999406604316) (lf 115457138711704186634616894))) (node (node (node (lf 1220629) (lf 3244337) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 12101532535098593296392) (lf 13060772241828601151522)) (node (node (lf 7969714099905612644488) (lf 3490145) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 93696104730989123407855638) (lf 62128917192781) (lf 132507057873069)) (node (node (lf 53330676293657) (lf 126455112319016) (lf 53330676293657) (lf 53330676293657)) (lf 35738222026797) (lf 53332287348821) (lf 1007733)) (node (node (lf 26940786663461) (lf 128657491050586) (lf 26940786663461) (lf 26940786663461)) (lf 96718788228421268288241712) (lf 53332690034775) (lf 3219847))) (node (node (node (lf 117110136316053) (lf 3522875) (lf 117110136316053) (lf 117110136316053)) (lf 62126769446953) (lf 1053955576194228418) (lf 128108608643271)) (node (node (lf 120409073868947) (lf 3375473) (lf 120409073868947) (lf 120409073868947)) (lf 35737953558569) (lf 6107586579) (lf 69826438291535)) (node (node (lf 11208532131) (lf 102266795671606) (lf 11208532131) (lf 11208532131)) (lf 106115557138589) (lf 14564368537) (lf 1859763)) (node (node (lf 8560118005452542083208) (lf 139653681234026) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1597507) (lf 105784551419033653416149022) (lf 3162383)))) (node (node (node (node (lf 1245321) (lf 3195163) (lf 1245321) (lf 1245321)) (lf 1053944579064430763) (lf 1459212463857246274) (lf 9371954918371161129118)) (node (node (lf 118208171548823) (lf 3195211) (lf 118208171548823) (lf 118208171548823)) (lf 12550840499) (lf 15906480325) (lf 16175145129)) (node (node (lf 12684861589) (lf 3408255) (lf 12684861589) (lf 12684861589)) (lf 101716973658265) (lf 121510599237781) (lf 9372026984762097385646)) (node (node (lf 98967322140834) (lf 139650460008506) (lf 98967322140834) (lf 98967322140834)) (lf 69823216705567) (lf 999920078253867162) (lf 8255266875))) (node (node (node (lf 5570224147) (lf 3408169) (lf 5570224147) (lf 5570224147)) (lf 15906218149) (lf 118211393151171) (lf 123709890961569)) (node (node (lf 84628054252200188107194376) (lf 3539287) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 103916265447603) (lf 13893198023) (lf 129207851638955)) (node (node (lf 14966579355) (lf 128653061865496) (lf 14966579355) (lf 14966579355)) (lf 103916399648923) (lf 122610110881943) (lf 132507192074449)) (node (node (lf 100617059377319) (lf 131955623329876) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866527) (lf 121510733455517) (lf 140203773386943))) (node (node (node (lf 29139004497941) (lf 3473717) (lf 29139004497941) (lf 29139004497941)) (lf 12819226795) (lf 50033081278531) (lf 15772442819)) (node (node (lf 7969822190145161560200) (lf 3359079) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015777091735) (lf 131955422773452) (lf 16175177901)) (node (node (lf 123708011454623) (lf 100067638165556) (lf 123708011454623) (lf 123708011454623)) (lf 35738221977645) (lf 53332287348761) (lf 1007735)) (node (node (lf 89464347826477860678582280) (lf 126458870415456) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691421873) (lf 53332690001999) (lf 3416479))) (node (node (node (lf 954862087519248530) (lf 3408193) (lf 954862087519248530) (lf 954862087519248530)) (lf 106114751766697) (lf 5436448843) (lf 128108608413863)) (node (node (lf 1286173) (lf 3482023) (lf 1286173) (lf 1286173)) (lf 35737953542169) (lf 14295916691) (lf 140203907735783)) (node (node (lf 12013854883) (lf 119858981978166) (lf 12013854883) (lf 12013854883)) (lf 12685058221) (lf 52233044189259) (lf 8523800679)) (node (lf 58827831877675) (lf 5033746499) (lf 123710025195679) (lf 3293455)))) (node (node (node (node (lf 1679517) (lf 3440927) (lf 1679517) (lf 1679517)) (lf 3288703013) (lf 14228750533) (lf 53332555800609)) (node (node (lf 118209782210711) (lf 3539279) (lf 118209782210711) (lf 118209782210711)) (lf 12282388643) (lf 5436465227) (lf 61030211084363)) (node (node (lf 2214846491) (lf 3539327) (lf 2214846491) (lf 2214846491)) (lf 12953526441) (lf 990909030104334484) (lf 62129856946225)) (node (node (lf 25841275035683) (lf 123158187999296) (lf 25841275035683) (lf 25841275035683)) (lf 106115691405487) (lf 1810525) (lf 1933500))) (node (node (node (lf 12013707411) (lf 3522857) (lf 12013707411) (lf 12013707411)) (lf 3288719403) (lf 117661570228418) (lf 1013431976446263456)) (node (node (lf 119307280507017) (lf 3490139) (lf 119307280507017) (lf 119307280507017)) (lf 103915996881045) (lf 16040714439) (lf 1062978719843958954)) (node (node (lf 8191210140627843104918) (lf 100066832859176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 102816351084699) (lf 118211661586583) (lf 132507057660081)) (node (node (lf 127005338427555) (lf 1753174) (lf 127005338427555) (lf 127005338427555)) (lf 9371810785588751548590) (lf 15101305045) (lf 140203706269886))) (node (node (node (lf 10182836931263069331474) (lf 3408183) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 16040583343) (lf 120410416455883) (lf 57731273482279)) (node (node (lf 50031738724379) (lf 3506535) (lf 50031738724379) (lf 50031738724379)) (lf 855785096552530070) (lf 5839167571) (lf 69826572574827)) (node (node (lf 1008894837821505688) (lf 117659824472116) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 106115557187741) (lf 5973385241) (lf 1007715)) (node (node (lf 128105521160359) (lf 1884262) (lf 128105521160359) (lf 128105521160359)) (lf 106115691323553) (lf 69825498701855) (lf 3383707))) (node (node (node (lf 47830433718291) (lf 3522881) (lf 47830433718291) (lf 47830433718291)) (lf 1080961229026328744) (lf 6241787981) (lf 1071984270166999206)) (node (node (lf 2214830101) (lf 3391859) (lf 2214830101) (lf 2214830101)) (lf 101717107974313) (lf 14698569923) (lf 140203907735727)) (node (node (lf 8338730055520019054755) (lf 128655075131446) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356244535) (lf 104576584825608357357961290) (lf 7986798647)) (node (lf 96218878664867) (lf 13356277955) (lf 140202833862863) (lf 3293461))))) (node (node (node (node (node (lf 1335443) (lf 3326231) (lf 1335443) (lf 1335443)) (lf 129205167038635) (lf 15235342531) (lf 140202699612367)) (node (node (lf 47832447049751) (lf 3227975) (lf 47832447049751) (lf 47832447049751)) (lf 3959857203) (lf 13758980293) (lf 7584161895)) (node (node (lf 10805813403) (lf 3252619) (lf 10805813403) (lf 10805813403)) (lf 12953526455) (lf 102762974726248130400632900) (lf 140203773485231)) (node (node (lf 1315075283132653602) (lf 117660227125306) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 35738356211743) (lf 121510733439179) (lf 1769656))) (node (node (node (lf 1433759) (lf 3178789) (lf 1433759) (lf 1433759)) (lf 11611234469) (lf 5839118407) (lf 106390194929471083827036192)) (node (node (lf 1253401) (lf 3490133) (lf 1253401) (lf 1253401)) (lf 1482805) (lf 7449731147) (lf 109412288176133265261609034)) (node (node (lf 86441664369572614550798358) (lf 105563317338136) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 34638710399003) (lf 103367511432038939215151174) (lf 111225344864161882050265136)) (node (node (lf 56628540153895) (lf 139650862661696) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117047) (lf 51133398294557) (lf 69826438225983))) (node (node (node (lf 12013756563) (lf 3309867) (lf 12013756563) (lf 12013756563)) (lf 7449600047) (lf 4765294601) (lf 6913024035)) (node (node (lf 119309428007061) (lf 3408225) (lf 119309428007061) (lf 119309428007061)) (lf 846777897163456660) (lf 62128917192783) (lf 1639370194860736556)) (node (node (lf 35736342732825) (lf 119858042454056) (lf 35736342732825) (lf 35736342732825)) (lf 855786745484361882) (lf 999917878962077846) (lf 1085498367650955440)) (node (node (lf 1035927981531660455) (lf 123159932829786) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1581121) (lf 14832803997) (lf 3162371))) (node (node (node (lf 117110136283283) (lf 3359035) (lf 117110136283283) (lf 117110136283283)) (lf 35737416605737) (lf 129207314800843) (lf 108203214782563847118798886)) (node (node (lf 102814874558611) (lf 3457387) (lf 102814874558611) (lf 102814874558611)) (lf 35737953558581) (lf 5839151171) (lf 69826572574799)) (node (node (lf 2886000675) (lf 128654940913716) (lf 2886000675) (lf 2886000675)) (lf 12685107373) (lf 15101272279) (lf 679987)) (node (node (lf 6789194545579406164104) (lf 131956831289446) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 869299194305052832) (lf 69825364451359) (lf 3260685)))) (node (node (node (node (lf 1122313) (lf 3490073) (lf 1122313) (lf 1122313)) (lf 129205167022243) (lf 1613893) (lf 9371954918371161194702)) (node (node (lf 100615582834835) (lf 3424585) (lf 100615582834835) (lf 100615582834835)) (lf 3691405347) (lf 14832771277) (lf 16175145191)) (node (node (lf 10805813397) (lf 3416479) (lf 10805813397) (lf 10805813397)) (lf 106115288703145) (lf 102762974726248130400518164) (lf 9372026984762366017710)) (node (node (lf 99517413499043) (lf 126456320278586) (lf 99517413499043) (lf 99517413499043)) (lf 34638576148511) (lf 122610245001371) (lf 8523833435))) (node (node (node (lf 1204243) (lf 3227943) (lf 1204243) (lf 1204243)) (lf 12685025453) (lf 56630687883331) (lf 123710025179297)) (node (node (lf 84628054252200188107210772) (lf 3424599) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 93091568025198314593337364) (lf 14027448519) (lf 131407546245323)) (node (node (lf 14966595743) (lf 123155503644696) (lf 14966595743) (lf 14966595743)) (lf 94905178124557991190806554) (lf 122610110882003) (lf 132507192107241)) (node (node (lf 96218610196643) (lf 1736788) (lf 96218610196643) (lf 96218610196643)) (lf 105015911309471) (lf 15101305051) (lf 115457138711704186097745982))) (node (node (node (lf 29138736029715) (lf 3375413) (lf 29138736029715) (lf 29138736029715)) (lf 12819243183) (lf 12101532535098593280008) (lf 15772475619)) (node (node (lf 7969822190145161576596) (lf 3514795) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 93696104703966975552176150) (lf 7584096337) (lf 15906726093)) (node (node (lf 10625612834976808796184) (lf 128654135607336) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 35738222026781) (lf 5973401685) (lf 958563)) (node (node (lf 26940786663433) (lf 131956025983066) (lf 26940786663433) (lf 26940786663433)) (lf 96718788228421268288241696) (lf 53332690034767) (lf 3227907))) (node (node (node (lf 117110136348821) (lf 3244351) (lf 117110136348821) (lf 117110136348821)) (lf 11215908654132681343016) (lf 1053962173398221003) (lf 128108608643239)) (node (node (lf 837756402579759250) (lf 3408241) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953558553) (lf 14430150867) (lf 140203907735787)) (node (node (lf 11476967587) (lf 105565330604086) (lf 11476967587) (lf 11476967587)) (lf 12953559221) (lf 15101272217) (lf 1728691)) (node (node (lf 8560118009301034123400) (lf 139654083887216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4765294659) (lf 123710025195735) (lf 3211535)))) (node (node (node (node (lf 1376393) (lf 3244315) (lf 1376393) (lf 1376393)) (lf 1417261) (lf 117111747289283) (lf 9371954918370892693662)) (node (node (lf 118209782161559) (lf 3244363) (lf 118209782161559) (lf 118209782161559)) (lf 12148170915) (lf 15906611405) (lf 131957033582760)) (node (node (lf 14832345237) (lf 3441023) (lf 14832345237) (lf 14832345237)) (lf 12416622761) (lf 990910679573217476) (lf 9372022478413690945710)) (node (node (lf 98967590576290) (lf 116561118134336) (lf 98967590576290) (lf 98967590576290)) (lf 69823216672799) (lf 999920078253801626) (lf 8255135803))) (node (node (node (lf 82814444134824463330082835) (lf 3424553) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 15906349229) (lf 127007486173379) (lf 1013431976714764496)) (node (node (lf 101715094462613) (lf 3359067) (lf 101715094462613) (lf 101715094462613)) (lf 101716973740181) (lf 14966972619) (lf 1071986469458690250)) (node (node (lf 12819095703) (lf 131951596797976) (lf 12819095703) (lf 12819095703)) (lf 103916399583387) (lf 119311441649815) (lf 132507192074417)) (node (node (lf 127005338443943) (lf 139652204838996) (lf 127005338443943) (lf 127005338443943)) (lf 140200551833775) (lf 14832853197) (lf 17114710238))) (node (node (node (lf 46731190542357) (lf 3506485) (lf 46731190542357) (lf 46731190542357)) (lf 16040452267) (lf 58829979639883) (lf 15772442787)) (node (node (lf 1269787) (lf 3408231) (lf 1269787) (lf 1269787)) (lf 100617327796375) (lf 131956429430990) (lf 1080994218401956012)) (node (node (lf 106113677893785) (lf 102266661453876) (lf 106113677893785) (lf 106113677893785)) (lf 35738221977629) (lf 5973401625) (lf 974947)) (node (node (lf 89464347826477860678565896) (lf 128657893703776) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691421857) (lf 69825498701911) (lf 3482023))) (node (node (node (lf 954862087519273109) (lf 3440961) (lf 954862087519273109) (lf 954862087519273109)) (lf 132503030833321) (lf 5167996997) (lf 131407143526599)) (node (node (lf 2214830107) (lf 3506545) (lf 2214830107) (lf 2214830107)) (lf 31339638497305) (lf 14698602707) (lf 132507192058063)) (node (node (lf 15235080355) (lf 123157516910646) (lf 15235080355) (lf 15235080355)) (lf 12685058205) (lf 52233044189211) (lf 8523800663)) (node (lf 58827831894059) (lf 6644359235) (lf 123710025162959) (lf 3326223)))) (node (node (node (node (lf 1679533) (lf 3522847) (lf 1679533) (lf 1679533)) (lf 7315267629) (lf 1630279) (lf 53332555735073)) (node (node (lf 819742003801809042) (lf 3375445) (lf 819742003801809042) (lf 819742003801809042)) (lf 12282388627) (lf 5436465223) (lf 61030211084331)) (node (node (lf 2214846487) (lf 92369177608216) (lf 2214846487) (lf 2214846487)) (lf 12953526425) (lf 990910679573102740) (lf 62129722695729)) (node (node (lf 30239321546787) (lf 1572928) (lf 30239321546787) (lf 30239321546787)) (lf 106115691405471) (lf 53332555817045) (lf 1802428))) (node (node (node (lf 14161191059) (lf 3162411) (lf 14161191059) (lf 14161191059)) (lf 3288719399) (lf 126457663250626) (lf 1013430876934635680)) (node (node (lf 119309428007063) (lf 3195229) (lf 119309428007063) (lf 119309428007063)) (lf 846777897163571364) (lf 16040845519) (lf 1071985919098699946)) (node (node (lf 1318945) (lf 102265856147496) (lf 1318945) (lf 1318945)) (lf 855787295844221098) (lf 122609976533143) (lf 132506789224625)) (node (node (lf 127005875298467) (lf 126458199326806) (lf 127005875298467) (lf 127005875298467)) (lf 9371810785588751548574) (lf 123709890928797) (lf 70927023743073))) (node (node (node (lf 10182981046451145187346) (lf 3424567) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1450033) (lf 120410282221763) (lf 61029808365607)) (node (node (lf 50031738740763) (lf 3539303) (lf 50031738740763) (lf 50031738740763)) (lf 828762948696850582) (lf 6107603027) (lf 62129856929871)) (node (node (lf 1008911880453079196) (lf 119858847760436) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 12953559227) (lf 6510288921) (lf 1007699)) (node (node (lf 128104447402121) (lf 1917034) (lf 128104447402121) (lf 128104447402121)) (lf 106115557171377) (lf 52232909938767) (lf 3227913))) (node (node (node (lf 30238650343447) (lf 3547567) (lf 30238650343447) (lf 30238650343447)) (lf 1080969475564880044) (lf 6241755205) (lf 1044962122311188646)) (node (node (lf 4093911069) (lf 3424627) (lf 4093911069) (lf 4093911069)) (lf 101717107974297) (lf 14698569875) (lf 140203773485287)) (node (node (lf 1351717) (lf 131953610063926) (lf 1351717) (lf 1351717)) (lf 35738356244527) (lf 104576584825608357357961242) (lf 7986667575)) (node (lf 102816082665643) (lf 13624713411) (lf 140202833862815) (lf 3162391))))) (node (node (node (node (node (lf 1597587) (lf 3375385) (lf 1597587) (lf 1597587)) (lf 102816082649251) (lf 14161633475) (lf 140202699612319)) (node (node (lf 10256632915856673923090) (lf 3342663) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3557187619) (lf 14832738507) (lf 62129454243881)) (node (node (lf 10537361557) (lf 3449251) (lf 10537361557) (lf 10537361557)) (lf 101717107875993) (lf 102762089264516544363790356) (lf 140203773452495)) (node (node (lf 1315079681447600162) (lf 119859250413626) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 69823350956087) (lf 121510733439131) (lf 15571026104))) (node (node (node (lf 1695903) (lf 3195173) (lf 1695903) (lf 1695903)) (lf 12684992683) (lf 6912860231) (lf 106390194929469984315408416)) (node (node (lf 18143619768341) (lf 3539285) (lf 18143619768341) (lf 18143619768341)) (lf 64325524299813) (lf 6375989319) (lf 109412288176133265261609002)) (node (node (lf 10805829787) (lf 116558433779736) (lf 10805829787) (lf 10805829787)) (lf 94905178124558541550665770) (lf 103367511432038939215151126) (lf 111225898279995991998988336)) (node (node (lf 56628540137507) (lf 117661971955796) (lf 56628540137507) (lf 56628540137507)) (lf 140200686117039) (lf 53332555767885) (lf 115457138711704186634747998))) (node (node (node (lf 14161240211) (lf 3522861) (lf 14161240211) (lf 14161240211)) (lf 91277957943850287122169894) (lf 12101532535098593296452) (lf 7181459523)) (node (node (lf 119307817394313) (lf 3440993) (lf 119307817394313) (lf 119307817394313)) (lf 1499191) (lf 6510223437) (lf 16175177963)) (node (node (lf 53328528777241) (lf 123156577386536) (lf 53328528777241) (lf 53328528777241)) (lf 1548349) (lf 999917328870719638) (lf 1085497268139327664)) (node (node (lf 1035927981531652258) (lf 1785946) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 35738222010401) (lf 8265136760400524181660) (lf 3187075))) (node (node (node (lf 99516339658901) (lf 3391803) (lf 99516339658901) (lf 99516339658901)) (lf 62125695672361) (lf 129207314768067) (lf 108203214755541699262988326)) (node (node (lf 120409073885339) (lf 3309933) (lf 120409073885339) (lf 120409073885339)) (lf 31339772813353) (lf 5839151123) (lf 69826572574767)) (node (node (lf 6644097059) (lf 131953475846196) (lf 6644097059) (lf 6644097059)) (lf 12685107357) (lf 14564384921) (lf 111830139851395718072385586)) (node (node (lf 8560118009301034123428) (lf 139653412798566) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 869299194036617376) (lf 69825364418639) (lf 3293453)))) (node (node (node (node (lf 2751668233) (lf 3522841) (lf 2751668233) (lf 2751668233)) (lf 837765199746654370) (lf 5704818755) (lf 8265145767599913156766)) (node (node (lf 118207768879251) (lf 3457353) (lf 118207768879251) (lf 118207768879251)) (lf 3959840787) (lf 15906513101) (lf 132506789404841)) (node (node (lf 12684894365) (lf 3359103) (lf 12684894365) (lf 12684894365)) (lf 106115288703129) (lf 121510599237843) (lf 8855513644349823500462)) (node (node (lf 99517413531813) (lf 128655343566906) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705591) (lf 120410684874907) (lf 8523833403))) (node (node (node (lf 1812111379) (lf 3309863) (lf 1812111379) (lf 1812111379)) (lf 15906250925) (lf 56630687948871) (lf 123710025113761)) (node (node (lf 84628054252196339615170568) (lf 3473751) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 93091568007182266614972436) (lf 14966989007) (lf 131407546245291)) (node (node (lf 10671579287) (lf 1245208) (lf 10671579287) (lf 10671579287)) (lf 105016045559963) (lf 119311441748167) (lf 132507192107217)) (node (node (lf 100616656707747) (lf 126458065109076) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866551) (lf 121510733455565) (lf 115457138711701987074490430))) (node (node (node (lf 46730922074131) (lf 3391797) (lf 46730922074131) (lf 46730922074131)) (lf 16040468655) (lf 1663051) (lf 15504007363)) (node (node (lf 7969822186296669536392) (lf 3539297) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107957911) (lf 132506252353743) (lf 15906726061)) (node (node (lf 106113677910169) (lf 131952670539816) (lf 106113677910169) (lf 106113677910169)) (lf 33539064504365) (lf 48934106603545) (lf 958547)) (node (node (lf 57727649128485) (lf 139652607492186) (lf 57727649128485) (lf 57727649128485)) (lf 96718788228421268019740704) (lf 69825498701915) (lf 3326211))) (node (node (node (lf 810733705035423890) (lf 3350935) (lf 810733705035423890) (lf 810733705035423890)) (lf 132503030849705) (lf 1053962173263995074) (lf 131407277777095)) (node (node (lf 981871590655615122) (lf 3441009) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772715033) (lf 14698586323) (lf 132507192090831)) (node (node (lf 15235063971) (lf 116560447045686) (lf 15235063971) (lf 15235063971)) (lf 12953559213) (lf 1008925627905638552) (lf 15168323762)) (node (lf 1400875) (lf 5033730115) (lf 123710025195727) (lf 3244303)))) (node (node (node (node (lf 147339658756124) (lf 3277083) (lf 147339658756124) (lf 147339658756124)) (lf 3288703019) (lf 13691822274) (lf 1843297)) (node (node (lf 118208171532435) (lf 3375437) (lf 118208171532435) (lf 118208171532435)) (lf 12148170899) (lf 8707854109071898132676) (lf 1925227)) (node (node (lf 14832607389) (lf 3473791) (lf 14832607389) (lf 14832607389)) (lf 12416622745) (lf 990910679573217428) (lf 1974385)) (node (node (lf 98967590600869) (lf 117660629778496) (lf 98967590600869) (lf 98967590600869)) (lf 96114251527134608856825886) (lf 990912328639266970) (lf 15906611389))) (node (node (node (lf 10134659219) (lf 3457321) (lf 10134659219) (lf 10134659219)) (lf 8707709976289488486564) (lf 127008023044291) (lf 1013431976714764448)) (node (node (lf 119307280507029) (lf 3391835) (lf 119307280507029) (lf 119307280507029)) (lf 103916265447573) (lf 16040714443) (lf 1071986469458690218)) (node (node (lf 14966579351) (lf 139648178307096) (lf 14966579351) (lf 14966579351)) (lf 105015911276715) (lf 122609976631495) (lf 132507057856721)) (node (node (lf 127005875314855) (lf 119861129461846) (lf 127005875314855) (lf 127005875314855)) (lf 140200551833759) (lf 14832853149) (lf 17114710206))) (node (node (node (lf 46732801155093) (lf 3522869) (lf 46732801155093) (lf 46732801155093)) (lf 12819226791) (lf 58829979607107) (lf 1053968771877191842)) (node (node (lf 50029859676187) (lf 3424615) (lf 50029859676187) (lf 50029859676187)) (lf 105015642742935) (lf 131956429430988) (lf 1957999)) (node (node (lf 123708011454617) (lf 105565196386356) (lf 123708011454617) (lf 123708011454617)) (lf 106115557187765) (lf 6510288981) (lf 974931)) (node (node (lf 128104447402149) (lf 131956428636256) (lf 128104447402149) (lf 128104447402149)) (lf 106115691389105) (lf 53332690001951) (lf 3514795))) (node (node (node (lf 1237015) (lf 3473729) (lf 1237015) (lf 1237015)) (lf 132504104607913) (lf 7315497035) (lf 131407143297191)) (node (node (lf 1946378261) (lf 3539313) (lf 1946378261) (lf 1946378261)) (lf 35737953443865) (lf 14430134467) (lf 132507192058031)) (node (node (lf 12013887651) (lf 1490998) (lf 12013887651) (lf 12013887651)) (lf 7084401006900703232156) (lf 51133398212635) (lf 8523800631)) (node (lf 58827831861283) (lf 6644392003) (lf 140202833862871) (lf 3490067)))) (node (node (node (node (lf 13691617436) (lf 3178785) (lf 13691617436) (lf 13691617436)) (lf 4094009381) (lf 5302181955) (lf 106390194929471084095537232)) (node (node (lf 963857191877664914) (lf 3391829) (lf 963857191877664914) (lf 963857191877664914)) (lf 12550824099) (lf 6376005711) (lf 59930565173323)) (node (node (lf 4228128799) (lf 98966247473176) (lf 4228128799) (lf 4228128799)) (lf 12416524441) (lf 1761367) (lf 62129454063665)) (node (node (lf 56627600613411) (lf 126456722931776) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117051) (lf 53332555817037) (lf 15839494332))) (node (node (node (lf 10403111059) (lf 3195179) (lf 10403111059) (lf 10403111059)) (lf 3154468903) (lf 126458200121538) (lf 1859683)) (node (node (lf 101715631349909) (lf 3277151) (lf 101715631349909) (lf 101715631349909)) (lf 846777897163571348) (lf 8781650092566125297862) (lf 1941613)) (node (node (lf 35736342749209) (lf 105564391079976) (lf 35736342749209) (lf 35736342749209)) (lf 855787295844221082) (lf 999917878962176198) (lf 1085498367919587536)) (node (node (lf 127005875364007) (lf 128657222615126) (lf 127005875364007) (lf 127005875364007)) (lf 9371810785588751483038) (lf 15101305037) (lf 70927023743041))) (node (node (node (lf 99516071190675) (lf 3473719) (lf 99516071190675) (lf 99516071190675)) (lf 35737416622121) (lf 129207314784459) (lf 56631493189671)) (node (node (lf 50031738707987) (lf 3359083) (lf 50031738707987) (lf 50031738707987)) (lf 855785096552431766) (lf 5704933443) (lf 62129856929839)) (node (node (lf 1008911880453062808) (lf 123157382692916) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 103916399665325) (lf 123709622509781) (lf 1007667)) (node (node (lf 128104984289445) (lf 1966192) (lf 128104984289445) (lf 128104984289445)) (lf 106115557171361) (lf 69825364451415) (lf 3178765))) (node (node (node (lf 47830836387863) (lf 3391811) (lf 47830836387863) (lf 47830836387863)) (lf 1080969475564880040) (lf 7315497029) (lf 1071984270166769830)) (node (node (lf 6241394717) (lf 3473779) (lf 6241394717) (lf 6241394717)) (lf 12416639157) (lf 8043744303020015894674) (lf 131407411994831)) (node (node (lf 29139809902627) (lf 139650191573046) (lf 29139809902627) (lf 29139809902627)) (lf 35738356244511) (lf 104576584825607806998102042) (lf 15638143161)) (node (lf 129204361732267) (lf 15235326147) (lf 122610245099727) (lf 3211543))))) (node (node (node (node (node (lf 1597603) (lf 3408153) (lf 1597603) (lf 1597603)) (lf 129204361715875) (lf 15235375299) (lf 140202699579599)) (node (node (lf 10256777031044749778962) (lf 3375433) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3557187603) (lf 15906480331) (lf 7047274537)) (node (node (lf 12684861595) (lf 3187075) (lf 12684861595) (lf 12684861595)) (lf 12416639145) (lf 102762974726248130400632852) (lf 140203773452463)) (node (node (lf 95119098552483) (lf 123157785346106) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956079) (lf 121510733373595) (lf 15571026104))) (node (node (node (lf 1695919) (lf 3162407) (lf 1695919) (lf 1695919)) (lf 15906218155) (lf 6912925767) (lf 123710025212121)) (node (node (lf 18143619768329) (lf 3359063) (lf 18143619768329) (lf 18143619768329)) (lf 93089501971846011145191444) (lf 100949364644900102929465414) (lf 109411845445267746617638954)) (node (node (lf 10805829783) (lf 117657945423896) (lf 10805829783) (lf 10805829783)) (lf 94905178124558541550665754) (lf 103367511405016791359471638) (lf 111225898279995991730552880)) (node (node (lf 56628540203047) (lf 119860995244116) (lf 56628540203047) (lf 56628540203047)) (lf 140200686117023) (lf 53332555767837) (lf 115457138711704186634747966))) (node (node (node (lf 7748434236364146507923) (lf 3522863) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702699) (lf 12101532535097922191368) (lf 7181459491)) (node (node (lf 6789122479188201341064) (lf 3473761) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 93696104730989123407855654) (lf 7583965261) (lf 132507057873101)) (node (node (lf 53330676293661) (lf 1376296) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026805) (lf 1777753) (lf 974965)) (node (node (lf 1384489) (lf 126458467762266) (lf 1384489) (lf 1384489)) (lf 96716463925156082222497824) (lf 1826911) (lf 3195139))) (node (node (node (lf 117108525703317) (lf 3440955) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446957) (lf 981897982156300482) (lf 108203214782563847118569510)) (node (node (lf 120409073901723) (lf 3285391) (lf 120409073901723) (lf 120409073901723)) (lf 31339772813337) (lf 6107586627) (lf 69826438324327)) (node (node (lf 6644129827) (lf 139650057355316) (lf 6644129827) (lf 6644129827)) (lf 106115557138605) (lf 15101272277) (lf 1859795)) (node (node (lf 8560081976655523119240) (lf 131957099724906) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 869298094524989600) (lf 69825364418591) (lf 3326221)))) (node (node (node (node (lf 145138219417609) (lf 3162395) (lf 145138219417609) (lf 145138219417609)) (lf 1053937981860438178) (lf 5704884293) (lf 9371954918371161194654)) (node (node (lf 100615985504407) (lf 3490121) (lf 100615985504407) (lf 100615985504407)) (lf 12282405043) (lf 14832738501) (lf 15638257833)) (node (node (lf 14832378013) (lf 3383707) (lf 14832378013) (lf 14832378013)) (lf 12953526453) (lf 119311307530389) (lf 9372026984762365821102)) (node (node (lf 94569275629730) (lf 131953878499386) (lf 94569275629730) (lf 94569275629730)) (lf 69823216705583) (lf 999920078253867210) (lf 8255266907))) (node (node (node (lf 1812127763) (lf 3375401) (lf 1812127763) (lf 1812127763)) (lf 12684992677) (lf 12027736550504854511682) (lf 123709890961617)) (node (node (lf 84628054252200188107210760) (lf 3490135) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 93091568025198314593222676) (lf 16040730831) (lf 130307900334251)) (node (node (lf 12819095707) (lf 126454038577176) (lf 12819095707) (lf 12819095707)) (lf 103916399648939) (lf 122610110881991) (lf 132507192107185)) (node (node (lf 127004935774371) (lf 128657088397396) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866543) (lf 14832853205) (lf 115457101795695841518534718))) (node (node (node (lf 46732801122323) (lf 3424565) (lf 46732801122323) (lf 46732801122323)) (lf 11745452199) (lf 58829979623499) (lf 15504007331)) (node (node (lf 7969822190145161576584) (lf 3342691) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015777091751) (lf 123159329751244) (lf 16175177933)) (node (node (lf 123705863954585) (lf 139649252048936) (lf 123705863954585) (lf 123705863954585)) (lf 33539064504349) (lf 6510288983) (lf 958515)) (node (node (lf 89464347826474012186542088) (lf 1835104) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 96718788228420168508112928) (lf 53332690034719) (lf 3350935))) (node (node (node (lf 954848893111279762) (lf 3375425) (lf 954848893111279762) (lf 954848893111279762)) (lf 132504104607919) (lf 1679437) (lf 131407277777063)) (node (node (lf 981886983818403986) (lf 3457393) (lf 981886983818403986) (lf 981886983818403986)) (lf 35737953542185) (lf 14295916739) (lf 132507192090799)) (node (node (lf 11476983971) (lf 117659958689846) (lf 11476983971) (lf 11476983971)) (lf 12953559197) (lf 1794139) (lf 7852433461)) (node (lf 32438613270563) (lf 6644342851) (lf 140202833862875) (lf 3260687)))) (node (node (node (node (lf 1417373) (lf 3408159) (lf 1417373) (lf 1417373)) (lf 3020251173) (lf 14228693186) (lf 70925010329633)) (node (node (lf 118209782145171) (lf 3391821) (lf 118209782145171) (lf 118209782145171)) (lf 12550856883) (lf 1695823) (lf 61030211084387)) (node (node (lf 1302559) (lf 3506559) (lf 1302559) (lf 1302559)) (lf 106115288604825) (lf 972894631594852500) (lf 70926084202605)) (node (node (lf 1368103) (lf 119859653066816) (lf 1368103) (lf 1368103)) (lf 106115691405495) (lf 999919527894007962) (lf 1933532))) (node (node (node (lf 10403094675) (lf 3506473) (lf 10403094675) (lf 10403094675)) (lf 1433647) (lf 127008023109831) (lf 1013431976714698912)) (node (node (lf 119307817394327) (lf 3440987) (lf 119307817394327) (lf 119307817394327)) (lf 101716973625493) (lf 14966972615) (lf 1071986469458493610)) (node (node (lf 14966841503) (lf 98967321215016) (lf 14966841503) (lf 14966841503)) (lf 105015911276699) (lf 122609976631447) (lf 132507057856689)) (node (node (lf 100617059360931) (lf 123159664394326) (lf 100617059360931) (lf 100617059360931)) (lf 7084410014100092207262) (lf 123709890928845) (lf 17114579134))) (node (node (node (lf 46732801187861) (lf 3359031) (lf 46732801187861) (lf 46732801187861)) (lf 16040452263) (lf 12175328513094859710530) (lf 1892455)) (node (node (lf 50029725442067) (lf 3457383) (lf 50029725442067) (lf 50029725442067)) (lf 855785096552530086) (lf 1728595) (lf 62129856929895)) (node (node (lf 864779649745649816) (lf 116560312827956) (lf 864779649745649816) (lf 864779649745649816)) (lf 106115557187757) (lf 53332287332377) (lf 974899)) (node (node (lf 128104984289447) (lf 139653010145376) (lf 128104984289447) (lf 128104984289447)) (lf 106115691389089) (lf 69825498701903) (lf 3547567))) (node (node (node (lf 30238247673875) (lf 3506497) (lf 30238247673875) (lf 30238247673875)) (lf 864788446912544936) (lf 5436448837) (lf 1071984270166999238)) (node (node (lf 6241361947) (lf 3359091) (lf 6241361947) (lf 6241361947)) (lf 106115288719541) (lf 14430134419) (lf 140203907735759)) (node (node (lf 15235113123) (lf 126456051843126) (lf 15235113123) (lf 15235113123)) (lf 1564735) (lf 52232909840411) (lf 7986798679)) (node (lf 10994736874783114616866) (lf 97322144410151951708749891) (lf 123710025162911) (lf 3178773)))) (node (node (node (node (lf 385055) (lf 3244321) (lf 385055) (lf 385055)) (lf 90673421238059478307651620) (lf 5839052867) (lf 106389051217826615441096736)) (node (node (lf 963870386419859607) (lf 3424597) (lf 963870386419859607) (lf 963870386419859607)) (lf 12550824083) (lf 7449747535) (lf 59930565173291)) (node (node (lf 2080595991) (lf 100065759117336) (lf 2080595991) (lf 2080595991)) (lf 7084382990303170461848) (lf 52232641470487) (lf 111225898279995991999184976)) (node (node (lf 30239724216359) (lf 128655746220096) (lf 30239724216359) (lf 30239724216359)) (lf 106115691372719) (lf 53332555816989) (lf 15839494332))) (node (node (node (lf 12013723795) (lf 3244331) (lf 12013723795) (lf 12013723795)) (lf 4228243495) (lf 5436399685) (lf 7181492323)) (node (node (lf 119307817394325) (lf 3318163) (lf 119307817394325) (lf 119307817394325)) (lf 828761849185206420) (lf 6510223439) (lf 62129722712141)) (node (node (lf 53328528793625) (lf 116559507521576) (lf 53328528793625) (lf 53328528793625)) (lf 855787295844155546) (lf 999917878962176150) (lf 1085498367919587504)) (node (node (lf 819750800968704162) (lf 131955757547606) (lf 819750800968704162) (lf 819750800968704162)) (lf 9371810785588483047582) (lf 15101304989) (lf 70927023611969))) (node (node (node (lf 117108257235091) (lf 3506487) (lf 117108257235091) (lf 117108257235091)) (lf 62125695688745) (lf 120410416439491) (lf 61029808136231)) (node (node (lf 10404224882845128286226) (lf 3391851) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855784546461073558) (lf 5704933395) (lf 69826572574823)) (node (node (lf 1335331) (lf 1474612) (lf 1335331) (lf 1335331)) (lf 103916399665309) (lf 14564384981) (lf 811091)) (node (node (lf 128105521160357) (lf 2080894) (lf 128105521160357) (lf 128105521160357)) (lf 869299194305118384) (lf 52232909938719) (lf 3195149))) (node (node (node (lf 47832447000599) (lf 3342661) (lf 47832447000599) (lf 47832447000599)) (lf 1466419) (lf 100344827939109294114947140) (lf 1071983720075411622)) (node (node (lf 4093878293) (lf 3506547) (lf 4093878293) (lf 4093878293)) (lf 106115288719529) (lf 1744981) (lf 131407411994799)) (node (node (lf 29140078338083) (lf 105565599039546) (lf 29140078338083) (lf 29140078338083)) (lf 69823350956091) (lf 122610379350219) (lf 1900760)) (node (lf 102815948431523) (lf 13624729795) (lf 140202699612375) (lf 3227927))))))
set_option maxRecDepth 524288 in
private def p1835048 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x119450683390b2d2ee60a48b79176a18825dbc30307c92ed657988c0940f0004503881c921b24345d9c90f11d12ec6148833c975f0c240674bad8dae18fc3304bab86ee0b1a5d4c6930efd2e9e14082a8974b034c2bd47d38fa61af44778b588fab1f54464485790ae2344163866306ee2e8e36a87b497432e043b64b9f8aca2bc25b8c78916e12e762ab8b9b829218825ccc05505592e5e0d18662972b15545c9c4cb0c391f460d187650cc61f4447c4b918f7a0e1457d8b8f858e2e36489885b920a216a5c5c91311ab241446a4b898c961aca5c3c0c70ad91f565ac87d511e52e1645788cb10bd030e06180bb008d2e0e16388f9121621625c0c003000a19525bfc8a9121623e257acaf516d12de63bd8b7896fb09a40e84b7b8ede2d1a5bcc07f0a491f6644d877b00fe1f64453852496e72dcc1554b7784d21c825bac4d90a052dce579884a96e31b643d24b6f89f603aa57ec7bf15f92db618382da96d70d143ce4b6989b2141a5b3c1bb0cfd2d960dd867a96c716ac3cd4ae982922ba243cc4690b2d1f5e3eb887896c31b9c3304b5f85120b225aec2fd051e0aea5adc4cb0e3d2d663e084cb0e512d5e213866496ab1b9c3314b5380fe0de41644b518b32102c28c4b4f8d161e02402c857121e20125a6c79105121d923e3c9090f8d1f7e3ef802096970a041644b4982820e0c1e6405180a20aaa3eec7dd00292d1e26c8a0f80aa141a3e2c7c5141d2d162138522968701541554b4183e207d42bd857901b2037422a844f14112cfe3de837f0f552cf62768590955b2cec54a86cf15592cee3cd87990b862b7a01fc03f013507ae0da81ea952b0dbc54a4b398dea06e433c4b13886e2c4a59bc493166b16fc00e4b3389ea10d459886770a8a1bd4379809900512cc600384350cee19ec37a81be965f273c596c56313712cae4ee8689128d2ca637a8742964f2c8c36886cf14420074592c36f0f352c8e3cb879906da2882590c2f3001a02c258fc9c10abe26ca510c5b514412c761d187b696370dac15e4ac5821e124c5624b1984da1d0a58bc78b15f52c560d682da911b23c44464b138de619da588c1bb05b52c3e20d867e961b0e3456d4b0b8c7a065c33c4b09862a1e02583c64b0ced2c160cb82da960715943c24b018dd61eca57fc6bd0e492bf62e98afb8eea0e143d44af98ba62b6c57bca6f0a4522ae48288aa95eb28bc2914af3921e229a578c3150f052bbe18a878495db15943c14aeb84d2074a3f9c37306e21fca3fdc4270cc1127e3fd89071039127624e849e8fe71b3c00e435585220d5415d47cf80421f3c3f94ae98996188a443c8d1121e221a417c82f039d2b1e2798ac695cf0b843c1489d913a242c4614ae587f210ea374c7710dd21e92571c0e906852b861b5879a90731f5c41c4833920a20ca56fc6cf15892ade1cb8ab695bb06d433c4adb8ba61dcc3d44ad989721d0a56bc60715ab1c143d94ad38f4a2b4653d88c0952f1ed454b87b6959f09540144a27944e2432566c76f14b92b2e4268870893f127c3d24ac9861e1e0a426c90b10992b1e2f5853e958b1b4400e4ac3940a20ba405c8cb10152b0642b8abf921e21ba407c907101d142e2cc83450f351416282874d0a1520464848810957b0a5c1ad833c957711942ca4ab986d60bdc1f04ab7852e0b6255ac28f05fa0b6241ac851039e1f4c41a4ab38eca2ac6425890f11ed2abe2fa87b6950b1a3c5424aad8b821e5a555ca7b10952aa617e8782954f157c3bf4aa58d1e2a82551ca0510952a8618987808fa31f444694a9f8ac617d431c853f0a8612ac27a843a953b0a3c17b82d8953713ac2ae85f50a7d2a66183878090ab1f5c42a4a978c121be40144a9586da0072549c28f05f20b6a548c7d511452a3e2af8782951b106c2a04a8b855a2a264518a879196214a542c3190f012a0e4448a819216227253fc3130f0929f62b1877e94f7243c4864a798bfe151253bc5670efd20ae481882a855f0c0c3c042a7854e1d3c15748638fb2218a53ac3030f05223e3ea888e94e7148c538c7af14df22ac482891294db0c3c3c048839206220a535c3b514d30ecc0144a67851e0bf416d4a658d161dfa531c36b0f312106473884094c3243c4684a5f8ad61e0a52ec78f09b61d92526c4851499296e275855f0a7d296625c8a5094af1c1c25c802894ab082c35d4a53835e1a3c33d48dd921e2372528c2590051293e36b89d0949b121c3cb4a4b8ed60cc42c84a4983f60cfa523c3b1075e00a2522c2270f31290e327876c94831bdc3d94a3f8106020451b4a3d858e198c51dc85d147323c446b4a37834a069c4fdc9fb000128d60748590946701fc1644a3183460b1a517ca27114d28b63028603005128ae325876c94531f4444e8506944f1f6444d4a2589f6288e27c8008944316cc00e4a1f86ca280a50ec36506c6007250dc29d053e002250cc6b50d7608cc243801c942f280c3cc4a1581ca280a509c45d00391fae38080288fbf1fac3e4c0150f921f7a508c6d70cc5283e3e18000941b194423286b89417194c0044a09800200543e189070fb9281e48387c2940b243c42b4a038d9a1b2c00e49f18ed227c2500c775071a1e9a4ffc7770cc127f622f840893f700843e389090fd527e63f5802093ef13d44fac4f7001127ce049854093e306d433d49ef83120afa4f6c0690a2d) (ReplayFast.packedGroup 6 0x1b1e36386c90039313e101833a989b10dc25e47e98fd20082208c227041d090e224844b07d61042120c24304820b1a3f2c015117e1f92625c5dd09c2148a624c73f091a1d0a477c8ef11e2231a623c10f00391f1e3e38000988b1d8c5bc4c4386b61e62620c16b032530fe0b8816f067530f6486872098771b9c3d24bdf853e2f7a61cc4f30ed930ce092810302b12ece619866091a31c7c5d988d0986f11842044c3589c2269a619c75f0a4d30c61a1833b020e28625d0c045174130be0da82d6985b0a241c68326984b28043d38c1d86fe25aa60bcc170eea1dec4e04c1792de1dcc4be4c1593ca1dcc4dd4c0183760b7a5ffc019002e1b4a5f8c4ed0b5e1e6c59e8bbd8b1e08cc0838a4d00392afe3a7874d0e8e01fc5de8be6877704cc09b8a5a87730eec01183b8914f0bac0a48b7907962afc4534b658c9e2d925f3c07f0aa6149a5ebcbe70f4d2f4e2e185c100392cd62de8b3497071744311849b0a452b3600c801b06e92a7e09b83bc952f0afc15d8a5d822201ba51ec36b17a523e617488d785120de416342b18d222a820e1cc01152e30040e186f904961ecc2fa8c210d22070c12586f90f6617d46008c210b8e0ecc1d28237148e0ddc5668a5d185a0ac242bc8f90ec90ac63408c17138a266c4ba89d91312251c3a08adf05120ba43bc81a30f261b145ff80f1058e276c3cd8b3b10b2217431f85991356242c47884db10ca22d446b857b168215e433180db064a128c22783490fbd070e6008a4706ee297461680290c120e9c1da812902661ecc5808a9f0daa305415884f50876150c2b28bd703861a044cd897513b2276c4c4892d128e0bd41448779034620be31f8a3c838730b452e8bd703861dac3b38c0100521824580878105c20c7c5c186d112ea27644ed8989125a251c10889f705121de40d1800d0c7e1a1c0bc885702f6243c4174bd78d221e04189895e97071e643a2837104ed0ac630487b30daa04cc58083b5074e30045238377185a2f5c29f85450aca106c21d84030eda09fc5f8879905621e04348899b125a251c17a8b8295072a0c2234bf18daa1cac3c082e106262e0e4ba89d913b6251c3bc863f0d0e068c5f88660959b30042ff84f30f6e1ecc58086f9005204bc09985910b2e15142d98c2494bb30b460082a314ba17fc27987b70f66291c37c8029076a04cc5eb4a5d98022a5c6168c1d1802291c5c18a5d0a8e157c2b2879b0b3227644e289db13122fe44d5892d09b618fc14180550a0e226c48788f7159a1de45358974985b30043788bdd14ca1a2c3da8609185714bc567867c983b300436286eb0f321ed45238c1c98531be4613c3af0f6930063038a4084db09b437c8742970729743cc86c514ca1dfc348872b0f661ed42ff86070c122cec0148377074a0ecc5c14a5d983a1be437b86eb14ba30042ff84f30b661edc014812f0266165c2a28c2587fe11a2600ca5d022a307437b86f90de2300400d80290c121edc0948133153e296c2e24c0194ba045460e86f90dee0a8c1ba8c01183f18240144c018dee1be45a9c7b715630e9c0144a5d983a1bdc37c8ab10f2e08cc367872b16a61e043bf82e10aca30046078a5c981b0ed43db4c018bfe13cc2c8810700392ac614182811819297660086eb0de20d144ba89d9138a24b44ed877900aa18fc52e8ab1055530563968c14983b1ecc3da85f50c0e18246098c1d0f021dfc2b28c1f060e0edc611c24b18431cfc3a186cf099d307e1518a69063d30763da87b30c0e182460985f50bfe1a2c3488c1714d20ddc1db824b0e821e543628c0318322e0e5fc8b8318370a0c1408968970727644ed89ab12ea266c4e289470ef2068c31f8a5d05c62e0a60cc4eb0abe145260bc735182b133c245879698270e940144c1189161d02606cc110052291c6064c1192d2303e01483b5181b18243db4c0b826615125ebcbd70a893026002800717a9301e2c88593080a11a25bfc1070b292d363bd8b4d16fe2de23f4c9070fd130161fd84689807044456f4c0196a61be437586f113b2276c4d5863f0f2e1cac56f877f06ca041c2a3855f0ace26244dc89cf0f220a0c3bb842718062ff426b84e1138a28b42c84bfd8eca2dfc2914b538de21b543a3874b0e9a1d3c3cb879b0e561b3c600876f13b22ff44d5877f0f022b7c54a85690ace151c1708365020e266c49689cf1312109c601852317b622bc34388cb128e217c1838b5312e9300e2e385c9167a2712600c79b0f2e2ffe3f9895e97fb26e43cb879b0e562b7c3bf83730abe2fee4af8bf98ede26aa5fbc021010a1fbc473880097eb0a0c1544bdb8eee2f6a5f9cbd90a452fc651d82c697df0a045194bed84d21ca244fc905113d2fae14b876c97d30c542b64809920a20225f3cbe71229222e482888a90c321ec4304be7947219825f2c7890f4d1ac6358834297c7010c0754be18df61eca5efc03d06792f7637887b297b7148c3308bd9947222b25ebc43b000a001c2018bd585421db25e9c361076d2f465e58874979f153c5c94bcd97161e925e5c8f111dd2f26148876c978f0a543b64a8789d614f2451c8a3150e0aaa5e2c37f0f4d2f0e36f842717832bdc3d24bbf80fe0bac5bc8385177b2e1416444fd8006001c27e4a3f859228fc16347ed8fda00825ddcad10c4128365c682c89193232c4644879800a03a443c43398ed6)) (q (ReplayFast.packedGroup 6 0x27ea666c4cb13cd323e2a484d9191d332e464861c99931e5c663c799149a330a662c867116e2d041924ad38dbe2b4c5ca4cc3822a1712660c523197f2ed45e74cbd8a9e152c4d44cbb94de1e9265cc59b0a0d32de3eb8918996b293c1c682e5034632d23c3c5690f0d32d65c68bbe9967109c5ed4cb184d20bbc1e4478786361e1a657c38d059132b631f86e710ae32ae48887a4995312e421c4ca596f225ea41dc83b0f8a19140fb40a798e2182c4188321014e251c4e7895f13be26e44e2828309c2328448989151232213c42d88ab10322f2c3eb8ca513360dfc177834718b62fd41e4892d039215a41638ca791ce1e0a652c69d13b618fc322864713b2224c496855116f2148c292897500f201f418187cb0f021a04345842313ba1fb436c84cb1947097c3934ca18f52293c3d2837f12ea266c181869d0f02276c5b886e713ba327e34589d8993b0e441c787de99371e0c1818309124532662b48c9186121e0a459c0dd1411224e2b48c808d3b03e42e185c107e7280c54a8798814f029c1bb8c9113120fcc24cc9cf137217244e243f387e61e4c3c8894312b627243d98b0104b21bec38089cb138e00a41d383b5132e12644b843f387e6126e4d589cf0a9226e224cc347088309a445943f39356273c4af89b9138a1ecc2cd828309b2126c540887d10ae141c281857907ea013c23983f30a462bcc460861d093232621f9c59b0a0611cc283804f07ea0fcc64a84a1118e2f2c44986d513b22f7437d89dd13b61a74220871e89371364141859b1152230c291861d07e6205c44d8c9487e7166c30e849b07e6325444d887b0af615e406e847119333264449c6430c7e224a64cc9d917ba325e5ca89dc992b10fc2814c9199222622649c28310ad32464d58c71137220c44e284d9139e277c2cd85490f52323e4898917113e22ac46485030a4610fc30e40a78f6e029a646c87b11ba2d0435240a7814e2622645c11b005e03cc06f40a7814e32264ef8c878ee626e25fbc3090f01029e41880a712bd20c63c687931399029e05389aa81f31e5c3cd836f1405029e6388947139e277c4dc89c50b3613842a480a7150221f42818b690af615e402a804f01b620c44228af3122e23043d4838f06fe03e2418c5230a4a128421f861d118229ec3d48a4f071e2fda3ffc7ff0fd9029e2a484e10b3620c445488c31222149431087a9149e01d409d811b071e0dfc4ba899b01f20c0c1f282f3014e1e0416e825b0d02065c0e84c858ada1e0a641c2990381320618d878298ff215c4884c7d949a1024248848f0f2d127e35e8796810b046c06c80dd0296127c042489388ae1f2c4494c7b92b617244ac449d9352269c2e489a481f3136c2cd861d0c4212743f18821029603cc07c857b0a0e227c45b4c79902227e255ecabd18ef1e343c5898498eb1e3455e4c7198e231cc4e185dd136d31ce2e685d3136931c64eb89c10b9227325dfc289058d2af65df8abc83fb07f435b4c6f8a2e0fe42a04c6d8c0e307a635c20b1861130e26484c30fbd31a6095815898cf094c12b817898cb06e433f48b9804e12cc35d88b90419318e09a809e98c3154c5bc4c5f92662fb448d4b558c7e1dc45aa4c5d957a2efc527877112ed30761bf838d12d52efe3d48a4f18392cce527897b16e225e2598c13101d52af64bf8afb12d1293e3ba838d0f51243e265800d0891242e01186128c1f194c149876c8c17183c012860a921313bc328876c920f04d404e4905970a0b2a481ca4f13a5240615e82c30526063a47fc8ff12720bac48d48ff85ea0ba448f48fd925201fc4b848fb8a2e044c28948f7812e0b62467c003052a233a473c975061224b2467c06311970afc15e822f031d22fe1bc82e9079122ee232840891731acc11386ba91671de445948b582920bd41e748b385120de417481a3058e22be56083c89133193459948978c9a2cc2436c397157908861238220802b21b400a400190da0002401c86d1005008645f80208ff322fc3fc47e391ce1f8a3e6c8e70f991f2e48187ca8fff240c3ff47db92061f6a44ac909117522464848890907b242441e48259212209241dc9071075209e48388269033241440c48579216215a3f8c90b0fe10fde48583f690fb242c45a48659216219240bc90f102d21ee48788b2848b21ec122421f90f6087a091c87b024521a643d8868901b21ec4064033919600ca423c8cb1171211646588ae8ecb24043b2481b91fe1d9240cc8fb0ec9205e47b87648feb23f43b24649919e1922253c899094d11fe44a847e8fe3225c23f43f790fa0fda122c8470489087e422821e8247206c09147ef902e048a3f3c819024500ce3fa803280431fc401047e38fde008200ac7e700291f863f080148f9b1f8c00a40018f9a00023e5c7cb000129563298a54947f1de451f4b418f222d025d9c77717652e863bd8bbe97231dd45c8404380862e8243cc4fb10f12f9e3bd8be6967f1e3459f4b0d8f1a2c32600c29918012ce63278b3894031e345004a538c9e294a620c22318810d561878354980b120c60247c38c82190c00081830f86241c4114221844209ea62dc14905e20f2a364c6c907cd316625d84ad0e85315e39f84af0e893156279853c91e32b4431148e391e2238a427c905109d237e48588de98a7040c1f04c5182120cf2562c13106791b263cc8ac50f35) (ReplayFast.packedGroup 6 0x3642bd4b0f832e2c3a686c131008d342e68385949a1304c42ca482182961f8c4104d07820a00dc0364d05864e0d3e432887080a30a0c1a780509a070a0c676439187220e3c4fc44bf897e108c2244caf851232ba680c149079533fe2af8569124d33f60be8a0899f71394017852495ef13cc2b28cde89bf137c02785068dd3179457b86e8803f007c4af4cf98c9619fa67bc9650dbe258267ac9630db22592679c053016133c662b84ce99df174c66d401f803e273a41fc4dd09be1f1a02dc16f0419007e41f805b003e1e344ef401f803e277a676c34719c5329e26c89c09937268c1bc897c98f31fa413187dc9077228c5b447ff8aca3242120c4370051024616482410ffe021a00fc947003e0bbc4cd894718f20bcc04885d3023102461728b230f4a24545e586bd12ea0abc3408b2716b6277200fc01f0122251a11ccadf140608e20fbc3471335024663c81f71936171c2e98091137213cc59885b515be20ea048c3210f321e5c56685b506ea02444cd47a38dbe2672048c7990f2e16d41a287a30ba6171c36a8321194e21344388c5b0121329e3cc87970b6a0d1436a828306420aac02a8091937202444964c9b903a1ea20fbcc7903ee0e446764c7996462104593883b940620064ee86d913b507de2b781f68473267c36c89a0803f251c00f85c70bb2175c2e9823910761e9c500837718f22002592c31b0606247a400c7a706fe0e3c5008283184a26543f184f317e22004598855700aa16641568ca710a6137c4058089001a02b241dc913122a213c5e5883d19d62fd41a283470f361e642da883b133508e600f85d30b8e08e43d38a0106ee2c9463cc97506062c8c63c8b3109e626e263cc79507be08b45104b25903a1e9a11cc9470302007c2eb85d9122624544278bcb107a08e4591883b108316d4592483b964e2cac420481d86fe266a11cc913109e20f42b78239133514062798b30803f251c14187a51226246442787d719d620741c88c79003e2fd4156834500aa1e6c2cc899b191e046649688431371007e1c887a512321f5c63c801f1226213c675883d0506245c464891110ca216c0be8ced19de1e6c1a282ab064e0c9402780550232047c16485010c42151c64d89748a03169428087dd10762062677c7a5122e23242cc8b27192d33b648c87d718f2266a675c34d03022fd240ec9470f4a244c427883d103a0e3467687a5164625d4157868119de1e6c1b78cea99df16d46754ced8ade1e940fbc9131222219448c87d703ee266a0e6c71f039a1c925f8c9230aca326a40ec56f128e1e94489891110ca24643eb81f7109e20f41418bf1068a0aac193804f00aa038440a880f103a052c48b88c90f9a169431085470ff12fc62b789470f4a244c488886512321f5c0fb884f107a1e6c3cc85b513362fc4675c9151796210635e8adf13ba1c8438f825f098507de427883d05060dfc1a383c917ea0aac193832504ba098c0be804f01c2204c40a884103ee1f2c674c4dd0c8a2062672cbcb1141338e02a8c5b15960aaa048c4f30aca14fc29e8091011a03ac2cb84b107fe11a40048a030ca6080435a4cdb89b2149263cc34702820f2a5f8cb2716552ef603f891a907b0a0c1a7881180ae0aaa11cc9190fae24444328913109e0a0c1bf8347064e0c9415583c9005a038411c8c788653204441e81f7065200b40704b7f801a112a41fc05b107e26aa598c79b0f2e2ef42c843f381f216cc2da83f2907f0c84274c5af0f361e5c11984ed17e213a4088801d149a165401b8b3089d308cc27685af0a32124420a801d07f62dfa02dc95f00b6273a053c9d10dbe275202dc9df09d2029c02d89468647169c2d287c880b720c402d8cb5138a20c43d4837f135620fc2cd84db05060bcc02a8a0f1136229443d88550af60c8c1554ca785e62a2e02a8a8b141d016e65a805b138932062d28cda90871594640405b9226227c653805b1356136c2cd8a0f107f1fe42b2892c8ff3338c3c1405b92321f5c488887d10ca244c427828306fe0d1c1778c5b064e2fd415583250792036406e817d030209740fb8843107e1fe43f2805b0b3a136c2bc881907ea1f2a653cca719c9339e5ca893299cb244c44f8ce50a8e244414184e7122e232443e89ab09b6166c40c857b141e188432380d901ba036c503814a99cb1e0c4d584db0b36283c671c99b063624b2653c9190fae244443e88651226216c427828306fe0d1c1778c5b064a0f245fa81c9058e329c2b2892509b6166c5a04ce18996156c30e4a0f8aae283a274c4e9139d32862e3807514b513a64af89df014e13a44a38831138a276c2e6855f19421e0c34e891312320b844cd884f10b61f5c1bf834718b60f245fa88e703922efa274c94713be029c2748cb58b9a2712656c4cb0db21c7a274c4e90d022a9a274c831138a157c65089131222245448b884f10b623544328bcb11921e0c170828309d2276453289dd09961b64393826913360c0c4498975125a0e345df855b0592072431180a5055913a61418cb5195a239c2ad84e88ac313ac2b08cdf812614fa273c64509ce215a668c1a1033a27ea274c4e709d218fc37382830d0e2d5433081a1033a10943e58cd10f8a1fb41c88327069e0d343ee8cdd8b3a336e262861c99b309a41e44cd781260b6266ac2691169334e0d18b5499a313a42738ccf81b6))) (q (q (ReplayFast.packedGroup 6 0x1d45824dcd8bba14926e5c78b0bba1ea26e4c4e10b9214926e3c5c70f6d33be3b98cee83d31a3c0f44dc5849609ea6e1cbd90a4d37063b8801e9b7f09540e04dbd84ae07026ddc3a30f6908fe11f823b0791212641588489b7315345bc4db784d236d626587269b670d440c082a89b630d441548daf84320f223edc2090685003e3ed800e8ffb1f243fe4dad8cd21db26d5c24f0d69053e0a786389b53083c1a04da78ef60a04171838301060b2267ec18119f905fe1a8817f055120463b783531021369636c8be49b47049c0504da18d1e1e125a3c78f0c7e206a451c0550a9a228c5a347d989b61dbc2a68b470bba1f626cfca05118136760df867e87271dd41c9807b0591366e276851895470b2455182aa9b3321841654d978636297a6cac0830a49364e1d387b688f31b5c31f87d088ef17245e740fb879a03ec1e4410188ee11e45ba40ff820203fc5b44b6b8d7a2daa2f2c32f0419147e2f2851e9b2317246b54d8f83620e7c16e4d8d84121ad26c5c385058d2f163c68bc49b1304dc098833e9b0f17e45204d858ac62b226c1c5651b030c743c144ad895a02b26bfc269117d27fe213863f13fd2dce3b784d90a9a01545b98b789afb1dec5194d7b81a20334093815a9af313645a28bb5172935de44e86209aeb1bec3da4d73873a1eda6b8c54909b22de45178a0e9adf12cc2ca4d399a720f2a0aec15d02ae18ac09487b69adb04ac0ad4d6b8f822f3a5a2c777168927fe36b89fe9a9f15746a74d698346190416580810f95359e03482bc9acb2f643324887910e11226b1c42b085a27ea6b0c37106e600726aec36306ca35726afc8610ec935765e9801d09221e5a6adc4e90b5e1e6c3cb836306ca3566248801c9aaf13642a68055114614226aac1090681351619e82250685350e5d8834104a2104207ec5b90f2e1e6c11980fd003a1234319863b07ba34d6095815681fb043408880fc9a4b0eb419d4bf585fa0b5a544c2ab1512141a5e0c12d01352d0e326864f00112b9e164823f05952846271841f0a4d07a60da830703d10a1e02582870555225631f8a108dc7150425b8ae48bd3159c53a45e78bba26e22d4c4db0af5147e3718423178112b640688b0871f08ac13c432990f615e2048c091128d087e548881a82fb0bc45a140fd8b72146c31d8635095a12242684091803e087c07e85c705060c844ee80910ad6159c2b1838f02fa26544d28927068e0bbc1948acb1a690e3e2d587970f362b341198375020e04342c9863709521342048c9dd0b8e0c8428f8ae701222134438899b06530dfc6a1409182fa1e3414189c50bc2178c19489ab13360dfc1a38d43055634d44dc887310de013c496885b14f61ffc3d3809112e90ca6141899b068e0aac4dc80491aa105f63c682830bce17942ee899706fe0d1c1778d4310e621c4437884f10ca29ec5fa82ab19d60c9c1c787a702fa03d44fc86d90651147e2d586350f2e1e6c086850184660dd21f7cc190a2e16dc090c3f9082903f630a89dd02422cac59781210ace15ac2a385e70bca177430a8d550db20fbc428884b10a62f2c53d8a9110160e3c49689ab13f201545a38d15112a2c8407e85a887df1e342808913125a0fbc4d545018db21e341c7892d135627e469283ef11da3452090ca7512ea0b941418a7512ea0e3428f8d451226213c42d82c9177e01d4090819f1aaa1b642e38615137204642808a5b138a26ac2f085e89a8b29d46ab89748a3f171c3c682830bce17942ee8d45071a355c489885b05922efc28f8081033e066c40c8d550c8a27ea6abca010db2355607c89da9a8b25c42d58b230f3618cc2468a94843f087c6a243ef801a136402a82f30506227c404884f1032142405682ad00a233ac20783ef00f233f26a2c9dd13361fe61778d44843f007c4ee878d05062cac07c8d551226244448a8919109e216c5e587f90a8e15ac2b3856313b61b6410f892d1356345417980510fc226e467488ab09b2336c40c80790c8e1f2a3fcc0f90f1a0a0c53a87f913b61b6410f89b9023225d468a82f300a20e341648bbf0fba01d403b819b0f8a2b1c27389c48ff329d41e1828312ea0e3417282c900fe1fe26aacb7113b535362b3878281f303e42df8d4c8bd315644fc868919d620f469285e919ca34521c7c78d071e1b943d34d53881e11126a8c5b91a9f13ac28a45018b5614026a6c0f9142e352e1b68b349a93136c141804f01ba00ca6a3c5b90f3522f631f88568fc715f42bc80dd01b21684504421f869a060413281f10d82087a2f4c7e313f222f42f484db0f92103c2d085029a8b1e341bf8d43196e1ea26a1c34719b135062a784270cc21d7c2914d3f84ca1ca2052c8ab113e336c0528b689a7b0bd40a483cc9a77068c5df419d8c860674331448387f6120c20a4d0186fe34023edc7db0fc134e63eb88cc9a63107c6984d3789da16bc28a4d3585e62d0a699c4eb09da31c2698c4e30a45340e1788d029a5f0c245814d2d89b2148a694c00d1a5134ae48b88c917292ebe0498565175d34a65bf8449081a10ba693c87b11813496179805119d61f22691c37f19630d1c6584d2186fe1ea209fc62319ba04fc3ef4d099a12163a68fc4fb05361db2687c59f1a1d34761bf8d1b868e316a68cc4b70c21345e2a784cb179e03f43114d15898e1afc38f4d1385323446329876c9a1f) (ReplayFast.packedGroup 6 0x223f9cb3b0fe63b5e3cc87971dab17046b04211844a0842769c7c11da52f363738bcd16a93b4e1348d3c8313062415d4ed18f361fcc3cb4ecf9a0232dc58b4ca98cf232a433d4207840e00a2609c7b30f6a04dc2fc8c129d9b1dac0c5837105813b2e38387b486b30d641ab801c9d93113c3ef4ec786c62f4a6d7c42717f9087610e8dae85170ba4145819b1b153b16076801d025e0d8c0ff833a9bb30d0419d812f1bb116c636286b68b5b16c42d6801c9d8713842e48b449acf01a4086810f1ace1dac28a4ec19ac21e6411882c0850b1f1c3e482851b653afe3da8e6505bd3af64f5838513412f5e3a587470e921b7c3418bd69d7718d431c848b09a13ae62fa8aaf0f660ec452c853d0a8613dc04d4eb7846608c4161430d80ca0c344804eb594061ad2759c36506c60cb400e8a2108ba164a736c2db0cf639b433c4eb1896a13cc2cb8a790b1e3abe0848e7c9d5b00d404d4ac5826e2b12755c257037d3aa614d800314ce0bf401a88ca9d4f153c5a24ea5870a1eb25d0c75d0eb6174c5d04ea38d663a8c35b4d798a9235e2751c65304a20832750c5b30b6a358450b4e039c061e5a70fca39122a236442286df0ee6153c3dd85d31c3e2d125ecc1a30d0e1992294c4270aa61ddc4ff8bd90a5134363b48767026a343274fc4b107fe119a74ec09705bd3a6e002809c9d331c1c3dc4e7d825a39f274bc10b02ad209e41388229d2b0e9c6094e9389a218ca748c4d909b625642ff895a950700345414e8f8ac614f2746c85712221eba745c30305ad3a2623284389d0f254c14489509d0b12142344e838a92172430e4e8185c60bbc49c4e7f82660eda73ec03d01d539ee3db8e6d0f6535de2ab81491aee283a73cc1b105ad10ae26c854917fa1d94216842b10c228fa73bc3b31ce139d63038e738e021eca738c7030f6939be12c870c9cdb04cc52c4e6584ae00a271dc0990a7d1f8e3c987e2992b1d7c64a44798d0a11e2048c7a1012138be1518e649c2b13ac71d4a3385d628ca5b9c28116e52fbe3dd8e1496c30b9c5f748f78ee22d82385c29b11ed1c2638480270e151f8e26d87e2992b1d2c64a47178e2e38ba694c5591a5111e63bc8478914f15444534d418eee3502052c54d01490246151809095171dbc5454e658f42007a599c78d166538d636b8e3494671dcc51948a38ede228a6abc76f1aad35c63b78d7096e70b9c5b94d018f7e3402681c76f1a0531be2778c6e98eb0c8463a4c258f1a309270ac7731cc92e663b78b989a431e346904d8b8eea362a5f7c77b17dd37462a68dd09b670bbc6d94d1d8f7e3472507c76f141d343e3c98d0e9903155464044bf8a9e12fa273c78f09cd22e625d88b896c318fc5b049ff8d0627fa6e6c6e71c291a3637a868c9b971dcc6e54d8f8ee6373226fc76f09bd20f63b7883c98cb193c6324a4f8f1a293a616c78d18590d7e329835e9aa31bec67c42ff85fe363a2aec55d1aa1349614b8d2480b7093c02d4e49896239222f2c1750bc92f0601e8bc09bab00f46ea4e6b901a2292582c35b0f35073e4048833015e2c140e74ba785c62e9a734c29d0ed9399e275876c8a5b14b43bf4aef8aca2bba732c5d316e1398e147809305f60b6a730c00300d92eae4308bab0f6920d63b7800d106a2e6272fc28f152e38cc0018dbe995b1a246564e5d80aa0b9c1554e5b82e206fa6cccd9911b539660b5818e94f313cc53c4e57835a0b5a5afc37916bd39561ce87b485970a041654e538a36145427784149ca300140364e4f94ea210c04d4e4d832a05e25fac28f17e933be2a48cee9c97244c4558cda962f1efc2e68b169c930ffc21d4e478d8a1e5a722c4e10bba2d125d9c4271765390e20785029bcf09846f34c8385b2320c16e4e41877e05bc1a14e3f89f21db251ac4fb146938f63448aeb801a0bd45754e3b8ed613dc03782c094670e145194e3988ca163a71bc269079d38d6341863f1c1d38ce15f8035152d38c6201843a9c5f1af438c879d068a0f220ecc2df03b20b62716c19703cd38ae07483409c5313646594e2782922eea712c0e90b29388e1fe84149c43215c42c8a329c3f1d6c3d24e1d81a2033c01a80a09c3701a428a4e198d222a6270bc36105220cea6dfc2db1b7e0b6270ac77117c9384e002806e869f0de414488bf069e0c921afc20b0d710d761ae835f003938463478a7e964b0c3c592895116f715345bd4e0f8aa632ca706c4eb0abe144a705c493022a0072704ce050b7e2cd456f8e0786c61e62702c79b0f2e0d9456f4e0394060dcc3cd4e018e961d2435f844f0d451a3634681b30cf137fe56b8d6f1bfb00a43048d929adf1c1c1d287b4991b1e3c6464b3d89da35bc59e4dfb8a921dbc02b8df5113a2da26fcc041120d37de14082e3058d37d60a385a70c4137ce3b582d705b604cc04e4df1822201b26f7c96512b21a0c2138bdb0dae258a6f6cd3b0ef60b1c16481a300fe24ba69dc9bb13061de469d4deb857e00ec54b4de983ce1df40f14de784ce1f7a6f2c11502120cfa6f1c491082937863c585dd0f49179611285e49bbf041c0754ddd86d6043c3cd4ddb821e05626ecc10901d9375e15e82c10626063a252c527094a1492055c07f0155363632586ff1b193756096809c8e5b1cb431b4dd380ea0b7a6e8c07d0bbe336a6e7c09905bd36ae0e082571b5537362708dcc960b)) (q (ReplayFast.packedGroup 6 0x164a653cca713653fb62f88fed0b253fbe5b8898e9fdb049431b410382062f8a3d1c7a313410be614782f905753fae0838be29fd31fec4e84fe793762de44974fe5937a2de44984fe388f2246a0dbc029036e002210dc72704361c7a7f0c925127e33544c94e37928226fc71b899498a7041c6294d3b930625bc4ca83791a7506de3b581b705bd3f7e4d689a51d4e26a27eec76b18ce28927edc7211ec33d844a34fd98052319400441a7834e02046b14fd7931228044ba4fd59fa61b7c4bd8a4f131d3f4e4c58a4f12ed061e0c381789fa3008c3884f77805206c416b82df060a3dda7e7c97f070a25a27e6c5411ea300d40044e878ca6080435c4a0b8a821db404b8a0a919f163c46785949837306c7434da3871a25b2467c1311ea1033606888cf1b46033240ec81d13113f2e4c6837f133d3f2613787409f8f0de44cd4fc59f8a1b7c36c89e09f8b278c37389e69f87094412582349b530ea414b8da89f83080c35c4fbf94361db27cbc2911f2d2f5e4b3896512c22f5c4ac4ac195823b4a7dec57f0f621aca7ddc2bb05860a540374f9f89f200142328f9e9f6f3edc7dc89d50f7a26627dcc7bb0f7e26827dbc9d713d61f044d14f81932226cc7c089669f6b275c4d98967134635dc49a4fb3826e17f4567802904b219fa7d8c981136602444ab4bd7884e2f5a7d7c2c105760bec0374fad822604541604fa5804a3e927d5c98300fe24827d4c2590f650d9e14783669f4f26c44d487c113253e763cb85af1f393e9601383c09f47032418f4fa18c7a19fc7994f9f81d6165a7cec7971f37123c20c4f999ac22f52075c109025e03aa7cbc35d05813e56097800909f616427c9c0290966389627d8e249ed326444f489b313d6253c4b389e5138225f41418f689ed73e4c7b589589f27306c048898d1e8225a44c5893b08f2263a7b5c96512a625444b18957126e3dac4b04f918a8a14f42b28bc09f1f135425e4f8b9f1626ca67accf512cd3e364c586df131d34ee4b78d3b12813e2e2a589c09f1327a44f589c113ca109c26c863f0dae2f6a7c3c28f1c660b6a294c9af134a25b44d689250a5226c27c2c995133a27fc4d04f8385060d1c1934f818ede007a7bfc027076d3df61fd8008857f0a3c15f4f7b8bfa00a27bcc3070f053dde01e809c9eeb25d44ed89d9137214a44964f738906163a6cec68f1b393dc60d1889496370a3c58d4f6f884e3baa7b6cf6d0f1a1e244c64f6d93221e444f44f51806e3d427b5c2891ed3136423c4f678ee227627b2c48908313d567aa897d0ef22792294c07f0a513d8e29784389ec309a44cd4f5f85a21e0a0e7c1cf12253d7610281789eb70ec40144dcd928e27644ed89751b9a3d665c58cd29e731ea43d38f370dbe3ce27abc25904a21ad27aac7710eea25da7a9c137025e164a7a8c10501d53d3e4b0895912ba259c4b28e1f1e9d2d5e79889c116ae27927a7c96112b227fc4b14f4d8cfe05c43b640cf819a033c08580709e9718fc3314f49931e26844b289d51a0624ca7a3c9b109b226fa7a2c9af0c7e26b21b3c3671e870bdc15d4f41930613644c04f3f93b626e44ec842711ed3cc67988c1513813cf64ed86e713b1062618981889e770c4c15d4f2f9e5e26e279cc9d10ba626ea79bc9eb137e174c4ea4f35884e278a60ac77118293cce4ed863f13b13cc63bb8c149e5f174c4e74f2d9e5a3cbc492855113513cbe2a4854d12553cb64db89a50aae249a795cf2b0ef61de44dd4f2b92de1ddc4bb4f2986ca0072793c2911a0d3c96099812d068538e627c8e389e471224247863a90db0e7c1f2430194420db42da85ab10da0e5c07383df07c60c040ac4f2186e21b443cc4c0589da2cf4602859496eb2dd428184db1369051e776876c801f051c0a4800e9e3f166438b48b381b222ca78ec255037d3c3e14d829900112b16098829706862b14112820e9e1b18243038f1d037a3c3c3b482991e193c3e0de82df1e1e14ec6324f1d853600a40de8e9c9e37166c5074f198df21ed278bc3b5005101b628b88fb00d93c560d882dc9e2710d40044f1181323bba787cdcf1d3a3bbc5a18f0d9e1200226e7c3b51b9d1f8e20687e29107220c3f04f0b9192188a784c4350cfd3c1e1cb833c9e0b134431d4cf3812e2d0a131c48508d5087625d813714a1074e10e826303a5050e0a18cf293eb1bfc37e80288de71bcc37a80288ceb1d0c39e822d04ed085e3048099076a008c6008675042e27d42a24f03821a055a780c28f05f2356277fc11300dd3bf614782f91cf13bee54b806f1df3005c0c74ef79bc6146277ac22904f13bce25584389de306f41d982d69ddf1c143838028842f31b427a85448307058411e821703053bb614a829300113bae26c877317f93ba62498ee907c60f7c087831b003a089c19f833b1866049414f85ab01d93ba6249822d003a04246f2833d048e0a7413c86c5041d311e18c83df07c209c46234d538d6e1acc0bb820c820304046a94ee798521ed437b80289dc71e547714ee580ca0af2771c2bd00ca2b7a6acc1b505b50d9e1b483670039284e60c8e0d02223562413c5910b1e039450941838352209c0c14a3f90b620643208a3e808b0d8c3b58799044e376402283409dc31a4c5844acb87922b2c1544edf8abe2a1a627c363189d34d631d8d350c653b763c8878f13093b6e6f98ed9835a) (ReplayFast.packedGroup 6 0x3eec4ec909ba1f23a8470f4faf9f5e2762185c5ab16c61e5c6b08487091a3fb485b40c186262c8c570909b0616288457880c11d6d3eee18990ef1d5e16cc2da8a210aca35847dd4fafa1f60c4c87c86811f5e3a8470f85ab1db7437c76d8b309f5f0a3c2798c391d422cc45c085b30b6a28840c68faea1ff3d4c5b750fda1f22c8c187884106d62b845108ee121ef08c475b90f7057543ee34990f99e42288476850f7807201ba87ac2e505e6247a457c8af1bed43ce3db87b31cee0ed43f550f192a637044b34a4589e62912877c4f30b22163c7248f90a1db277436f89de9fa300947e850eb936627044518934a1d326fc4d888a31265439e3db87b31efe39ba855cfd713bd41b67e286d713d13d664f3894d12f63d648364887910e1982528c8d5115626a44d285d31a8129163db8a450f6642ac73a8a50a1cb3d4446550e39eae0ef2870c2f31aad033603483150ad2033286fc56b19214376422881aa1b7152c2a98924a1b305a40044af98ee2109c57c4eaf89e63abc29f50d785fa183c147816d0eda36fc3288f50a1ab26344a58979216a267a869c005013543464c484c312bd368e6d18980a19f158c2798ac71d5f14f47248eae9e7b3cf44ef4eb18fea28e43fd4a45948a1eca757c58f1d5e165a522ceb11cde1eda108c2830ede32c43eb8764830f06b40c382111489160e51085830d9a3a1a46ec8dd11d12a8e040804f1545433625a8468a197278c4d0897b11f22532864c9bd1afa24c2863c9d3029224c2862c5ab0f6642e486384fb16c61edc6ef90c51cdd431e2d58b30a18b12d42c94f7f804a3dfa861c79714061aac2c981070f3543061bc8d7ca17f25cc4b68951141e247a85ec9a1068e259285dc4b9096a102400450b9804a008c3864eb189723ac20ecc029011e0a3c0ec50b78032124c5b750b591f228ec5ec50b382520eda703ce0514421b4470345b184a216c42bf8e469043046c410508d8f224232858c9d9135640944dc50af8f661cac3cb50ad87661ed2855c5ff20af04cc09790570b2d42a618b83e4a14f31ac00450a58bfe1eca45dc4f91175428e2d784ed0f361e5c1b08d610922121c4678d9aa143280c2da909f943e1e6a84ec5b3143a1e62841ca2104e20f7a655c78d098632aa649c0e90011130e3c68c9286cf0e1c261430b86160dac2d98a21031a09c4841836705760a4c0e2825507bd426e185836b0b5e28842da8fbb831a3eea84cc4f3051e337c7318cd70bfa18045674ea19d42380a2d6ceb70b593b6e27c84fb1db5425e1058178a12b042c08682bca12721345d35091853a0d0272cc5ab0f2e1cd639a8e5915bd423e128833ca11b0a0c40b4b6f8b1e2dbc2c9508b80922da2844c1fb067530162d78b3b1c8e1e5c56f8c03020e30146cd508789b225b2546c6d106da1e7a363c093151907f636386ef03f942161ac839907c5420e185818d03c542065c09018a0ff16bc2768b30a0fb13b42894c3b8f1230ea83dc9830506256283cc9870506257272bc2991cad41de4a98d2112a93ca60d880289cb3043431b4c6b8ca60a746354c4f9cb2313c79450759ac21e7272cc33d0676039472c48bb8ca222ea72cc2030039209e51088268447088c72c5073928e2e5c4ba507180ea02ba837c9e713a6333438f506d931e28044bd506b91c62452834c08b0011419e03282c293db13b44f650658f521e9475e86df20250d5e1ab82270675418e46f86a29e0f0a5c7834f939f2628d2830c6031481417e19b845f0b2d41761d590549b17068c66982811476362a715c29f1c55416e27c85910b1e039422d801ca0b31dac1a150579c92151282ac3a90051414e3738bdaa0a3117c014504f85ca0a040d18834a09b13e401480e70b2d412e7979026a01b40344ef5049804a049c75d4faf9ac23eba823cc1d19353d2e4a089bb137a25bc0d18f4aa08b1dac2c28d449f2f132c4d4435d9f2e0a44111835c9efb165c81d8d45053e3df2821c9d30f82267a820c2250d71402e5fd900aa07f094c127867e94930d8c524503d91922f3a81dc29d03fe0d0a81cc79d0b2a34243b683311bbd40de2fe8601005140d63b9801ea06712ec38750318bda40be2f880289f0b3e144cf502d9e62407a815c9ab0ab224b27b7c9ab13723dbc4ec4fc79f8e26227e5cfcb0f490d761ae833aa0531ea47c58b711d79409e4cd8afb12e9409626c8b449f17267c57d89789f133e2c7c44e1f937227744ef8f3f1c3e273a811c979137a2dcc49846b18ed2162c358502186661ae2808c29d2021407e7e287a4a03b25e41c2899ea037039c1a15019853e1db261ecb710db230f280bc4b7097619fa734c64f1cd1405614084789d7b3af44bd5013933a0e144bb4f5d8ed61d9c7ae501184160d0a6e6c97513360e146e64f759eea27727aec02903563d72807c0e70be2164a7aecf5d0051403640e8dcca017007c4c44ff19fe20272485c027121540260de82d6a00f0c643c14f899f1226ca802c937172e254215fc56b159105b614782fd057e1db40b688caa0070b0415d831500dd2f8e3b585951a122f8a800c43b0a8523e60d188f89fff023c0144ffd89e617ac2c74ffb9e1e1db23d1c78d1a421e8c3d24fcb8f523f2c3738ff29ff314fc7f7c4b708752cce5998fef13193fde27d81b69feb00f40044c9b993626427f9c98b06fe26727f8c135025a)))) (q (q (q (ReplayFast.packedGroup 6 0x29141f98fb71d5e1594882446387e616ac1858b630f2e2b342318a02a19f09cc00583f3148a433c8738fb71e6227744ec8cab93722fec24d86df13563cbc4af84d9178626243ac8caaa1cf3a840054edb9db6263a867ca4513bd430e17e90c2818b0dfc06250c38ada1e127f3c1050b2132967968f47137e24cc79b8ca492ef3f9c4bb500d932a26dc4b7892705d634027b5c9a513262494551896c9ed3121c3694edb934207961bf8f4880172914139800b17d207941578df317ee441a5f4c5ab06162d8c3cb823316de2b3476d837483cb07940058b310efe1e043cb879b046613cc13986d320c22fa456641e584e62914005900d16123d547b68bfb2186210c0f28f69139e3dac866c7bb13b9430e7aa8fb720ae402a806c273148a002c8618aa121fa3edc595900c9eb327ac4f18fc51eb1430e5228f5504e6002c86181e5218b44044ee41e594422c8c11682310b662a5418c9083219e0792861ca45220e09ce0058fa304e542be3df8d769f47391c603c5ab1f4509ce59390f904e616ac5b18797159a2b7c08681070c6e13346034273801609cc2798fa3166109ce00590af001609cc7d18b270f2e2cc43cd8adf0d9e13e408387810b26301c18e90cd004e12a433a4fa38b6616d45108adf0f3208ac6784273964e43e40058fa309e61e04598831f0b6616d4510827315be33c667887449f47002c39f4c57932a1efc4db4713964e1c4c7d1473f8ada1dfa389cbfb1e663d5459385990b6a288456f82730f321cfc62b8345045e1b54389825703ca0b84861895912ba24744aa895112ce13642e988a6a18743ac3d38913109e206415584d900aa249a7ccc95d12aa1efc4b34a45a18643cc861800b17ee1dfc7cc8a45218a15b2861c00b0efe3e6452287810f661edc12c90c307e60edc09791130b6a16ac50b83450ada0c744ee8187131227644cd9111128d43668868964818b03144ac50c380161dfc7cc8a450f0243148739061863615b27ccc7b30f6e09648308b2714d60edc7cc81290b561cb43cb4f99964e43e458081c300161dfc3c087b30f6e09641db812f1f32135c2b68bfb063a26244cd89751e66306c79589db0f2227643b2886111f2251a676c96d12a225cc676891e9f3341845808b310b2e16cc2da910b08d22b7c00384071f321e623e1c7b30f6e418437c87c2a1831a1c341894c94a31b7c3418a5097070964389437b8fd60bac48e4323868e0a0c26c8549029201541788d0302fa20ec1be837b1096214c4268af3119221c45c183cf13f2099c19150b7881a3342849cbed212542be3bf8bf70ad9424e133800ea0af0c743c04fa3935226944c989b312ae24941bf8d1d196e2b6a70fc92306f2247a6f9c2fd0f012a8e14482eb21811fae17182e712451f0e279905700511cd6144885710b228ca261c4c312210be614784fb09f237cc86c8a96820b00dc082806e83c7124c245874481d71a1c4a3400b89d2002a062c983134a26dc4ca90af124d002e70f82f9001616ac5b1879704661cd45b78375218a041c889400b85f2387c3d987b704b20ddc36a86811f461a4452280c501d6306c87383b71cfe04a409791130b3216d45108a1712be27644ee800b030f266c3e089ce8017002c18e89891356266c4e78d031259002e1a282131e56071c5fc849b1356266c4e789b912ea109c26582e3154620ec0248b870016221c22487c321262222075c6910f6603ac3cb879b159a08cc86186d281d71edc1da86910f6609642d98a2103c639bc88584b501d6165c3b3876b030e28920f1c2590fd503167d186911c3e291417c87b70f661b543408b1d16460c641f983a718363cac3c18f331cde15b425a9109216e28843ca910b04e208c407583e70b2e031426b81e3032e257c5fc89d90cc6234c4c488570f22276a7d1cfa30d25444e3d987970d56164a888c44112e9443e4e887c1133944364aa87c112b943a64a6898f12ca268485e82ef050643a2885c04322153d267a489b0a15f1f046814fa385f2387c3d987b704b2070c5808b271482004c85785b30b6a29ac1db8e7f025204bc8858071170e1df47d14b87970e1e0a885c00509f643342cb42f99c3e1edc3d990f91d4239bc25a91090b663fb46b0910b01820be4873510b9c3e43e475087b30f6e39bc25a91091fda3b8487e90e705fa397a884c7b70f2e2ffc87f4fed8b6628846b08faf84621e6276dc107021a301c2c984a90c6d396604b8dbe9c3f3ebc70f85ab16c61e5c39a823316de2b341ba86d308c7041c08685930c6e118c2684b6f96c616ac4208a95149a12347f68b6e9c3f39647d78e1f1db61a448778eaf0efa15940089107144216cc5918a9504e208c484181e3219f0f9c7d28129159d3b6e72c8f551f5e1a4c5938e2e9cb339641838edb1cb2433c38a8faf1c3e13cc57b8b312206441e7db9105933626244af89df1356273c496837f1a05440e51085b50b660c1c54a827121060f9c1d081589c3f433c38a8681093627644c489df1356387c4e789b90f1a0fcc3dd84d9103a2be2880c7151312257c4ef89cf17f21eec04850cf9cb21a444ee4edb8b56433c76d4e5993b239647d78693219e2c9c4ef87711c5d43ee10f85029cb31a4c87d8e5916c543ee3498b271e623ebc717c98912be277c4cd89cf17f21efc7174fbb936626a43df89929f5f1a041858faf21f6) (ReplayFast.packedGroup 6 0xecc77e41d98b8e180c3028bf91f32076452ecea1051e0bf47708e5f05f23fb43b6816d0f362e0452e41d99be6315c53481d89f3313642e386030c0a2fe44ae80290a9239dc6f74bf989862fe278ac9dd1d231f044cd4bf99372273c4af8e911dc22fe44cd4f05925a36bc4ba4bf98a9213644ba8daf17f2246a748c3130f021a044cd8549208e27726d7cb79170a2a8a655c29b01392fe647c885f169b211475345b18016171c2d88f3121f2259c4ac8f9917f61e3483b84d9003e244c70c8c1b103116c600585c70c06181487c895912ba2554748802917f6152478c86f915560ddc2d88c1b12a2258c3c88b4d085624741749057126d2aae1d98f18860b0c1478a400f8016003c5fc89891bbe1d842f78f310bda171c15185ab16c61e5c1a28233159a0dd40868cab1556278c4d689e5133a1ef43d18913109e05f4497856b1e092aae4ef89ab09a218ec2a3856b15561d7c3ac899b13ba1ef45e14cab9c8e3cca5fcc9d91312002c00785ef1e6217b42e3828319560fcc5fc4cab8b561e5c3cd8233068a0a0c79882a3159a0dd40868fa31f7a134431d856b155636bc3c6908319552aae14189c1132a26fc49386df02fa2aac59f4daf8ede36ba7dec993134a26cc4d8878d06fe1b7c3d7891311aa1a0c3fd4fa38b561e5c1418f310d8a2fe65fc8f6d135626e426c90b49b5f3cc42a5828309b236ba655c9a302fa24d2191c99b02fa24b2007c00b001e0c8c4ec475386361e02191cddf06460a8c3a98fa31f6e277c65589dc9f470c8c3a982a31e6638bc3488fa286470c8c6efc3f31e650c8e30286030b8e26ac6ef89b91312273c191802913360d1c2a48f3313ba39dc3e089750882251c18e87810d02411a191c9dd1336273c3a983229bbf18f479986eb1c8e1b147de87b4801f003c4ec4a518d7a418a007c00b001e26e44c48a5109b21dbc6ef8f310b8e0a0c1f98f6d216b215c4548f9e94a3377c7988b270b8e26044d889a913661e343dd86df14a21e926efc6030c0a26ac2e38ddf0146046426c802906361e0c2a387810d020e943da86d5196539c61d28e709bbf181430182a3108231a40148b2307e60e943da824d07ca0f8c18c8a9506da09cc0ca8487148a010e2ca80431bbd424e1d28f18801f003c389c7771371003e4c48713001e130e0c389dc801f002c38989ab0b8e003c4dc876f09b2277c26187a2801f002c38989ab0b8e180c30290931372266c26c800f17ee126c340842717b61b5453487b4a08f3e7c45588c5115a22345e58427099635e42cc85a50f2e112431186bd208e2d62007c9dd001e25d4852c347213311044a3400f838e0c743c0849b0d02273c3b7828312ea0de417190b1115222b445888ab084e132c6bc884d111a1f5c46284490c4616946d8800ea1271c4c4d589b92126266a285cb730a1635c2849c9dd139e0c8e191892ca01b0bc448f4a5194a2244a642c6d7135d315e1838c848e27262400585c713561c4c8498c57093613643b78283201a1a447d18f6d1b5d40361518e2e98af315c4e04713801626ac3b785c70546424c00f90570ede0a0c151801f1c3230543488fa31eda1c4c4ef879b18ba0d14489891910321f5c26c900ca127002c4d5909320ae26e42e3828313561dbc30186050936136401486f91e32109c1d985b117fa1e4486a50938c0a180c3b785c71e5a424c4ca80291246136437c8f19076616c44b58b4d133d424e7968283068e42c449688a9109a05f2841c84b15e63e7a82bc69120ad41f60028007054139763b78e5c96df2dbc591506d8ede015c2d3850686471dbc19150478f82424a6b4c6431ad11cd63c687349e731e8479c4ce38ede338a786c5ab2205076677e81d881df000c077442d8eee10b217cc4f305f139660018e58979b0ecc7864ac5826e2b123cac78917990da63ca8c42861b0da41864d238f7a348a7d9c4351f653dc63428f709d871c547614a1384e6284a74ec29b1d393a7e37d90a50c9635d456b87b30c123a7a816cf21166a3b427abc6fb0f6617bc32585f90f6a04dc74fcacf0cfe00a412886bb1eae121c74f442b8ef610aa51fc77b147d323e3b78c8e86471f041914cc58f1e33126b4c77b1ad1402e7db900a8e6b1dec39a4eb18eee3ac2814c7a120513ce67988f3897871dcc5e14ce385e2338a457c2e3115d20ee3b7883a95f3153c57c4f4b8f4240b2762cf2b1e9504062a5810081df3b1407748358526290a374c2f31069147e3b9851e81fb159c07e442d885a1ba272cc29b1cb140963bc90b49e9b09cc8414d8b85de362a786c7071e193ba63278f4c958b008c5624bcd8ee22f323cac7951dd132b63dd8cac9d83006c760430d802e0c326fdc5a71bf52c961818b249a870a446a1417d8ede05f27fbc2591e2d2e5e3bc8b9686bb006c1ae4fb38c9a3eca7b8c7791ee13e5609b8f949fd713e47fb47fb8eee1fea5ecc77917b13a0e2cd8e82974315445d04fdd85f642620fec01703f930ee3b88c3a9f3f152c8124f638bf6364a761c65720d93abe7cf8e3891f31de447c418985260622509c2331425382e26d8f1a96cf193c5b34df98a9e3b0a657c775195d3056190904686f70f0c1bd4b1b8b5e41f2522c7671fb90bde17b8b1a866312dc7b1412586623faa081c125020514de3d08c1488c714dc6fc42738466382a005c00b1d4209cc0058463219e)) (q (ReplayFast.packedGroup 6 0x52448b855509963c2a201c9dd0dbe24b42ab899b1fae052426588f0860b360c05241b1952606c405281c5001618042fe85c70806159429883050e13221c53344039526004c0d881c50016171c0528af7060a0bf43498784860b0d9c7db830513ca26cc4d189d713d6253c49a89671d8600340a4855700aa36dc47a880d05de02c2182cfb7060a100c4d4895d0ede1c22182c99312aa1dbc18244039f6e3b6c20189ad135e24947cb81490ab630ea201cfc506ce3db47db84030ee2407c48a8bcb1716007c3b78db7126d2e2e6db893a95ef3f7404983091cb2033a549c0a5038a002c30085fd1ef2159429891071526221e5678ab48e13261c6e089d0860b25fc6e0899c8363071405284f30362435c3498d2f220d06c605281c5001618042fe8307036214c479482db05ba1da414c829b077a094412c8e3f001106c605281c5001617f4279903703620c14883860f051e2a4c6778097812e0022201cff3125e2584681898a860b024c182854104a209647248e310d750d9e86089e30d122522110c5971d0a16420e2cdb51f6e0294279908106ce277c20190cf014a27642b2854704420712201cfb71b6a0294279908106ce277c4ec85650a8e1c2420188870443171c1104887814a13cc7e289d90ee23ccc595899b139e27744a3892d001a052417a84cb1b6e221c476841b101241c42a24a7f93a6431c66686228443266c4e789dd13b624b40a484cb18750716052856509e6420487785b30b6a28841108a1d00de106c0e2435d999a1892110cfc513b2266c4ee8975070a1a0c47b41c58aca00447c885450136008c099833f20760d746208221038a37a2201c4f317d60c1c62a8403206e29fa201c53308063b6470e4a7f860e31542798beb052e151404c802909aa11642038a1d001205dc1a08587166113562c784bd0b6613521b3cdb51f6e02942798af717162f042e386010136150420d90cf1eaa3edc4ef8fc52026244c48b891911aa23243eb90a114fe26ac7e28f3313b2266c4e789dd12be24b4330855706cd428679986810cc227625e0c4f30a7e42845e0809b0b2e16440128e8497172e2c5d4479593b21e544ed4e799656273c4ee89db128e2dc44868db6971702942798beb1b6a0c1c3c2868118aa40dc7db8b8b13bd315614b83a91cf12e2e7e28c550836100c0048e5706ee23de4ec89db0ee223dc5c58be495ef36d40528d8115ee42d286ac2e305d224da85acfb7219d12563ce849514392d2e1718b4a9877188c5688c3aa03b04440395013a16a404c85a8c3b2039420e4bc896b12f6420c49c5039a0721e7422d8a1ca14313cc29e853f07fe2f042cb5077845e06527e0c23103292c560498b148923124420c4af7852e2bdc1848cd70bfa41726dad0a11d15329656782da971f2f2c5bb4b259b6a3f02468c3e507be04340ac40a5814a26e2285c3e70736376a10fcb8f0f4d076610f8a0e814b234459380a501822342052c8d103b202941ce835b160a16cc180cc4706d102964e789ab11a207645828b23144208b418090f313be152426c8b050b323cc45fd85d322020c6418d836906ee142c3dd90d5014a244c45589768a1725944bd850b1265029618d83190ba6152426c8f3121aa43f4489889f115623540528b2520ee3292880c549160a16641ad8f3107be0f9c1bb813b219a43f62e98bbb21a943ce1f988d0a1d741843bf50e7800616d4510818b200543562e990b4a19f27644ee89df128e1a146e650b59f8a1eb257ac4d915e94276111818f045e38aa84dc42717b1420e1348c3ca0ef3f947b8891a9b6b161c19f4aff8d0636d230dc59907920f341a2861b15fe1e72831c63d10310a162068284a08f35141074fbd863e1e027d1c38104c20f32487c4cb121d3e6614b82d69d4b174c752490f9bce1c9a38ec427121d0f3e30283b10f6d0d9e3e082f10292188c38e83cf079a0d441a9838906cd3bf645590b09dc305143104e1d852e2db2468ce1d03b23a2c35e90a113b627644dc899b139e27743e086d7099627fc34188d09d2b2fb438f86d712953a2e84e87969c7f119435d4e1d9c0e07626efc2d905be0c1c0e041a785c6216c4558da71bee0b240d3852298d71ea43d283770daa31aa677c6511c7d315e2b58e1c94bb26244ec895f001617bc79885c7135643e42d58e031eda277c7e28c5714ba26e262bc5ab0f3635845268e03001617c417e90df05f2010a52ecc150f5e244c4558f9e83b3003c0ec8ddf14ba03044b04a5d818229725abc89f0a0d030606090fc94bb002c2e3895312b2255c4ae84d90a922c9c4b28a5d12ce1e343dd8bc294bb002c4ac8b2712ae25742a484d90b8e180c3028e9500521ed43818dee8b6309fc7458c1a83b30764007895f1d423cca0ecc9d91312002c2e3800f135616c40ec890b1e623edc54f8a5d16ae25644e08995137e2fd469086df032e244c46a86830cc52fe6769891c96af16c40ec800b12162a7c5fc8fb718ae2fd455a8197139e01d426c8fb71e62171c2a48525115a22ac51c89130f461a0c5ab4c5789b2259c4ae89550f1a0dfc57c4bf99f6e25944d089d513d62ad43c6837f15b601d448988ab19dd297652e89b8970324f47b8896a94bb003c4d585b103b229744ee86832135297626c8c151f6e259c4ae878d15f107662d8800b0b8e180c3028bf903b225640148a5d14d3) (ReplayFast.packedGroup 6 0x19fc073816f068228742d98a4d0b25116612c870e882f1e24351906b17c90ce614e8eb30b06082c3ce8a1506810cde20c8a230832105c3b68beb066e16442cb85b5067200241ff845d04b2095433f43398672002220cc4fb2031105e00484f90eda105c19b85b50b2e0ce41ff8b248087381c02144178b1e16440738de907fe0022021c00b01ca010a0fdc43313f9039654283048087002c021841709e616cc50e81fb086e15145ef8b4301c907ee2d981fb0c9629120fdca210b6613cc4138beb187221e414e8a1b03f63c4c7be85871649105e2798a350b222d0c0fdc76d17d60a747898f908087002c02187690c9a193c00480e9146a35145104189935626e44e78f2f12be323c825404383f6010c072c00b004e00942d98a21083241143b6829d053e286c85d843320a21352021c1fb0086009c01284f920a2163a021c00b03f62ea451a8a1b0012105c22c8ef3096212542c9804306c20624072404380861a3c3388c3e8473257c14089748087010c0cb81af03761e0417089df182e2ffc7db8c4f19ea08e44688f2f12ea27741408b9088b328d4004800b14a611641b080e488b307ec51a800b143600245b28a5308b219bc25a8593187f1e6c1b183331c9911660fd8a350016002433f8c3f143a116425e848d0f2d2d960058a3503f600245298ba91f6e19dc5b286d5182e277c627c99b1e5e39e25d4ca350dfa38e48534b258cf619dc12b870e83f7002c0fd858d8c9616342d98a4590f22d0a2c6c00b146a2d0a2c3ca21208a209c2048587149211763878d9c83f707ec4138a21208a37045f585b3143a03942cc845d09a727744ed86d913bd11764cd8fb71c3907ee005845d146a37042698b310ed613e421c84170012292c3878ba903f629142c684951c2e3f02525c67f1fb205bc80d48278b66287451085b51406080c592445d904e1dac62786cb08ba1e748108592904f1db44138a4b0d9a1e726e0c00b1b82192c5a188790b6628d26e0c00b0d1e37042cc85b5144241145f5876d053a0a7c1488009067238c451083ff0b0e19dc524870e9c63002c3478fb7209a06cc33c86d51336387660b897512be26ac4dc89cf13be3cbc6478ea48673280c19c4dc18d1e28d46e084f90b1e16441ff80e71bd319ec73286769b8310e45298008808719e425c867a8017010c00785ef001534be1bd900c94bf0c5452f4c55860e3152007c043001e17ac005c0a5001533363428b7698ff0a0463f4ca5a03a344262bc99512d6248c26c8db895c70024060c29f15c5003e02180c1001d2ec64dc89d912ea426c4a340c18182382402140e585222ec419d80e501d2088c80140eb81d62762619cdd5068518a6314877e980f08c40c94ba983f641642c841fb946a08140fd905b001129762b5877e86db118c7f540c180860db4007c00f14ba03044af436d808616ac582836c82ab0c6c0aa8c5691ef042c1f3448794ea0e5c181862b07ca3e64124802886db010c2d5836d0b8e36d424380431eea1f0e2b5857f9b022ea2243cdb506da171c4ef8fc51e66010c2f885ed0f361e5c86f8365143a121c2468e251a6a241c2a3857f0f860d9c47b8b2713261ef44d84b279c52276247bc9bf0f7a2652468c78913b51f0e14b83071c3a2b3c16c457f9c4a241c2e389df052e010c2f885ed0afe165419682df1eee065c1b387948aff118c82e8fea86db029402142ffa10e25ba150c2811cb902962d58b631d162c141b28a1d091a293431b8633201e15ac0ab4043814a010c2ff87c3014a010c2ff800b0bfe1ecc6da87b7079e0eb47378a59096a2bda021c1b1164e15fc05282a1001618040d884f316460304420884318d20bfc7aa8043144209cc11683e706324312021c79b06da3da402142ff8c0217f453a82af0a621a4c17f80288aff0fcc0d8436984de0e7c46842a1854202940d8884306d20c141cd84f307e6420404d83990afe106c7bd85448aff06c4593836906ce0c141bb83f3139e15fc4ee87bb13bd15fe4ef8fc511ed0da60d883690149142e1738b9888bf0c64348878086d30c64591835b160a210c5108f4d04e2142a150c1b1072e0a8414b8303014a335c7cc84f317d605cc0e08249049e0d0c61983e4860b0da458242a1814a06c41818ab701320e5c385829719ae13cc1828c551cae00a4004845f1e1a163a0fec0930612329466b41b1836243e40528ccd001617f40d8857f1eaa07f41508c070d2238ba150c4f30f361e5c5668adf020e16542348005000e101c1508c388aff33340d88e1913be3d9c71741fd814a333400586010bfa06c47238a210afe07f40144d11a11e0d02666ce0703611cf63a2873d049a09da61dce270f512f06046854095ef13cc7c8859691e30a746884305860e315481b41c58aaa156c49241b1838a06c41828af7139e23c44c88c9b13ca268c4f5897d129e24d456088f891e30c140d88af71eaa071400585c71f6e23c4489891910b61f5c5e08c3b18832e2c4c44c3b93a226747f989491da624ba5e0d0cb131d2e2e4cd897511f2251a57bc30503620714052869315de3d548054a93930e26a44cc892b12ba0d1c0be48f19faa23c253fcd01123923c663a8fcf0f59221e18e8b02880729fc4cf4305939e0714182800b0362171c7db89df0806264c4d8892512da3e5c4c08149149e156c4784403880626747e989e3125e))) (q (q (ReplayFast.packedGroup 6 0x6ce30180c103661be40058f190d16308a0d9c6030bfe030400581cd03662caa0e6c9dd13b603042ff849b0182002c2ff860301ce32940e685c7191e1c1c11b81b3131226e44cd87910d3e1d1c3a789cf128e3d844ba83790d422d646db86bd0d361e641a2834e8d430ba447688f510b622ac3eb82c9058e34c46968b490102066c21189fa8d3f1e444e789471ec225d4174837905121a7c43988c511da35ac5ac8f1f1b6d1a7e3bd84d910b622ac40c82c71a5a18f45874211868e22ba0e6cbfb036627f44dc899b18362624108879112be273c4a38f6112ea0d1c74084cb06f235fc1a78acb10ea1a7c3508bcb0399084626c89890f22257c4a389750ef60de41084ca5818226aa647c2fd051e3bc20d9c68f0365315e7cb89b08a031e6c2808796989f27444d48f9f136d12c6258859698932b3c090867e916b27744e7892d128e3d8445a899a97672ecc4af44b189620ffc11046a9875e4222055c14905d602aa353c6a70d5130fe31e876c976725d47e38584946f13b42c88d071b35284617d82d889cb109c03f8be714222ecc3af876309ca1b843328d7d070628da412c82513f130be00980c68a032ffc2804c278f362f961198f6897bf35743cd4bd989961a8c46e871e8d4f1d643534bd58e0e1eca5e4cb5b139d06ce38381b30cf22b8e571867c975325cc46b899883f719340fd802896cb296c59cce7b1dbd292e34586f10efe1bfc3d987b50c0a0edc12a8a4b08b92c960a4892c95c7193421c40c1818213a2516c64d0ed9030683f80c102aa28b255dc9cf19c224b2525c67d0c9a0cc2524c68f0f01288e01489fd87663b2a4f6c2991485275e33582da93070bbc48d410b82b6042c08785148b5b15a42768e1b00d20c542d685691f3a27b2468cbb50c4503060608db509d10306060860320fd209e2b48d8081830304602870d0f661814014457f876e1ec4097859704420014003840717a9030660280c10f6a0ebc27440c18afe030238ecd5b163515fe2b4857e8183096412980c10e1f13b42d790a30f36356c6f885188183030427446ff8c062b5237ac5eb084e1d7c5f346718aa21a1438e462d87460c0c64145eb884e1ddc0d182ed00fe36645ec45938c0a364a2c5c4391bd116060da83071cda30ba24ac68f1531121e2488f9c88b73a845fd44199df6232a1e7c98313023d044b48db912410d5662b8992866f1bfc35d40e780860f3c0734189866e257a073c04301ce180c005802902ab1c1c61340e9a12a056a073c00b0086027c052cad50051027e1d78e988087002c02180a50c9a193c325809f01ce04dc22d409f9c0e06240058043013e17f4014839901c9027e005809f03120294325864f0c9a010c485800916460d6c2088e2a813f062400580a50c9e1da43b380430bd617b42438a850026055404f8b4301d24274014804706aa32920c4c00b014a010c0c4866b1686160420c85fd20aa3a7220cc00b014a10645a1804312163e4c052800b0c962d0c3278043121628841b184948b03002c0528b4301d2192c32787690b02344400580a5168628741b18a210409162642d8b4a8b030efc43c4419808617b400580a50ed22d0c07480291a2216ac50e8205949a38920c4c043040a062425b86130a5e1dfa0c4c00b014a192c327864d0ed2010c0c480270976002433e80e910f2164c1df420580160294325864f0c9a010c2f585ed087206260c48acf08b219f20c4c189005219f4004824f01810626819825315c5029600580a5040a062402185f10c02106226acb731255116e0118009053e21e220cc68b14ca41843c041898016010c102868b024a062459c80288313029400582050d16010c0928de90832184c21a845d13fa06240044419824a40bc37a826f165231243169084840b010c102800b026e0394052422384460d02102c0a507e60294021800b01ca2c141cb83990b0200a481984d5096e367409240a59c0e02920c4c6710181049625b84bb0ced0296021800b014a10640928007053a290c61c8589040a008c09b90110e1e10e452541258832288c0058419014a010c5e48beb024a008c2f8860101ce04dc0048fb7182e162c387845b1b3a0ffc68485990312277a2c5c8271575116e5f58043014a04943008c170be23edc005841900122f242e38b2508360ffc24d8d090b3206244e08ca713ae33044f5418991a20622092c00b008610643b68009005204943098f131f6640fc2c58a49067e288422d8a1c8b1710642c0858b2072124420441258b562d8c50e812508b7116c2ca4205805208141a18259148b10e46324a158eea25d24fec613048237a243cd0470685092612682490cf119c612782530cf10296021800b004e405c25b84bb0cee1a3c052876d17d6396a052c027004a1dac512858903763902021c0a50085164e16787808b1b257c2c2c9b912ea2d844964337935608e419140439c0e0cdc02187670016193c326800901d2165c51a84850c96009c50e84959c5610447454043892a0a743b68043160a161426a404380861254005829d0eda0cdc0138025077e161c2c6832d0b0a1e6a2c6c4d50b25161e25a84b116cd135614e85b3144228740ffc1ff068112560218337144a10643b6905f001111766f48acf14b219e219cc39b073200a219bc00b0b1a010c0058419066e001c14e8a4318720ce422c84391fb2) (ReplayFast.packedGroup 6 0x1bd63b98d8f0bba32ea353c4e10f1617745e14675918a227c70544cf8606123e1d182dc8657415c39f431783460b94140807f0dea08de5c282ca83c3145c2478c1881430c5c1f083e707460e9c0f080a1018d035e61084cf0ce902262178e9f0e2a15bc04487c1133603565708a6301532ffc2544089899610bc74f89db154a251c5cf892d0b36071438a8b2b0112222446188eb16fe2aec31284570f22103c2e785cb028a1f7a044c4cb085e3a7c4ed8aa5128e2e7c496859b038a1c5459586570a3a219443e88df0112171c2e785cb01520354312813b0292266c1878d731312035c44588ed08ae1e443ef844f081e1afc3f840d78f1e1c545bf8d29081e220444287c90f9e084c36081f1046e1b7413c86a70d4a0f942bb876106ee0caa06ac8c5118e222c5e58b7f1a52115c20788828153171c5cf892d154a251c006859b038a05140298625118a20243d980b115ae371c1768ff712e902263c7800d0996166c26d8ce10af216a446288c7089e114c404888b179634a444088851006115c3e4814501ae014c06a80b101520bb404444578d8234fa217c59b09b62e7c0e28aa50e2a2cac32b851d13be24b44a384cb0f161eec2e6800d19c2231446188c71182227c445887d179629ec5bf84490af2103c20684a1085e22044488457195a2dc436087470f92014c2834a9d851e0c3c5fa8a9d006b06ec01a4cd78b9a2e5264dcb4f1b6a0bf464d40e9862a0a3c5d78cd7025203a22c0c68f051e3c0467985809c4b3aac33d4e1d92fa27044d98935134626442a68dae9c3718cc31c8e17821e055a1fdc273022a194424783fb20820072665cccb122d381e3498aa68cbf09a434184cb001a052431288c5118e20cc4458bcb16fa112432f8afe899f133c00d82769777266c49689c512ea05242ad8bba9be32f944964a9fa18e267a01ac8cb006a1062483c28f05fa242c54f8bf5156a06ec8728005120d3116489885b115631145194dc1932625b449289b313023b3c4d34db58b323b4264dcc9b14ca151c11190f90d162bbc8168a6d1336273c4968ca71b2b1efc4ef4ca7938a05244ef8c770b9a18844608a7b204d2eee2e68bbb162d088e1488e0506c21e6456f8fad0212088a64dc68b161240b4345873e986b329c06084d9986a13644d24c15993630547e74d9391fa26d26b5c06f02261e7a6b3c971070a265a61ac4d918692e6e49389b7173626526adc2491651351673580b095cb1b8c57280251d5934de2dc8bde8b132bec1c285891225342e4b985cd12e133d68148f8b0eea25ec4b589690db22cfa611c4eb0a8214f409a8c229947328c7564c25984a3f3c3d34ca58abe01b465286e28f131e243c589c883ff0a740ff4ce59a6e16bc68546e38abe13ac3714cc18abe13ac5538783104e1a3c189830700da3294371c6e314b532962af84eb1846328e012813515ca3b7a611cead0136145400285c1082930363488aa680db13ac28b806d006a001452d8fef0a812f9603f877b0aa23722585c79b15831b3459a41618aa605824fdc093019d1096210842513f529e62cf8ee094af26ac4e2859b139d292e0e285591255288e4af89c5139e136c2cd8d7691bb1e643cb836316692126325882d8d1e1602309c4d32155183609a85d08bdf1da43b584088ba3183406086128953124c2e244819eca102424084a908d5136626d84d9136913963cb848d0c75138e25784bb0c71034603583150ad2359c068442984ee091c125833a84d7136c4e642198f321e5c0d9c5bd1ac1058634184e4823b058411d8219035221241354021835220a441687c70042138c2e884290a45046e08e811b0591030606081b30bde002c0738f5717d11bfe49082a112a5181642b8b0b058d164e7d48aae869f053485441b3818206cc1a7800b0dfe288a1a7c605181906ce060800b0dfe06cc2c98d6f005106ce060800b069e292c26181b28b2f273c2bfc7c113b90d3e06080e684233eb480141b38182002c0d987b30f6e1bec6118a791846030400581b30f661bec3db8bdd069e1dac27c84fb00122f941088a2106e2439a108c0c1001606cc3d986fb0f6e308c1da8bdd0b260d3c27d84f90012295c52980e71312266c0098767025204cc1bb8501137216d40388b87063e03243be867b032e27744ba8f6112be1dec108434f83661edc611812f076a164c1bb80c100161ecc37d86d515aa2f74073834f166215fc11085970b3228842da8fed000a11341b890030f3209fc35e89ab1336273c46e856d0efe1e0c34782e113ba26e44968ac112e9237618a8b0905861a04347804919461d243a589dd13b6251c35188dd1b6d328e24d89dd1372251c5b48ce51b6d308e060800b03662b541a7802894af030400581b30f661bec56a87b714ae29e409784b109f210e25f2c7970f362f947a94ac1928e2b046be4b4990ca3e0a53cc4f3026604bc2588a78961f05bc0df4acb94722e5a252c7e10fba1f2c252808115cd284632788ca8e431edc5208f1684cf099c36087208d430a3c35047918dba328a350c08f14211a7e36082650e4112963f487c501021292301cfc712e917fe1d687b68bab103c3ef434f836603045ea800a84ab17546ca42518df21eca0e6cd15121d06ce3028603005203040d9800b1aea0304005864b0e06180c2ff825504a2354474486ba836703040d98d6f0015)) (q (ReplayFast.packedGroup 6 0x9cc4e0c5bd1c911ff60e68b048eb705ac4af46259aee249a1acc9b50c4a0d621dfc341067604bc1df462595a23a621acc995162e27020bfc813102a1f2c0bf87cc865726544aa896b1ae2248a0e6c0e70b3205ac1ac81cd0c4a021c348832a810f1a4470c8d8303861dfc2a38087132626a44d3896d124a3eec4d98e27162d021e348877f0a8e1e0417081c31b06147470c89cf133631546ca8ce10eea0e143ad8913122e246444f884f10b623243eb8df5190218840a48141123a1dbc1408b4b09be36c43fe80868eb72c5c57d875b1a5d31564b88951123e25f426d90ae8c4b273c0738e891b0626ac31281cd06b205ac74e8a2318aa25ec3e0896a98ab31547454e9d9f6e288e4968a2313353a2e63685fe9d13273c744868f14921dfc18e856c9d1326ac0e683590b323a2a312c9ab039a0d642cc86251d12360c74589ce9d3326fc4ca87c117293a2e4dc899b13ba27643e08d789d1326ac0e6835901ce05ac2cc89cf125a3a2486c8a2312a93a2674484db132e272c3e08a229d1327747488db9941e2a044618b948c4b1a3c524877f063a18942b64d9f853a33de27e8a42945f2ffc3cc467592ba26dc4958b7b145e36e2312c0e714920c744d581cd06b205ac2cc8c471f6e0b1467087750c4a359c75e838512aa266449186751729189667b8d2f0f161ea44898917113e232431289cf141e339a697c95b132e270c6bb892899ef1d6c26d87a9138634ac4e54ce1939a136c7da4c1f95ae307a623cad7148e307e3db8ecb183d1eae4d389a9134a136424d8d91176a2d12221ce75148e1edc3da870318d90d8638f88ef0c3907361ac80e702d616642e3836112ae264c4d489a70b9617342e785c9136626943d987b7148e360c0e18ad71cea1b541bb892513623e9c4d689af0d06202446388cd17961f5c0e6835318b50d862e3835901ce05ac2cc83610f6617fc3db86d504b20ddc1d8802914b2125c3828a410e0212642e387ab1b06110c26b87550ec6136c2a2895b132e270c4b889cb125201d469788091b3e0b22221c44315022a4446186250ede311c5a38ce1139d2d1e494891f125e2d1c4984ce190121dbc4ce899712d6267c3bc863f05021e3c0ec4c47939625ec4f189e7168f0a043bc8b4690131f04623462592ca24744ae90d9188e2552221d0bf19c225844b2891d12ba256c86c895512c61de434184cb0b9e0dec31288c5118e202446a8bcb175a07340a1805308861412670c76f139e0a04507906d124624a4499892f1262173c3e087790d061f2447581cc988f132c31249e58ece1da40238b428f57151c6c08a4a86c3039c65a435981ce16644d5831906b6310c2498c47150a17141bb8397073a043c7aa83e704b609d41ac87ab139a270c65a89cb0f761b7c1b0891517962bfa3d5c9cf01ce310c249835b188e0e7465a89ab1d12039c2cc816b150a310c249835b188e0ddc1ce83971eaa0c642e2810f07ce09d41ac87ab1226277c7aa89e48f57227c705896712ca33dc3c587bb0f56245c4648ce09d1324b44d580e70b322a14621849306b6311c1bb839d072e3d5418c85c5021e0f9c13a83591086126c6388efd1226277c4f2c78b21da1eba1acc9d1138e27944f185cd0f161eec69587a886030d641804357867a0d5c084801c9d0b0d6c5828c43060a1b2c623406180c2002251ac00b135a271c3ecc7d90b322c12285c2810a15153671c8a35001112b62a684ad19b5253e4f289a312fa253c47c89909d030a3c17e8dbf004604cc0e08bf49cf742540ac45bb84164242035c06b0b761452369cb350c66380c3cb848d0da539e601481bf202d063e118818e926b24d449486f5124d37ae3b58dea9a87192c37d8d431aa139ce47787249cdb17344d44cb593be32d44e74e6b98ae1872731cf130cfe302c5674e5d83ba0f9a72bcc770f49302e09b8c0a9c932ffc87b86d28c931a3c536416786b20e6c1f140f78f1a1e4c4e080c1136900063ac847b064e0c9407b816700021f2c5a287e103e21922720ca8b125a15344dc4e3f98e23cb45454e318ee6436c2914e2b919e3c9c2ca4e1785fa0c3c5454dfd970a363a6ecce170c6536d66e58a6f1b1d20fe4d180c1132d0fae3e3883f07d614226a1c05b0d7534fe345868f012134a62708eb099e73d8c7388cbb805217e47394c85873a0c12620d0b31d752fce2ee9052978705f4150896a97731e6c2df8a1694330d1c19189aa880f1adc50c8741080e13342334b0b9c8e2cd43628799044a16ac3758d8716152d2642d8c4096171e5c35a86b70b7a19442334abb990a26c2545c9b913363c144c448bd9efe1ed425d87b69123105428b4889804e0efa1b0c7710ea20d843d4488585fa0af2441c55117710d863c586df13950a4649789e315d227420b5c3610f360a440b580c10f5b16bc021429186c21e643cd84930522000c3d68a17003a350c01bc0371d811eb600b81131bad05ae1b087990f36124c1488dd9044e2f4c00e8211022605ac6eb47518f5a1d443d54881861e266a401cca9080219ea3f8ce711cea37f2312c1490ab618920edcaef01d2398c0ed80128fdf173469045938bea164a3e7c3710f311f263c788bc86fb280c3ce42878b36136c545413d91ba287c585407d8f26036c09e837d0bbe01f45a487ee80670a0c27080dd00f2012c143803310a5199e3bb8bf30ccd) (q (ReplayFast.packedGroup 6 0x1f5c5fd816b103a266c4c480590e2a2a944a38b2b1ec206641a28d7f079225d417a90df125906665fd816b1312016438a874d0e8e1d245dc89db1002380415e8c3d0d7a1e7c2cc857b1682036c06c88b30fbe066412241d1935601ec4dc854b17f605ac4c480590e2a1d343a4830f06d606144e285dd0d4e27643248ac9128e07442b580f9125a200441086f512ea01d41478a9d14ce0aec1cf81bb1dea063c1f386310f3d07464d5894717f60dac1e180590e9226e43a6854b0a3e1d1c4e7856d01460c343c88a1713b506161b587a1001e2c8c5b183f30c921af44e789db1d32251a03dcbfb02d6016438a89ab00f6277c0c2830f1b0a0dac42189cf0f760b4421789c5164621043cd90f7144106164d5807b13be14745fd816b00b21c543b7899b103a1ef417489cf165e29f45548783173e1a044ba82e1062624b44a38f610726171c18589c50bc617840c281b30c25061600687bd12262464419885b0fae2bac0e8828b03a606140cf8824872726ac5fd82e9139e2e7c496851d165e1e0c1898947001a0b84554897514fa1a0402c807b13be266c3de816b103a26243b7874f0e9a1d2c3a387491a422e4448989111232067c0cd883310b61f5c5758b5f072635fc0e9818500ea01dc1a28823158e2ee43f487c5138a276c229840d083a0fda174c059135601ec4ef899b0f7a2fec0b5881d13121c543a386150996155416883cd138a13cc22285990b4a169c2128d21122a245c48c8bcb11921f5c3118149125a2bbc0ed8d710d0225d44a38f6116b20ba438b8db6884b01644cd87bd17f605ac40e89890e2a1d3c3a387490b8e175c2ec84250b22379c3d380d3122224544328bcb064e2dac392444593561d1c5fd816b131201ec4ef899b00b21ef42658555079a271438a82d1103a1d2421287a7122a245c5e588c91b6e20244a38d711259109675088008843332c69043cd8fde17342cd8cca85a3185400589c5196a295c418407b93562fec0b5898900b21d3c3a38749018227145cf892d19b6266c1e689db0112276436b868300f625d416889cf14ae132c3e08809118a230c46388d510ca237c5e58895175a380415e871f032e108435e8bf50f320ddc1a28327064a07d4459407b935601645fd8cdb011227641e6899b173e40ac49680c1138a05ac38a82c51f8e22f403d89cf155e17d473787b280f726ac2cd807a811303044e287151d4a02244e743cd99b6266c5fd8b9f205624b428e816b00b21c5474f8e0313b2166460789750c0601ec4e78b2f043217d43698233177101ee17580590d0626ac5fd816b13121d3c3a5874709961f040a48809118a233442d888b11aa1f5c5af82c7079a0f2c7d1807b00ee06941a584250cc21114370840f1bcd303e73a8e77181d336e02c87150fe2270263dc95918f6174c0608966904301fc1768b79170a32ba0b8c17119ed1e4626586890a962fbc4898915122e22ac5e588c919b61e443118d17104137d62e48d789ad710d40a34cc38d1235da61dca3112850ae615c8d6a91ef39bc3d981370ba11fde3de8bc480b301644ee43ed9f7226847138d2080b326ac5fd90f91d66295c4e7816b0aaa330c1588059038615944ef8cb5125a0fb45368665861e14161b5879909470dac56f86d10e6e23dc48043ed8e8e1d244cd881d0f7e30ea02cc9ab17f60ac44a38cc31d66273c2aa90f914ae05ac4c489c50ede1d343a587470e9226e42b6849901460c545848b4f0d0227648588e29084e22a44568a8110fa28e42d485791a1e199406d80dd094606843f48cd10fee0fb402c850499873acc4e78bfb1bea29944ec897502d6262487c89c50e9e1d2c1588ac915e2251c4cd8b8b125a216c2f5891313722c5c482c1c313bd1b0603f890517c90bee3cb8cc30f310af63a587490d8207c4352405d80ba0bec15e4eb3a05a2fea755c1c30ad917ee2fc85fa9d4b2abc2b185f50b26311c56b82d1188136de3448db69d3b1af43524e9997de243465649c181822fec06a8a5f061e0dac57089c114c53a2e34987809d131edc3da90b91cd712ec2e84e498d2637ca168caaf0ac617d41da87830f660b44719ca590a8537d65548bfa9b872e145f24d95862a3b9213cc3e107ce092c13c4d779b6e24345e24d718d1e221a69ccd39101117ee2fd8028882f1d1c3a5841695b310e47798ad89abf12dc09a80289ab3001c3278ca88ddf1bb43778028911300944444d2f8512357c5df4ce18ece1ad425a86b898ff31fc57d48fd8a46149c2e488fc8fb70ea43ed406780ce045428a4907943a170470242f985fa0be40b5816d120e3f9a1dec025004e0ef265fccbf1bf127c64f88d58906327642b7898913be20c47b38ad313b9315673589a883ab1a3c34881d518aa06ce70181b31771315628e8567001613642b5854713fd29c687b87ce93ff147479589dd13b224b44ed8975084e27fc03f8dc283ab159c2b583130a8e0a3c5348c551c6607545384c558d1e14742b38a691e620a3c005869102d60c4c2a38ab505b60ddc0ea8f3b1ac216f47018f6d13be3f1462a87af19033bf44894a718a3a1a3c00584d90d221a040b583131f0e2fd4533818d06ee01d459a8e031eda29c44ef8c558bba2712538c51d1e623e242928fc514e129a6348831302ba17e42fd8a690051057610c856b163a1ecc3db8ff70e0212bc5ff815d0c6e) (ReplayFast.packedGroup 6 0x26ac597895f1e66003c4e284db03b224b204ac89908da313401481390a6602545a1867684a30fdc0f186d117a6288459b8599079e1dfc2b283f70f0212a418f40bb83c61b445e98a21166e16643c083f70176415c0e6830708be09441aa83cf996a021a1aac4d91c7d09460f186c50da228845e98b370176073420e83f70f020c1c60d845f20ae1dfc2a382e1001e166435e87a1038610cc61a816702ea1b543788f331e56215c3b287f51032206c42c88a910aa21a447188b715222a4c85f820f0b8e31ec3db83770592266c8648d931f561a8c2bb8f82841f10741aa83cf1fca2d7c3528b411b2505d63da81370f65059e01485d104a102ee0b38433038602ec1fb877f0f02078c3688bd30d8a2cdc1398adf0ada0c2461086f9005225d40e18bd312be288414089ab0f4230d40ba87b70762126410741758b8e04dc0ba820e88673164520420f9e563ccc007841d10ae22a44dc8f9f13b105d60848de5067a05d4107416783c61b1405d8f3307ee1dfc2a386d117a6003c56f810f14422cdc13986cf0952059c2b28c7113be257c3c4897505023dba0b3c781063e0f8c2198fa50efe059c2b64433970630820b3c3e306ee42140b3802918b210cc26b9081013615142558a590e8510ce7aa8239086512a60f183f70da22f4c5108b37055e2fdc4ef8445939e32d44d5899b0f7e288a219c9df0f123ccc007885712223cf465a87ae8177078c36286d104e62b7c0848781017611145fb82af07ee1dfc5e98b37086615b222dcc891c5d10ce3688bd3166e070c2194445852e0cf41d583411b520b3c37981770cf110ce4ef80c3084b266c3df91048187147459740bb87ee1e043bf81e315be043c08486d117a628843628b3704e6166405d831f07c60ddc2b6851d0386030c36a86f3073610744ba8b2f13be0a7c4d5842509b62712212c95f196a04643d78a27141d0a7e3ba89de818730840138437162619f432781be81771dfc2a38781001e159405d84d901861da43b5827f084a39a414f82bd0012106c2198c210daa1bc43798c71182e182c09c837713be11143c48e8c888b1d6453989b88187030c003864d0eda100415e40c395b211143b3864f01860022222c76d09fa0af2212c76920fa2b64654867704ae396a1fbc77f0f020b840f186d117a628843628b3714da0bf40b582b116123aac1fb441d9dba26343c989c887ef151c2cc8c9b083a0fdc2128991051225f2212c9cf13361efc5dd441d84d626ac26d8997138624a43df8ca684d709ac4d943f79eaa3ccc7b68c15001e1d9443089cf129e0fdc2e68d0b1876271a1fbcf551e663db4007876510c2253c40c8913182a3cf43d743db946a24ba1e6c979133e274c58b89c8878b30bc2b643938bce27121b4cb4913b1078e3cb8799022a1dfc0f1801d04561d143178cf083c71e0408a801b03c616f42e0848b07b61cf40e682b106e90d5e791812086230e243ef430d9d7600640878e9285d7008c1b44127851e0b6455c81271cf50666555819885d3124c139835685a339ac3da42bf84de21b20cccb1d1ec6066215ece250ced0a2e1bf87ef196e34f2122c7d5101107ce0a482eb1a7107be188906683a736444778db6830b0dac3cf40a18f3612a43cc407b89322a2a02cc373145d003e4d58bfb02d6262402c87150e9a01ec4dc854b001e074c4cd830f06d602844ef87bb030a273c4e285dd14da2b2415f81d5125a251c349882112ea0a3c17b8a9d05760e7c77a83e71bba18c4037879f0006063a050cbfb03a6266c1b5830f00f6016438a89c115921e0407c8a170ada36540328153061a0a5405041d3801e2fec02c87c1139e08640e98ac11c05074e5fd89ab00b2003c3de89df0f82273c52f807b1372152c38a874d13b6074c4ff8df3155229a472441d39356016400787bd13be1f044e781d30b8e1ecc36a87b70182271403d89b90bb6177c5fd82190d7a297c496854b02d626243a58749154a2b544a38ff7001a0bd44ba8aa310b2217c46f880b057a1a94700814303e61f7a007c9ab00f626e42a58bfb00b21c543a687470e92003c4ef80c1138a07bc4e7849914ae132c6bc861d13b2231446188c7154a22ac43e8bcb128e2cac291857908361134122899b17da36dc35e86d50d322e244ed424597f605ac02c87151382298c3668d4283df003c4ef80590e2a07bc4cd80f9138107be00789df03a6171c3d986d517f6086435e8a5f125a01ec4dc816b131201643a6874b0e8e07bc4ec84270d06198446c88d5108a23b45f38ccd12ea251c6f98a69155107be36a87b70e2a2a9456a894716563fdc5bb897511da216c55141d397f6297c4d5807b1372152c0b580590e2a1d3470b87830f0207543498f57138239044fe81d18bf605720ccc5f90051003e5fd816b00b21c543a387a103a206644e2800f03a60c2c22d8219154a171c4ed86bd16563d8461e41d3935606645fd816b03a220744cd80590e9201ec4dc874d0a96147c4c48747139e3cbc2658adb0842244c4888915122e24642d285a7115621945e588c90fae34c431181411bce074c1a483c50fbe1b9430d41d38e9e1d1c3a48327064a33ec0708813102a1f2c0f787cc833326ac5fd816b03a2207402c874900f626e43a6854b0a3e1d1c2b785dd0d4e372c4ec89131222245c48c88ab10fa237c4648d310332273c52b84768333)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fcc652426d8a7a150461181351d5a145a135c7630ebe13844a1892912e217ac4e3420f92de13844b841e39e66107442b4139822a0434000868b0d221a044af8239128e25d44ec81a305ca1de409c89df03862ab44dc84d91356152c2138f9f0cce22c436a8baa8273000434589d90ef21a444a382e5034604e41638377071a0c144c4413980021a0434589d90d22251c0d182e50272273c08689c510b2217442f8a81147221146698df913b6046434e8e0b135504e63bc8e0901f226244ed838d177e28ec5aa4115821a000434586910d0204e40e18f5512be251c4ba899b138a27644ef81a31b161e2c1c28df713b6216c72386c512261e6458b87af022a273c36a8b350b7a08941158406827304e405d810d00021a2c3488947131226e44ba899b138a27645c5842710be40944228f331bf2391c2dc89ce827326ac09c8e050b320004704849b001e1a2c79586910d02257c11c8947137225d44cd89d921620b9421388a9115a22c457a8a81109a223451c886100ae04046d98bb11ad21f820bfc9ab131226e44ec854b17162e145a2413980021a2c34889ab1372152c4a3898912ea266c85889d9170a23e2086c0010d16301400540bb920e2cea04ac9b9151601ee27089c480630e346be400180f61dfc3c0803103c62b7c04a879b06de3b4470286c5000202ec2b58565061230d44ef8c1b001e030445e841d02ce05d43788f331e561fd451c8bb081770c7c482856d13be361c1288aab1e2d000603d877f03c62b7c04a879b06de3b4470287a10002158c06185650849000604a879b1da200c40f1807b0f421dfc56f836f1c0a00042b5845a800304343c082e1012a1e6c1a28ed10062078c362807b0f42003c3bf854715be0dbc702831f13b60b1405d84d912be27144d5898913720e4c473899b19120a0c0198a191aae228c425840d10c62bcc000908c817701ec3bf856d00620254768878103c62b7c3cd836f063e38143628be9001602ec818862904962ca2086c1e315be02543cd836f1c0a2072070c93b050624da05dcbf700f6078c56f80950f36041c70286cf0d8a2fa42f8800b206218a42f6836d1ab61654326846880f71dfc3c0803103c62b7c04a879b06de0d147688e050d8a30142af85670ad202ec40e807a81af265c1bf8984817700c404a8ed10f02078c56f879b06de1dfc2b4831f058a159c2af8c050da21b144e284991372277c47384e1155609dc21980d70daa1bc479980eb1c1e276203dc41d00f6021e4e789b913361efc56d407b863e0b1417089190fae01ec4e7898911ce34744cd407b92ba254c53f8954806338640f180950f36300c7688e050d9e02ec26b826f021a02ec26b81e315be02543cd836f1c0a386403d86c51da2041c3678139196a02547028ed103c62b7c3cd836f1c32415c3c082e100f6305408680bb0d8a1b3c08384d7027209ac13683550eaa3db460d8c03068a03c4043827505920b1c03a819700621ebc14f86d513ca19e2018c031182a09ac136874d1836244c488884f10ca2a4c1078c2d1b82166c2d2811f09ba265c4ad817f01c10a7e13587550f5e1ea41e686e71f76136c4e34275982a306c42c885b109a244c54987a91b82166c3df8996808f011c00441b19a1a2d0a09cc1b10b2a164425984690c9a3022086c0bb0efe025470281e30d8a158c2b384d917d217c400585ed0c521bcc58c80288177078c56f80950f360dbc7028e190efe415c76883450176158c2b38189109628145d940bb83c62b7c04a879b06de381470c807b182a0ee43628f6d0efe1e0417090571da2306c0868107068a02ec2b689df04da1dd413a863d1e662c4c34680290312212c50282c9058e01d40cb81390a5e19ea13ac00f18361d9442a818884db003c60d896b12e625a43df8cec8177078c56f80950f360dbc7028e1900f61dfc2a39057180a30346388a8a80f71dfc2a3878105c2415c04a8ed11c0a38640f18adf0f360434601836f068a1b3c36286bd0182070c13680bb04de135c03d426f8a32378c7118c0884db09b439687b284db17ec314826c84a33c64123c5fb0f6d02ee3d081c3186a003c060841d117a306c0b381750daa1bc47998f2b0eca206c42a8861108a083c7b580bb06ee387c3db8bc30b8e25645bc89508177306c20e800f0eca215454988610176266c2cd895b12e2364c5a5420f92d21bfc4c040bb98361074007876510aa2a4c40d88451522218440c88e1116e26e485f88fd05921484107409583c61b4459b8bd301761cbc04a81c30f6a1ecc0ba878107aa092c2e88277039a386445e40958176078c3688bd314422cdc04a8247039a09d470c905706a9091e0f186c50da22cdc510809517a602ec56f810904e6091c25483f704a21dfc7988f3318e2136414f89cd13d21e3c137429f9e6613643c4826f801e215c45485472161094613f8c1b08520cf41ea8780848f078c36286d1166e288404a8bd301761cbc56f8599169e326c24d825104ee092c1238de508b509461708c7109b20c0c1ea831b182e0c1420e89b904de09444ef426f860625d2128cc1b001e24b45bc88a911622a04430895f16f6368c302409583c602ec39c872f15be043c08486d117a6288436285990d9e14743c0877f07ee1594128830308be09bc1ea830512ea0a7c1e78897012a0cc433e867702e606fa1e7c41d1836) (ReplayFast.packedGroup 6 0x26a47dd82cd0f161dc40bd837f001a0bd40a481cf0f51021e04380b300f61ffc00d80010d1626ac2af84eb0f0609bc03640878036021a03dc01b00f6021e05d89aa80f7262400d89ab021a2714000868b13b20004348868b00f61fcc4dc80b319321a04213808715562cec1a281150272059c24b86f714821ed42e38377029e2d1445488ad116221f444687d7125a257c4a3899b139e0034179807d0292343c22483c7098a097463c414f8aa624b209ccaab022a109c0ba83b50daa1bac3db8f330b8e2f6c707854f125504566c38f1704a1021e000868b00f626e40598c990d02277c2ee80870b72391c799892d1e7a383a043c0870a9e154c49540878f2639144558913103a021a05ac4271aca2d12059c14f020200043488013016a02cc0668115017604e4086868b128e26244ba899b072626e424c89df084e2c2c7999024829f02d400d8893135504e664f8000816702d427580b2816b02d43f98101803626aa05ac01b00021a2c348895f128e27644d58975125a32943bc83171371006e03d810d00021a2c348868109fe003c080814f00363d5405a81391c1203e460d8f3303c6234c4ec8f3d20e504e605a801b029e043465a8138816b000408086910cc9006e0808303000202d43cc87971a9600040808303016a1e5c53a84ff021a1a2c348801b0ffe0bac17d8a4d091605fc6418531013214cc0148ddb097a1ccc1f2417f800201ec00d87ff029e1a4427f810106061a2c72c826b13be043405a8c431ece0ddc1d081990daa1bbc7998cb518ee13fc00787af21a2244205ac6cf0e6e2a54364401b821a13fc080801b060629d40a7800118e2182c2b6817f044602d405b808f05ee0afc014827703321b3c39b8a9507cd09de0808303057e0004345814f14ea151c27f800f021a1a4418283e107ca2a5439d8737149a354c25e8f33083a277c21e8007038216c47b7422382fe040418184ff021a0004345869104461e5c17d819909163f246414223820229d427f856d15be054c000873702020c0c27f869100262e1c60183e68333040427f810d0f321e5c17d83d1182105fe0808a75000213fc2b6810d029e31c43458f310a8e0c0c007807b0d22004c36a872b0e66298c62187990f2e16640cc817f0dda3ccc20e89df0446320c1bb83d30f5e2e1c489804916ad088e2a384ff001e01d405b83e506ee3a343d78e4b20f5066612c8257057e02dc16e417f8052023c1d08c82829f0404000868b0d22070c849814f163a36ec0cc862d0dee18320a7c10100021a44111831b0a0a0404849817f0052053c52042238202424c0bf802909fe361c52085c7038615b4564813882ff00040808175074e1cac3db8a63029f171c09c410189fe003c03d810d00021a2c34881010386088c0a78331205a05fa0a7c10115561c840808aab0446053c0e184ff00f6000434585c70bf615b455483691371088e0a78101038613fc000868b0d221a047048223149615b41b689b90f060c7c2ff83ad0b8e1ed436a8b26829f04040e180010d2209dc7048223029e04542e387b714820ec40b342778202070c27f800f00f60434000868b04ee0cc486f849b06da27641c486c5083a1c4c1aa4389821a0e1e3cc8acd05f50d561aa89b886db0434000868b0c7a3ccc72386c50dd6331c3594355955613fc00789d9084e0d5436a87b30b8e2ff44af828313110d563408e290b8e1c82198c1c300f60434000868b0d02045460d85c70f662c0436a8f33083a26e4142ceb113b109de08081c309fe01ec08680010d161a4452f827702ff12640bf42779e423b4418a8a5f038604340008691051e2aac771827705f6122c3a086f702ce3fdc350414f8bfe0c2414b83ad05b204d4773410189fe04040b5807b021a00043458691133627144ec89df103a1e2c142814f21be1ffc4e789b90f7e2be20a7caa902d6262408689c500021a444a3868b0d0240ac496800d029e40b42b6428593b226244e2899b12ea2e2c42d8913162e40b44e7414f8a3a251c49682f513b21dc417e8aa9051e397c597817b0f7e0cc2080c4ff001e01ec08680010d16053c08087ff13be257c4cd89c513b21114815892d0f161dc4704805513120a0c1aa884b10a6205c5488f330a0e16647234101821a27144ef80010d163cc427f800f00f6043434886810f160db47048e05093631c42cc895f128e266c4ec89b92162273c3df8427115222b457c842d1bf62bd4540884d111a0e1c1c4804f16ea040414289f886db0004345814f09fe01ec34889b90bba0da486f845a86d327642a584ff168a22a4426895f1312266c1aac2831431053e0868115138a053c2f389de829f000434589d91336000434086910d1604344e281150b8e3d5427f800f00f6257c11c894712ea32d44ef82e5034638242b1878b070a362c1b489890f06276c43383471a5e0c7c72383250c7a16fc0f68eb50e62053c377407b821a01ec14f43318fde05240e742cd9cda269a15cc9c709b626b214fc9c509b626aa13ac94309b624fa00dc01b002e1714546426b85ee0a3c25182b9152d01ee556826b00f6157c26b80010d163264554806d01761e0c137c6e3059a2cec3b68acd1c4501ee086807a84d7135c0868aad04d602cc03dc07b137102ce2b48b9f0f0604542e38a5b150e02cc28a85170b820482135c0010d161a44086826b1372)) (q (ReplayFast.packedGroup 6 0x1f5c6168d01123d0ae603784fb0002097c00580c10086003c5918a8517fe1e6c5708345152a29342ca8be301a639f43b682bf05723ff4180c9df142a0bfe4c482f7003d0be64d887bb13510bde86689ce85730afc60b89df057e306c15c8988857f0c0c4eb82ae857318f40d582bf055e0ae215fc63d035619ac15c830305b50ae615c82ff071a30b4433885b0b190ae6007881910ce30b44ba406f8002097c00580c100860ae45a1806f16462a145ff879b15c22f8c83b8c390eda13e400489b913be1dcc17b82bf13110bde3b684f918722dbc81885ed18ce291215fc00113ba003c00f82198f76273a037c00104be030402185010572000412f800b0182010c17b806f17c6086415f82ea85ef00645ff907484330ae412f800b0182010c5f1821905d7002427c8a2c8433097c037800b057203040218be314863b3400e864f18723fc426b82eb04320c2c24685c70bda17c469a87090a8e2a2a175c25f001603040218be31486135c3278c391e5a0be44e789df1372174c54542bf862627ba15cc7970002309a12fc20509d109763ba8588835706ac0608f6d040b03043d680e70e3a1e6c2b48a1d040a1c3a103c31d149107e64de89311b8643220efc7b715aa2f547ad41cf8c462ed45bc41b9960a310c1ce8493060106ae0dc81ab139106e63c789da83571e3c4e2403d852e0eb42ff87b5097642e43868ebf04a634941a18365007a03b20a8c93708f2258a061c09913ee1dac1848151162a004a022c0990aca360406189cf0002277404c801302a225d44a381ab008a266a0d5ca7d00023a94349404592be02642b2878305c213ac27980450f7a277a022c001001e277c3ba8385012206ac1a2879b166a01144c441ab84d20f244c4886f027a29ec6d289da82a3159427584f7061227ea061c8430133026406189ce829f097c2ea8b7e8187053c06189de829f13ac4d584f3138a135c000895f0b3617340808a8111862774086c7bb17290406507892c8133000404c85630f060c6453a8a7d09ee1a4c080814f0be604320a7c09b13ee1dac3b38029037205e481f81f90a6a2cd475d83dd0f3504060ca90771f5d026e01281510bee3aea04cca7d013217cc2fb80290ac627dc3b5876701361a440d5878303be05e47ae820703f22cd4280409b80021a4c04c85f30bee118c29a84f709ea27dc7ec821d1802073a04cc5630132053c53e825d0132158c27b84f50d2204042a19049013509762b1877f0ac60264347814e839f158c0a7c31f0f050436012814e8133158c061810d14fa026415c905d086e073a04cc68b13ee158c600853901322d9c12e84e3095e376215cc68b0ac60ef413bc25d02523aea137c76b0ece20b20a1c1430b4628a4403426b84d6248c4c1891c84d709ac17982f1127909ae4aa82f5126d04362b184f50f060c1c080854301320434000825d9d760c340ab410d8ac6043431a8f030f35066600789b3135a1dc47d8410d8ac61dfc2df81570c7213343494101887612ac0128e1a818713d408080c3033204342b185f50b261ecc12e8a6b0972073a12ec5f51d7239fc7bf9000821b13cc27581010332000408683ad181e05ea128c4cb1d29088e68d8cb11235073e7af8542815302a4280410d820204340e1c0010985043606181990386291c73a810d1e66073a086c4eb020213cc0cc81c3148e39d411183770eba273c128895f039a04344cd879b0f1e0d14671892884a3000408080c3063e3a2a0e7c0c309d6040427980010272135c11189750ef2257c0078281102e226c4e781cf1389088e27589aa838713ac08084f3000206641bb8f491312257c4cd8a5712ea24b44e7834703e506660cc86070f6d06663db8199020227dc3b587670a56182401487b50efe1e0c63381df063d06de4b9894513a640544ea419989ee13d43db86090c0e118c0db40c38186307a0bfca6b086e2d9a0a7c4370136150a061c10115ae29ac0a7831f0f0614ac080814f063e1e0c74f8c4717ba030c27984eb0c2a05ee28080a9070d053e4fb868f0a5a294a080cdff033205fc27584f313ee1dac26b8767139e088c2e3852b0c12181c3bf878300521a0417083191ce20e9484987b50daa094c633817b029e04044d7893112c625e41408286829f24a44e389a712b625c482789428203003c3c7810112c2259449b895108f2321460d41018f1e04044b68281029d04063c7800f0b36094408090bf0c7e0a040e1425191362294548887b10aa2d1c2d48b9901a60d0c60d422382fe25d40bf87b7074e0e940148e751ae613ac0cc89cf09e6135c4ec841d1836003c3bc8f33102e226c4af89c51356073e705892c83871de442b881711a6226c5cb90051236382c4a1419989ee3d8c55785630bea304c7278e3282ff29d42958b1c82cf24c47f1892e829f003c4d8893f135e26b423c896c8273267449789c713c626b44e882b90202166c44e8808822b0dec3f58954821b00044f38a9f13a624c44e489632086155c2cd8e0b1502230c1ae4101925e271c4e88f1b12c102ee14782951e260af2059c4531d91021e4d18773132901ee3258d750df62f8409b85d1117a22e425b8b668037000407e8d4c800300045568100800302cc00d810d00021a2c348868100f614740e187ff010e05ac17e8aa9051e39642a3855f0ac62c7c54b89a7127e26b44c98981124a) (ReplayFast.packedGroup 6 0xc21e9c76b1c550f463bc8a30879f13b467243cd8f7e1fba055c551015509563bd8254878f1f046db439d93ee3f3207ec00101f909ee1ce827a87831dcc6f043b9852e1f6a1cfc6fb17110e762c18a2481db0fcc01b406389de03b2004c0630011038e071800880bf017c00440398072002201dc03b001103b6278800880830104004402b80560022002c00501d9000e00180ec813b000c04e438985ea197a1bdc9331246246c658892086e724345ad43718b42141a1b7c6831a810db63d287a31f190a6e495829b19cd0da64cb84db13250d760e28a4b13510d564dd868512810cde73887b30f6e1c045584331968a25da18bce77076a32ea186c30f04f10c2e47f8923127a0bb44b54301930e25cc4cc892b1b5e26da17fc2eb07620ebc65d42eb8f6e1ed438185fa858717744b7838513290a2e4f1898b138e2524497899d13a209a414542bf8b9a271a14dc92b0b9a24a2067c3e7019e0f82089c113018d092e81f83368493347c689800881d3147430a85c904923cda067c24b1de9024e04983090026396407480ce852b15a43bf427b89de17045e986cd1d0e08046708466849303044e54231862a0632066c013173e0332110c21106c6287c5e9879684231e6c2e18a1683fb1e2c63f41fb86e624020f2cea1006d064e32586fb1aea3d5c5f0807b02ea0ebc73c85d1096629520c6c5690f05062e2b2877e83070c2404981830ed62c444fb41838612159466f89f3086e060c09b818b0ed207f20c1c70b0305062e2b289f3086e337c09b81fd14b20a6414d8e6283073c4c29d8c00820704dc22e406980d235ea05bc27b004e0934571824880871a3c1838042811b045448f895105e225aa037c569063a368202ec68f060e27b4008804383d207ac1148192806f097c0378a2100ba02dc1b88037031a0c4c79d82c3052a3bfa01bc25f00de288405b83710306023402e85ab0002002c0608043006e040c108410586e21df4538410385fa0a3c4f684190eda19ac754403780ba097c03780b70b5600dc861806f04be000406080430b5602341084037816e097c00580370ed202ee14980ba806f0414081825f00de288405b83710306002c5218037004e10dc0df8af7096a19f201bc25f001630e45a1864d020601bc51080b706e2060c01b8220820b040c12f806f144202dc1b88183011a017400580c100860bf4147816d13da10643858105000a0ef4110410384be01bc51080b706e2060c046805d0b561664000800b0182010c0d585c70c0217f4014810305fa06f4754828f13da1062081c9df1f6e33d448b88c9139e07142018621061626840a48932817f3edc4d089eb03ca263a05bc08d00de16ac02e80c100023edc12f80432209023602e806f0b6616ac510800104be002c0608043001e2c8c54a822d150a01c4181830f060101c61f383df0252376a02ec06f0b6616ac510800104be002c060804300e2017459188430f062a547cd8227046208b410383e707be02fc05b814d1d6e02340c5876b020607ec1e08fa520fa242c11041fb8ed60e7c68f829903f600220c5c0c10eda13e427d800906ba05e40dd8fa4811b277c0078769057e305c17f405d8002097c005806f144202341b8805d0b560304021818b0423030418b418b84be081c00541838ed613e427d82110316002202ec28f16ba01740c582ea811b01bc2d585990002097c0608043011a0d544ef8fb71912277424d899b139e262479784cb0841023603785ab0002097c00586570182010c0d5808d038e35c44ef80c113b6277460d895f1312305460b8fb712ea266c6d2891310b637dc4888865109e003c1a38ba703060c92046cc15011a28544f4830b13d501c603785ab0182097c021800106360c741848315182a023460b856500e102367db800f003e0cc47c04071862a0c2418e831b00de16ac2da800104be002c060804303561dfc8058c1709e601c4045cb430cd22f02038c0c12016305c2798013187201c40468039011501c6060900b182e13cc0098071011639f418684b10a790c3603a8fb70b8e266c186830b13b50c364f5897b04ba2592045c53f1ada0322037c00104be0304021806f011615ac3c18af106361402045c08b04be01bc18683550612000400580c100861d9c3b584f909f600240dd82db05ae023c1ae8587077a405c42090fe86bb10e422c8fd881170c34037825f0016022c3b6828f06b9022e18487691686022c16d866b0f010d76000825f0eda0304021879b0a022a541b78a4d17c50d56184800b09e6210c2b28d71012627cc0ed8b030026033c3348d1e861b030412f804300de0c344218001001635c418bc9db13ba0c2e7db898913be266c4e78b2b12ea1b643ba830a861b01bc12f800b040e030460b825f0086003c000830d15c2262400f821993ba08644ef430d8182000412f8043062e0c32198c98d130e263c4bf893b0db236944868db6862f26245958fb7182e27744cd89cf09a60c2a186c0c113bd0c2e6bb894685730c1c6d0406f8002097c00580c100de001415c80430a023bb455284fb0f2e1e6c1198f69119e2f1c50882e10b2a034c0b6863d1662171c35e834503560c2c7fe8c1711020c3418b8c351c390c5e59587bd1666420c4888865185a2622186c00f13d6263c4df893312f63d1c39a430b9f6e277c4c48cf5122224644cd89cf10ca))) (q (q (ReplayFast.packedGroup 6 0xce02b87b50daa015c1758051007600cc3bf87831b2e29d434082e1063224b411c8975128e2abc29789b91e562764799807f034636645cb405780a200cc1d283a70052015c27183d70f05015e02883a50bf61eca028c05700a20ecc2fd87b300ae01441d983b5005217ec01984e3095e18cc08790df02ad014602b8033192224b402b831713b601443db8aaf0a5e171c2fd89b913b22aac71a89dc80af000401d8057001e006c2dc80af0a023d5c3e140af8b72351c00d80330f0634dc052ca1d0a3602f4272405780a2277401d895f133625d4171823901822714019805702aa0bfc4ec89db0ef21f2442c88a911a61f0c4968eb902c226e202bc0c1138a029402b8051007608e44cd895f0066262430188bd068e02bc4ed85010b3233142e387b70f66096462040af9eae0bac45e803301821f0c00d82772056171c2fa8094814b06ac3c982ff1311015e0288975007608e402b815505fe276479987791031015e42d884f113e014401d895f133625d41718239006626241a382ab055202946c08947171627647ab840713b614044dc85990b721dec4d5804f00ae33a42a58e4319f9029601d801b0311014606089c5053e138424689b8807700cc5548a5f1592030400d816b053e26ac01d8aaf00a21eda01dca5f003626ac060829f02d600cc5548ac9007609642c987b300a3171c720403b82d600cc5648aa9117a000452f85fb04ed00ce06087a10c2a151c2b185670ad6003c61a824706ee09344c480331eae06ac0288aa500fa03dc5978975125a251c00682890ef601fc17682c902ba217c31e880b108a02bc5f38b790276106c2e382bd15aa02943be803a81ef014481682470ace0ecc17e81d081c33dfc1db8acf0e0e19fa052c76b1dda120431b8f9b04c6102201dc76d119637ac01d8ef91c2501f61498cf680a300cc123805107660ed42fd80a480a309340198f57048e0ddc3d085630ace30d42b585470182038431e80f712ea306c0d58989001e01445428115133605744da89a500fa26f2028c051138903861268c1b00663d5c0d58989048e0ddc3d085630ace30d406080e11492271407b897500a3014417682e7126d01464dc807f001e276c6be815d10b2217c4af8645150221344d5894716f601442858d490b4233f20aec77b1c4103861268033048e158c2b3856b0c2a03dc597854705c21df4070898881ef15ac49640e192ea306c1bb87a1186a1dec03f8d7d10b2217c4af884d108a2de429385c708362b546f483a713360d1c0c4403380662cb203ec0f712b241ec02a834702fa212c429886310f62a447c183250a0e14242b9857503e207d43f14033849a262412387a10ac6159c61a800f03c60c5c1d981ab0bf600043d986d500660c1c3c0815d0d02257c7998283050900ce12381e3076617ec3d986d500020ed40148497062e06ac1d1824d13121e842b18567186a003c2b58547018239241b3853913b209ac07087610c7e19044e489311296258c4cf800d068e01f401990e10286228c668847b19fa1ba2070c26b0eee109c3fd8eb111b2236c141828d01c2223c4228839123a25944aa895b001a111c6e890b716f914e600789ad134e3d144ab82831a51078e2b18f2b049a26243d08567186a003c2b580c113b225d4496842705122f9c45488b103c621845518cf31335093617f8155048e0ec41d780290bf61ecc37b83ad0f42158c2b38c350ad6151c4ff8b2c848f158c2b3856b0a8e0bac596824d02aa1ed412387b7217217ec2fc82530a721e8461a89fe8a730a5c6198ebe8a5343d448e82ed12a1093659685390eee14bc299871505d606ac3d085630ace30d4007856b0a8e03043da87b70b8e17ec313862b049a095c3cd83450a860cc429488a90a762b8404a453b983614ec42b863f2045150e38a8bf5176e140229dc9630c7e37ba29cc52f13b114ce00089dc848f30a4123452f9d96091a0aac1df02aa17ea296c56314e902463478adc810f1e844aa8087012114ae325829717d63634031835f0416161c82e80291e4a3002290cb770a3f24341e045058bee38ea150c77905022acc15044fb8ee6312a27ccb67012e0b54326867e89ef2e3458644f58b6e3062279c4351e1d13c640d884509d31264858412d89d204b400144e99fea04b400244dd8b020172268ce9f1aea0e8c03d44cd8022010a124c64b0491131603780cc89630bf414781bb096112f614789ed0eda193400444b185ae299c255c133013901ae2b38ac909d638340358d350913122422d44a98ad23942252c68917d9128e1e88761172d024e2b280928927166c6fa445f8dbe1a143de845e891b17d459c8a9a8917084476a8e0288db2e8457e85510ba63112234c5690f09118e2d6800a88bf0bbc140838503460f4410f885d0eb22b2a18bc3171cee091a22ec13513e9116e26884ab0be62a1a222c66b037610f6031876c8877351428344338ef612920a7c559029d069e3bc81a6885f1f0448740938306024a128c7c104a110b627f842e807b030401e414380a6050a214c7bb15a510961e18a1883b31dbc0ec44218f424192198c51d0661073e2a881ce84471f0411140b58eee02d220ec7bf084107ce3e081f28833000474441d38f82074a203c0011d490fde31f8bf287131f041c4421f8eea087a1f9cf0f14150f76000869287ab41e454940318512) (ReplayFast.packedGroup 6 0x147c393420f8e3a002a0f4d05d067506de0db89d082b30d547624129861e0dac1ef83e7025237740ac417d816223ca05ec801017a022204fc0270046174404f41378f66040c3da4089851a1b5404489dd02fa0a1426982bb018206ac3d9877f0f6a171c2a38377026e1e042e882e1004e12dc09288bd0cfa1da4327816b032e06fc10389cf03d21d543b1820f058e217c46482eb09c2249c176899485d7151c49482ed132d07a64e785471372271449682eb03d223344588be512d60bb63e08ae885d725544a8910d015d07a63eb886116c225ac3e0814918b6132c1a286230f321e6c46184110b3221f45d2834081230ae404881b503d215b43b480b916d90aee36a808902fa134c114c7b30f6a0ecc09b878100520b3c25b867c81630bd400686890292156c265880b111e23240588b7f101201245a841eb861211a20f4c1e9012206d418381eb0ed20b5c1148dc4851b0224142828d21d61e02146c0890f0e0a3215bc4b70f650a36142880101120adc1468a6d12cd0a3653682af12b20a344ae42b79002022415189df139e0abc142828d13710ad64cf89d3101224c2142c17d01121b54269877f0f661ed40ba8ad71855098e4d8859b21d1051e5618b7c81ff19343278008814b159c3c185b91a6e351c052801a8113200404440e1806600dc1ee831301aa2b84531882704ed02260be86d509a61ecc07f8c6d1ade05544c4826313360224144897481131b5426987b50f6603fc6368d6f02aa098c0ba8285028e0384326876918ca1a3c15a8a110012277404489aa856b1b5426987b50f6603fc6368d6f02aa098c0ba8285028e03843b48c6513ee1a3c5cf830b00b226241bb85c700661a043be82b504da3b046eb834505760adc7b089dc857700cc36a87b318da35bc7d389dd0daa1ecc6368d6f01110ade1ae81ab079221c443a887710ca2f2c46489cf064a100c4ee869b16b1051e21a85350cd2051a15ac77d056e0ad41598ead1c2a1db43348540850b1b5426987b50f6603fc6368d6f02aa181c347826302ea306c28089dd050a13ac2af85c10f060b8418f808b1892145c024897512be262436a87b506ee1ecc2e380330d02273c4cd87c1068e0bac1e4871905750bae4c48037035621cc438884f10ca21f44e282ab064a276c3a6803a8577251c4cd8f610f820d1c5ac8bd1117d0a16019803702f503fe4ee84d300661b540ba87b30ba21a3c1318037050a03fc0b580cd01aa22f207fc037138a098c4ba868109a61b543da81750f66171c131868f006617440138497137213840d58037139e153c14284b700260ddc3bd89db128e08e44af86dd05ca0aec17581b9112626240078a571356423440d8819198a43ec44d884501fe0d3420782550fbd0bae172877b09c2153c4cd87c105d60b241638da700ea02040cb819b13f219fc3e387670c9a193c20f8bfd001e15a4085805f01910bae27084cb0a9e217442f8bcb108a232422b82551a2e33743ef42bb8d1e251c4ed84cb0daa18f434b8fa11b3a065c77482c709fa21744498bcb13361f04252428589a61b543da81750f66098c34780330ba226e414289cf051b1b543da8377006e271449689751b8616320fcc963129627244bc82e5050207e213bcbd304e609da142c027006605ac02c8a3d117a31a43cd8799061a0c3c13bc22d00e1098e36a84d302ea1ed43d98037215a0e8c1d68c6d0052262424b826313ba326461a89c5137200cc4e782770d1e1b543d985c7006e1a047488033093606ac265800f13b6266c52b89ab128e1b746c888c51186231c44f887d17962dd4687857b094a115c23e80db0fbd09de01980371206276436b8abb1392410c24989bc84c7098c347817c816b278c4e580b5137d098e36a87b5075a1ecc8568c6d07460ddc2e3803304c626244cd89dd139e26e44af850104461f042cc903d10ed098e3d98175215a00a425b8c6d00662aa42b6869302da2d9c031417d93b2276c36b89dc824f0a3c093817d074239ea126c5531b1d04fe2ad85c91a2e04fa124c4e118c103462b38ac880d30c542b480d100d1091e2ad8388816b138405a416d897a05b20f8c29719de13b45f58d130a9a324c1dc8595167a00a47ca86b083c712cc35d41d1890e092421a88ba8313192c61c8eed08ca10d424385ee82bb0d140ae417d86d6033c15d41618b92174c41f40f796fe1124205841b11f603dc28b405d84de01720aec28f1109055e49c83c712d505563d987b5075e31b2057c1490996073a035ca3b07a1006627580450ac6006474785410bee01ac0578ead09e901ae27580191d1e17dc29685b900d503de7288e61073901ae02285631c1a353c74b863b1e46116a00cc56309d6011403580190a5a141474b85b906ae3832035c4eb0ac60fba00ccaa700d613ac022815507f2048457280190cd203da0aac563154e01ac275804500da23ec334843501ef398401c876c80d713ac0228563154e1e0c0358aa9062616dc34980af0cd235aa057c4eb0ac63a3c2a085f700af3ab48698890808b158c578884313ba158c30a804514fa437c3c187c30116015c05e80af12be26244cd800f0f7a285469f40af8ac623741028491027a3efc21a853d18fa02ba05ec03313bd02be20485f308d5015e2b1855d0b7202f431d84891c19014626086db0846114c2ed84a68077262428085991681)) (q (ReplayFast.packedGroup 6 0xddc1d1807513be1eec6da403981621a2c004800f0d3a11ac5ff88930036273c34787690ed600e43be80711ff6394413b85190f36104c54a4039801e224c34e8a75023641f43b5800f1bc62ffc28b8e61007102ce007869d017a251c29984cb0165046e00788930d3a03b44a385331436310c18281b90d7a2ffc1bb839b13be394401f8c6f13723a640fc4071939e003c34e80bd1126251c299877d0abe26e426580b318860d6c5828305080e0f6403840b381da003c44984a3115622c4430852912ea05a44e285c90d3a1d3c3a3898908d61af405980db01060e2c08d87e682471eec72b4009801e00240d7856702463b5c0e5c12915c208b45e94123801e02c434781af0012157c0cd868b02d6003c2af8122835f00242b4800e801300243c1419b82da12c4031400981621a2c007830f05fa0c540b5812309d609b40048d6a82472624007801b0245051e495857f1245048e4ba892d0e9a048c4ea89bf05d626842a78dae82471d344ba89b90177273c26581ce8163116c007874f0e8e000453b80b1017625d44e78147154e26e43bf87810a8e0b84008822b0d7a02dc0768a850d3a0a344e281690b92251c0cd84a3115a22c44558bcb111a218429984cb16b61c8c3dd81cb04ca277c224844b190a0fc42398989116606bc1c5811b0106048a0d7c4cb0167116c3a688b711da343c391823b04ca02cc4ed40b7801e29dc4e78aa713721e04008822b05c225d4000831f035e301c117879b046602dc0cb825f02d102de05b81e6845f25d400785af17a605a41168e2c84570b844ba800f0f2e1e642e085af17a62a540b4822f045638b418f4147852a003a05dc00f01760c5423440bb9542051c004876d0176051c55080090eda3bb40588293057a0fe400782370a320acc3c04237828e00243b6800f046e0acc2888784846f003c2268a77028e08dc55080090eda3bb40588293057a0fe420d8a6d0a2e151c185816b13120004007874d09163b5c35e82c1082a2a2c0b0837905da1f0417542c1800202f42cc845b0e9a126416042ed936e2afc49542eb81d226fa160c00106022774152c4cb06c1002600787690c9e19340048489001e14646f18796846f05ac00785af006e163c11b864b0c1e22e211bc5af073908564938ae9132902c60a3800f01622a840b640b1801e07ac0a389ed099a257c0078a77139e14cc157899b0f8207ac4968001128e02c441b88771c7a0a9445a4147801e11f400784eb09da29dc3bf856907ae065c0a3878114da0b844dc8975139e05a63a3815792be24b4251807f046d051e00784eb0efe11ec2b48fbd001e13ac3bf847b0ad20c2c03183d702d2065c287850d0a8e13bc3b5876714ee000422d874702d60b044c483451ac211bc2458797017a1af40ab89df117a162c08b814712ea08542bf800f09d613b43a787471246265c3608994828f0c2c4ea8ba9125626644a2800d028d085600080bd1312003c2b4897513ba0c2c00784eb08b61d1c10a816111ae21745e58b5a842b0c2c007806302be13b43a382eb1246387c494821511ad0bae00784eb09da116c1758997091a2652175c00f09d613b43a68379114e05241758e3682af0c2c00784eb0e9e1d343a387490f4230746998fb70f520c04176821f122a2f2c0ab44a3938a37c44ba448d96b62f945e588ac89133b045e944879f864222242c5d100523ea43db42eb8e9e1d343a5874910e621c4437887710b6219446490c9064e0bac2ba8c8c890339cc311437b93120dfc68e837a88b712040008b2b001e1a0453b89cf0a661d3466089b90d06132c4ec806f035e24b4008804312ea2a140e7c9cf1336116c3e0814913be073c060849889031a040008aa1165511f603184eb03760f5a23dc1af00c511b634389ba835f06bc6ac446b801e119e3cb87990b822a5222fc11106e911463d0800f0daa43b44008a5513b2192c0318bea842b1d3c3a6874910b2216c432887d10e60c9c1928d0f079208546f384511165117614b8029075621e222dc99b08da273a1acc9df18e20b1c2108913115613641ac89171192277424d8fdf189e116c2cd847688b72d144e3435998e226dc4da89a50b360d6222bca61140a128a223c9d91336251c22f895e82c326640b0899486bf41bc34189e085770d7c24282ba883f0b6c25582d6882b25cc4b587c1000225ea208ca7b140a2af44a740d581820352205c96d13020b34527440986d609e43e7840787ce08b413c4403927e003c4a182751971083e0058567041d0efe011802503d20efa1fdc2c301ce30921f7c68f056f1bec32581378cee0adc09b43df852e21221a6c64f06990f5e3b3880282570a3c1b58f42819b15a455480cc821713ac2b48561175e04ac08543d180aa156459043b598a604b21d9c64b086a19fc29e845d0a810ebe32589f50cfd04962e38f73146d040e0928102874b1ddc4ce43a1854614a449c82e712350e7668485d10b1d0d5e28a851707f610521aad09f0f2d0d468048fff05b10d3602f85168577001c32982ba85871e9416187a6862f272c2e689d4861b24cc4d0897b154626fa161c2c31acd0a9e34f8351030223b442782a685ff18944ac42f58cea26a2176c94d126625ec41089be858f00047db405789d6157c76f8541026a015a112c05f0a2904be11286b6800704bc00142bb8d6a1ae425a8466850b) (q (ReplayFast.packedGroup 6 0x2420b423b8ba6172411bc9df01822712119c1df18e108c61d3834e845f029c18b86df057d07fe2188c3681df17045e985af143a03bc0ff422d8f322ffc050422b8066298c059820101a908561818ab7072e0ed4783420d852e05ac325852b087a1b340dd820b1c990806000830f06d61024701810f014107e613789ed0085037670680dd1831079e46a88ab06dd0776019800107462c7453a87b51d1231b42988257099d073e4688ea6839717bc50d41af89fa183a0bcd10f0002278a0b4cd0f1a4e29e2074c42707ed02d607480b4824f000417e812b02520774093412f80fe216c4558a33049a265a090c54f0661037665186e28163293c6508cae802b005443f40578532107a01dc12100ad0026004800f000202c434e803b13ba037409781690066437c0a089de82d30024058803b025e251c007869d133600044ee89cf0f8208841088c9913120d144ba844113b105062238974825f00ec088c827001d0376118800e807714cc00480b1007603744ef83770f6e1ed43818c6d1372171c36a845b0e9a1d2c0b440dd801e02c434e8221103902761bf89de8077003c058848b0075016e2ad82148077003c00d800913b200ec02d800f0162002422d89cf04be088410889c513120d1404e80dd13be1ed43db870318da05e206ec7470e921eec3d3409d88b61d3c3a587470e92244c48888d510ca198c3308325064e12841f8823d02c60374667405b8daa1b7c3da89de807700ec00780b10d3a0004004845b0e8e1d2412f801b00b6277c7db86df0f4e05e448a8cc117963f6a02dc00f0036273c05882110442097c34e800908b611340a08175025e284c50186cd04e6121408880271efe016c35d87670ca23bda02dc34513121d3c3a481ed0bca016c1068325013a21945b68871128e06bc111899a835f2fe44aa412f825e3a8a0a0c00f0daa1ec45b28178807711d4058895f001e1a744cd892d05e21af434a825f003608843cb89c5139e26245e987c1029200ec10987e511ca1b0a058c00100120364058814108320ddc0d7800f0e9e209c4ee818d1932276c4a382e112ea2764035c06b1ee106be004814101b200dc00080bd08b605e20d0c29111de2d6a0bcc74d0e9627144dc89cf0b9205a64ec8e0f125905060008009001e046e6608e0681af3b1c3cb40b181b2003c0588cc10236033400080d9001e02c42af811b159205ac66080370012116c2998fb71312277c05e87470e92050451c89150f4a1e9c3fb80d70b9a26620a0c9df1f6e1d1c145800f0abe13ac05e874b0cc2198c20d8197150e150409a8611077a2fd46e6411b801e0364058855f1982277c01b8001017a002422d874b0e8e1d2429989db138a273c4a387bb08a6113c2e6901f1226235408d814114ea25d45cb89d88283273c3dd89db128e1d1c3a4901f122a2f2c34f89190fae257c4ec899b0f2a24b445a81a11da60d4c188411b8002003c2af84eb198202f43a58747108627646e686c70cc10366000800f0b72159c0528d470f2e006c1198bff15e2224c1ba40b1806e31c44ef8001017a116c3a380b108d61af429989db139e1eec1b98b708167224c0e540b1806e31c44ef80010012116c3a48fb71e96022e48988d51e7d01c60198419000223da01dc74f0e920d2c06c8d05079500e63a6874b19650026058800f0d1e1a2c01c803b0a8e159c2af8569139e26e412f89c50116172400482210129002600480b10d1614cc007803b0ace273c265803913361f042af89b90ad21a3c4a3808b044213444ef807112bd00ee01d878280e309a422d844d0e8e0a142288989103a32c465b83cc80cf231c5e583c6807700e400480b10d161a3c226800f00e21da43b580b3063e019c01d89cf0b720294280403b801202c4226803900e21da43b5868f0d1602cc18f806713b602f44ba800f0e3a27144cd89470a66116c3a6874b0e92185408d879b0f322f4c35e82270f822ddc47588e910fa237c53d86a5162e277c0a0803b0b8e17246e38bd513720eec1db41418ed20a7462381df013e362473c411b801e0d1408d89891aba28742e085128237251c07ec99b0f8235fc5e883c680cf003c108822100ce280c820837481671dac007871d138a0c24787829701fa273c0458211159a0d5c0888e5080e302c4004800f0e3a271401c868b0d1e01c4184844501fa273c045864b04220884515843d20ee2b340bc820104f6117c729408b928e14cc05e808b0d7a1e64496899b068a1f041e38bd119a9022e22d892d13363d84265855b02921f041228571090101c60588009001e1c744e282e100721a3c4a3868b0a66116c4ba831f00e226e4045806309de057c05987970f361af46f182330a3601240888a0306ea007405e80a508de273c4ed845512be153c26585c90e9e1d344cd8f610f82074c1e38481054e167c476814110b622ac21940b3801e018c4dc89c5128e14cc2cc85b904f6273c05e81d31335022e007876d148619341a6805f1c46170428a4071801e13ac045876c80730024058868b0d1e003c449803900e21e0c53a82e1016626e42758dad04d902ce4ba846b0d7a003c449801b139e1a7407689470a661d3c28e84a3016622b44588b0505d206e45e5886106ee277c65690c880e300e40588009001e224c00d89cf01da271434585330d1e151c3be855f00e226e422282d705b6) (ReplayFast.packedGroup 6 0x8361ef820c84a702f44ef8fb7078226e20a0c9df000200442cc8b051f6e05ac1aa87970f3602f435e8a13028225d402889dd13720f04125c91517962f220a0c56f017a277c3c58fb7058a1dd41618913122a216c5e58141048227745e48b2b040e16320a0c9df028209061c2899a8283277c16289dd028215bc16289df0eea02f43c58fb70586244c42d88270b0a3d3a10bc35305550856320865b0f8a1c7c26487dc841f35bc56a8b5281df170c0774131826209920f4c3a3091e04d40bf4107852e07a4083834283eb0a5c129825707720cec08382de83ab0a7484b41b38d721ad47e884b51cc901c645e8070831f0f4c232864b1c72366c45c83f9049600a20c2c28f145505fe1688b1c82e30a04573414394de13ea001c003068104f625189b8825f1dec47e412b82e23c7208acbcd18d903ee38287071e2229ac0148c01042e27dc6e784f30a8900d66478c6d006a29ac38280f8806b0bf414780d9156a00d45fa40f994d605fc21b89f709f2151207ac3a5132903a62a48d2d192a3a0a06cc26f0306137204dc09b13bd02b64ec87710851026e4e28cd713b900b601680f501bd013624d86a7136d011638a80bd06f21e4c2cd84ff001e136c40481f3118a230c463834506920d2c44f88df1796140c28383c7081a103c026894b0fc21f2c3cc81f50c8e3a72021c53309fe0de41ae87c11a06257c27f800f06f20a243c9859b09b620240f988c511920d241a5889f0a06141c206840f009a1f8455287cb13b2190c3bc881a8063257c4968347011a0c8460d835d1356003c26d805514ae2a22015c3d5128a2e3c428401b8d2613442804011808a00c401580110a66006c021895e8133379c1e440439312010c0d980371552158c26c8033000202f400789df0f7a0dfc1e1809b122602644d5409b93be32243fb40999552158c01981b3006e27144ef89b91b962434455889f1be61a0455485630a8e0a3c17e8033036600dc4e28001017a01144ef84fb03aa1a4c25888cb0092142421f80779ec21c9a021c033036600dc00080bd13be1ef44c4878d0786011402187830ac6305c1fd891312ea0a24496812f1371010e4ba831305c200cc0d98037138a000405e89df0f7a26241bf878d008a1dd41448a01043e244c48889151232216c5e587d716be2cac496807713b6003c3de84e704ce34544d583c309b620647b0816501f62822008c03100560114299801b0066277c3de8989068e0a0c151837f0f1a0f0c02280110c2a003c49689ab20560c8c17880551096213453d8a0510c621c47c18d23128e026404d89c5041e1a3c0218a7d1765026e26d80ad151215cc813409993be000401b8613015a2712015c0310786011401989df000205ac09e88dd040a02940d580bd01b21af44e2802b12ea02344af89dd070a1dd43de87a713b61dd41c2891310b62d2c14087bd12321f5c4278db114f624444d5828109ce136c40888570c8e24b403b82c1141100ae0b580990056257a04cc0a5135500ae0198205138a136c04d88dd0d7a04f406c8001017a02940b58031008a277c30a892d0a6640ac17880550f7a02b44a38521001a2ddc4dc814311da29f404c889f10661a4c5f589ed0a1238f4326840d081e00ac67e40ad860e29243c189d90d4e2cba04dc00100a31a0454c8b2a806300c4028899b00f308141ad821480a305ac4ba823911ba05ac022800100a20b8408a878306b62c143188b3507ce09c4203405182d6257c05289ab006608144e2804513be18544cd807913722cbc803805080f3266c3ec892c80a300cc4ef8775000204f405e81ab02d6011453e856301321a4c3c1831f060a026c1bb839904820142018c0450066277c00089890f1a266c07c80ed017a2714095803114fa158c29680990d021e0c60d82e10632257c4968975003228544a3838d001e26ac815829f001a014402a8079083601d403b828d0a7e103420785c70f5e244c14a884f19fa142a03cc2c9100a02b2028c5630066277c74785410b8e01d450687ae8063266c07689c5006213844dc40319312266c095803301da271402289df00a2257c49689b912ea0b9c018807f0aa637f2028c989133617a400782af0d0229d42a3812b006603b44e2800101f202f44ef878d008a32244af892d0a6626e41c989db13560a0c02a80e913b22a144a3800d05e612b403c8051055a33ac41e82bf0c8a33f42d086bf089e0ca41604051801e1e34425885310aa29ec579908d152201443d78e310c8e0fac1c8412b806603b44e280f9008a277c00080d1159229b46c2830f0a8e1a0426c89b913b6063c07481d5025606144ec418f8a8e011401989df12ea24b44dc8393104207544a34185881212c4318818f03090b062d0840f098e113c23f42bf8bba0a0c3c6908d1dd63a3444d842306e23272022c56b0f060c6c86f80330002011460b8a5d0d0236044ee8a5f13be1f0c4a38f611336257c3de82bf131234fc3fc800f0e3a0e4a15fc03313be04f446e820513b61af41c98c3c854f267c4d0896b133a24f4144806a85331b5458380bc852b244443e8913113e168c28380f50af5010e424829900850a4e27b8cae851b15645418508849f093c5874285969a236213dc38f07c109b63838aa718da19b476f426580460ec443c425f982e007a126c2eb13a9041e083812c848b002c27690d6847b))))) (q (q (q (ReplayFast.packedGroup 6 0x1866ce8676807f14f42a28565007d017e02f8a1f140616ec084835480bf0884073820b05761e5a01ec99b1b2226e2014c4e121ba1492013c955078e24da002c55f03c1000e0138003000a16bc0f84005806e000e00183ad004e0a5c002803d0f6a17fc5e98221097604c41b186a9005100f60028027052e03ba002c003075a00cc01387b50bfe099c110826d0e0a39ac3068c011589000e013800502d6015c00189c500020834113807900c2004401e405d80c615a4112405780de0172001c0270b861664008806118e20004002820d017a0a5c001843d0c9a089c03c89c513be1e2c4dc84e10782244443e857b01a602d40ad8057061241a402f85690195015e0008227004e001410680bd00c226e400889cf17a6084c2cc89df138a0c84036805680c3009c14b8003087a0014326820d00c600442af806080db009c002820d125a00444e78297000610f432680630a8e15444dc8061812e296c2a08ac51a31015e2e684e10f160f0448b88470af215ec46486f50c4218740798c8b08e2203c3ee4005804e015c2af8221000a009a02bcf790022000c0138063044e01e40b58001138a277c3c5829703221a4c0f5806d1212015c1388bd30a2a341c0308f5107720df46ef834506ee3ce448c87d7116901b60138297087a05ac32a83fd00da001202bc3630d9a080c11a848704f901364e989d1136e18fc7f44003804e0a5c077822700f2000400889c50006083473484eb04de00f64ee80011656127c01e4003809a009c0018cc1060e326402b40038022277c4e289cf0b9a276403c899b009a089c4ef89c50f1600043b880a70006041c0448946800724545e5891111be009c14b80ef02d61e7400186cd0ca606540ea4107852e0d94196812d05bd029e635901e811301340b580890ca616ec83b81d48113089c0b58001138a277c3c58297203e244448a891911be2f2c3eb8003068a02241a1837712be0bbc66c89dc8113009c14b81771cce0012001cf33004e0a5c07780010f3a2ffc001404d844e01e40008011138a277c3c58027052e065c0dd817302de06b43b684d71a6613ac79880eb009a31ac0d98911122a1af450f887d179616ec069857d089a1aec36a8fdb0a650136075879513bd011e2a7855b124d00f6044824b04a5009e07389c50022011c0138533020e26a4053803d13a2277c113804c820f26ac02380270a6600440d580e7138a166c053803d13be31c4798842913b102d6012802308b9029e01380470022039c14b8041014e0eb43da85ff026239aa053c25713bd01060738d9e804f039c0238113052a0104008807902d6000413280e7138a0a5c24d802706ee0eb414c89df044e26e46da808f00ea3cd46df86df061204e2013c00104ca2cac008807902d6039c3da89df044e31c479889b903ea009c7cc8309053e2772013c0a7093609940738297032e07040138209020e30c416c863d061202d414fc6df027107d64e2878b093632043d2404181ce011c14a81130082004413286d503ea070414c8f9906121cfa14cc0110936039c1bb83ad13be089c6388c810ea107d61d481f4852b13f468941138082011c15b89df0022126c0738001138a1e841138c711372044c52b89cf0287187426589dc82271dcc3c58001118a23044558a7b09f61e9420d8298811f050c6e5404181ce011c008800104ca271414b82951456192c27e801306aa023c184829f07560ea41d6802913be089c30586fd008204cc050810f02250a7e1aa864b052e0b5c14e866f0265023e0238295052e0d54008849b0c96039c4e2856d13721e0c0478d7513be089c3c5829d02661b543378dd30de90a7662880a08267287450f8a4d0d65023e07384d9002227141bb83ab07520eb4167802913be089c63886fd1b9633e4489841b115638c2020c49b0c960a5c0208401080a04cc04783af13ea0b5435983510d963e3a099c0750f1626e46ea8e9b0dea04cc36a833d143e1aca14ac00104ca1a4a139c7710b9a10a2071c6510d5e038c1a04047852a09cc023429584ca004403c80930002039c4e281ab052a00f44ef82271ece273c2e6901f122e232404d859b1355026e4ef89c50b9a0d7404d8c54852b039c14e404782d6030c5f58265002201e404980e7052e28ac4788651012e1e6417d8365149a01cc023832d06660b7c6de86b684e705ac0618beb0022000407382970d7a0a54139822d01421abc6aa429586aa099400880790126039c14a829d988e277c12b89aa852b0004008808903560994595807902d6039c4e282670272277c1138771139e173480f828d84962772132c0e70022073424a826706aa0992138c16b01862fac4788651012e3fe41f9426786aa00f2132c011139e26ac4ef89c50b9a000405e82270f1627642cd87710f4a245c4648c9684af089c0b5801104ae060c4af892d196a00044e284db13ba004427f8a57002236e44e74257800202f400889c518e226e41e089cf13ba166c6954227802201e416341ed8a9e1a0c01c405183ce273a001c001017a06ac01b829700221e7435e800303da1a941af89e68007000c19d4007800e13bc21e83fd0a2612a428c4005807a00dc14b807900a22f4c2e180ef06c610f43cc8655044e0d041df800480a300dc008803d18e23cc400081ab13be01e47db901f00a202f43cb86bd049614ca01ec0010079) (ReplayFast.packedGroup 6 0x106c211834506ca0d8c7b481cb000e128c0c6805d05c2057c3e5881f0fda052c1308381079100b62bc80090059017e5958bc913b9012e02582051389012e623800312ea277c3ba8041004a02f4008802903562cac4e785cd051a1e92020c02900220bdc4ef8c85098500ee4e2839313720924496402982d62a1401440058abe13ac002803b0a2d00a60128037138a00040178cc1014a01bc001808d0d1e25d43bf80b70a8e273c01e804103be26e4270802912aa43644b280af123900a6017806f000625d414087a119821a3c23d8025006e271405281c70cae06ac190877b125a01fc5f28029116218f461f880d10c204dc50d82c902e20b2c73583e902ca045c0d4882910561f1c435804b01560e52020c025006e271400080bd014a06ac00189df1f6e305c0a082c3122e23245cd847713b900f62e38232805f000c4ba89ab002205ac01781b9188e077c2e3803d039a081c3cd83450082257426a89b6808305ac00080e7138a000c4ba859b065615fc4e2859b09b60bfc4e2859b09b6220c496403d805e26ac0ef85c70022311c24d8041013e06e40128001017a05ac07389c5001e06ac0018975037e08b41b28d6d00be277400989cf00da012403980c9018e1df44dc877b007a106c15e867d036239aa01ec59b1a5a22ac462803c80e7171c26d80751abe04d47778fa113721dec2928029115a0a045e5802680db136c2cd85071502230c01e405f9ada0c7c6318073078a1e0a017c0010022039c012802f06b608b2017c00312ea277c3ba89ab0002004407389c5004a06ac7db802f1332268402785cd1a5640a2017c9ab000200447db802f000625d44ef8775004a02f40b580e7138a136c00781ab06420e143d389151796277401f859b0b9a00b4013403f8022273a017c9df000200445428fb7150a266c34789ab150a00444e780e7000205ac0088025035602f400189750eea0e143d389dd122e23244e284db001e0c842cd85cd173a00fc0168887123900960088025188600bc22182c700be088407389c5005e110c4ef878b000625d43ba8079004a310c0b5800106aa1e640e6834500da10843d2864b0daa04ca036c0e7000625d419089190fae27744cd8775138a003c1c290d5079209a449b82750059017e2e3805f00da277a02fc0250f32000c4ba80251886088407389c50b9a26641c2816b12ba0b8c14085e30bc2000418b82cd0f161dd41a28a1d08de017c3d389131232213c3eb88110131017e1b2805f005e27dc000822101ce1b54117864b0eda0cbc75a402f805e01e62cc8354809f264c2cd8998805f088401781cd06a900fe07384d9138a003c00189750642245c46489dd007e00b44ab8b9512b900fe4c98b95133100be012822101ce013c01789d919920e7a017c089007e01e411080e709b200044e2800f000625d419089df182e00bc01689dc805f0094621899a805b1e2c14082e315f609740fe8b91122624440b2884f10fa15ec2bc802f023e0fd43e58813005a085c06f4089809e00940b5895912ba258449b864b02d600044b28c4312aa088407389c50f3204cc36a81d2809f00fc03c822101ce0094621816b00022714001804f12ae25644ae849312c9013e3cc8345009d01e611080e70b8e31c4036c7b3016a1eda027c9ab0002195c26c80eb00da27744ba82810ef2266c4dc89cf128e3d841718549034620ec457804f06ee0e0c1c08ba30cce358c142819c807f009462181c2804b017c0b580010442039c50f8a030d9a02241aa8599039a043c08480250eda0a741a08d1109ae27dc35689dd007e39540c38003044200040b583550b32017c50f8a03011200943b689f70d9a0734087810901ce0a7468884d706821ab401f8e55032627644ee89c5139e26ac030c493137100fe0738003007e0ce4030403f938a277c3c58c71182e0ddc4ee8975111209e418d82f50f761ea448b88c90135009650183550212287c00080030ed601e4356833f04b202d404b80a7004a12ec25c803e814f1aac50d8221014e1c4204bc22101ce271403c8a0306aa042450f86ad067e02d44ef825906ee1aac50d827f021e073436680cb0dfa126c19c82c7012e26e420d808e8197039c63884d9138a277c3c586d502d60004007800312ea3cac036871104f20c6c24b87af05c226e44af8913147e0f6a05ac701148d01e650183550442073402f8a1f01120004073800300f202d4065806d0f6a1ecc19a81e3148d032e50d8305066a0ce423086ba816b01e450d800300be287c1108355039a280c08480b501120004073867f07fe1aec104833501ca1ed4030c2c700c101e650d800300be287c1108355039a280c08480b5011205547848078816b093c78e833e80f3286c1108355039a017c50f8a03011205ac00080031d1601e41ff86930d761dfc19a85651d0a0c7a03cc27f0ed6280c07886bd02d6000411080e7000602d40658c0b1d0a0b1c03c40cb8ed6184401f40b58442286c3b5805f143e280c044849103fd029e21a8097892217ba044c76901c501e64ef8cb5138a1e2c4ba87750842244c4888915123221f45e587d71356277442789c50f161dd400784db1032257c4ec89c50f16003c321899b139e295c1c2825d05c62e442bd8db1005e196410a406193be2714036897500c2106c24d89b90482023a036c9c513be1e2c4ba877506b1)) (q (ReplayFast.packedGroup 6 0x438c5fa40738006305400280491312277c3c68011058e00fc00080cd13ba3ce40058917138a31c446480659356166c5ca4049800a0f745774017802e01940fd4035807e27142e681c50022000c4c48e57122e232401a859b05362e4c1f64035806a26c2002c53300922e7c00240359326330c49f4005800a0124000803f0022071403a8037138a2a9403989df006a307c116897506ee0d144cd8a5700fa00dc4e2800313120114496407d83e6249203bc06311de2e4a039c049007e1e840394075800a01240c489c5007e3a7c039c42d1355018e59584cb00ed0016024809309d6157c5478aa9000901264dc803f00023c5400089dd0a3a018c00880731e5a00040f289c5001e00fc11d856d1c2226ac2cd8b93118a233444f88ab0fae2da4024803f0022128c0ae88b480e7000428e806303ca271401f801100060c544ee80730ee61dec4ef8975051e081c038807d119602f4024899b013224fc1e3809711d501ce00089dd0022061c4cd851d040e018c008849b000227740f289c5007e08ec001898900ea02344608a7b079a01cc04d4075840e00044ee806303ca271401f80110006262409d809b00ea01c404e409b817a26ac04cc59b03a6251a03acaf1040e018c008851d093600044ee831503ca2714007803f0476000c4c48e0300e216644ef841d1a4236d47cb891300ea227c84583c4812f2a0428e849b138a100c52b81d2811b188c310859b1f2d018e00080630182277c3b98011058e13b40018093007e08ec28e8989006e192c0c288350eda31d47768913122e216c464830d011a02562cc8bce811b11942768d09031d018e049808d0ef625d4049851d0962018c24a816c81273264262408d807e153c28e808d00ea024c780819a812700fc11d851d00060252046caa50a3a066c4e2803f1b9222c44308003131225d41858b5f1335022608a80fb01f21ee203dce9f0179001600282b301fe1db203cc7711a461b7c65b87f680e7277c038ce9f00f501b681a89de80d700444e789d900062624035894112b2249c2368347000226fc3e08269048e33542cc88750fa61e5a035c5330e2a0d9c06089c50f821c542e484e10a9e37e42658cbf115a073c2cc8bcb02921e5c35e8c5e80cf03044e28011133224f44ce89951bf222b4000888d1342326433889228097000400882e104d6024c34984688057001c06089d900020d9c008800301260d7460780bd00be1af4015825117a2012a02fc01100060e1a025c04b00ba013406089c513b200040088093181e02f402f8937123a255c2cd838880bf003c06089c500062624141834704463f841bb84db0b362a246e380551726019c48d405d809a03044e289d900020d9c00880031312268449e895509960a0c3ff8c0f1c0e2fc413580bd001e0d744c98369009e00347058055050e36e421d88a10302172c2e78145179622340a78afe809b03044e289d900020044001898921b20a0c3ff8c0f04d6051c05e855b1c0e003c7d384db1c1601542cd889b114a2a04544880d11860d141a390bd056a1e6449e863f0d7a0f4430b8c8c80970004724403d800626244ba82891bda32bc5de8d3a805b26e4000811a8053000c03840258ef220ba003c0011c0d000e016803d0022000c4ba875b0502001c0148f2b004a06ac0008037160a06e418280bd138a16644ef8c7106ee27743d789131222245c44f885b1156235443e88c902b213845b085790012059c74681b711263d143dd80e8805b00f4008800312ea1d6c140802d0052001c0128995133e26744cc893d05ca00044d08b8100d628e41bb891508322fbc4ef403d800625d43ad8281005a001c0148f2b004a00f400780e709b22714025899f133a1f2446980011f09012e00887fd007b00f42b48011005a00a40038025000200dc4e2804106322c1413b8c42808326540b0899f133a268449184e11c6900f6008802d000e00a40128001006e2714803899502c2267c4ce89a109c21e0c18e8e35124500ce72e80ce805b0004016802f8022165a016c00713b20004017802d13be00cc06089c5078600a40038025000625d40b5841906ee27744ed89b912be08e427082e300d6251c41380bb125900be01689df006603040148007004a06ac0018975001e27644d5816b08320ddc79989b912be12644e7823905c610aa016c0291372000c4ba8011005e0b8c016800713b100b60018975004a06ac01b89c5000e00a47958011070a000479c891113ba13840178281122a2f2c05e802d06be08f43e4402f82d6009400087a10052001c7a7402d82d6009400087a10052001c7a786bd004a00dc4e284e10052001c0d5800312ea0e140008f3912321f5c488887d1226235442d89dd0f4231c405e8f2b06420a046fb802d034a16640d3879d068a0f241e5871b0c320132014c0010052001c70389ab0052000c0038025035605ac00780e7138a136c07580bd1e6625d44ec895f0ef20a043e88946805333044d5800713b200440e6816b01ce001c0128f330356000c4ba8d830f360d144af89c509b6003c150892c800f00a400386bd0f3100a600386bd01ae00ba003c001002205ac014802f004a000c4ba80bd0082012c01b89c5007a273c4dc8b2b00be153c3bd84e113ba132c47688f311ea0a9445588c90fae16642cf8be51a62149429182550c461e6c3cb8bdf0102) (ReplayFast.packedGroup 6 0x1c4ba80031312000401f89dd0f822764852895e800f0114003803f09fe009400589c50b36000c4c487930036001400989d9009614cc13989df00560172009c01b0026001c00d830709fe00940058001000a0044001801700790096002895f0036060c496800313120a0c00d8005000e13fc061818301b209ac01f81c5001e015401289c509b6166c0fb8a88804b074401b400780360004002803f0022000c4c480070a6600944ab8fa7132626b41418347030603647f0803510e5009600d80250112001c4ec40258a66001c4ec801b0002060c0128011058e277c2af803f000626240138041017a27142e6806311d229ec59f899a808313ac2af864b14563fec21a83b305a61502013c005079e120c58d401780be01cc0544013860e2bb2003c007060e006c54789aa800f006c00280c30cae000401f801100062624009800713be0b1c3b88199021614cc36f899b06fe005c5e28cb70445001e32b801b000a012c000803f009a017401580071361006e00d89ab004e27644dc801b004e002c4e2803f008a000424989dc804f006c4d5801b0022126c0078001000a000c0208309008a010c4ef80490d1e06d415c809103f202e401382dd083619cc25c843906ee040c22c8eaf138a023c4dc404993be001400880031312321c00f40438002277401f8011000603044e28071040e010a022c00113ba3a4401f40418036000401f80110ada0ae478a80110002001401f8003008203044e2807104c6010e05e89b90132266a020c00f0002001400880031312277c05f801f010e1dcc0624035909e1092017c00512bd009e183868f13e1006e00881c30002277400d8827004e00fc023802f0182271401a89b909c2132c02181ce806b03040088498805f009c00d80250002001401f80031312277c798878d005e27142d784ed024a016a017c0031312277c3c68f31000200fc2e6805a804f006c4ec8025800a015a00dcc9900360094013806701ea00044d0899d007e08ec0028011000626244ef82c7003e1b7c0f6402780360004002801100062624013896121b200bc4ef90f106fe2f5a017c005003601aa013c03f004a08ec002801b00d6000401f8011000626244ef82c71e621e8c65b837a804b006c0008005000626244dd8959132a25044df807900d6277a00dc0031312006c4ef8011058e0004002803f13ba26e411d8773128e266c00ec7f912bd006e64c80250022000c268803f008e000400280110006006c2cc89b904760072012c0050002000c15b877f0a8e08a43828a6b1b8e14042cc801d9336000405e803f003a01dc4ee401d800200ba00bc937123a25940be8026800b000400b80bd003a2774002803f0022009400589c5006a166c4d68f450d062e7c24d84d9134a1274659403593ba00fc7488005004a002c4e2801d13ba00fc00889d9173e01840244025803a004403488270025007601280351982005c01b801114ae26ac01f8025002e000401b89c5038a266c02085cf0b96003c18980bd00b22a843c18105003a1a0423789dd09b624b440488c5118e227c5e5850700a610ba020c0250002005c01b803f038a2a8434089c5017a004402085990b361e5c7d38c57124a26c435e871f029223cc464808c8083000401f857f007e005c00080bd004a0c4c01b8aa10d0226ac3c18059020a007423789c50356000c4c489dd09b6132c5ca88c3118e21f45e585a90af2343c39389db01b6114c6f3403d951e013a01ac001006a005c002803d1e62000c0d589df00823f2c48b88c912262354455803f00223e1401b89c5008e26e47228290808300fc01b8c72807b005c01282b1017a001400880c1138a010401a8313007e2a843c186810a8e15b476b86bd137208ec01e81a113c500f6799823b09c232ca01ac025002e001401f8011058e0ac455080c1138a3ccc05e81470d0201040bc87c1137e09342708e0e804b005c0d58005007e000c4c48001006e0d9c03a897506160a2401a80290a3a2764016800f004a0da44cf893d08f22682012c00313120a2400080bd06f200f40d18457004a23a41e389e6807b071401b89c50002000c4c4893f123601144a640358006262403a897505120c2c00b8037138a00140008367017a06ac01f801113be0b1c60a8f551eb2173410f82a7006a0a2c01e841103460374460891b0b32202203ac001000a3922021cb251335005e4cd8005002e122c00589c500ea24b403e89750006262401f859b0022010c4ec8093118a2024299409390b62e2a03ec48b135501d600082fd000a122c00b8011009e01ce3c18c0f0ad9013e00589c5007e0044001898913be0b1c03985cd038a1e4c2cd804f135a24944d8837f0ee205240468ad10f5101ce01f800b138a277c2e68011058e071400189890f2627643b8836d122e23240a1405b8dbe0db4489891703ce232402d8926807b277c0018c15061600f45c68c5c802f005c060803f002200044ee8b9f1d22126400b8e030b322e7c0608005000227744e2803f13b232fc4dc4049935a264c24e87aa802f000c4c489df0f1a00441638005007e005c23189c50b9a012462e8917119200044ee8065904e0192024c00508c6271400881db19320004008849b1e6200fc4ef85cd000626243c682c719020db200bc315000a000c0248073048a033400b90d7035e280c3b38dab1d02))) (q (q (ReplayFast.packedGroup 6 0x3c00b8989139e08b41a28fa11356166c4dc877b103233144ed4015800a1ed4013814d1cd50036002801b060637fc00a4009800a03b400288930032005c00e874b001226e4000869d002214cc05e89db139e003425188a914a211aa00ec001002200744ee800d801a006400d89cf000a0c0c3dd801513bd00760068219000a1a740018c1b00362a1444980190cae083c23386bd17fe277463489cf12be02f459583a1099625d44e28005003a21344dc892d0ef60f0c5f2807f115a22c45e588610e4635f4165825b06ee0f8c1a282a90392047200ec8a90279003600d8005150a00044ee800d05c235340068005003a25744a282f3112624aa00ec00d05c22cac00c801b000a132c076869d11261e0c4e28047128e14a400a89df18e20094311813b003a0ddc0138023037a402465582dc803b00640028893008e132c34e82e10f0603b44e289df004a188c05e801d0b3214a416283c3002e000c4c48751122224544328bcb16b61af44af879f05060bcc1a28327010a24d2013c27b07c9009605e88c114f60f044af82f319fd007602384cb0c3a23044af8a7b05e60f044934015802a0012006c01d0ace2cac002869d017a00343a58009139e276c01286bd08d5009600b8bd8801b001434e80bd003a251c2b485670a8e2cac4e7800d12bd005615783a3041e1ed433781e8801b000c4c4800501da271400c84ff137224b4270800d08ce1af45ad88ed109e33ac24c8b5b11da222c2658003131205a4152859d002a090a010c00300da262200ec947000a007434e89da803b2cac34a80bd003226e4002801101da224c53a89cf138a24b44ba84cb027a00343bd88ad1156055c5e5888d118a067c10d84bf027d006600d8005002e000c4c4851d0abe299400c869d1982224c53a80bd165625d46ff89df071a1dd401087a71226273c29989471116132c00e8118804300142af801b1bfe277c532801905ed00762ad84eb0abe003407b401b800a03b400d89ab007e271400280170006007401089df1126011c000869d03ba02f47998c1b13ba27640168683047600e46944021800600844ba801d0a6e271401f85cd000a000434e889313ba02f40918913115600ea010c03f0002433400282af0d0200fc000801d0d3a14dc4e285cd002e022c80f401d8abe001400e8a75194900764498004803700444e7800113ba006c2aa89c50b360014000801109fe003c26d801d0eae00843f8884303ba08b44ba83450ef224b44b0805505ce2a22010c0050002004427f8f2b06060e8c1578b1d03ba01cc0f4817f0d26075c118401d8996006c002801d00420cdc3f885c712be13fc0029007002215b405189c5000626241418025004e15542cd84ff001e136c00283c3002e000c4c488a911562a0443e88c50a06137c83685a90c3e10344ec80db0296190c50340278aaa004427f84e8804b15544e2801109fe003c26d801709e1008600d8555138a166c002801109fe003c26d8017000607747998c1b10ae206c4548a9109d2141c4af884300aa24b200ec01b138a166c0028001002213fc00784db002e000c34982af0efe1d4c4ba8c1b0ada276449687f102a23ccc0ec401b938a166c4ef85cd0027005c056853280170804116400793722dcc49640059336002c003801d115600fc00d89df0182271411d84e10042048401080031312001c4ba8379005e0b8c00e885b0ef62efc00d89df0182271427080050026306c00b80250222206432e89d8804b001c4ba877b007e08ec455854f0a4500860018989000e25d41bc802f05c6007442d877b177e065c00d89df01822714270803f047622ac00980051836004400b868f004201bc00788190c7a19ec20d8cbd0a45008600d89df00261a3c0018989000e25d41bc802f05c6007442d877b177e065c06089c509c200fc45580051836005c3bf8547025e106c33d80b720c50076001803f005e2624000800713ba1f044ba837910e6346c496801b13be00fc06089c5000227743e0800b0476231403280128017002c4dc401b800e25d43ba803f00023ee401782e3000626241a383790026071c00580051836004400b89b913ba3cbc58682931722244c48889190106020445588650fae0c9411f81630a9e008436f8050802f000c4c487930f1a08da009c00b000a000c0038001007e00444c4801313be0b1c60b89b9128e266c4ee823b0039004e4cd800512be00040018989000e277401f87c112ea0d1c0098d7f128d004e009800300020014005800713ba00fc43b88c9032626e4280823b0129004e4ec8045000e25d432b80031312000400589dd002600a410883452132266a009c013001e005c060800b000e000400280110006017c0c980a88027004c4cd40178016001c002801100062624163825e8017006c32b8007000200140058e8b0d26062c18f400b9b06266c00880050006001c4c480170036195c00580311389006e4ec8017001e0094013801b000e25d40028011000626244ef8775003d006e74f801a804f005c00080050022000c1638e9f018205ea012c017000a000c0088025058e35c4882402587de006e060801700020014008800302f5005e4cd80170a3a195c0164017805e005c6608946802f00044ec89dd000e25d4171800313120d1c1bc8001007e1f04658887310de216c53d80b101fa01ec4ef4013800a) (ReplayFast.packedGroup 3 0x1af4531400780220004004800f003600140018989000e277c0768a85138a00344218015003e27743aa89cf135617342cd810d118a227c080895e802b001c4ef800105ed003600389df00020bdc002801b0012001c542800f004226e2003c00d12ea006c00280c1000200246ff820f0b8e005418d8017045a26ac1a2800712bd005e002801b041e37fc0068a850182002432586fb1aea05d4095901709090056002801b041e35bc6ff800d150a030400080090f0615b400a83a70256121425b8d51000a006c1078dff00022a146b780090f0615b400a83a7090a12dc10e800d018204ac1bb85c709b2000c60d8975138a)) (q (ReplayFast.packedGroup 2 0xc3c11580a102a600cc0f74003802200140038ac90ada000400187f101a9000e0088005000e000c564856d01da271400089df14ae27744e78cb5085a004a001c0010022001c002800313be2b24536856d0fe237fc07040038022315c4d88007000a000c17c80ed14da04a4340812704b6102c48a8bcb0e52) (q (ReplayFast.packedGroup 1 0x4002800714da002c347801101da000c421800918e226ac4ef8a570026273a005c005000e0dac076801100150026002800706d629b407680030022) (ReplayFast.packedGroup 0 0x38001000a03440598a628003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835048 : (runProg 6 (evenMask 217) (s1835048,get4 s1835048 0) p1835048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h50 h60 h62 h100 h114 h122 h123 h125 h128
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u36 := (R (R (R Z4106 u50 50) u100 100) u114 114)
  have u124 := (R (R (R Z4150 u50 50) u60 60) u114 114)
  have u126 := (R (R (R Z4151 u50 50) u62 62) u114 114)
  have good : Claims4 f s1835048 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3427,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1037,(R u65 Z1681 65),Z2421⟩,⟨⟨Z490,Z3644,Z490,Z490⟩,(R u57 Z1220 57),(R u70 Z1935 70),Z2647⟩,⟨⟨(R u6 Z653 6),Z3841,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1407,Z2124,Z2846⟩,⟨⟨Z856,Z4079,Z856,Z856⟩,Z1539,Z2306,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3472,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1086 70),(R u36 Z1749 36),Z2458⟩,⟨⟨(R Z526 u67 67),Z3712,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1263,(R u7 Z1971 7),Z2713⟩,⟨⟨(R u7 Z704 7),Z4018,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1428,Z2188,Z2881⟩,⟨⟨Z905,Z4098,Z905,Z905⟩,Z1566,Z2334,Z3211⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3522,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u7 Z1129 7),(R u36 Z1802 36),(R u57 Z2502 57)⟩,⟨⟨Z568,Z3758,Z568,Z568⟩,(R Z1320 u122 122),(R u36 Z2017 36),Z2757⟩,⟨⟨Z749,Z4038,Z749,Z749⟩,(R Z1479 u125 125),(R Z2220 u123 123),(R Z2909 u128 128)⟩,⟨⟨(R Z947 u67 67),Z4131,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1586,(R u126 Z2372 126),Z3284⟩⟩,⟨⟨⟨Z454,Z3579,Z454,Z454⟩,Z1172,Z1890,Z2615⟩,⟨⟨(R Z602 u5 5),Z3805,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1375,(R u57 Z2076 57),Z2812⟩,⟨⟨(R u1 Z795 1),Z4057,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u126 Z1514 126),Z2253,(R u57 Z2927 57)⟩,⟨⟨Z996,Z4153,Z996,Z996⟩,(R Z1636 u128 128),Z2396,Z3375⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3434,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1045,Z1687,Z2427⟩,⟨⟨(R Z500 u3 3),Z3653,(R Z500 u3 3),(R Z500 u3 3)⟩,(R u57 Z1229 57),(R u70 Z1944 70),(R u36 Z2666 36)⟩,⟨⟨(R u70 Z668 70),Z3868,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u124 Z1411 124),Z2141,Z2853⟩,⟨⟨Z873,(R (R Z4083 u50 50) u114 114),Z873,Z873⟩,Z1544,Z2315,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3500,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1095 70),Z1757,Z2466⟩,⟨⟨Z549,Z3718,Z549,Z549⟩,Z1291,(R u71 Z1988 71),Z2724⟩,⟨⟨(R u71 Z720 71),Z4023,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1453,Z2195,Z2885⟩,⟨⟨(R Z921 u3 3),Z4115,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1571,(R Z2353 u62 62),Z3234⟩⟩,⟨⟨⟨Z421,Z3547,Z421,Z421⟩,(R u71 Z1142 71),(R u36 Z1824 36),(R Z2511 u50 50)⟩,⟨⟨Z575,Z3762,Z575,Z575⟩,Z1345,Z2025,Z2783⟩,⟨⟨Z758,Z4042,Z758,Z758⟩,Z1483,Z2224,(R u57 Z2915 57)⟩,⟨⟨Z952,Z4135,Z952,Z952⟩,Z1609,Z2383,Z3320⟩⟩,⟨⟨⟨Z463,Z3596,Z463,Z463⟩,Z1181,(R Z1901 u69 69),Z2623⟩,⟨⟨Z625,Z3826,Z625,Z625⟩,Z1380,(R u57 Z2083 57),Z2823⟩,⟨⟨(R u65 Z821 65),Z4063,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1519,(R u124 Z2265 124),(R u121 Z2943 121)⟩,⟨⟨Z1001,Z4161,Z1001,Z1001⟩,Z1640,Z2404,Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3443,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R Z1054 u69 69),(R (R Z1718 u2 2) u50 50),Z2432⟩,⟨⟨Z507,Z3663,Z507,Z507⟩,(R u121 Z1249 121),(R u70 Z1950 70),(R u124 Z2691 124)⟩,⟨⟨(R u70 Z676 70),Z3882,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1415,Z2156,Z2857⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z4089,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,Z1550,(R Z2325 u125 125),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3509,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1102 70),Z1783,Z2474⟩,⟨⟨Z553,Z3724,Z553,Z553⟩,Z1296,(R u71 Z1997 71),Z2745⟩,⟨⟨(R u71 Z727 71),Z4027,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1460,Z2203,Z2891⟩,⟨⟨Z929,Z4119,Z929,Z929⟩,Z1576,Z2362,Z3257⟩⟩,⟨⟨⟨Z433,Z3568,Z433,Z433⟩,(R u71 Z1150 71),Z1863,(R u121 Z2531 121)⟩,⟨⟨Z579,Z3784,Z579,Z579⟩,Z1354,(R (R Z2060 u72 72) u100 100),(R u126 Z2794 126)⟩,⟨⟨Z775,Z4048,Z775,Z775⟩,Z1492,Z2230,(R u57 Z2919 57)⟩,⟨⟨Z976,Z4141,Z976,Z976⟩,Z1615,Z2387,Z3331⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3615,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1200,(R u6 Z1909 6),Z2630⟩,⟨⟨Z633,Z3830,Z633,Z633⟩,Z1387,(R u121 Z2100 121),Z2837⟩,⟨⟨(R u65 Z832 65),Z4068,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u126 Z1525 126),Z2278,(R u57 Z3010 57)⟩,⟨Z1013,(R u1 Z1653 1),Z2412,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3463,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1069 6),(R (R (R Z1745 u66 66) u100 100) u114 114),Z2448⟩,⟨⟨Z519,Z3688,Z519,Z519⟩,(R u121 Z1257 121),(R u7 Z1962 7),Z2703⟩,⟨⟨(R u7 Z688 7),Z3886,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u124 Z1419 124),(R Z2168 u122 122),Z2863⟩,⟨⟨Z899,Z4094,Z899,Z899⟩,Z1562,Z2329,(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3515,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1113 7),(R (R Z1794 u67 67) u100 100),(R Z2486 u128 128)⟩,⟨⟨Z562,Z3739,Z562,Z562⟩,Z1312,(R u71 Z2003 71),(R Z2751 u125 125)⟩,⟨⟨Z735,Z4033,Z735,Z735⟩,Z1471,Z2211,Z2901⟩,⟨⟨Z937,(R (R Z4125 u50 50) u114 114),Z937,Z937⟩,Z1582,(R u126 Z2367 126),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3574,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1156 71),Z1880,Z2598⟩,⟨⟨Z590,Z3791,Z590,Z590⟩,(R Z1371 u123 123),(R u57 Z2067 57),Z2808⟩,⟨⟨(R Z787 u72 72),Z4053,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1510,(R u36 Z2238 36),(R u57 Z2923 57)⟩,⟨⟨Z986,(R (R Z4147 u50 50) u114 114),Z986,Z986⟩,Z1621,Z2392,Z3341⟩⟩,⟨⟨⟨Z478,Z3619,Z478,Z478⟩,(R Z1212 u72 72),(R u6 Z1920 6),(R Z2642 u123 123)⟩,⟨⟨(R u6 Z644 6),Z3835,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1403,(R u121 Z2107 121),Z2841⟩,⟨⟨Z840,Z4072,Z840,Z840⟩,Z1535,Z2297,(R u57 Z3014 57)⟩,⟨Z1031,(R u65 Z1670 65),Z2416,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3430,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1039,(R u65 Z1682 65),Z2422⟩,⟨⟨Z493,Z3645,Z493,Z493⟩,(R u57 Z1223 57),(R u70 Z1938 70),(R u36 Z2653 36)⟩,⟨⟨(R u70 Z661 70),Z3854,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u124 Z1408 124),Z2138,Z2847⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z4080,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,Z1540,Z2307,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3488,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1089 70),(R u36 Z1751 36),Z2460⟩,⟨⟨Z527,Z3713,Z527,Z527⟩,Z1269,(R u7 Z1974 7),Z2721⟩,⟨⟨Z709,Z4019,Z709,Z709⟩,Z1431,Z2191,Z2882⟩,⟨⟨Z907,Z4101,Z907,Z907⟩,Z1567,Z2336,Z3231⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3524,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1130 7),(R u36 Z1803 36),(R u57 Z2503 57)⟩,⟨⟨Z569,Z3759,Z569,Z569⟩,(R Z1321 u122 122),Z2019,(R (R Z2778 u50 50) u62 62)⟩,⟨⟨Z751,Z4039,Z751,Z751⟩,(R Z1480 u125 125),(R Z2221 u123 123),(R Z2910 u128 128)⟩,⟨⟨(R Z949 u67 67),Z4132,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1587,(R u126 Z2374 126),Z3317⟩⟩,⟨⟨⟨Z457,Z3589,Z457,Z457⟩,Z1174,Z1892,Z2616⟩,⟨⟨Z612,Z3806,Z612,Z612⟩,Z1376,(R u57 Z2078 57),Z2814⟩,⟨⟨(R u1 Z804 1),Z4058,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u126 Z1516 126),(R u124 Z2255 124),(R u57 Z2928 57)⟩,⟨⟨Z998,Z4154,Z998,Z998⟩,(R Z1637 u128 128),Z2398,Z3376⟩⟩⟩,⟨⟨⟨⟨Z141,Z3437,Z141,Z141⟩,Z1048,Z1693,Z2429⟩,⟨⟨Z503,Z3654,Z503,Z503⟩,(R u57 Z1231 57),(R u70 Z1946 70),(R u124 Z2678 124)⟩,⟨⟨(R u70 Z670 70),Z3875,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1412,Z2143,Z2854⟩,⟨⟨Z876,Z4084,Z876,Z876⟩,Z1546,Z2317,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z368,Z3501,Z368,Z368⟩,(R u70 Z1097 70),Z1760,Z2468⟩,⟨⟨Z550,Z3719,Z550,Z550⟩,Z1292,(R u71 Z1991 71),Z2729⟩,⟨⟨(R u71 Z721 71),Z4024,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1454,Z2197,Z2886⟩,⟨⟨Z925,(R (R Z4116 u50 50) u114 114),Z925,Z925⟩,Z1572,(R u126 Z2358 126),Z3235⟩⟩,⟨⟨⟨Z424,Z3563,Z424,Z424⟩,(R u71 Z1144 71),(R u36 Z1825 36),(R u121 Z2525 121)⟩,⟨⟨Z576,Z3763,Z576,Z576⟩,Z1346,(R u36 Z2028 36),(R u126 Z2787 126)⟩,⟨⟨(R Z760 u8 8),Z4043,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1484,(R u36 Z2225 36),(R u57 Z2916 57)⟩,⟨⟨Z957,Z4136,Z957,Z957⟩,Z1610,Z2384,Z3321⟩⟩,⟨⟨⟨Z466,Z3609,Z466,Z466⟩,(R Z1184 u8 8),(R Z1902 u69 69),Z2624⟩,⟨⟨(R Z627 u69 69),Z3827,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1381,(R u121 Z2093 121),Z2834⟩,⟨⟨(R u65 Z824 65),Z4064,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u126 Z1520 126),(R u124 Z2268 124),(R u121 Z2944 121)⟩,⟨⟨Z1002,Z4164,Z1002,Z1002⟩,(R u1 Z1644 1),Z2409,Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3445,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,Z1057,Z1724,Z2433⟩,⟨⟨Z510,Z3665,Z510,Z510⟩,(R u121 Z1251 121),(R u70 Z1951 70),(R (R Z2696 u100 100) u114 114)⟩,⟨⟨(R u70 Z677 70),Z3883,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u124 Z1416 124),(R Z2164 u122 122),Z2858⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z4091,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,Z1553,(R Z2326 u125 125),(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z391,Z3510,Z391,Z391⟩,(R u70 Z1103 70),Z1784,(R Z2482 u128 128)⟩,⟨⟨Z556,Z3733,Z556,Z556⟩,Z1298,(R u71 Z1999 71),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z729 71),Z4028,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1462,Z2205,Z2892⟩,⟨⟨Z931,Z4122,Z931,Z931⟩,Z1578,(R u126 Z2363 126),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨Z434,Z3569,Z434,Z434⟩,(R u71 Z1152 71),Z1866,(R u121 Z2532 121)⟩,⟨⟨Z580,Z3786,Z580,Z580⟩,Z1362,(R (R Z2062 u72 72) u100 100),(R Z2802 u114 114)⟩,⟨⟨Z777,Z4049,Z777,Z777⟩,Z1493,(R u36 Z2232 36),(R u57 Z2920 57)⟩,⟨⟨Z977,Z4142,Z977,Z977⟩,Z1616,Z2388,Z3335⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3616,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1202,(R u6 Z1912 6),Z2632⟩,⟨⟨(R u6 Z635 6),Z3831,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1389,(R u121 Z2102 121),Z2838⟩,⟨⟨(R u65 Z834 65),Z4069,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u126 Z1526 126),Z2280,(R u57 Z3011 57)⟩,⟨Z1019,(R u1 Z1656 1),Z2413,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3467,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1073 6),Z1746,Z2450⟩,⟨⟨(R Z521 u67 67),Z3707,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u121 Z1258 121),(R u7 Z1965 7),Z2704⟩,⟨⟨(R u7 Z691 7),Z4015,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u124 Z1420 124),(R Z2169 u122 122),Z2872⟩,⟨⟨Z900,(R (R Z4095 u50 50) u114 114),Z900,Z900⟩,Z1563,Z2330,(R (R u126 (R (R Z3207 u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3517,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1116 7),(R (R Z1795 u67 67) u100 100),(R Z2487 u128 128)⟩,⟨⟨Z563,Z3743,Z563,Z563⟩,(R Z1317 u122 122),(R u71 Z2004 71),(R Z2752 u125 125)⟩,⟨⟨Z739,Z4034,Z739,Z739⟩,(R Z1476 u125 125),Z2214,Z2904⟩,⟨⟨Z939,Z4126,Z939,Z939⟩,Z1583,Z2368,Z3272⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3575,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1163,Z1883,Z2607⟩,⟨⟨Z596,Z3792,Z596,Z596⟩,(R Z1372 u123 123),(R u57 Z2070 57),Z2809⟩,⟨⟨(R Z789 u72 72),Z4054,(R Z789 u72 72),(R Z789 u72 72)⟩,(R u126 Z1511 126),(R u36 Z2241 36),(R u57 Z2924 57)⟩,⟨⟨Z987,(R (R Z4148 u50 50) u114 114),Z987,Z987⟩,Z1624,Z2393,Z3353⟩⟩,⟨⟨⟨Z480,Z3620,Z480,Z480⟩,(R Z1213 u72 72),(R u6 Z1923 6),(R Z2644 u123 123)⟩,⟨⟨(R u6 Z647 6),Z3837,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1404,(R u121 Z2109 121),Z2843⟩,⟨⟨Z845,Z4073,Z845,Z845⟩,Z1536,Z2299,(R u57 Z3015 57)⟩,⟨Z1032,(R u65 Z1673 65),Z2418,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3432,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1041,(R u65 Z1684 65),Z2424⟩,⟨⟨(R Z495 u3 3),Z3651,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u57 Z1225 57),(R u70 Z1940 70),Z2654⟩,⟨⟨(R u70 Z664 70),Z3861,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1409,Z2139,Z2849⟩,⟨⟨(R (R Z870 u2 2) u50 50),Z4081,(R (R Z870 u2 2) u50 50),(R (R Z870 u2 2) u50 50)⟩,Z1541,Z2309,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3489,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1091 70),(R u36 Z1752 36),Z2461⟩,⟨⟨Z528,Z3715,Z528,Z528⟩,Z1287,(R u7 Z1976 7),Z2722⟩,⟨⟨(R u71 Z714 71),Z4021,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1450,Z2193,Z2883⟩,⟨⟨Z913,Z4113,Z913,Z913⟩,Z1569,Z2340,Z3232⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3534,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1132,(R u36 Z1820 36),(R u57 Z2505 57)⟩,⟨⟨Z571,Z3760,Z571,Z571⟩,Z1322,(R u36 Z2022 36),(R u126 Z2781 126)⟩,⟨⟨Z752,Z4040,Z752,Z752⟩,Z1481,(R Z2222 u123 123),(R Z2911 u128 128)⟩,⟨⟨(R Z950 u67 67),(R (R Z4133 u50 50) u114 114),(R Z950 u67 67),(R Z950 u67 67)⟩,Z1599,Z2377,Z3318⟩⟩,⟨⟨⟨Z459,Z3591,Z459,Z459⟩,Z1176,Z1895,Z2618⟩,⟨⟨Z616,Z3816,Z616,Z616⟩,Z1377,(R u57 Z2080 57),Z2815⟩,⟨⟨(R u1 Z808 1),Z4059,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u126 Z1517 126),(R u124 Z2259 124),(R u57 Z2929 57)⟩,⟨⟨Z999,Z4157,Z999,Z999⟩,(R Z1638 u128 128),Z2399,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3439,(R u36 Z161 36),(R u36 Z161 36)⟩,(R Z1051 u69 69),(R u36 Z1695 36),Z2430⟩,⟨⟨Z504,Z3656,Z504,Z504⟩,(R u57 Z1235 57),(R u70 Z1947 70),Z2680⟩,⟨⟨(R u70 Z673 70),Z3880,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1413,Z2144,Z2855⟩,⟨⟨Z882,Z4085,Z882,Z882⟩,Z1547,Z2320,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3505,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1099 70),Z1763,Z2470⟩,⟨⟨Z551,Z3721,Z551,Z551⟩,Z1293,(R u71 Z1993 71),Z2730⟩,⟨⟨(R u71 Z723 71),(R (R Z4025 u50 50) u114 114),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1457,Z2198,Z2888⟩,⟨⟨Z926,Z4117,Z926,Z926⟩,Z1573,Z2360,Z3236⟩⟩,⟨⟨⟨Z425,Z3564,Z425,Z425⟩,(R u71 Z1146 71),Z1852,(R u121 Z2528 121)⟩,⟨⟨Z577,Z3764,Z577,Z577⟩,Z1351,Z2045,(R u126 Z2788 126)⟩,⟨⟨Z771,Z4044,Z771,Z771⟩,Z1486,Z2227,(R u57 Z2917 57)⟩,⟨⟨Z964,Z4139,Z964,Z964⟩,Z1612,Z2385,Z3327⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3613,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1196,(R Z1903 u69 69),Z2626⟩,⟨⟨(R Z628 u69 69),Z3828,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1383,(R u121 Z2096 121),Z2835⟩,⟨⟨(R u65 Z828 65),Z4066,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u126 Z1522 126),(R Z2271 u100 100),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨Z1004,(R u1 Z1647 1),Z2410,Z3385⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3446,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1060 6),(R (R (R Z1742 u66 66) u100 100) u114 114),Z2435⟩,⟨⟨Z513,Z3671,Z513,Z513⟩,(R u121 Z1252 121),Z1952,Z2700⟩,⟨⟨(R u70 Z679 70),Z3884,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u124 Z1417 124),(R Z2166 u122 122),Z2859⟩,⟨⟨(R (R Z897 u66 66) u114 114),Z4092,(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,Z1558,(R Z2327 u125 125),(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3512,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1105,Z1786,(R Z2484 u128 128)⟩,⟨⟨Z557,Z3735,Z557,Z557⟩,Z1307,(R u71 Z2000 71),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z730 71),Z4031,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1465,Z2207,Z2897⟩,⟨⟨Z933,Z4123,Z933,Z933⟩,Z1579,(R u126 Z2365 126),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨Z437,Z3570,Z437,Z437⟩,(R u71 Z1153 71),Z1869,(R Z2537 u114 114)⟩,⟨⟨Z584,Z3787,Z584,Z584⟩,Z1365,(R (R Z2063 u72 72) u100 100),Z2806⟩,⟨⟨Z784,Z4050,Z784,Z784⟩,Z1508,(R u36 Z2234 36),(R u57 Z2921 57)⟩,⟨⟨Z981,Z4143,Z981,Z981⟩,Z1618,Z2389,Z3337⟩⟩,⟨⟨⟨Z474,Z3617,Z474,Z474⟩,Z1207,(R u6 Z1915 6),Z2639⟩,⟨⟨(R u6 Z638 6),Z3832,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1392,(R u121 Z2104 121),Z2839⟩,⟨⟨(R u65 Z835 65),(R (R Z4070 u50 50) u114 114),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1528,Z2285,(R u57 Z3012 57)⟩,⟨Z1022,(R u1 Z1659 1),Z2414,Z3408⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3469,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1074 6),(R u36 Z1747 36),Z2456⟩,⟨⟨(R Z522 u67 67),Z3708,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u121 Z1260 121),(R u7 Z1967 7),Z2706⟩,⟨⟨(R u7 Z694 7),Z4016,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u124 Z1421 124),Z2170,Z2878⟩,⟨⟨Z902,Z4096,Z902,Z902⟩,Z1564,Z2331,(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3519,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1122 7),(R (R Z1796 u67 67) u100 100),Z2488⟩,⟨⟨Z565,Z3754,Z565,Z565⟩,(R Z1318 u122 122),Z2005,Z2753⟩,⟨⟨Z745,Z4035,Z745,Z745⟩,(R Z1477 u125 125),(R Z2217 u123 123),(R Z2906 u128 128)⟩,⟨⟨Z942,Z4127,Z942,Z942⟩,Z1584,(R u126 Z2369 126),Z3273⟩⟩,⟨⟨⟨Z450,Z3577,Z450,Z450⟩,Z1168,Z1886,Z2610⟩,⟨⟨Z599,Z3801,Z599,Z599⟩,(R Z1373 u123 123),(R u57 Z2072 57),Z2810⟩,⟨⟨(R Z791 u72 72),Z4055,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1512,Z2250,(R u57 Z2925 57)⟩,⟨⟨Z990,(R (R Z4149 u50 50) u114 114),Z990,Z990⟩,Z1625,Z2394,Z3372⟩⟩,⟨⟨⟨Z481,Z3623,Z481,Z481⟩,(R Z1214 u72 72),(R u6 Z1924 6),(R Z2645 u123 123)⟩,⟨⟨(R u6 Z648 6),Z3839,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u124 Z1405 124),Z2112,Z2844⟩,⟨⟨Z847,Z4076,Z847,Z847⟩,Z1537,Z2302,(R u124 Z3098 124)⟩,⟨Z1034,(R u65 Z1676 65),Z2419,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z3433,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1043,(R u65 Z1685 65),Z2425⟩,⟨⟨(R Z496 u3 3),Z3652,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u57 Z1226 57),(R u70 Z1941 70),(R u36 Z2657 36)⟩,⟨⟨(R u70 Z667 70),Z3866,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u124 Z1410 124),Z2140,Z2850⟩,⟨⟨Z872,Z4082,Z872,Z872⟩,Z1543,Z2311,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3498,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1093 70),(R u36 Z1754 36),Z2462⟩,⟨⟨Z532,Z3716,Z532,Z532⟩,Z1290,Z1979,Z2723⟩,⟨⟨(R u71 Z717 71),Z4022,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1451,Z2194,Z2884⟩,⟨⟨Z916,Z4114,Z916,Z916⟩,Z1570,Z2342,Z3233⟩⟩,⟨⟨⟨Z417,Z3543,Z417,Z417⟩,(R u71 Z1139 71),(R u36 Z1823 36),(R u57 Z2506 57)⟩,⟨⟨Z574,Z3761,Z574,Z574⟩,Z1344,(R u36 Z2023 36),Z2782⟩,⟨⟨Z755,(R (R Z4041 u50 50) u114 114),Z755,Z755⟩,Z1482,Z2223,(R u57 Z2914 57)⟩,⟨⟨Z951,Z4134,Z951,Z951⟩,Z1608,Z2382,Z3319⟩⟩,⟨⟨⟨Z460,Z3593,Z460,Z460⟩,Z1178,(R Z1900 u69 69),Z2619⟩,⟨⟨Z622,Z3823,Z622,Z622⟩,Z1378,(R u57 Z2081 57),Z2817⟩,⟨⟨(R u1 Z811 1),Z4062,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1518,(R u124 Z2261 124),(R u121 Z2942 121)⟩,⟨⟨Z1000,Z4158,Z1000,Z1000⟩,(R Z1639 u128 128),Z2401,Z3380⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3441,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R Z1053 u69 69),(R u36 Z1704 36),Z2431⟩,⟨⟨Z506,Z3658,Z506,Z506⟩,(R u121 Z1246 121),(R u70 Z1949 70),(R u124 Z2682 124)⟩,⟨⟨(R u70 Z674 70),Z3881,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u124 Z1414 124),Z2147,Z2856⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z4086,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,Z1549,(R Z2323 u125 125),(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3508,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1100 70),(R Z1772 u3 3),Z2472⟩,⟨⟨Z552,Z3722,Z552,Z552⟩,Z1295,(R u71 Z1994 71),Z2733⟩,⟨⟨(R u71 Z726 71),Z4026,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1459,Z2201,Z2889⟩,⟨⟨Z928,Z4118,Z928,Z928⟩,Z1575,(R u126 Z2361 126),Z3237⟩⟩,⟨⟨⟨Z431,Z3566,Z431,Z431⟩,(R u71 Z1148 71),Z1860,(R u121 Z2529 121)⟩,⟨⟨Z578,Z3774,Z578,Z578⟩,Z1353,(R (R Z2059 u72 72) u100 100),(R u126 Z2793 126)⟩,⟨⟨Z772,Z4047,Z772,Z772⟩,Z1487,(R u36 Z2228 36),(R u57 Z2918 57)⟩,⟨⟨Z975,(R (R Z4140 u50 50) u114 114),Z975,Z975⟩,Z1613,Z2386,Z3328⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3614,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1198,Z1905,Z2627⟩,⟨⟨(R Z631 u69 69),Z3829,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1386,(R u121 Z2098 121),Z2836⟩,⟨⟨(R u65 Z830 65),Z4067,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u126 Z1523 126),Z2276,(R u57 Z2956 57)⟩,⟨Z1009,(R u1 Z1650 1),Z2411,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3462,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1063 6),(R (R (R Z1743 u66 66) u100 100) u114 114),Z2445⟩,⟨⟨Z516,Z3672,Z516,Z516⟩,(R u121 Z1255 121),Z1958,Z2701⟩,⟨⟨Z686,Z3885,Z686,Z686⟩,Z1418,(R Z2167 u122 122),Z2861⟩,⟨⟨Z898,Z4093,Z898,Z898⟩,Z1561,(R Z2328 u125 125),(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3514,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1110,Z1789,(R Z2485 u128 128)⟩,⟨⟨Z560,Z3737,Z560,Z560⟩,Z1309,(R u71 Z2002 71),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z732 71),Z4032,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1466,Z2209,Z2898⟩,⟨⟨Z935,Z4124,Z935,Z935⟩,Z1581,Z2366,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨Z440,Z3572,Z440,Z440⟩,(R u71 Z1155 71),(R Z1875 u5 5),Z2594⟩,⟨⟨Z587,Z3789,Z587,Z587⟩,(R Z1370 u123 123),Z2064,Z2807⟩,⟨⟨(R Z786 u72 72),Z4052,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1509,Z2236,(R u57 Z2922 57)⟩,⟨⟨Z984,Z4146,Z984,Z984⟩,Z1619,Z2390,Z3339⟩⟩,⟨⟨⟨Z477,Z3618,Z477,Z477⟩,(R Z1210 u72 72),(R u6 Z1918 6),(R Z2641 u123 123)⟩,⟨⟨(R u6 Z642 6),Z3833,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1402,(R u121 Z2106 121),Z2840⟩,⟨⟨(R u65 Z837 65),Z4071,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1534,Z2291,(R u57 Z3013 57)⟩,⟨(R Z1027 u5 5),Z1661,Z2415,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),Z3471,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1079,(R u36 Z1748 36),Z2457⟩,⟨⟨(R Z525 u67 67),Z3710,(R Z525 u67 67),(R Z525 u67 67)⟩,(R u121 Z1261 121),(R u7 Z1968 7),Z2707⟩,⟨⟨(R u7 Z697 7),Z4017,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1422,Z2183,Z2880⟩,⟨⟨Z903,Z4097,Z903,Z903⟩,Z1565,Z2333,(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3521,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1127 7),(R u36 Z1800 36),(R u57 Z2499 57)⟩,⟨⟨Z566,Z3756,Z566,Z566⟩,(R Z1319 u122 122),(R u36 Z2016 36),Z2756⟩,⟨⟨Z746,Z4037,Z746,Z746⟩,(R Z1478 u125 125),(R Z2219 u123 123),(R Z2907 u128 128)⟩,⟨⟨(R Z945 u67 67),Z4128,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1585,(R u126 Z2371 126),Z3274⟩⟩,⟨⟨⟨Z451,Z3578,Z451,Z451⟩,Z1170,Z1889,Z2613⟩,⟨⟨(R Z601 u5 5),Z3803,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1374 u123 123),(R u57 Z2074 57),Z2811⟩,⟨⟨Z792,(R (R Z4056 u50 50) u114 114),Z792,Z792⟩,Z1513,(R u124 Z2252 124),(R u57 Z2926 57)⟩,⟨⟨Z992,(R (R Z4152 u50 50) u114 114),Z992,Z992⟩,(R Z1635 u128 128),Z2395,Z3373⟩⟩,⟨⟨⟨Z484,Z3641,Z484,Z484⟩,Z1216,Z1926,(R Z2646 u123 123)⟩,⟨⟨(R u6 Z650 6),Z3840,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1406,Z2117,Z2845⟩,⟨⟨Z850,Z4077,Z850,Z850⟩,Z1538,Z2304,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨Z1035,(R u65 Z1679 65),Z2420,Z3425⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835048 ok1835048)
