import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1866955 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3359103) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819226791) (lf 14430134419) (lf 9298240007368016167116)) (node (node (lf 117108257235091) (lf 15435874321) (lf 117108257235091) (lf 117108257235091)) (lf 136901614182553) (lf 9224362949183415074970) (lf 2056403)) (node (node (lf 6375612447) (lf 15435874362) (lf 6375612447) (lf 6375612447)) (lf 106115557171377) (lf 123710025179345) (lf 141303956250817)) (node (node (lf 96218610196643) (lf 16644964464) (lf 96218610196643) (lf 96218610196643)) (lf 12101532535098593296392) (lf 57731273498665) (lf 3547567))) (node (node (node (lf 73735) (lf 14362001413) (lf 73735) (lf 73735)) (lf 132504104607919) (lf 972894631594852500) (lf 61030076833839)) (node (node (lf 118208171548823) (lf 138548666662936) (lf 118208171548823) (lf 118208171548823)) (lf 68723570860061) (lf 139103053766869) (lf 17114816731)) (node (node (lf 35736342732825) (lf 139650862661696) (lf 35736342732825) (lf 35736342732825)) (lf 13624713411) (lf 9445746396616225063072) (lf 3178765)) (node (lf 128104984289445) (lf 5436448843) (lf 136905372803241) (lf 3539285))) (node (node (node (lf 1679533) (lf 12080701492) (lf 1679533) (lf 1679533)) (lf 1482805) (lf 999917328870719638) (lf 140203773485231)) (node (node (lf 119307817394325) (lf 139649252048936) (lf 119307817394325) (lf 119307817394325)) (lf 1135011022027194524) (lf 52232909938767) (lf 1139548160517701820)) (node (node (lf 11476967587) (lf 131955757547606) (lf 11476967587) (lf 11476967587)) (lf 55531042086981) (lf 1603340847750348836) (lf 3277089)) (node (lf 3288703019) (lf 6376005711) (lf 1941613) (lf 3391845))) (node (node (node (lf 1450129) (lf 16107233392) (lf 1450129) (lf 1450129)) (lf 31339772813353) (lf 1008925627905638552) (lf 141303419363565)) (node (node (lf 4093878293) (lf 14362001462) (lf 4093878293) (lf 4093878293)) (lf 139650863194286) (lf 140202833862815) (lf 1148555359906676926)) (node (node (lf 125906229436579) (lf 17047486590) (lf 125906229436579) (lf 125906229436579)) (lf 56630687883331) (lf 1612345848116068390) (lf 3211569)) (node (lf 15906349229) (lf 1712209) (lf 132507057873125) (lf 3375473)))) (node (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 1744981) (lf 9298226494919463764140)) (node (node (lf 99516339658901) (lf 10200989720) (lf 99516339658901) (lf 99516339658901)) (lf 34638710399019) (lf 68725718605909) (lf 141303956185273)) (node (node (lf 10805829783) (lf 16912449594) (lf 10805829783) (lf 10805829783)) (lf 106115288670369) (lf 123710025113761) (lf 3162371)) (node (node (lf 783718705347707014) (lf 17047683198) (lf 783718705347707014) (lf 783718705347707014)) (lf 12175256455500821782594) (lf 7584161893) (lf 3457353))) (node (node (node (lf 1122439) (lf 15301640197) (lf 1122439) (lf 1122439)) (lf 8855234388183685070992) (lf 1540282755513507910) (lf 140203907735787)) (node (node (lf 963857191877664902) (lf 11274764328) (lf 963857191877664902) (lf 963857191877664902)) (lf 68723570810925) (lf 123709890928845) (lf 208915598770268)) (node (node (lf 123705863938201) (lf 125358553464916) (lf 123705863938201) (lf 123705863938201)) (lf 14161600707) (lf 15369789603) (lf 3293453)) (node (lf 8560118009301034123400) (lf 6241755205) (lf 1117024664621449384) (lf 3473751))) (node (node (node (lf 1302663) (lf 1105978) (lf 1302663) (lf 1302663)) (lf 103916265447589) (lf 5973401625) (lf 9372026984762366017710)) (node (node (lf 7969822190145161576584) (lf 117659824472116) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35738356211759) (lf 69825364451359) (lf 210015244632158)) (node (node (lf 1017906985415508131) (lf 15034171482) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 125908377247941) (lf 130307766132933) (lf 3211559)) (node (lf 4094009381) (lf 7449731143) (lf 62129722712109) (lf 3539301))) (node (node (node (lf 10403094675) (lf 10201735192) (lf 10403094675) (lf 10403094675)) (lf 31339772715033) (lf 1558297154291458122) (lf 141303419347177)) (node (node (lf 10537361557) (lf 15435874358) (lf 10537361557) (lf 10537361557)) (lf 35738356260913) (lf 140202699612367) (lf 141304359002305)) (node (node (lf 6641602578041397330052) (lf 16644866148) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 127008023109831) (lf 128108608643271) (lf 3408183)) (node (lf 4228259887) (lf 123709085573325) (lf 139104127639781) (lf 3482023)))) (node (node (node (node (lf 73733) (lf 11275378728) (lf 73733) (lf 73733)) (lf 35737416605737) (lf 1531272257522401300) (lf 69826572574827)) (node (node (lf 6641530511650192507012) (lf 117657945423896) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11584834534455803985946) (lf 68725718556749) (lf 140754200363192)) (node (node (lf 12819095707) (lf 119859653066816) (lf 12819095707) (lf 12819095707)) (lf 9445602264933595545760) (lf 123709890961569) (lf 3227907)) (node (lf 1384489) (lf 129206375243971) (lf 132506789404901) (lf 3178833))) (node (node (node (lf 2751668233) (lf 15704342533) (lf 2751668233) (lf 2751668233)) (lf 450613) (lf 1540282755446259734) (lf 132507192058063)) (node (node (lf 13745439023113) (lf 119858042454056) (lf 13745439023113) (lf 13745439023113)) (lf 106115557138589) (lf 139103322218653) (lf 1711436585126035516)) (node (node (lf 8264866511433774596240) (lf 16644735060) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 8338874188302428700867) (lf 15772442819) (lf 3260687)) (node (lf 10994736874783114616866) (lf 15906480331) (lf 1630363545428901930) (lf 3391835))) (node (node (node (lf 1695903) (lf 14630469639) (lf 1695903) (lf 1695903)) (lf 846777897163456660) (lf 119311441764505) (lf 9372022478413690945710)) (node (node (lf 120407194837147) (lf 128654940913716) (lf 120407194837147) (lf 120407194837147)) (lf 69823350956063) (lf 123710025195735) (lf 1720444884026638398)) (node (node (lf 55528357437477) (lf 131956025983066) (lf 55528357437477) (lf 55528357437477)) (lf 8412670172895966150788) (lf 1062977070778040516) (lf 3424553)) (node (lf 11611234469) (lf 14966989007) (lf 68726792478797) (lf 3457383))) (node (node (node (lf 14161240211) (lf 475153) (lf 14161240211) (lf 14161240211)) (lf 106115288703145) (lf 138003676373211) (lf 132506789224625)) (node (node (lf 12684894365) (lf 16912449590) (lf 12684894365) (lf 12684894365)) (lf 11806208975238511067168) (lf 9371954918371161194702) (lf 141304358904001)) (node (node (lf 25841275035683) (lf 131956831289446) (lf 25841275035683) (lf 25841275035683)) (lf 8486466157489704943750) (lf 1071984270166999238) (lf 3391803)) (node (lf 7449468967) (lf 1080978823360118928) (lf 139104127639725) (lf 3219847)))) (node (node (node (node (lf 1122437) (lf 475141) (lf 1122437) (lf 1122437)) (lf 91880723694654925561987088) (lf 119311307415701) (lf 69826572574799)) (node (node (lf 47830433718291) (lf 126454038577176) (lf 47830433718291) (lf 47830433718291)) (lf 35738222026781) (lf 123709890977997) (lf 17114833147)) (node (node (lf 14966841503) (lf 128655746220096) (lf 14966841503) (lf 14966841503)) (lf 1597507) (lf 8302034753247350751392) (lf 3482023)) (node (lf 89464347826477860678565896) (lf 129207314768067) (lf 136904835915945) (lf 3391829))) (node (node (node (lf 9887797121271134814212) (lf 16912523388) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 450595) (lf 999917878962176198) (lf 140203773485287)) (node (node (lf 84628054252200188107194376) (lf 128654135607336) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 139100905971885) (lf 9298167940976811278492) (lf 139104127525053)) (node (node (lf 2886000675) (lf 15034138710) (lf 2886000675) (lf 2886000675)) (lf 55531042021443) (lf 1603340847951945796) (lf 3424537)) (node (lf 95669055742114) (lf 14832738501) (lf 8781713157805590528170) (lf 3318163))) (node (node (node (lf 401425) (lf 15435874311) (lf 401425) (lf 401425)) (lf 103366241058964) (lf 136904298930389) (lf 13577312605488510992432)) (node (node (lf 4093878299) (lf 139650057355316) (lf 4093878299) (lf 4093878299)) (lf 96114251527134608856825886) (lf 123710025162959) (lf 1153061709118554334)) (node (node (lf 88255274414894044026257412) (lf 15705309290) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 6912794691) (lf 1062977070777794724) (lf 3195179)) (node (lf 12685025453) (lf 16040714443) (lf 68727060930637) (lf 3391851))) (node (node (node (lf 29139004497941) (lf 14630469649) (lf 29139004497941) (lf 29139004497941)) (lf 136901614280873) (lf 9224371956933029675210) (lf 9445818464107209818288)) (node (node (lf 14832607389) (lf 14362001466) (lf 14832607389) (lf 14832607389)) (lf 141300197744829) (lf 9371954918370892693662) (lf 141304224751809)) (node (node (lf 56628540153895) (lf 131957099724906) (lf 56628540153895) (lf 56628540153895)) (lf 5973254153) (lf 1071983720075411622) (lf 3408193)) (node (lf 16040468655) (lf 14295916739) (lf 139104396091597) (lf 3441021))))) (node (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 14698569923) (lf 9298240007368016167084)) (node (node (lf 99516339626131) (lf 15704342545) (lf 99516339626131) (lf 99516339626131)) (lf 864792845361676440) (lf 9224371956382669815962) (lf 1859795)) (node (node (lf 4228112407) (lf 15704342586) (lf 4228112407) (lf 4228112407)) (lf 106115557171361) (lf 141302345490649) (lf 141303956119745)) (node (node (lf 127004935774371) (lf 138554572243056) (lf 127004935774371) (lf 127004935774371)) (lf 12101532535098593280008) (lf 7584161895) (lf 3391811))) (node (node (node (lf 188423) (lf 14362386518) (lf 188423) (lf 188423)) (lf 106114751766697) (lf 990909030104334484) (lf 69826438291535)) (node (node (lf 118208171532435) (lf 139648178307096) (lf 118208171532435) (lf 118208171532435)) (lf 68723839311925) (lf 121510733455517) (lf 16846250203)) (node (node (lf 10625473221738958618640) (lf 117661971955796) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 14161584323) (lf 15504023779) (lf 3195149)) (node (lf 128105521160357) (lf 7315497035) (lf 1117024664621465828) (lf 3359063))) (node (node (node (lf 918828892453732484) (lf 442375) (lf 918828892453732484) (lf 918828892453732484)) (lf 3825639461) (lf 1777753) (lf 140203773452495)) (node (node (lf 119307280490633) (lf 12080037940) (lf 119307280490633) (lf 119307280490633)) (lf 1564735) (lf 69825364451415) (lf 1153060608667254972)) (node (node (lf 15235063971) (lf 16644751446) (lf 15235063971) (lf 15235063971)) (lf 117111747289283) (lf 128108474425541) (lf 3227941)) (node (lf 3288703013) (lf 7449747535) (lf 62129722712165) (lf 3424613))) (node (node (node (lf 1712273) (lf 2031623) (lf 1712273) (lf 1712273)) (lf 31339772813337) (lf 1117015867454570648) (lf 132507192107217)) (node (node (lf 6241361941) (lf 14630469686) (lf 6241361941) (lf 6241361941)) (lf 139650863194270) (lf 122610245099727) (lf 141304359002361)) (node (node (lf 99517413531813) (lf 126459138850916) (lf 99517413531813) (lf 99517413531813)) (lf 56630687948871) (lf 13208364209916567142438) (lf 3309873)) (node (lf 8707709976289488486564) (lf 7583965263) (lf 139104396091627) (lf 3408241)))) (node (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (lf 35737416622121) (lf 51132995510293) (lf 9298240007367613317292)) (node (node (lf 117108525703317) (lf 10201022488) (lf 117108525703317) (lf 117108525703317)) (lf 34638710399003) (lf 51133398294557) (lf 141303956054201)) (node (node (lf 12819112095) (lf 17046683706) (lf 12819112095) (lf 12819112095)) (lf 141300197695649) (lf 141302345490593) (lf 3187075)) (node (node (lf 1035920284480454790) (lf 139654889193596) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 12175328519692063703115) (lf 62129454227497) (lf 3490121))) (node (node (node (lf 1237127) (lf 15301910628) (lf 1237127) (lf 1237127)) (lf 8855301943827497320592) (lf 1540282755513507862) (lf 132507192090831)) (node (node (lf 963857191810515078) (lf 105564391079976) (lf 963857191810515078) (lf 963857191810515078)) (lf 68723570810909) (lf 139103322218709) (lf 208915598770236)) (node (node (lf 123708011454621) (lf 126458065109076) (lf 123708011454621) (lf 123708011454621)) (lf 15235342531) (lf 15772475619) (lf 3162383)) (node (lf 8560118009301034107016) (lf 14027432139) (lf 1925227) (lf 3490135))) (node (node (node (lf 1433735) (lf 14228185172) (lf 1433735) (lf 1433735)) (lf 103916265447573) (lf 5973385241) (lf 8855513644349823500462)) (node (node (lf 7969822190145161560200) (lf 15033860148) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35738356211743) (lf 69825364418639) (lf 210015244632126)) (node (node (lf 1351717) (lf 125358956118106) (lf 1351717) (lf 1351717)) (lf 954875284410613892) (lf 130307766132901) (lf 3227943)) (node (lf 7315365933) (lf 7449862223) (lf 68726792478821) (lf 3359079))) (node (node (node (lf 14161191059) (lf 12080783412) (lf 14161191059) (lf 14161191059)) (lf 35737953542185) (lf 1558297154291458074) (lf 132507057856721)) (node (node (lf 12684861595) (lf 15704342582) (lf 12684861595) (lf 12684861595)) (lf 35738356162593) (lf 140202699612319) (lf 141304358969585)) (node (node (lf 8412490009117514285188) (lf 138553766936676) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 963883583311200390) (lf 131407277777095) (lf 3424567)) (node (lf 7449485359) (lf 132506252353743) (lf 130307900350669) (lf 3252619)))) (node (node (node (node (lf 172037) (lf 12080685108) (lf 172037) (lf 172037)) (lf 62125695672361) (lf 1531274456545656852) (lf 69826572574823)) (node (node (lf 7822122132367603810436) (lf 119856968712216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1548349) (lf 68725718556701) (lf 140754200232120)) (node (node (lf 14966579355) (lf 15033958464) (lf 14966579355) (lf 14966579355)) (lf 9445602264933595480224) (lf 141302345474209) (lf 3350935)) (node (lf 26940786663461) (lf 129207314784459) (lf 136904835916005) (lf 3211601))) (node (node (node (lf 684626317392527492) (lf 15704563818) (lf 684626317392527492) (lf 684626317392527492)) (lf 483381) (lf 122610110881991) (lf 132507192058031)) (node (node (lf 84626873552489231146975240) (lf 15033761832) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 139101174472885) (lf 139103053717709) (lf 139105067180221)) (node (node (lf 8265006124671624773776) (lf 138552693194836) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1613893) (lf 15772442787) (lf 3326223)) (node (lf 129204361732267) (lf 14027432133) (lf 131407546245323) (lf 3440987))) (node (node (node (lf 1695919) (lf 1835143) (lf 1695919) (lf 1695919)) (lf 103366442524836) (lf 136904298930391) (lf 1974385)) (node (node (lf 120407060603027) (lf 131953475846196) (lf 120407060603027) (lf 120407060603027)) (lf 69823216705591) (lf 123710025195727) (lf 141304358756543)) (node (node (lf 55528894308389) (lf 138553095848026) (lf 55528894308389) (lf 55528894308389)) (lf 1026937276964839556) (lf 1062977070778040484) (lf 3457321)) (node (lf 12684992683) (lf 16040730831) (lf 68726792478765) (lf 3506535))) (node (node (node (lf 945840594210685075) (lf 1187898) (lf 945840594210685075) (lf 945840594210685075)) (lf 106115288703129) (lf 138003542139083) (lf 9445818464107210014928)) (node (node (lf 14832378013) (lf 17046683702) (lf 14832378013) (lf 14832378013)) (lf 11806208974138999439392) (lf 8265145767599913156766) (lf 141304358772929)) (node (node (lf 56627600613411) (lf 16644882534) (lf 56627600613411) (lf 56627600613411)) (lf 5436399685) (lf 1071984270166999206) (lf 3277117)) (node (lf 11879702699) (lf 1080987069898670224) (lf 139104396091621) (lf 3375485)))) (node (node (node (node (lf 1220741) (lf 1089594) (lf 1220741) (lf 1220741)) (lf 91882494649641645491191824) (lf 121510330671253) (lf 69826572574767)) (node (node (lf 47830836387863) (lf 128653061865496) (lf 47830836387863) (lf 47830836387863)) (lf 68723839311931) (lf 139103322218715) (lf 16980599019)) (node (node (lf 8191210140627843104918) (lf 131954281152576) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5033730115) (lf 9445746397716005191840) (lf 3514795)) (node (lf 97318121824421) (lf 981897982156300482) (lf 136905372803301) (lf 3424597))) (node (node (node (lf 1679493) (lf 17046741118) (lf 1679493) (lf 1679493)) (lf 450579) (lf 999917878962176150) (lf 131407411994831)) (node (node (lf 88520954929301) (lf 131952670539816) (lf 88520954929301) (lf 88520954929301)) (lf 139100905971869) (lf 9298154428528259072156) (lf 1153060609606910172)) (node (node (lf 319523) (lf 125358687682646) (lf 319523) (lf 319523)) (lf 5704884293) (lf 1603340847951945764) (lf 3473689)) (node (lf 128654538801323) (lf 15906480325) (lf 9224444023324234301610) (lf 3342687))) (node (node (node (lf 663569) (lf 15436144742) (lf 663569) (lf 663569)) (lf 4228309015) (lf 123709622493337) (lf 13577312605488242360368)) (node (node (lf 2214830101) (lf 475190) (lf 2214830101) (lf 2214830101)) (lf 140200686117039) (lf 140202833862871) (lf 1153061709118554302)) (node (node (lf 99517145063587) (lf 16107962480) (lf 99517145063587) (lf 99517145063587)) (lf 5839118407) (lf 1892455) (lf 3309867)) (node (lf 15906250925) (lf 14966972615) (lf 68727060930605) (lf 3441003))) (node (node (node (lf 46731190542357) (lf 1835025) (lf 46731190542357) (lf 46731190542357)) (lf 136901614280857) (lf 8191345281055680184474) (lf 9445818464106941382832)) (node (node (lf 8117414157133615939732) (lf 14630469690) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115691389105) (lf 9371950412022486253726) (lf 141304224686305)) (node (node (lf 56628540137507) (lf 16644915306) (lf 56628540137507) (lf 56628540137507)) (lf 12101532535098593296452) (lf 1908841) (lf 3440961)) (node (lf 11745452199) (lf 14295916691) (lf 139104396091565) (lf 3473789))))) (node (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (lf 16040583343) (lf 14698569875) (lf 8855504637150434525356)) (node (node (lf 117108525670547) (lf 92369177608216) (lf 117108525670547) (lf 117108525670547)) (lf 1116998273120665752) (lf 1810525) (lf 16779067602)) (node (node (lf 6375858207) (lf 16107044922) (lf 6375858207) (lf 6375858207)) (lf 141300197728433) (lf 123710025179297) (lf 141303419248833)) (node (node (lf 127005338443943) (lf 139654083887216) (lf 127005338443943) (lf 127005338443943)) (lf 1663051) (lf 62129454243881) (lf 3375433))) (node (node (node (lf 319495) (lf 1835013) (lf 319495) (lf 319495)) (lf 132504104607917) (lf 990910679573102740) (lf 69826438291503)) (node (node (lf 711652314142883974) (lf 98967321215016) (lf 711652314142883974) (lf 711652314142883974)) (lf 68723839311917) (lf 139103053766861) (lf 1144052860663447770)) (node (node (lf 123705863954589) (lf 119860995244116) (lf 123705863954589) (lf 123705863954589)) (lf 15235326147) (lf 15772459235) (lf 3244301)) (node (lf 6789194545579406164104) (lf 5436448837) (lf 1080992019110461608) (lf 3408215))) (node (node (node (lf 9961593105864873607174) (lf 1105974) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4094074917) (lf 5973401685) (lf 140203773452463)) (node (node (lf 6789122479188201341064) (lf 12080070708) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35738356244535) (lf 52232909938719) (lf 2089087)) (node (node (lf 11476983971) (lf 138552827412566) (lf 11476983971) (lf 11476983971)) (lf 125907840311491) (lf 128108474425509) (lf 3309861)) (node (lf 4094042157) (lf 5302214727) (lf 68727060930667) (lf 3457381))) (node (node (node (lf 1204243) (lf 16912539772) (lf 1204243) (lf 1204243)) (lf 35737953558569) (lf 1794139) (lf 141303419363561)) (node (node (lf 6241624093) (lf 1835062) (lf 6241624093) (lf 6241624093)) (lf 139650795946142) (lf 140202699612375) (lf 141304359002353)) (node (node (lf 125906229469349) (lf 128658162139236) (lf 125906229469349) (lf 125906229469349)) (lf 127007486173379) (lf 1612349146650951718) (lf 3391797)) (node (lf 1433647) (lf 7583965261) (lf 132507057873101) (lf 3441009)))) (node (node (node (node (lf 1597603) (lf 3539327) (lf 1597603) (lf 1597603)) (lf 62125695688745) (lf 1531274456747122756) (lf 1957999)) (node (node (lf 117110136316053) (lf 105563317338136) (lf 117110136316053) (lf 117110136316053)) (lf 4094124075) (lf 68725718605901) (lf 136904835801273)) (node (node (lf 14966595743) (lf 116561118134336) (lf 14966595743) (lf 14966595743)) (lf 7121298999747529801888) (lf 123709890961617) (lf 3195139)) (node (lf 1035923583082487942) (lf 120410416455883) (lf 7047258153) (lf 3539273))) (node (node (node (lf 1368199) (lf 15435874309) (lf 1368199) (lf 1368199)) (lf 8855301943827497287824) (lf 1540279456911376406) (lf 132507192090799)) (node (node (lf 1253401) (lf 116559507521576) (lf 1253401) (lf 1253401)) (lf 95507501207548606221221916) (lf 123709890928797) (lf 208915598639164)) (node (node (lf 123708011454617) (lf 128657088397396) (lf 123708011454617) (lf 123708011454617)) (lf 14161633475) (lf 15504007363) (lf 3211535)) (node (lf 58827831877675) (lf 13758980293) (lf 1630363545496281162) (lf 3539287))) (node (node (node (lf 1695879) (lf 14362001415) (lf 1695879) (lf 1695879)) (lf 101716973625493) (lf 123709622509781) (lf 9372026984762365821102)) (node (node (lf 1269787) (lf 125356405981236) (lf 1269787) (lf 1269787)) (lf 69823350956087) (lf 69825364418591) (lf 210015244501054)) (node (node (lf 55528088969251) (lf 126458467762266) (lf 55528088969251) (lf 55528088969251)) (lf 1026932878448541828) (lf 128108474179749) (lf 3375401)) (node (lf 90673421238059478307651620) (lf 14027448523) (lf 59930565189709) (lf 3408231))) (node (node (node (lf 10403111059) (lf 442385) (lf 10403111059) (lf 10403111059)) (lf 31339638497305) (lf 122610379350227) (lf 132507057856689)) (node (node (lf 14832345243) (lf 16107044918) (lf 14832345243) (lf 14832345243)) (lf 11806208975238779568176) (lf 140202699579599) (lf 141304358969569)) (node (node (lf 8412526040113757855876) (lf 139653278580836) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1035941177349128326) (lf 128108608413863) (lf 3506487)) (node (lf 3154468903) (lf 132506252353741) (lf 130307900350637) (lf 3449251)))) (node (node (node (node (lf 303109) (lf 442373) (lf 303109) (lf 303109)) (lf 62126769446957) (lf 121510599237829) (lf 62129856897103)) (node (node (lf 7822230218758660702340) (lf 15033630744) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 35738222026805) (lf 12839352759550854397980) (lf 136904768684216)) (node (node (lf 12819095703) (lf 125357211287616) (lf 12819095703) (lf 12819095703)) (lf 9445602264933327044768) (lf 123709622460577) (lf 3416479)) (node (lf 89464347826474012186542088) (lf 120410416439491) (lf 128108608659625) (lf 3342673))) (node (node (node (lf 756683911430455428) (lf 16107217008) (lf 756683911430455428) (lf 756683911430455428)) (lf 434195) (lf 119311441649815) (lf 140203907735759)) (node (node (lf 84628054252196339615170568) (lf 125355600674856) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 139101174472877) (lf 139103053717661) (lf 141304224653501)) (node (node (lf 8265006124671490523280) (lf 139652204838996) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 5704818755) (lf 8634112179769926238370) (lf 3375385)) (node (lf 129204227498147) (lf 14832771277) (lf 9224444023324234498250) (lf 3277149))) (node (node (node (lf 927837191354318982) (lf 15301640199) (lf 927837191354318982) (lf 927837191354318982)) (lf 103366442524820) (lf 123709622509721) (lf 62129856946257)) (node (node (lf 120407194820755) (lf 16644472884) (lf 120407194820755) (lf 120407194820755)) (lf 69823216705583) (lf 140202833862875) (lf 140204578824383)) (node (node (lf 55528894341157) (lf 15302656100) (lf 55528894341157) (lf 55528894341157)) (lf 1630279) (lf 1044961022799544484) (lf 3506473)) (node (lf 15906218155) (lf 13893198023) (lf 68727060930661) (lf 3539303))) (node (node (node (lf 1220629) (lf 14227767313) (lf 1220629) (lf 1220629)) (lf 136902151184565) (lf 122610245066955) (lf 9445818464107210014896)) (node (node (lf 12684861589) (lf 12885426234) (lf 12684861589) (lf 12684861589)) (lf 106115691421881) (lf 9371954918371161194654) (lf 141304224751857)) (node (node (lf 30239724216359) (lf 138553901154406) (lf 30239724216359) (lf 30239724216359)) (lf 5973352517) (lf 1044962122311188646) (lf 3309885)) (node (lf 11879702695) (lf 14430150867) (lf 132507057823949) (lf 3391869)))) (node (node (node (node (lf 1351813) (lf 12885426181) (lf 1351813) (lf 1351813)) (lf 106114751783081) (lf 990910679573217476) (lf 69826438324327)) (node (node (lf 47832447000599) (lf 131951596797976) (lf 47832447000599) (lf 47832447000599)) (lf 68723570860085) (lf 123709890977949) (lf 16980599003)) (node (node (lf 1318945) (lf 16644571200) (lf 1318945) (lf 1318945)) (lf 1450199766641705027) (lf 9445746397716005126304) (lf 3547567)) (node (lf 101716168335525) (lf 1053955576194228418) (lf 132506789388457) (lf 3473749))) (node (node (node (lf 1417373) (lf 10201653272) (lf 1417373) (lf 1417373)) (lf 483363) (lf 972895731106496662) (lf 131407411994799)) (node (node (lf 84122774184073) (lf 16644374568) (lf 84122774184073) (lf 84122774184073)) (lf 864795044384964764) (lf 9298167940976408625308) (lf 1153060609606910140)) (node (node (lf 352291) (lf 126458199326806) (lf 352291) (lf 352291)) (lf 6778626117) (lf 13134568226422339960868) (lf 3490073)) (node (lf 128654404575394) (lf 15906611405) (lf 9224435015574619766954) (lf 3514795))) (node (node (node (lf 1187977) (lf 15704342535) (lf 1187977) (lf 1187977)) (lf 11437260579666835849238) (lf 136903762026649) (lf 13577312604388730732592)) (node (node (lf 4093911069) (lf 12885426230) (lf 4093911069) (lf 4093911069)) (lf 140200686117023) (lf 123710025162911) (lf 1153061709118423230)) (node (node (lf 125905424130211) (lf 2031840) (lf 125905424130211) (lf 125905424130211)) (lf 6912860231) (lf 1612349146718330950) (lf 3457325)) (node (lf 12684992677) (lf 16040714439) (lf 68726792429645) (lf 3457387))) (node (node (node (lf 46732801155093) (lf 1835153) (lf 46732801155093) (lf 46732801155093)) (lf 136902151184553) (lf 9224371956933029675162) (lf 9445818463007429755056)) (node (node (lf 1302559) (lf 1835066) (lf 1302559) (lf 1302559)) (lf 106115691389089) (lf 123710025212121) (lf 141304224555201)) (node (node (lf 88858040197222780681601030) (lf 138554169589866) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12101532530699875680264) (lf 62129454243941) (lf 3473729)) (node (lf 12819226795) (lf 14698602707) (lf 139104127590605) (lf 3506557))))) (node (node (node (node (node (lf 1597575) (lf 3441023) (lf 1597575) (lf 1597575)) (lf 8781505959783715651750) (lf 8043744303020015894674) (lf 9298240007368015970476)) (node (node (lf 117110136283283) (lf 98966247473176) (lf 117110136283283) (lf 117110136283283)) (lf 4228358203) (lf 51133398294605) (lf 141303956185305)) (node (node (lf 10805829787) (lf 2031674) (lf 10805829787) (lf 10805829787)) (lf 141300197728417) (lf 141302345490641) (lf 9482770506746634698944)) (node (node (lf 127005338427555) (lf 16913465468) (lf 127005338427555) (lf 127005338427555)) (lf 58829979639883) (lf 7047274537) (lf 3408201))) (node (node (node (lf 581639) (lf 1835141) (lf 581639) (lf 581639)) (lf 7084346957107568115856) (lf 1761367) (lf 132507192090855)) (node (node (lf 963853893275631750) (lf 11274731560) (lf 963853893275631750) (lf 963853893275631750)) (lf 68723839311901) (lf 139103053766813) (lf 2072701)) (node (node (lf 123708011454623) (lf 15034122324) (lf 123708011454623) (lf 123708011454623)) (lf 13624729795) (lf 15369789635) (lf 3260685)) (node (lf 8560118005452542083208) (lf 6241787981) (lf 1117024664621465768) (lf 3424599))) (node (node (node (lf 1302673) (lf 475143) (lf 1302673) (lf 1302673)) (lf 11363464596172608667668) (lf 48934106603545) (lf 9372026984762366017742)) (node (node (lf 7969822186296669536392) (lf 105565196386356) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 69823350956091) (lf 69825364451407) (lf 69826438225983)) (node (node (lf 15235080355) (lf 139652339056726) (lf 15235080355) (lf 15235080355)) (lf 125908377182403) (lf 130307497681093) (lf 3162407)) (node (lf 7315267629) (lf 6375989319) (lf 62129722712141) (lf 3506533))) (node (node (node (lf 10134659219) (lf 17046757502) (lf 10134659219) (lf 10134659219)) (lf 35737953558553) (lf 52233044189259) (lf 132507192074449)) (node (node (lf 10805813403) (lf 15301640246) (lf 10805813403) (lf 10805813403)) (lf 1581121) (lf 122610245099679) (lf 141304359002337)) (node (node (lf 125906229502117) (lf 131956697071716) (lf 125906229502117) (lf 125906229502117)) (lf 127008023044291) (lf 131407277777123) (lf 3473717)) (node (lf 3288719399) (lf 12396716465226540220432) (lf 132507057873069) (lf 3457393)))) (node (node (node (node (lf 873787397950718084) (lf 10201636888) (lf 873787397950718084) (lf 873787397950718084)) (lf 62126769446959) (lf 1531274456747122708) (lf 62129856929895)) (node (node (lf 117110136348821) (lf 116558433779736) (lf 117110136348821) (lf 117110136348821)) (lf 4094124059) (lf 68725718605853) (lf 140754200363224)) (node (node (lf 10671579287) (lf 117660629778496) (lf 10671579287) (lf 10671579287)) (lf 9445602264933595545776) (lf 141302345474265) (lf 3219847)) (node (lf 1035923583015338118) (lf 120410282221763) (lf 7584161833) (lf 3162443))) (node (node (node (lf 1630343) (lf 15436128358) (lf 1630343) (lf 1630343)) (lf 8855301943827363070096) (lf 12617996333166656798742) (lf 140203907735783)) (node (node (lf 18143619768341) (lf 117659019165736) (lf 18143619768341) (lf 18143619768341)) (lf 106115557138605) (lf 139103322218701) (lf 1711436585126035516)) (node (node (lf 7084274890716363292816) (lf 131955623329876) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 15235375299) (lf 15504007331) (lf 3244303)) (node (lf 10994520702001000833058) (lf 14832738507) (lf 1630363545496281130) (lf 3359067))) (node (node (node (lf 1433759) (lf 14362402902) (lf 1433759) (lf 1433759)) (lf 103915996881045) (lf 136903762043093) (lf 9372026984762097385646)) (node (node (lf 87421711769747) (lf 126455917625396) (lf 87421711769747) (lf 87421711769747)) (lf 69823350956079) (lf 12913148743045081579550) (lf 1720444884026638398)) (node (node (lf 55528894275619) (lf 128657491050586) (lf 55528894275619) (lf 55528894275619)) (lf 1026937276495052932) (lf 130307497435301) (lf 3408169)) (node (lf 11879686315) (lf 14027448519) (lf 59930565189677) (lf 3424615))) (node (node (node (lf 14161207443) (lf 1187894) (lf 14161207443) (lf 14161207443)) (lf 35737953443865) (lf 122610379350219) (lf 141303419314385)) (node (node (lf 10805813397) (lf 2031670) (lf 10805813397) (lf 10805813397)) (lf 11806208975238779568160) (lf 140202699579551) (lf 141304358969537)) (node (node (lf 1368103) (lf 128658296356966) (lf 1368103) (lf 1368103)) (lf 1035945575865442438) (lf 131407143297191) (lf 3522871)) (node (lf 4228243495) (lf 1008921229322190992) (lf 139104127639757) (lf 3187075)))) (node (node (node (node (lf 565253) (lf 1089590) (lf 565253) (lf 565253)) (lf 62126769446953) (lf 121510599237781) (lf 62129856897071)) (node (node (lf 1237015) (lf 125354526933016) (lf 1237015) (lf 1237015)) (lf 35738222026797) (lf 123709890978005) (lf 1153058409375531192)) (node (node (lf 14966579351) (lf 126456722931776) (lf 14966579351) (lf 14966579351)) (lf 9445602263833815416992) (lf 9445746397716005191888) (lf 3449251)) (node (lf 89464347826477860678582280) (lf 129207314800843) (lf 136905372803303) (lf 3375445))) (node (node (node (lf 630829) (lf 2031621) (lf 630829) (lf 630829)) (lf 483383) (lf 122609976533143) (lf 140203907735727)) (node (node (lf 84628054252200188107210760) (lf 126455112319016) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 139101174472861) (lf 8265136760400524181660) (lf 141304224522429)) (node (node (lf 2617548835) (lf 119861129461846) (lf 2617548835) (lf 2617548835)) (lf 6778560579) (lf 1876069) (lf 3408153)) (node (lf 129204361715875) (lf 15906513101) (lf 9224444023324234498218) (lf 3277151))) (node (node (node (lf 270353) (lf 15301927012) (lf 270353) (lf 270353)) (lf 101167217803412) (lf 136903762043033) (lf 13577312605488510992464)) (node (node (lf 86871888846994) (lf 138550545711156) (lf 86871888846994) (lf 86871888846994)) (lf 69823216705567) (lf 123710025195679) (lf 140203773386943)) (node (node (lf 88253503491431971867082756) (lf 15436873830) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 5839052867) (lf 1062975421309026468) (lf 3522857)) (node (lf 11879686309) (lf 14966972619) (lf 62129722662957) (lf 3359083))) (node (node (node (lf 46730922074131) (lf 14362001425) (lf 46730922074131) (lf 46730922074131)) (lf 101716973658265) (lf 120410684874907) (lf 8892402629997261095088)) (node (node (lf 14832345237) (lf 14227767354) (lf 14832345237) (lf 14832345237)) (lf 106115691421857) (lf 9371954918371161129118) (lf 141304224751841)) (node (node (lf 56628003282983) (lf 139653412798566) (lf 56628003282983) (lf 56628003282983)) (lf 5436383241) (lf 1071984270166769830) (lf 3277119)) (node (lf 12819243183) (lf 14698586323) (lf 132507057823917) (lf 3416479)))) (node (node (node (node (lf 1613957) (lf 14228168788) (lf 1613957) (lf 1613957)) (lf 132503030849705) (lf 990910679573217428) (lf 61030076833871)) (node (node (lf 118207768879251) (lf 16644243480) (lf 118207768879251) (lf 118207768879251)) (lf 68723570860077) (lf 121510733455565) (lf 17114816747)) (node (node (lf 35736342749209) (lf 138551351017536) (lf 35736342749209) (lf 35736342749209)) (lf 13356277955) (lf 9445746397715736690848) (lf 3383707)) (node (lf 101716705222821) (lf 1679437) (lf 136904835899561) (lf 3490133))) (node (node (node (lf 1679517) (lf 11275395112) (lf 1679517) (lf 1679517)) (lf 483347) (lf 999917878962077846) (lf 140203773485263)) (node (node (lf 101715631349909) (lf 138549740404776) (lf 101715631349909) (lf 101715631349909)) (lf 1135012671898615964) (lf 1826911) (lf 1153060609606779068)) (node (node (lf 11208532131) (lf 128657222615126) (lf 11208532131) (lf 11208532131)) (lf 6778691653) (lf 1603338648727093284) (lf 3522841)) (node (lf 128654538793122) (lf 8707854109071898132676) (lf 9224444022773874507946) (lf 3375461))) (node (node (node (lf 1319057) (lf 15704580202) (lf 1319057) (lf 1319057)) (lf 1515577) (lf 136904298930329) (lf 132507192107241)) (node (node (lf 6241394717) (lf 14227767350) (lf 6241394717) (lf 6241394717)) (lf 105565935485086) (lf 140202833862863) (lf 1153061708313116862)) (node (node (lf 99517413499043) (lf 16913268860) (lf 99517413499043) (lf 99517413499043)) (lf 6912925767) (lf 1612349146718330918) (lf 3522861)) (node (lf 15906218149) (lf 16040845519) (lf 68726792429613) (lf 3285391))) (node (node (node (lf 99516071190675) (lf 15301640209) (lf 99516071190675) (lf 99516071190675)) (lf 136902151184537) (lf 9224371956933029609626) (lf 2056419)) (node (node (lf 4228128799) (lf 15301640250) (lf 4228128799) (lf 4228128799)) (lf 141300197744825) (lf 141302345490653) (lf 141303956250849)) (node (node (lf 88859811120685952352403462) (lf 139653681234026) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12101532535097922191368) (lf 7047274597) (lf 3522881)) (node (lf 16040452267) (lf 14430134467) (lf 139104127590573) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p1866955 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10cc2bb8a29805a28a25a2c69909da26f25a1c32707392d062cd85589673198c59c4b3f889e10f259ec23111b52cee1fa844f083d2ce61f783b50d752b7656e8440966f11f423f832d073928be07584808fdf28bc0ca472b8fde1caa59ac321073929362ae8a4d0a712cce00d801f084527ce20689f30a7d2cc62018684965f2c4c2144b2d8296094a595c6e31611265e2e586a88cbb085c32e47c38a72265c3e14b2987ee1a12593c5d5067e2c963548b23946610323cdc7ed0f351f163f487c50a712c2e32b8b0b0fc52c863f687c2963f0ff434247398fda1ce23e8c7d110112c76377869296371c045134a318e02288a38fc5d50e3e28c258cc08704a91dbe3c0876e962f05940d24b158baa2a8a585c7f716151b96372862f16112c4e4dd87a896232b443644b0f8c1a1b2a586c5930ae52c2e3fa86a896131a6436c47e78fd21f9a583c5230d092c161fa84389607148c0b285950aa92c0616386ca95ff184c1af8afd94a61b2257dc009001a101a397c72f00892be6346831495ef0d7c57ac4290f521f463f487d10ab92bce2e286a895e3170c29d471f8f961c7c3f986a895df277c3f9480190022bb640187e095d7193c2da4ae9811a032a573ca590d592b9652c86c895c7183c2ae4ae1810e0962566cacd0d092b7e0a9853a95bb0db4195868495b7115c52f4ad98326196256bc40d13be1e5a56ac1790abd2b4e403876b8fda1daa568c807159f1fb43e7480b90161c6c2064acd8012002c29a49b786be0cfc21489b708192b2e10b81969593027421540af815e0bba563c3250d092b1610b8658958718443644ac188f211fc20280d6957f28e429d4abd84f21a4255dc69d09361afa55cc39d09052ade34c86e50d792ad634c86e50d751dfe34c86ba8e3b1c743bf4ab386be2ac630e855c8e2f1c5c3e14aaf8c3a157a556c33d0a712aae19b835706fd2aa62e586aa954f05e42b045cd8b9a0d0429c470d8fe21c32391c7230089269e1aa842c8e8f00e44d3874690e721bc11b8872954b01f420847218e4200e2551c33f0a711c2e4fa85388e131c2c3844aa186be10a254fc33f0a722a764f9840c8f1f1fbc3c74a9b86420eb41a84a9987ee11f254bc6bf0d7a12d450e479f856e1e7a54ac3b707661542549c633030e15ca547ca8f152312bc2fe86ba951f285435d86bd09621e7a546c6d90dba0b744e44a6986d229a2545c3bd008612c43044a8981a211ea543c3b906952a1600683670ae215d4319818895072554229893a95030ee41a84a6f94de163c2c488b494ff18cc33d4a7d805600bc220884e94df29bc4b34a7994ea17f42ff8a7894f7148c2aa4a799362010c53bc2b70d7d29d635d86bd056a26c2539c23114e308cc46d4a6f8b1a22ea536c57f0b1a22da4d8c4a7136129ae15982548f131fa43c44a698c6215c2533c5c10aa1299628580c894c707740214a61859a1b2a52fc27b0d25297613d86908f471c7c3d1842894b71aa452cc9ef0fe5295e31489c694ab0b343664a5393ce10a23d3c7ed0f4d294640187a2949f085c0cc4a4d93be1efa525c57b0b3628d441447778e621f7c3bb4a4986be1572512c5250d091eee1e08a248e671eec389c0450e261cca523c7cb10061e12510c3fd1441291618f836c9487188c3644a418d461a1251fc71f10021b3251ec5f5008528ee15986be8eaf1c743ab47518fda1d4251cc9ef0f7d28de4fa89da946b005c00a853e943b17e450e4a338e2e1e6a518c6130ab928be3e0874e945b13b4515c6430db127e636d89f90db928a61008054936726cc4004a278b2e1a3a512c3c30d91288e13a86928ecb1fdc3b24a2189a210ea50fc7870f831fdc3e04a1d8bf6010a39ec7bd0e79159630e85648ea71b341e586ca8e331d4c17687190ef9286e1a4804294330a6c3564a178e321d4a50ac5ff0085284e2cc8a1184fa1a42507c62f0db528363fb87f49417114c381868e9413113c34a49c393862002503c4530dda136c28f843b087e0ffc1e7836c940b09d43484a0387ea1134500c4db087527fe273844093fb18342b949fb87ee125c23e472d8e5a189402249f989de18dc02a479f856a010a38dc71b0f3d27de37c869293eb10444f9c7c50fd21e723ccc7f70f3127c613c869493df200c40049ed89ca11023a5c7eb0e9527ae2c9868e8f171c6c3c549e98bd21a6c35e49e78f4e1fb440349e584ea1c0434849e389820d8c21449e18dfe1a3a4efc8030f9527761dc804293b70cfc29f49d98dda275e22f869293ab0abc02149c1875e27024e9c3f5089e10ea4e8c5550aa60eec2fb8042939f15542a983bb069527261ee89c8939b172c2d649cb8fe61f5e40187d69393081402a49c78dd61b624e2c60f12ad270e401874c93830ec435d49bf8a521a124dec6350dca1b624ddc7e90fa1266e4cd800093731c643e249b793661e8a4dac52b0d091c5638a8799081d26ce38f87969363129402149af8dc61b72391c72d0e1f00e43878722935b183c2af47098e1200024d5c531073216f24d4c00100721c244d3c7ef0e4117c62f885ef008526961cb84e908f1268e16986ca934317544cfc2a30d5526761ca83309337011438687f10e5926663968044932f1aa438bc7170ff1265619283210b69264e1ff8401001d26460c18574931f056c12b498d811a1082023c01b00d203a406b80470085) (q (ReplayFast.packedGroup 6 0x6e24dbcadf136d2c5616382d311b92b7e366886716b12a165428aa792fe172c4b64a9f90ce23b456188ea9527183c2d64a8f8226035a542c53912d927162e58538936f23d452a88da909321244bc85cb12cd219e16986cc90cb23044bb8aa711e513c627883df09ee013c08b864f0ad610f2430c3df0c9e217e02784f889eb14cc34244f189ea0144278485b87f214c43424857822e02aa429c52d0ae1213e4e2895880bb1a140a18252806b017401a484b9096229c1338884909709bc1328888909317142ea8964908b08cc461484191260274471483f884203dc20e483d87f61a1241dc06103b6073c2db483986420d0c417482b801220aa41ac03f01ad20ce017802d0af120be2da88170c15204e0a088129057021c413c25704aa07740b5482387ee0e641c9846f069a107240fc2c504ca0bb240dc3990661205e2da81d50b7d204e0e881689023054429d480f8a5a2a12401c6fd151d1fde22289b6801f20d400747f19046200a3f5c81f0fed1fa640b87f08fbf20e43f547bd904e1fa23d8c83b0fbd1ebe41987bc8f57204c3d84783901e1eba3c0c82f0f551dc6415878280ab20443c0402990361dc200cc019005100d600c8034806700640194007800e0152002c00500a9000e0018054801f21840074803909e003a3fbc84b001d1fc6422800e8fd7219400747e990a6003a3efc867001d1ef642f800e8f63210400747af907a003a3d5c85b001d1e0e42b800e8f0320fc00747719092003a025c04b001d0126024800e805f00bc007402d805a003a014c029001d0136026800e805700ac00740458fbe0112388c7df0e2100063f580008e871fac3a147598fe21d6218ec7f706391d7e3fb87b08ebb1fdc3b8473f90061eba0e6c78103991cc63c0873e8e4f1ef43d547258fd21c9218ec783063907363af81cc8e4b1d740e640458e62011201cc72500711c46393803880031c44000471f8afa1c7a16cc61305b12a362bf8a9e950b001c5424a87805e2d32540c5831629295e0178a8c948b15f45af4a118b3e28424e4c58115bd086e2978a928247016410d405780ae048a10cc0590431056600a815882af00540ab417d804a05f20bfc02502fd26f634c89bc934b1a8c4d243e780b60f9a4c9c69f1369018e031899287e71a7c52b43f1805e291200fc01f150d0fbe00f8a8086e3018c1f9436f805e0dc21b5c02f06d50db6017836e869f00bc1b6422f803e0d3a01ac029006908a603183ee8123018c1f8401b8036024204ac01b0129024e00d809280c30184114422780c2089a116c061045904be030822e80bf017c097413580be04d2019c029006504c602f8130869700bc4e440a580560292054c02b0151029e01580a6831b00b40c64189805a0622055c02b015508ae00f834a82db0184115401d803a05b2099c05f0265062e016818a831f00b40c749ab8d4626aa1a8c01f06a10d3600f834c86a7007c1a9416b803a05aa0b4c01d02d12d8e02f8b62966b0eb459a4a9b803e2a6a5c1c59f0d29269e12e816f134e15da5c0c8010d952dfe33a83d30cf92df60ed831696f70dcc32b4b79863e15d23eec7e90fb92dde0b783550ae92dd64f78ac28fb31fdc3ec4b7381ce0c422f3c5e50bce010a395c72b00891ee626d86dc8e5300e43dc872896e3130c2144b6f8b8a1aaa5b6c675076e19ea386c70d00012dae400865896d3027444747f594b21aaa3bbc7f70fea1aaa0bdc17b0abd1856340843a85b3185430b80450eee0b625b3c61d0d912d962e2892c96c7041c073813095db167c3484acd85261aaa3e5caed0f9528f632c86ab0c0728343f145f78bee28f2300c6010082180a038c07115992d8635185b696bf184c2af4b5d8b162b125adc9a30d962d6616388dc96af00fc01e860496ab0fdc25086bf15320b8e23c81e101d6270402142e185c6013c1704b53899a1b325a8c09d089210b25a7c7d10d951fb62b187cf8f9e1fb440386ca969b0dac1e783dd0ced12d625a84b300852d2625784b100852d1601f804105792ce6375868e95bb095c12980f50125281e350890a93f3240c14d8918939f273c00f855493270edc1f7403b8076211411b88488dcb168455e403b968a21cc34c86eb13f21bac34c803b0c6e1b6426d88e50dd61a6401d86370db2136c11b88fc807721cc5a286e50dd61a6402a84ef05ba042c08a8b09140e2ce456e83ff06da10fc22b803b1326166c5a149938dd629cc4c988730d220a0c5a785f31687239c11b88fe93271a0c2d0869104f2204c46689930be605742a9403b8dd629cc01d85a10d2209e455bc8c514fb08dc461403b968a21cc02a84ef0dca045456e83ff06da10fc22b844313a6042c50382dd00761ae647b84b7846e237a01dc8730dd61b9453e8b4500aa13bc584869914ae2d245a18a6d031a1a0c59c86b90cbe2adc07c84b7007601044c981bb169a052235cca6d0dd61a4414186b9169f2adc33e82b9044d1ae635c85f9096e03dc12c8b4d82962d2e19f89f296931a643758ab50d7e197c34882830576287650e8b47903608dc40b4b438d321bac2428ab50d7e197c34882830576209c50e4add89de045434c8b450dca2b7250fca1f06fd29f65a288730d321bac21384e507fa1b745848a5714fa18dc02a8111022a11f42418441094a2d0a372cb4510e61a64375862f0dca289c2cb86db09de) (ReplayFast.packedGroup 6 0x132c36740df85e2037417640db81c20bbc06f80db081d038607280e1081d0d6e265835a98c3135436e49bd89be26f262fc45318bb1c0c5114c5b8ae231662ba863303110286050813282db069c0d581f502d9315e22b8c5585021a4a629c6131479314628e86870a31207e10b881e989f0d7c5714c498baa003a61dc341067226a261bc3d70901308608882de979304d402f850502161b725bdc1df04a52b662268c2082ab055429d4a638bda17ac0214a4784f628d6046825493bb00fc01e8608933f10b443ecb130ac121ee1af858700621584523838085d705e404e835f0b0e00c45a887a90f5a285c398876f032e02dc175825c90eb0ae415d8042906f1af435d82b905762772411c23111e51f8635e86bb0aa603e453141ed8c1a19d20d7c1ed027206ba3ddc1650aa51dd62c586110a721d8e5ae871f8f821f8a179c2a702420bca1b9cb210a750c0e35183f71786125c5fe847d10461202154c4ab0d761afc0f082a900860edc28b852106060ba6086805e855303c407a8c36843321f400280030f7907a62958bc8820b0aa42ef86aa80b717542be86130fc21b2c364810503d20dcc2ae8a4d0e3e1f34567801707521f0450687e50a761aac02d86570cb203940e487290e421eec17487630eea1cac10c89c9055a0b4c42147e18c2615f42ea8807100a20245908acf141a1f9c29d8539146a291456c86a90d56016c32c81c9026e0ea40f380e50e1e1ca43b087450432267c0ab43738c2615f42ea83730d92201c4048b210fce2dec29c437386be184c43a84bf06be184c2be85d50fc2195c32c837307c228d441288210f7e26e44f787fb0d961aa435582e9106e121440e845318751f8601386130afa17543f287e30fc22c8450689ef0a7614e451a86a90d561b2c0e4833d01ca07a43878c4890eb15f42ea805b10f621dc3f287e31642283429c8a810d520ccc43a848507ea113420e4373804e184c2be85d50cae19641f283730a721efc4dc89ef0ff61b2c35486ab03d2312407281c50e1d07a6309857d0baa07bc0f48a45189b1f2c32c4c4b8de61ee2624c3c7020a26621abc3570859286e20f842101f2286a4eacb8d13a9311e2a5854d077d311600280070055310e2638a42988310f41ed83f0987f0f741f84c3d898624ea57ec2250cf10d6e30c835b15f930ee381851698731c0c5ca4c378dee12ac21285210a360f4461ac3b3012130ce0f082bc98630c7c1a64bc387ee125c20f4af197862f2a399c58b15e1133e39984ce985f12c435f4c2d959e2922578c15315e1307e3648ac30c2625ba5c8cb910962307a615c075082130a614486ca984f054c0ca405b80b6016432d42d585aa186c3654a158bfa2852612c0ef0a41308e2558c2187ea107a60fcb9116660ad45a44b338d362cca011c027004610b23dbc5c30a71011602289990f6e133c387833b090e103260ec5970d29306e14f85db0d552b6652285d515b214ea0b9c1730abd30661908c17875a0d3260acbfd0845304e1af837a9823302c1bd4c0f86ae10a25fdc3f70942107a3a0c69b17f5015e3a08056981b08ac2ab47d18c460d743e88a428427084c2ed8658981729443c242958b261a52135c29504d5302616386cc97ff2ffc23c4c078bc21542602c557102616f2601c03106fd3006089807297ff044c2404741808a1d025fec0e900d2006a5fdc5e90d812fe62f4855697ef26ec2b14bf58bbe20425f9c26911850eae1d5822890d721ac0018007000a1eaa5f8c6a314492fbe08180ff016d1ed62c0853e892b125438887b497db001402a4beb8e2e1aaa5f4c3470839294e2658a5314850ade34e84a10d761afc1fb82b705c52f9e11f870897cb234c30988ce97c701ec05c4be18d3a1afc35e85ff13612f7e4ad861112b12f762918ba106ce273a0a2c14503710b1649082c511e529d634e8a7497b70cfc29e4bd98c26245a5ebc9670c2225925eac9190c22246a5e9c27f111129de34e84a714ed2f1e13f8bc697a314cc0da8b60979f001c001802c8b6316bc1d185b0979b14942f68556979700c41c14b558a4616442a942b7856e1e7c4e083bb09022f2c21142e38d3a1afc35d82e308f92cce2f886bc945f1a7425086bf0d7607841fb8b3316aa28bc2f485fd008603ac07a848108460f5c59a4a2f8d3a128435f86bb03c20fdc5998b55145e03d402189c109022f2e0348a8e945f07841fb84a116661a7421183bb069a010c1908a2e9793189c2b84bc788ae1a4a5e2c79b066610425e1c7890e752f0619f879b08192efe227868e933705dc0b9899a977b08dc4774bbb8aaa15440ef816897732a541144bb7842e0bb20bfc199032e04dc0bf4bb5934623925d9c179155d2ec611b88f2975f08dc4724bad8f1e1c825d5c333029629ea5d4c445124d2e9e4f386c8974b08dc478426b842e09ac1764ba387ba0daa5d0c5230b2615c25cfc3f9068e0cc25cec2d705aa1c8a2e7c151052e08440d685ce972b11745ca4a7d94fa2e6e53988c4973308dc4704a7d846629f25cbc23311912e5613f8692972708cc4664725921208cc46b45cf8b9e1c925c8c69b0d761afc15b85f091ab241c11988d4971f25844a484c3127106ce0d985ba971b023c1588254971702742174b8991d6172c4734b87821a04c25c2c1ff040605225afc1870af12d662f385b4969b014c1eb85bf102e))) (q (q (ReplayFast.packedGroup 6 0x9f43808c96885f0d7c2248d43162610ba6c3c3d5064e0e6a6c2c8730726010c24e80d108f9360e2cc85729b0319143704d7f81de017a6bec8cd00b6235a10ac2a5042a0bb26bdc6350db135e611283169aef11145914a3394661aa26bac445164d35ce04885169ae3016c469450990e6142409585e70cf1357e5808a5919ed060e0c181a695cb114c21c4431867e357a0d8cae5132d04f609e81b0820713343668103086135be1af8d6d8c3a29326b5ccf71ad329646044d678c3a34226b2c4890819358e19f8d6186be357e2bf8a4c9abb11145464d5b875e0e726acc8ff02a622a26abc11505bd35462418d5108f1355648285d511fd2f7643986dd17ba1b62622c873000631124a4c927091225226a9c48300db11e4087806d1aa303b406b4d4f867e1f0a6a6c10f00da035a6a5c4ed1a9318fc36c4d478c821b6a6a2c2050c951f7e4398005000e000c3ef4bdd822a0d2a4d4c2030f4321cc3d042eb88920baa3bac5c30ee919262c98bdc8c8f191c0298648802b00544d442eb84ca0baa4cdc025133533163078cc49487111c521487b889221ea41cc32510712d361ef8b4c97eb16045fa4d438b06313a682c61d0d9532163518c8496bf14bc5af4c23889a308a5cfc527173d05160fd814499cb0f546824c9f8a8e33920a0c141193d350643980050006001c3c04bcf90e6000c0038005106528a64398a288f4300145e747318e621e8269fc29300ea095269ec69d163d34ee004816115b934e61b581890ae90c8e19183f5045534de2ce87ba9a6b0fdc4c94d338df21aea698c3f50d0934be09f8574865b0cb41cd4d2d8b362792695cafb0d0934a614d881e9a4f09dc12b499186d62642692c29d0d55348e09f81889a4309d453e4d1f8dde2e5268ec7e70cb907be0f7881e93db0ff44f64d1b8d321ba451d4d198d422ca268bc6a10db1345615286aa9a2704dc29d4d11972a288c00d4d0f978e0292367cad10d9d2b9e57386ca9a1b172c554853b165b0a4c5964d0b827e05aa684c2cd0b02341e0bc87cf0abd2e063088b8116b93416193834e9a07130c5504839868e20e2153c2a7168f124c356433b89220cec206420f841e2d1a680c5db042a196267fc5930d2133f604d84cd085533ee2c78a4f806209bc5274a67900e20143cd8a0d081a1aa41998a6699f3112c5934cf785361aaa1e5c2a505d90f061e083cb0cad33d61cc847899e7095c0338adc86570cac1a7436f86560dba0e3c1c705d933c62e5853a8f8717543e14b258b8a2c92677c4890d512f065e08806934326e43fd89a099db07bc1774ceb864a0d42661c589198533a63f18a0d15e5339e192834c998b160c6624ce5864a32a20b8c20d02e2065a671c0cb0192019c0554ce1811a107a66fc29b11b533762e185ac982f265460b4cdb91b6242c5d9890299b3085c11b88eb11e6183c16386cb19af203466ac71d05d9334e07b801f19a3002c0494ccd84ae094c07a8ccc999f14a412b82530aa6155407a83bb199b07840214ccb8b3227c2664c6a90d5a17641508720998f081417280510c9933162248af69987170c5514cc187ea113c20e4cbf880a100c3f44cbd877a03e402140e788f6041c07380d699771a6c2f882bb0d7d2ab62ee8aac99731c04112830e996f0b7436e4cb58dd21a64659c64505b61b6a658c6ef142521be43780050006001c3f441eb8a4e14a43f440ff8d961d4c07f81eb133130de00b80150a7921a61fb8c3715311e0e4348005000e000c3c14caf81ea006a656c23711f132ae12b806b15b92d1e10a8722906f2d1c41b49d5968e275243acb4710e931165a38c44942b2d1c50a4a63968e298a599cb4716651f865a387e094372d1c50d42a9968e0aa2171cb4705c52f865a38be094eb2d1c53a4bcf968e2f3a15bcb47056d012e5a3804a96b32d1c5ac4049968e0122015cb47005501365a3804c805b2d1c016402f968e00ba419cb47106512d65a384b48bef2d1c2fb4b49968e2d222f3cb470bcd2b765a38adc952f2d1c54b4a8b968e2a2a53ccb4714f1200e5a388028f3f2d1c3cf49b1968e26c24e8cb4713a1010e5a380428be32d1c2f84ca987760d32653c60f15ed329626186c8994703ac06b4ca1837e078a64fc1d103710c4e0778312993b03cc0984c9b805208dc3f44c9982d6094a58bc271162d324e12a825904f205aa5c8cb4717211dfe373877e902310b41e3842a829b14ec408814c97231bf45c849a982a205360a689a880fb01f46494c978b421a5a649c58d067e27d46494c8f869e1102521c58106be0cfc60142478062323a03cc2ab00f2091a265c4cb1485325602d800e9927054c4ed4c91898610aa647c35906fd323622c86ed0d25322e16887229913130c3664c8788f20f7c2da4c858c7e13a437040ff81fe040436646658dc2199436e4c83842e0a8c51e4c8185da1aac0f7ca0d0ef1079e0f781e705d92fe62928bf898ff0cd44d449a78ed61e9c4d34c7d890a145a63dc447159131e624486ac98ef12242074a278dfe289a63ac1c305d931ce30886ca98e304240554c6f8b321a5219cc339000131b62d0828298d71a4c347859f050531a60c4857898cf0fdc211438989221aa217ac25705ea096218dc31b07110bf617e851a8ee709fc4ec47118d021b62156c7110ee60ab2632c35f16a11eae11887aa98c708dc01440e18c32) (ReplayFast.packedGroup 6 0x14cc3518e489bfb085c48a41a387ee002459f81a31c0d2cfe33f8148834738dc20f401d9cb638c459a8e59009e38f4006800906660d341a7803f0082035c703847b0cfe38e4723814b097e013c161857b167e0074366815b9c56201a00ec14b097e1a741fb80090af613442278b3b087a00742d0815b03461a4c3838d7d0d9a201c4028b21141a14fc47f896712ca37f44b5401d803a02340524b3f82961a7402783f70012281c4b6897f131633c42e589b90ff62aa4692829311b2291c0ad80a5167e38a2723c69d1c8d396e2978e31166a3964102804f1c7a003400482c3066615ec1a6803f1c72035c0a58e0708f61a7425f8b5f06d6134472d859712c228fc72ac8491caa25aa51fca3f1cbb14f44aa4a3f947e1efa72dc69d02960b0c2bd89890d9a201c4b4897b130e2c846784e598d4239642998e489cb31a840278e3d001a00247038e5781ae00fc1a64e4f9c9e394c3668807164214e44248e5592fa170c4c14e53916a258c4b288e71a0a39465688bb29c9f23044c5897712fe26144798a8502f21efc4ef89ac9c9b24b446f890d125224bc49588ad0c22342271ece311c79392e365895b0c26255a724c20503fa16da723c2c31c85391638286789c8715ec51cca391311390634e87bf137227bc3fd86cd140e262c5538cf7124138fe3df89ef0d9a262271ec00d045e08ac294854d075a38e671c8e3b8232044423dc47b0d0211fa71cc005145207f40a44e3781d2035a718c05100a638c417241bb807a06ea718ce3107ee1a842748479071a1a841fb800d137e0d3271ac8cf1192350c4684e31801a38c41c6822a9c67085c30785c5147938c6029805105ca014400680091c5a035c01f822a9c5f14e44aa4e2d8d4213a423f4e2b96422b3c29f8e269c5323044bf898b12da251c4bb88f306be27146d287be9c4b2c845678e251c4f259449d8ab312c5389629f89c511a2054c45c4e2392f625a44e2898685f70bfc17d8678947325ec4b48973130e341451c89c49c43259430e89629b9309e46e44e1f84f2094a6b6c849130a25c44bc8967128238446b64e1d92ae016c4aa48239046236270dc52f0d0938664a0898512e225e47088e178c3a2bd270ac98512e22c444bc4e13930625144be8975198a2282708c35f12e1383e51c85389c1b24e44938447112907160e28494992b32543b84e0b877a36b22ddc975091225322dcc5bb0cfe16e2160c03f00820b0267ac0cb170600d2617c6a3080633d2401c6fd185e200a310c1770c42157a6fac0051be9382615c85fb0d79381e1fb8869166a1202702c6790ce607cc0e7859d044d374602188171ba1060e0ad81829bff18e46ff4e0389122c920aec15d139d11462288db3011a107c1dc84b510ea38060b182509bff1a7c3704db3811a36ca641c5790aee148c2d44b23867e2c8a3b1c5c519051cce39985c30ec537f614e8b6e826304c418a483f884220fc00d4df98a0637e26fdc485083937e627f841c9bef0d9c0174cf3973e15346794df58006001c3d84c7598ea08440cc4be382422f8a6f9c077002937c633d867303b6089a6f7c1590e871d0c01c4cd599aa1ffa6f6c11f0e4537ae10b8a3c9bd30d9c1b48003005d379e078805e9bcb001c00180050fe1378e07b80929bc3010c1a4841c9bbf2b740498ddd807a05aa6edc1d700c137661e7836a9baf058412b4dd584ae09544138c47102d374e0b38ccd0aad2c0e4bb88c111b22c0c4b64d8589ae36126e8c08904a9205e15882af0085051634086830b7e205c0a24dcf889e2c126e6c6990dce1ee2174c52105d2145a54bca971b861af435d84b310e9372e13a8c8c962318745888aae9b93056c1294dc7995a23826e2c6bf0d76370e2fc8874974715cc5d185749b8320143ec828d851a16ba0dbc1b7000936fe34087110db6046426f82db000936f60af82b904b136ee1b585789b73191436d466f8cde146a65ec08f04b1071e0e581c698eb072463a487390e632f2666c873199932ee4398cba999f21cc6674b9190e62e4241bc873106d275643989d490eb21cc43a4a1590e62852531c87314c52cce4398b328fc321cc3f04a1b90e6286a154c87305510b8e43982e297c321cc5f04a2f90e628ba53ac87314e90ade43982b6800b21cc002400390e6000a003c873000d12d643984b48bef21cc2fb4b4990e62d222f3c8730bcd2a5e4398a96951721cc5454a1d90e6287253cc87314f1200e439880294af21cc52b479f90e61e7a4d8c8731361274643989d0806721cc019434b90e60d2a021c873008517c643985f09b6f072c15647a190e61e840018007000a00bc2bb4db590e6128c24f80429b670fd422884209b6303c451a4daf83be09626d6c6a30b6936ae43984b50c0d36a643981650f7615541dd8ccc9b4f2614166891a9b4b277c6c44da38a36147c1da80909b4303e415f4d9f83c2077c1284bed90e6001c5f649ed87b201b61fe848300da27b26cecd9b08760fd420080929b37019c05247ef8fde1ed26ccc20303113046608842c9403114c5004d9790e612a425680429b2b16f42da81ff0371364e43980050006001c0144d918b6a36442dd4b5990e618a45ac85bb0db636462998d8f83fa06e26c6c873094a129c43a8b329b1721cc65d86ba9afb09f463788cf163a236464b88d30d262e0c37c8d7c9b1305e42c38560992f)) (q (ReplayFast.packedGroup 6 0x33ac369c0411b210d4654d86a3106a001c24083510d0616a60208d94836708140d98d9080ab1fa43d887af001e01543c08e6505f72b44682415b842e183c2e28c4c817b02f40ad8349068e3a0c2d486d30a9a0074172804b14fa205c57042f9917225bc49f8c031135056e74185a9017a153400e857b02b6166c2c9859f05f629f425f86d305ca0b0c199827504a6205c17c83451446012c22182f500ea01fc58b84d11a4a329c72fc6cd100e1e6c2084b1792c21b3445ec8070b4f2b3c740459d92fa23c44ba8bb3117d0bee36982e500a62cd4749415b94fa007405e85a91d063a5436982e500a608041028e9702b607dc100854d0b4e09c458b82530066205c1a2804b00fe0bd20adce830da60b9402982050b5202f42a6859d1cbe094c13982fb07c239dc2688973117a23bc4a1815b113d3a5e2a18579063e391c1b584371442257274ac6d305ca014c59a854d1d2711ec71b8e9185ea29f2747c90119b622a2746cbb1121538e63268bce85ff38e449a42fd85fe0bf2745c3ad064208aa744c9010c262412743cd4d08f53a0e05e801d1d053a162a186849d07150c72b8e3c9d03256c4ab895911ca39944594e7f902e096272bc403080a318c65f4e3d8d421a122d4c5a905c12e5e5cb88f89c7311144a34ca792fe26144a38ca712ed38b6041807298070d7c6014df795a22ac2663c97f0b8a26122d4c6a1017a150c00e85a909aa331c3424d7d91ea23e446d890111523566175888a9a4b24b449188df1256223c217892e998f100c20287bc90f7243c48b8d4312351b4e0288b351c7516a600e86a10b52100c2028e4300920b7a2d4c47d08f2044459a846380a60b7a0adc17910f502f671683f7017a1a7436086bb05f2306423c86d305c102f671685a307ee007416184631cae16a41728cc700a608040ad80bd09a2388c69284590e06107c71b8e070cfe15e4349827d0b4934962bd8333097e38f205ec5a307ee3564172805309f2113c59d84bf03ee080472a82c3066615ec6fb85a507e209f421e86931b3602f417c8a47034a35f40a589610d9a201c4028b21141a14f447f8d2512d537de2278c1314f9356625f8333058615ec71e4c1399c2107c6cd80871bee10f251ccd5911891c961fb8e7f08f516a672b84631c5a168c16183330af628e438282e500a6081410081f702b619e460984bf09a20ecc67385a91d02168462e8e291c721c92740ce2d0b46118c1728053040a08040ad8a3903ee134472b87050cf20ecc67385a9066615ec4c4896912f6261c4a189731adf172c6b74e7f9c6e107a73cc35f149928e672b84631c5a168c00e82e500a608140fb8e770cf21c0451c84191cf128e62d182e50402081416183330af628e41fb841f1c6e381c33f8579063e00bc720c08714f926864d08e410f6d39ee7368e398d9a38944034c138a02140c33c45a380a238e20adc4631c5a0fdc1618053009e081410081f7166a11e423d867f1c6e107c60982e102b6116422685a30b53388c2bc415b87ee2cd423d8e3708f2107c33f83330af616a459d845d0d0e1a345b1831701d6035c005834d06d60b042bc8257029625840ad8e4a8b530ccc2bd85a9130e2354138825504ae0a4c0a588491cde1fe4590853d12d1388e18f836a982738b41fb804f1c6e107c221867f03ee08041028053066615ec72b8e7908b2113472283e107660d3418f85791c461f1c3c58943182625ca73cce770cf20bec17c8e7584aa29f272bc2e108c738b41fb801d0d42381c0888e7509d21b5c36984d509ca28a473b8463000e000c72b4463822238dc0fb82db0cf22b1c2314e3f909239e473e85391cf61efc48789191c7e245a73ec8e712ca258c49d842f112d39ee42485390f7e26e44ef87fb1cde33dc4fc88f91a86240273cc84912f224144b3891b1cd233c2231c04b08c6107c038868d0b32209c641ca731195118e46a883d083e01c42b4846319060d3472c827704a939de1d982289ceb38b43508e7387ee306423c4c698b3231a2732c17913592a164bf8985150a251c4bb87bf1c7f277c6a14e3d9c7e388a716c01d1c7a399454d8e3b05ca2a6c73988351c5939ce27484791ce3100c202804c9c5b38b423d800709aa0862733ca9d1389399671e8e650d4204441724835800e000c41a83509ccb1a8471e8a9b08f604641724e3d953600740278e3d1c86398c2404e3780d238da727cba51211390e2018405009538f60fb8201040a013c71e82c30cfe1a8434e85791c86399c73283330af639c425f8e4f04fa38bc38184d10d26141422f83170066384c14981a51cde052c3fc8b211c562a12717c9610d9a201c59087b7109238ba738ca9b1cc611ea3dbc96b12fa1edc4c14e6f90921aaa736c69d0d42281c735c98b12422a9c5428e698e2e33da733ce43040a1a840fb8e610cf21c041704e658d420b82721c69d0cfe38f410082050af21a8416183331c852a16542898a9cc708bc1a9800b106939861d983529cbf07dc102881705f20ecc33c4e5b81ce146272cc03f00820afa71ec31f045d38c65908538934321244d086cd100e20145908a0d0a721aac48a82a3119926864b688d9130a24844d08a84803b38c471e8e39000a07f4514801d0a5215340a44e3391ba236c47588a7053638ca217c09d085d391e219836a9c7304640888a9908f61a8c59a401d803a) (ReplayFast.packedGroup 6 0x3c4e760898a9d270fdc7668e07166a014471b4763915224044858905118a23d448186130ec5068e0608349177a15340d18aeb84ea3a4a0d1c0c107ee2ef42c9859b0a9a150c7838f1315d63c541fb8593083e338404781a31cb73a1c70ac4e709c6366c1a7843c8347166c1a48adf0b26167c2bd81a31cbd2b7e048805107a21c920d1c34907ee107c0478043010e33842c9859b0b3e15342bd8e5b05d212fc26b86891c263c241298e8d162a2b7c0e98ea100aa20240d187e702de385478c8b110b8a22dc56289169e3308dc4754aeb8d463b746438aea9e272ef478385430a9a166c2c980c107ee167c2bd8307166a01441eb83cd1e263c5620c868d04ad3c4e20f8ce1011e017c28c8e5f9d1a3a847758807159e2a7e5d78e8e860f0fdc351883d09ea326a060cbbd0b26166c2a685431e0e0074606801f0b4629f478986810766010401f8e8b003e167c2c9859b0a9a0ccc2bd8f1504ea094c12b83070d0e0304049806908f612fc54f8c5f162f2c5c4b04a9f88862a7c23040c180fe030418a806103e607d459f804a953f01d478b8edf1c6e11ec25f8f09194e3a846928e5f153e0b4c40388e9185a2382183cc5d12c20c1c74384bf162f3bb458b8807159e3c647474e879d0e10ea183cc5d12c200d4183809300d211ec25f8b171e123c6616988e49e2b00fc2bd8e591e0a0964129807f00d21a2434682e908f6258425f88bd136d3c4e020803f1d16007c2a68f1514fa3a2c2cf80350b3615342a182751e26095c76683fd080a024c183868701820c5403081f303ea0524721430784ea297c1838ce3021e032278bc45f18b93c5601f8e5914fa3c4e7828259080a3b32788c233119d3c3e38b85389e1b08dc4734f0b846e21ba784c901120a23e444588db085e240a5d4cba912713c1e5de801d18c223f400e8bbd18c22eba782c25904a609ec0494c618d421bb46304d699ad22862781ca1914b22c02780c34f087d3bfe35686a913f217144828a1912353bf61fe84d108f130266048bd90d913b062ce8ad11d813bee56889a29d5b23f475689129df3116c6704ef78d9a3aac30e8eee9deb0f6c1a74ef38b8a1962776ca9f1dda240a32bc07504b10e9e6bf851a838b17145b78af30c22196432b80e5074e0712778c4bf08f50b16162890a93ff0ff44ff4eef92020b1c48b410f822e043c23d4edf89ae3b7c23d4eed95862412702ce0516c13bae4898b0111f93b7e083851c990f1a8c1cb8c8697b32f6448d45a38d463a2c11585a30b6a16f476e803f00123b7c028864e81ab0ff4351805101aa139c23e4ee98d460e5c26984789dcf1a8423e848109d22cd2772c93d1592226244fc9431262111c44f4b7381d62dca771caa111d11d0e5c28e42862703d418941578e86055a6fec53d0cb22d7e6fe88b490672f3c5af88329dc308dc480427184e2095a76fc6a301ae06dc1ef847e9dbb16d40ff85bc9beb23fc4d188e690cf240443388e8992b000c3ef8d41000a32546fa4edb8b72014c0dc40d5809e193c06a4ed982c6094a76bc8e700b623b2739c21d061d044e7398e070226107a76ac3d916693b4e33f883316be396c26b84d300093b463508e731c0e107c2758e369d9f23d416688da97a314cc0db8b6081ab034406a8bd100853b3623c8113090107460e881d31d97096453e4bd197a20122764ce3704b13b1e16988de8227044c71b4ec592ea251476186cf8d9e2922761c90905a623c275fcebb05a63afa638c0cb105631c40634ec1921225d44be88f10c3a268a75fcebd11fd3aee75d88e69d7b27144814ebb971214e275cc8ff147214fa75bc47b0a32041c3924eb591fe0b1c48a4eb398320d341dc84789d6314e45c489c5046e240a757c909058e247a756c61d16013aae48182c712310fbe25083ee9d53088433c4ea78006035a752c49707dd3a8e62686ad132e27e2750cea10c2618444b74ea192e218744bc4e9f84ea0952738c3f71b9e39c421e4e9d8b360d32592c93112f626044a18987088a2c92742c48301da12f2738c4e3188933ae2998cea94f323ac2e288ec934b08c4462478188061a8c005839913490bd637c8a78817b1274021401d803a1e0405e847108da3a1205ec7810a9a00741dc8e710016100c1908347017a120c3508a7d1d220b8417a8817012609cc1294e9b94fa3a4607b80f904b139c674d801d1ce2106c3c0854d1d213a6e738878107ee38f62a18e3c9d3323e404e888a9c6b38d44694e9792fa25144ba8d4313053a5610286d89ce31e042a685431ce20072749c81704a53a4674882e09d07078c43a8a7c9ce30ee46064d91853a0a6c4634ceb80e60122626c8ff143224525decbbd120d2b8640b82508f032b8400e878108360ee46268a7d05c209d440b8254989b00743c08c17892e2572601c70115f92d365118a7c95c300743c083f707721a8454dcac70699269605e8482906b25a44c387c313011e0600e83b906a51b4e4828351846e23b205ec0ed0222035a00ec01d017a0d442a183f7148116a639585d90e41007605e86a306a2150c724801d0b5204645a680070b4516a605e86a306a2150c00e8c2f0b473a2c2d4822a86a31e0400e80bd06a2168c172801d017a0d442d1878107ee269400386a31ce61b5c60b86d306991e0605e86a3040a305c0d943518d462a6c71d81b306a239c423c8b4d07be)))) (q (q (q (ReplayFast.packedGroup 6 0x2d360a58e3e95bb134c26b800690f721ec48c49a1864a0c7c0068c6912c2396c403857b0b4d0bfe5908acf0a72389a12dcbbd04b61a746434271902e09d465c8c9884b7068419083250d9e0bfc5de85a10b36100c006800b003a096c1388353007e010472c816b1e0a29f2138c01d0342002c006840306422ef419286cf05fe096c2cb85a10b360ccc2bd8271089e1a1c70a86a109d213ac36d8637000d09c65de801d0342002c006840306420c9436782ff04b6165c2d0859b097e0ccc2bd8ed11cd626844db425b8b2e16842cd83330e0239ec7308353007e2a3c7738b4d0d1a110c4b0804102d600fc25f857b1d8209c46ea8f0515ba01d4149845705820c1c6b78d6704b624fa160c9031ace23fa138c03f097e0b04138831108ae2e1a73dcb4d0d1a10644138a7c9c4b2dcc5474c878dea1aea367c6a3190d09c6712880704e21b2217fcbbd0dfe0bfc34e86ba85ff0684190832509ae134c0038ea9003a0bfc5de459d92fa25d44a28eaf0c3a1b3a17fcc610b2e134437f84d70b42166c25f83210806003400583330af6167428280bf1cc60d4c240803f0d2634442d182ff00be1efc13d8ec11d7e39ea688cc5d14f902fe201800b083e1a4c0778d11017e017a2cec4d10dfe16842cd84bf0b3a39841a9852100821a3422f816b15ba29f22cec6ff0b360ccc2bd8459083e044c29086711da6168c2cb8e5f100e15ec2cb859b159e389c59085a11d621672769c3131a213b262228ec5889622426b7cd6f12593ae6494844b112d096e208879713de2944366842b04b63b8a754c6a31db93a1e40b8e8704b2094c068827301253a9653e8e8799463b2273ecf0f155119be337851885ff27bc5288e5f128e25dc17f8aa09cd739ac4854e5f9dee1b226d3c35f088a2bd2561c6cd1cbe2b0c6d34e6d922a29544734d6f9266248c6b7892a9cbf246452a88ea990f100c5ff8c871dba001a653c2ff194d397672e8ea10d92201c4028b21141a39bc3db4e5d92da25fc6b3898a9cb73a8436446f18c6e1bc47544e53958618445b54e2b92ee23044a388f312420bac4514da79b4e23b270ece7d12cd37f6346845f15b9359e4e2871715512cb649588ad121a24b46b388de947f338c56e422f9b5a3b7432741a194fa2ef40d0869d01820fbc35d86870d8221d41d6822f07ee3b345fd482b9d6a394a184cbaf11f906860608f07177a00741178309034229f460c834d007e0ee402085970b320fdc199857b1c3a1064343868d04ae209c4158dfd0296386c3518e5512c238ac25f8a3f1dda2cb47614e2b88f6039c06b8315009e01821bec03106f938761fb841f1d9a1a8c72a808712c20be413a895f1c3a38a67768b2d900e20145908a0d1cde2cb472e4e1d87ee12fc4ad872501ce013c030830d05261aac3fc87f3164227bc75d8ebf0d9608dc3088902948f25ac4c188bf123e3b0c5c0897c85f3256c4aa88b312261dd44ac41a186122ef411780c11e0e068417c8a7c90bf201c5678e8e89cf014c42f42f99d3a16841fb83330af6139c38082750d26110c20c845d089e095412b88270526052c0a186850d4638a47278e2b100e1fe4523853f15521f1c3c582f8948f38846fa44e7877200fc60c83331cb2139c20c868d04a9139e52383f7083e021c7668e1d1d0e139c271834f014a10f270ec6a30af63856714886193423bac138c9590c3a255a0d0c309177a08bc1fb80c11e0e0074199857b18320d3401f80410772068416082711c2a113c71c86a310c138562d2827d07ee15ec20f8ecd0d4638e470a8e8709ce138c64a834f043a10f405dc0bb061909c61fb857b0e0e09c422788610b462d8e4af8e1d12b5218623c848117fe218454784f900123b6c03842718b4a0fdc2bd841f0d263b341408e1517fa3bc445e41a198320d3401f83b90b4a0ccc13c8dfd1cb61064343845d04e2068418a8b8716c611ea72dc3f70af6107c6708ecd0d46396c71cc96112be38746b64dfd9cb21c1c12a84190d253726025804d00923252699c6131a112e4e02d88fe93433b044038b21159e3a3c4ac89c5060d0c265de822f01823c1c199857b1d4a116418485970b3230641a683b31d6e3c6c2698e23134229f2579caf31dd92ca62cb86a31caa16642bd85a3136e2bce4038b211d7214e45c949a187ee11645e18ecd0d4619fc75b84d309ae38e425f8e55010e3174769804b0c1a2e140a585a3136e201c4048b210fce14f46fe89668b471a8c7364309977a08bc22c8bc301823a941fb8f07066615ec2d185a11d3a1bfc60c803f0766145c2908ecd1e3612fc3518693017e0ba413a83091c5239143068ec51c4a201c3688ebf0f7e277c74782d31089168e5de822f08b22f0c0608ea507ee3c1c199857b18320d342d28ecd07663adc78d84bf09a6135c64a85a3117a1c0c13e8692917b1a8c54289a11d6a3abc777805b1ad9168e22c808718ba012c72c8dc8845f0304117430791ce0b4c72940c18a86030434e8b29060d09ae453826b11b90c1e060869d177a167c2c9859b0a863c1c2bd801f1a66168c35d86f71cbd068e47e8ea1117a2d6a060cbbd0b26166c2a685431e0e03041a481a308360c1c53e4ae195de2bca183c30704ea2b82183c497090a0c1c78ec95f1d1a3a847758805141a3bfa70acbfd1c2a11ea78dc4d11d6d3c5623d8517079a2cd20d1c1a314f9) (ReplayFast.packedGroup 6 0x213426743c78a9617ac66643c187ee26321a9c3c1078e1f945678ab084e709cc6da8c14868b101434241cf87ee073a186ccbf0d09073e04781ce85ff1c4c3ca837f07020e941f342f982421c8a144c3f7092e3be2142c29f05420a242d88b9c8183152406042739b6a2a62117c4e91af5074652d86ca839f36d421141a3890a0e1423c41a1941a2dba089c2731ba102f624c80bc81db339422040bb800e3114647406d872e18ac6d6401d8af60ccc05d83b9018200742c985970b320d141a6841b092e003403680ed14fa09d441340ed8d460be42d1406d81760ee4060801d0b260d141fb8a9a803b03040d180bb003a03b435086e10ace01b40898b3107dd044e07681a3003a1a8406086dd00da1ba405d86b7094226c46ff86651b0215342ca801f045a0034650406d803a068c07686a10cca02ec242806d0af60ccc41a406d803a03040d180ed1bfe1a843708ed50ad6199405d8485066606840368347164903b605d80ed09362572076c0c1034602ec1dc80ed0d021a8c23981a1022612141998591068e2c9418f843908820d1c2a683b911aa073c74884550979073e1a385950a9a0c7c1dc8cd319e639fc14240ed817603b41dc8113982e0d4a076c113018216440d180bb0772121400e83331d1608ac0058403063e120c07680431a9a035c08389ff130e2c944ca89ab0c1a074c0e78471061a2354139889f131224c44778907081a26cc4d141bf905625b2060c1d101760ee41a981a3003a2ef4337869d135e02ec33781d10182068c2018bbd094e0c8434e848307720bfc12d859f0016035c027822d001a01444d8854d0a8608bc0df8e828cdf2ef40608321080607440d180bb0772007433786a118c23a12337cbbd0b3e02ec1dc81d105fe030418f8403001615340d1866f0ec61a8c74d86cf14fa205c78246cf8af6121436748618212368a3b1c0bb0772068c0e8854d0182100c190831f177a0bfc337859f0016150c242801d0af6120c07680d7008612f40288107045e1b3c3818da30d1a0c440ec83148d9f3a347608eff1d421fe43f98acf13de21ec5808e8e8cdf2b9421c84bd0d1a03dc07c825114f9167658a82c488e324c4483891d128635dc50c4415915e24f456a88e084e322b40bc88de83a33c1c5de80bb092e12840d183b9066615ec0e881131862373c13886a31c710c960b1825684e32ef40d180bb0772044c6188dcf092e074425084a307ee1214199857b0342002c19083250906035c028822f12be35b43e1895483a32ef405d849709421054199857b0b3616840e886a304e211b65188a7c83a32ef40d180bb0772166c6188dcf1d3a002c2d08c19092e12846da84a307ee0ccc2bd848303a2035c028804f1cee19446018e1483a32ef405d83b91d3a36d420d81d113550d162c9835285ff166c1a942c1846e242a12dc6f914e9068e05d847108da2b1c0d04113868e068205dc01d0342002c006840306420c7c1928bbd0d9e044c05d847908f61a8412d82c105fe068c3508e6312c20144027864d1ade16645b141a3801615ec2a685930b3e0d1453e89611d0e068a17fc47b01ce31441d980911cc201442a68ea48583096c190840308f21a84006800b01ce0c9418f83330af60d1c6e78343058237542d282ff00a2013c3268c6885ff11ec71b8ca30e4a1a3473a42c188b22b7c28c425b8642100c23c86a1001a11ec00583330b36168412d8e6306a63984068804102d60a1c2bd859b0b42165c7468a7d1e0a0a4c76082c1060e359c4ac42878dfe3b7a12dc5970b42166c190840308f21a84006847b0016039c199857b0686071412d827190c2168a12dc5a10b361c045ca827117fa107c3468b7306220c540ec8042838b116433741138d3a1a1205dc25b03420c8419286cf177a100c005801d017613a4275800702263b9c547803f09ca13ac2748c610d4212fc199857b06a63b4422e86870d1a00cc36d8db91c4a26a40fc85a512be2d340d24113880638f205dc25b097e068419083250d9e2ef4006800b003a02ec0e282ff066615ec1a98287008200fc2bd816b0b3a396478281128b3b25844af8e55022609d471442ff8af6164c2cf8b16838b02ec4d084bf0642100c006800b09a2071472a804f066615ec1a98e63090216742cc8ca705fe201c72d459d808216940b5803f0b3a39647828b288b3b15ec0898dfd18b9071605d89a1001615341a280530122167c01a84d1097e15ec2c98ca7009e396c403880d159e1c7474b81c510f616746fe857b1d1e2c5414d87630d12142c51f47638a42297c08e884b05dd167674b8e3504661d8a0e2caeb14f902fe13a8252817726840278053097e0c7c201800d00160ccc2bd8347017e13e42278b3b087a07142cc859d0e0e02ec1498e5c8b3b315405240bb809e09f410e80bb01490716227804f0af6169460981139caa2bcc41140bf9342014c1a18091068e102402784bf08060ccc2bd846509a2116408980bf0d121c0c2d189f90b32396c2ce88bd100e20144048b21141a1f9c0e249f98af6168c72a8409097e11942d28e2f1586201c4028809164228343f38a470af6071673789f91a1a20a443f81c512cd38be25f8b28817f116405f8520934312fc199857b15ba321c71f89a1050f166472e88fd050e38ba71fc59f134137562cc8e389adf31a42d24cb9889e39c2643c3df0c99)) (q (ReplayFast.packedGroup 6 0x15ec78981390cd200745de86ff0e021a1c251859b004e0fdc20e848512c23a8c3f989ef1d5a256209cc9951c9e128c09c8e8c838b29242b387cc827307144ac857b177a07142cd85a1094604e418383a10b96187447e84311dd6357c4038c2d121d10c62bd8bbd0b3616842518139060e0e8430e8a7d04ea159c3e68a4908290e866e78355132e172c30e8ab1149a1f341998a0d198212143544139838a255c5de81c5094616842bd813912c23b04013cbbd0b36128c4b087710b42194c2bd866b106a0ff43f989ef004e259475a8d048273393c5de859b094616842bd8139060f25b418388fe827315ec5de859b0b42128c0e2866b10ca0ff44fd8653004f265c19f85cb0c3a271421887bf0f8e009c1aa835d06b2277c3eb878b08722abc4e685af0886115c09c88b3104a23f41d0889493f7128c4b04865925a24a4456893514fa09d42b387cd1766237a335c92712aa0cfc4b089590b96187473c8938838b2ef40e283f7092e116428b841d0cd600720e2c1c5177a166c2bd88651202258c4b7892b12ea245c19f829b1acd21960e2886493131fe435547719266243447b892d125224d43b889fa90cb2ef42cd84a30b4215ec4c483fd15ca0d5435c88651c9d27ee2e58d5e90cb06fc4cb833f10c9265e78c890290cb172c4e28a4d0f7e18744ef88649313265c4c441c5977a07144fd8901127a317c78849fb838a2ef42cd89fb0d022ca425185a10af626243c8cc5f14f90e865e58be707421e441f34b63869e04545acc00b014907165de859b13f61a0459484a303892ca624b84591872107c62e841d17fa3c520e2c57b038927ee2518bbd0b42166c2bd8b4d020e2d640e2c9971329041e1fb849713f611640e28107083d265e5948e8d132e3b0c52487cd0f823afc5b0833f16852d8676388f696b324f44c4c945127e248c49d89890b960cfc29c87bf13be10525a6c45307fa28845a3c43919ca354a594ce8d132e1f3c5244997897a187478c4989928e187449f478f9c4225b23b8c92d0c3a24d2332c051007e12641c68ac089472ef42d0859b0af61bac35086dd0cca08bc36c860d0c6e197c00e877107ee250c242849f09461e5416e811109060e144cb898911f225143c78414932f24044b1896f12ea245c2e589cd139633da4c4ce4f185a1fe4751478f8f9a1f6478c89cd1e191dc63b88bbd0dd61a8436c86650b3615ec3068939132a2c9447e4771977a1bac35086d90cbe00744cb8bbd0dd61a8436c86370c1a08bc33286dd0b361dc42cd86670c6e183437585a10af6262416f84850216147c221845f0f1e265459288a911b6356447a4b25896e08dc47888e717122b5e19f8e788f1f1834491893b082a0cfc56b477185ba1e3c6a08de5000a000c00387710f5e1fac1af85cb086127b635086d913da1b722fec5fd094a1aea4cbc6a11a2e199c4cb49d593aa3b624f6c9ed1a89180e14d8ac50c061aba58bc901120a240c3078afd920a22a456288f495e70f641ce4aeb942a1b042ab81dd05792b1e48089051206313c47c4ab98a4e1a1254dc93d0c1e250254ccb570d81118e0288462872b0144005839501ae120a53ac1dd01d6010a325c051009e192a52dc1e104b1291e3798cb693ff298c2d9849d13fd28fe05e8d8508f127fe068847a93db1a841ee89ec851b1f64506860d12b623f44ac8b6f0b8a0a322a2c54504a52476292891d16c127e60b080489367081416e89af9e16364a4d5c397105d268662686a90d5a35542ea829b1235206e001800518921dc23efc3931c151e3e16d82dd0fbd1bc601f83bd158101b6292806c83731a8429286290bc21e3c40d85b717a2381457e86f10371265e24b89fb18ce1474083c1071c6d2656480898d846e23a24c4c6670c6e14744aec10b05bd250e54c8c67022238da498ca991c6e319a48ec1410aad23be00280070ee12356005839c917b240455088f8913f24ac5248922909b0144029863505be1b7a3cacea7000e2ae2332c6a107fa13943ca822f0cca18dc05d80ed89ca1a8408a811101da120a41ac8fd12aa25642e58cf7122520ae26a849d0256147240dc81b09d208a23c7c03f00821e3a40dc6291a2d073e01e81ce8f2b1a8427286d88f1f1a843c78042878b100c1e2402b813e00aa3c7c39316b11d8e7668c66834b07740ec81a48117022c5e147178d3a36346c547139b3e36d2374c05b12b51b3e07780f104a919be497805b126514264a0805b12890eae33c83ab0b710e2e110862d0a110c763ea82ab8ede097210cc007043106c60048092829f0fdc20e40e5927e208443b861d0d9203946fb4105867e1f0450689db03620414155814f0e4200e43c7838b046a00041ac831c86830fb41a045e59202286448b41c9859e0722148cbf50e2e0f2a09ec13d052116c60018bec8b4721d436043418bca00741a043cb8bbe34521e2c53110350ea60bb86250abd0d062f2839309320efa012c027004a158218dc21107950aae1558b4683930a9c64541b18682177429c40e58d9220143ec8a0d100e2c840d88cf1138a2aa44e683a9039203941e28bad0635159e3e08a0d1a19150e0a98cf083471f645068997034627320d0c8051b820682267c0411ba512f6480861d1205129e0438c6688e724144d188ec88e31f744044455892612443904285941a1f641428b6e88830a6c6f543ef90ee) (ReplayFast.packedGroup 6 0x36d40b38103010e105c3498707102e0a342a283950aae0db42e08b9f070a256454985a70fb5040e0b38256817703045318102803303b41fb8bbd004e209413c81c50d4202ec00c805d883a250c34386dc8033009c0768825038a2ef413c86a10176006419281cf07ee127c6da816304a20c3434383c10066017414683f700ba1a1476c832f034a120c0c7804f01ad0a36024804d00961e5202ec05d0d0a051c0d24251963a205c20b825081770fdc1a14019977a0fdc35084f504f202ec0e7832507de01240168019126236d40d28ed8838b2ef4412827901da009c2bd828d0c02007414281c5089e3304349849f1b6a275438341c592aa25644af860b1d420714284460b930a251c16b81c4851b2ef413c83f7004e1a8c146834398323acc00e84790686182c20d8d9e851b2ef4351866b04f20fdc01381cf07de0a34192c4a7010e0c946da43ef8d460f141ca836c861b1b7436c84631a890c1e6fa896c85af3a84307897e851b13d46e4428587ee125c22c841c81db393c14286a1177a03b40608027061a0b5c1468c610dda1b646a2864b07a60f642318665105609d462e881700862b042a281670a222df42ab42d78d422ef4183868713d90a365de859f004e15ec14686ef05ad0a365de857b004e167c35086d90c1a1b4c49c828d0f9a157c47281791a8622e2186c2850d422ef4076859f018214941848b4d18c21bb436c86410c7e0db41e2830d05be27fc3428557080a27e2186cc6105861a841738773148e0c340018de517da1e0c155c35f05550b5e4ad89590b8a20d447e4285977a03b42cf857b050a3c4c16b83fd050a2ef4076859f004e15ec7468ea110ca317c572835507de265c2e28ae313762b3c40487e516b62c5a432c8fd1d42239477d8e8087df25e445d88ed1ca211ca1a9c8170d9e0c4216bce4f050a2ef4076859f004e15ec23283091d1a3a8436982d7120622a466d88650b8a2b3c78b87e515f90b5e75086d306a60fbc49f841515a20b5a1f7c91d1e310d4e2e28f1885af1b2436582d506a60b5c1f7491d9a861f344dd8a0d0fb220245b78c290b5d0a165de80ed0b3e0304013878f050a040c4a288bf131623c4531835f02f23b0c08288a1072e257a3c7c525063b1a8c58f4285977a009c076859f0182040c5318285072e0c747158275078d0c765de859f0182040c5318397063a170429286a30c260e5c2cf857b0f1e219647c88a911b6222c1af817916a22c4c2b1478f8c260e5c6af8237061b237418682751a750c76482894111763844476831d11390e5e13d845f011204a467a428581da009c7468bbd12b6030408188fd0b82184c6af83c704ea244a081c5250d46155c0b381611b2a0e5c0818e430d09040e327891c81db393c08180bb177a109c01388ef050a259c4b6861301da39546af891512aa2a0c62e40ed977a1a8c5a6895481770ff45de80270d420c1c34386dd13da1b640768d4b040a02ea142c103004e2ef447782851caa1ba462f8865123625e44c2861d1abd1ba63748960850b2ef401388ef02061a8c5a6835100b62582111c1d703b20962081ce4f0206009c2bd899f044623bc4d9882910aa259c43f892912ca24ec4b6878f1c4e11141af87cd06b60a145a74223977a1a8463086ed0db2192c6a2866507a60f642d282790d26118c40b882b00862b041118511062d26ce4cf80270af626cc02d866f067e35b24d9c935067e2a124cfcb430d46040c5de80270af6267c63086ed0db2183431f89b30da6175444f8a4d15ae23e2526c5d515020cfc4dc8e790ff628fe67b890e913f175447b890d113e2bbc67b4a3786a221962ea805b126a219449049fb8d4600fc0208393093228fc56049cd8f962b524e2c8ad088224324cfc027109e23be083890a909f3a3402d83508207393c4aa8bbd104a09e401381030af6256c4278939038a256241ac8b31226213c22041038206009c5de86a311fa2ec441a895490ef000c4774835906a249c4ad878d0baa21967348a80906b1bbc36e86d905b60b7431f8218904b009c2d2478d846e2372081c0270205041e5c9890482071ba44aa4027932a2ef401383f31d1a393c01386a3177a040c08383088f0b023413d845d18e11dc6569825c8cd7113c18346699b122c4c5c5431d85a60aae0bc8d89013a09a418e4103977a166c08188ff0b363c32082cb51013a09a415587ac820729f40138bbd061204143518b4d0b4200d42bd810311b623e445488f711ea05e4175835f067e11144cf85611116025c3e6827b08be031c3cc8c2a82072ef42d0802706121a8c5a681050af62e6437f84b70742009406dc237114d0096222835f162a128c52182370f0e1e143c6881511ba1f043cc89ef13be294438e884b05222ab406d81030049128e11b88888743117c52f4105977a1a8c5a683410b56168401a857b08ca0e8440c887111f222a447b884706be11145298431118a04143c387a50f9a290c2168d891116025c5e9812d08be0322218c275102e0d721d0cbbd0d462d341a085a10af629f437f803504ea205c21883a109463b1449144a3888a11244474431825a117c0648ce3022a0c421d0c4b706bb0cfc12a825300ea052c51b4139827e00b2012c025075204e41af835d10ee1c8a183c3fd168e10ea09cc0251b12157443686230e45009e5de81390dfe255c5de84a30b42))) (q (q (ReplayFast.packedGroup 6 0x1a0c675407d889601f2228c3f508a1116e3518d848117116c0454781888a2a823aec4e1148d0b5e2ad82d6845f1a8411747438f0230ba379c6f31b7d1c5e1de8daa8c2f1344412414f8942053a2fec69d0bf90bd634e82f4894b1a0c3a1439587b6391a136c41b19a5079e0f0887281af185c0f3855e80db17840364025804a035c1368a7c820f14942f48551020e154a1a1c6830806273a128cee511d1035e06b825100490cbe48a8cc312310b4e22b869481af009406b81bf8d3a126c1468abb0d7607841698b4506860af206bc02501ae0cbc012801905c61a3c348869d0d761afc0f083fd0eba18140df8b4504f611820dfc27f08c1035e012832f004a1294242875d01ae006453e839510ea387c0e287170d1e110c53781bf1d1a3a845e08eea8e2f393449a42298cfa2dfc11440d7804a1a7400c86e30d221d7453e871701ad1d76012875b834a29f202acb691245009600c802500aa0ff41848ae508a6209450583550d1e1a5437f8a7d04f22fc47468ea10eb608dc06d88f111da23a42c28e328eb7240447a890511b622a416681790b0a1fb21b0c5870b0622ea0f6c903121624040f688db11520b342c3885f1a09015600c805514fa0c24155c703140906ee1d88550831b0584667405580aa393a02ec45f03750156012830914fa017402a80190556240447b88f911ea242c48288db0c260b343658807159e0d840c688a90acb161456a436191ea0b3448286130d96201450682a70fb2201c567884710e2206477f8903092217145b785af054a08ec11c87290e421d6c38481af06c21592155c78d003200941848a7d00ba0154155818d1d1a1ae44c68b15046e08f411f8351102a21b442188a70c2616146af8f03169e17642ed84930e421c241b088e0831b09e40c642ab97623a846af823714f1015602e80190dfe050406a803303da35f401981ed1c562c5402a821f922e243c46e888d055622aa02ac03303da38ac02a898c83db059413c8ccf0356069c10f818e80ab212c0f682371e32229c30e858700a907b6163829b0ef61fe440382ed19ee1b2c10485c103d9035622f827b0d2d01763508c610dda1b6410280d500ba0b7a06ac0190dda318435086d9040a0c3416f852513fe15442a98e8b01a906ee1408696831b14946d441418d4614942f085510aa63a2c0b381611b2904f60b089ce820f3a2c76e80d5828216f2066c7f313de26da02ec6a10dd61b7400c89c70c6a18dc1f986e5031a01743418405080601240b089d10376052202ec11108fa120c1d78ab907390096727830900ba1e44184805d104a00941fe8ae508a610ec08387951052258c4b3887f1252245414d896d00523ad47818d5f1602121424984910b8221242e285db100a30bc77486a313f61ca43ae80d5103611f43ad81e5019a04f2412c3fd08a610ec57286a11049041e480810711de281c412c6ed17b91e564ca8309004a209402e830908a61e5241ac70308be09fc34b405d8612017438184ce8cdf281453e405d968619bc012830900ba24046aa810711de23e450386ed0db218346b1482b8dda1a3a02ec66f004a01744b889170baa162419f8f0f19ed0176012830910561bb402e482b8cde0094369805b0afa2ec435086d90c1a2932412c6ed109d1e5600c868e8cdf0094184892b125224bc337857d126a1a8437686d90c1a227a012c7951a420c2437f8019004a1f6e229868e8f63042402f40258f2a1ae401288ff11b6169c47a88f91202222c223833f06be0bac5a888a90f4a09e43cc8aa5118900964c68f0d0f2a1ec45cc86b90b4e006459c80248f630c243ca86b91732117c3d88025976229f411b8279114e15fc01247b18d420fcc4e3860d0afe2c923cac30900321bfc34846f191ea08cc46346e98f1a23d2332c95f12aa1ba44ab463f80d2095412b8e5914e9182e0ee804280d301a407480928b4f09ec53e450984f229f2267cd21099d11fe1de847e899f0064348447f876a19f21f7c58711690e5634e84a5136221d40ef86bc868703ac0788b3708fe0f3428e432f94fa0c9634e8be10bfa21d2169cabb09361a7453b879f13820edc76f8ac0803329f400c8bbd06120a3634e86f709362aec35d887507620edc76f86f084db1c5c128c6f70611071634e825b0df209d41598a3b16f626c20d2c69d0dea38244d88dc48207370c35f40ed95be3ada00cc0191329039e130826d111102ee5b289c480bb28dc477402992ce184c4b640278e060c3a00cca7d177a03b41fb8019018200a4350805d00521a8400c80c101da2ef40138db502ce2f3405d868901af09d418640bb81da36d400c80c1177a059c5e6849f00521a8433583f7137e073c2cf80270af6040c043828d0a4e0e542ab836d0b822e7c1c286d3132e2a4c30787db00ab2b3c616841480532ef4076801901820a140e7859f07ee009c2bd80bb0cfe1a8c0d284a7083a1a3434384cf008600a423d80e701ae0afc028825306e2311a014c3b10aae05841c780290fd2015416987b081cf039c23d80d7009e04440308314834b2ef400c802701da030414280bb0d4619fc2428db5099e09d478e40bb977a03b400c80c1050a073c1fb80270176069434682751bf63c720d2c01901da03041fb89bf034a129c4988ab9009106965de80ed07ee00644df80270182073c33580bb0af6167c142895b093e) (ReplayFast.packedGroup 6 0x87436e831501e22e1a0f5c3611c3a3954459895711ca2b5446587cd0f822722098c3f70b4a2e7c060846f08461074189868d026100be5368d1f0dde0fdc350822f10e62a1400285b1000e000c3c1802f19721fc434288730a6a19a40f545358b2e1fd20f5c003000e001429a8d2d0f5607aa334c44910e6000c00380050a560fcc6a084bf06be19a43f44a6d8dde1a842758cb6947b0dac17a4169939e2eec0b480410455267637b868e837f1bdc0df4977920a163c454487785ca0c9c17a486b9bbe209a41dc8f911ee236c63d888a81cb039448648358c7a16fa3fac62f0f4104ce367813287b70f6c1ef85708a0f07e40fa857283ff1404283868e83f707ec0ff85728fd70da457247af888a10323c0cbd712d9193e30883ee8c8f100c202802c88e30bd4514834b0ae50fbe2d684710d950f760538135023500b6016802f0ae90efe1b2899c840715d42b882030c990d065ef896085eb15d44d485708377148c1b581bb139d0b961ec83d50ae107ce2b983dd0ae906ee09c8574804b11ec59b83ad0375003e007830909aa00920e4c27b13b1071637f85a100b9003e184800f09a200920dec585158905061c783be81cb243c46e8c7b1119003e184800f0dfe29cc01281c9156e12fc26984d704ea050407288f9120223dc4858d9311fe11142bf8341097a2bda0c5ca6d07de258a096c7f50d9901f64868917121e358c48a40278f0616c443b87eb00fa21aa007c30914e6072455b800f01ca071447f89011216241402d8908801f0c2453981c9156e09d4381802509ae134c25f82f5025a00cc69d89d106c21ae40f989771d42003c709818b037a082401382c30da2201c3d38acf082a11143c08ee318f609445d98884837b25dc0de8941127e171472941bd92ee3a842228e19183e201c40487a70fce3bcc3c0418b8d7225dc750864706c2062c14982af037a0b94104820705861b4440388050f4e2b3c5068415088a1e045b78e1885cb25dc172893d128224fc2e28c5285cb25dc75084451c32307c51e88070b8a1e9c3c041f38d4614943d782e503e607dc72483170256298a0f9c52506220c3c09581f903e6298c2db42e585ca193c41d830e8f5f14943518817055e0e4c2f58d94885f09f4739400f89ae134c25f8add000600146f28d4110de1e0c007842f0f5d04b641a827f025a117c671859f0069261607783168f0324b43c0896e92ef25dc4c28583194d2b4e62a85a495a32ae42a883b100852b0e75086ca957315540ef8550956b23cc0f688e8955f25144ba88a1117e0bac4784aa585022e0a549cd2d14f92a4646788d911ae35c4466487f8f9a2ac242ac82910aa21fc39143bd877a181a542c27d0e0216843484a7782f222aa53acb2d1251294e33e867303f2089a04fc09f087929362e588d0948f0a041694a37975e2bf206dc21701b5281e47a88a911fe342446d49f984f60b4a4f6ca5f14f927462cf827913a9128e251888a92e3167c083436186c225c42c788b6938b120c6ad847c85f70bec558497f91ce23ac2e188ec8a0b23ac46e88ed0a0a229a19cc79b081a08ec11c833890cf1bac37242d785ae25da3e8c90d125224bc49a892d10be22b233dc95512b6256442f88b28ca300fc01e86068a1700f40b389d08a0b085c72942d79242262c4c2897f11e6230466382d70b0a20943e58ac48717167c13c8da886a7166c4e242058a622cc20a0c02509ae134c13a870309aa166c34b81410a0a14041a98221062a081433d43538ca20b941a940e5804a135c26981c504ea1c0c26a84bf01ca142c1c5892b127a25dc4b1897511d225c42ea8867100e20143d38a0d18f61aac44c8293025a0c5c0fb8310871707144fc41ed9dae23c2072c995096e009426981c509aa09d438184d7097e11940f68947128a24ec6f2857f01ca0d06110862d07160c5c40b834116d907b601284d3038a135c25f81ec8863205c18b41ed846e23c4473886f04421e0419f857f088a1e942188af70f8200fc1f6860d1d76179c72241c9804a13544f68901118a23dc47a890b039212fc47c89050c26247436441c9804a13540e486ff0b3603540a0803303d9072601284d5121623dc48088f9097e23fc0e4869d034a126c37b86bb120a17043098d628393240447f890b10e2206447c884712121e043fb857f0f4a1e9c24887d1141a201c1e581c90d9927fe45b8d2911d127ee37b832493db26344f68b9893f30d445d8823711e2016c47349ed8d72009426a84bf0b3a3a3448e86cc93ab05940c6818f8356069c0fa818e939b1adc76c410382062ad24e2c525180d0d4e2cd870104ea19cc2fa83530bed26ce5678414933f22ac41288dc926315f44e68b5c923b279c3c040638cf6018c33a489f85b6351a439c2db10e51fae00180070fd521ce37586370db51fae00287ea82ab175c0aa414d8b0205320d0c5c50341219660d8cc890bf170c5c042a98dee0aa2427c57f149120962c28e648f2b14c43ca445184ee114216bc65305ad200e34d8d8a8f3f1bec7048b491b8918e637e880315221e7a0dcc6390d3e1bb436c84d50a56137c36d8119145215e45e781fd0b7e39241d88d86829b30dc0a6406d80da06e207fc6c51585016602c80fe8fdf16043f742a988b20aa21b1c36314a5142e0038c94848f161c123438b8a160e2a1d4c5810751206e20d8e928f2b)) (q (ReplayFast.packedGroup 6 0x2efc34982b70b3e166413c8067096619ce62089d28967113c1fa84b30cb3014408b83f11b9d12ce6cd80a5083e002c259834c80cf0fd4210883f00ce002c4e98ef50879020622e83fb010114ee3d38c64832714ec32c8d130386064c0ab466b9292257a30bc44b1129179e562880116b513e649a8b610fa10c1e3c0830685df11ec340867f1512034c5e7818700590486172839c80b30a6c16384f90ef2201417682ef00b2048438744f985361dda279c2ed05de082c17c44eb900e1b3203fc07f1935138e279800509f108762768438835326044b989ad12f506160c2821d035113561e983df0a3d12be13a8b8c83fb07f401a8499811e09ec22e8db1019507e61ea805303f22ee433943d596fe2ee433e422f85661be435e41bf8dee1af435d84af10e9068e291859303e613aa098c35516a101262928a630aae059c0b08d95075e010a013c69d1035006600284e30866080a002c0490d422ef418484d50dda006400781310e8629b452b8003000a13a46588773004e09d4435404980322ef400783090dda04c435084d50e8608bc0dc81bf18c230842f384990bce0c245de8c6100321a8426a86ed001e1d0c16f8c210f2a068c36c860d026206e40df822f0c2e395438983d5080610140248a6f0f1a120c36943d5861200645de84d5001e06e42f38c610d421bb43a18c21026227141ea800d0a5a15d433581888e271a8418484d5177a00640078c610dda1d0c16f8c210f2a12dc0d145e786122ef463080190d421354376800f0e860b7c6108795034608bc1a8801906122ef400781b909aa06fc350822f0dda1b643068c610e860b7c6108795034615ec2cc859301763954267c78d090733dc22087f9117222d45908cc2817702ec49741a38d422ef418484d50dda1b643068019001e04c411781b9037e23dc48189050b8a1c7c24c8bbd0032003c350830909aa08bc37686d90c1a23dc0dc8903120a171438f81310c2e23fc0d18403080a13d402487c10b121f8c57e41a380322ef4350830909aa1bb436c88ff001e08bc30688f70372240c48285c50e3e23d40d184830fc60e142f384cf157a0a8c389471f920a15ec2cc859315fa1c7c27a479586122ef426a8019001e06e40df8e4e8933148c1e080250906126405e840304562ae22ecc1670aa516562ca87ba8ba317442e98038871317641c447839d2a1ee23a1c6450db11c4e6c888c48cdf001c51e45e78bce23fa335cabd14f919a62cc8abc817702ec4994651864e0daa2f3cb5d1151164629185910ae1115660d845510c90ef62a88ab9077916c629788268a930584323453589ea240a299ccc3122913d666188fe89d7148c6dd44e98b26148c17a41ef853607ba1e2c6bf078a1aea1eac3d5090513960f38dae87ab0f5419389c4899f16b44e58e6e893f260c469829d1209012e296852f009511be47f884f11f110be5dc8676818b00d40624417942a010c36081dd0aa50f165ab8c3280e301c46518a99151d0f0629182e5166a15443288ad080930eac4c88048875714b4297804886df152400e401980322ef2186c97b12d2172c4c3427387ee1284211402f908a236a00cc01907ee1a8401784e513a6373c1b48367132603066a9839d138a00fc6a6402f805e34d400c402f80320fdc3508b07003200bc1e083ab00320fdc35080c105fa3aca060c30d07560dbc60c8019005e1a8427484eb1c460bd41e28ce71c0e030401f868b1d4e1914139436f8d120dba1e2c49f0942339c300801d05e90f0637585970c5e09cc59c43ab850a0c22139c1310d421b6436d84eb05be0804139847086df28bc29a436d864e214a189c36b0ae10c36646830885fb14b434242738aee14b41ca422f8c5e271a10cc3f704e507f622e8aa483d7162c3e140c187ee0302040c0810841044622e83f719c2023413d871308ba09ec1e0801d0d290306766841e80330064376830880db00cc4e8401994fa07f403680c10d4209e455e8693191a2bb400c84e909d60db40f586db0c820862036ca7d03fa0304036811083fb1a84272866a82231a8436e86db190a13ac32089ae80db00bc23183f70d4203041b68a2500da030401783f70d42169434781eb0db21d0c3208eb305be355c4a186850222105c3ca41eb87ee1a8427a802f09d61b5c16f81fd03d608bc60c82fd0b7108be1e284a7009507ae6da846f082e16e40ef8a5a80db03041f984d509d601b435086290db608bc01781eb03fa07dc1d585e705fa073c53e42fd9832327c2df42b788ba3152060c0c109d200bc11786a1061907ae35089c70db613ac16f40c186120fdc3508497050a135459a8478805f1bbc01780c102631a842748a2a81831a84377802f196629b44d7402f8dde00bc27484ce805f04c415b82fd005e29b468f86ef0d42000c16d889f0db607e43378e41018104c653686ef07ee1a8409884e9085d04c62998d19056e0bf40178a6d1a3e1bbc35085b105b60c4c36e86db097e13943068131009614a42d281ea8263346437786a11a3e29b401785330b620b6c36e84e506de1b6c0fc860d097e0bf418982b70a4e04c40f5ca0503d516c600285b0856f1bbc15b45b1800e318c43745339a320bf429985310f790bf624b845909aa318417e8c8c885f1b641ec8d5081830fdc21780c10a6b180400e442f8846108464e8af8862709f437782db085e) (ReplayFast.packedGroup 6 0x156221816b0d8a01540f48a83122a086c16680ae83d307a43d2880504362984487421b96a210a4261889283d30cfc3e0879904760cec20684930912214443c88b1043600542a0416b914222fc4788933128a25ac0e6803116a21634605837e80b300b42cb86ff157a00342968c5b06aa035421786910d1e1164221800313ca0924126816b0446077c33a867d0c1a18bc31383e10a1a1b0c02c4055921a0b3402a405980b207a4203843591ba337c4784407846e23fc47c88a91d32163419f8c1086530a6c3c641e986520a1a02cc90d1266237c49a88f705360bba016c5970dfe2af421789e5005a01640f4852f1a5d07a62cb80030dfe2af44f2842f0d1e00b402c84e90c5e1834348824d029607a422c844301aa05ac62d80410446077c33f868315e619f43cf81ff0a1a11e4162840700aa10d447f88a91212163419f89f3091223ea274c5710aee14bc0c48d0b03ea077c33a402d86d63764029802c893b086c09a405591be248c49a8055124a3244057c9e70d9501662cb86ff157a016462d867f0f3e2794057862f138e1b6c2bb84e104020b7a057c5970dfe2af40f4868f08b2110c00189e5080e0a4c12c8075015e10d63c6829b174902be47f88f71152242448185cb015d10ce19f8f0e880f000c2cb842f0dfe2af4347845903d2279406a869104be0a1c162843302de15dc306832985820bbe203880508a10a1e46f88e711d6229c47883950b1a0cfc73e40598b2e07a437f869104be1a3c22c8abd085e035400189e5001214bc05385710aea18343178631135205bc02c80d305de135c170832904b20a4c14382c5858a16747674287850e10cc46e88f311e2357c46d443386a61da4203ca0d046e23fc4848aa912050a1e143839506a61dac40384508237135c23d851102350e565c488f086a708dc74c825c865301a404980ef02350bbe2cb86ff0d1e11644f280d5157a1a4400480d3085e101c3528e1a850f2a9c4c5421b9296254c2e5894e8423210449b41cf98ee10440e6c33f12d504d64a58925015e22c2099c33f0e15034e0698259057221d41f68a5281a7092c04980f70d8501662cb86ff0d1e11642218abd000627942e080590bf221d412c80750d72033c11b88e7015e229a067c8ff115202be19f858d0e15016600489dd1e0a078415f40038b2e148c001800d02c22d5402c85910cc21a3c0578459139d02be02c85910b2e000c291800d02c22d543308713177e273a02cc6a10a46165c00181610716086c00689e5139e2efc6ec836b005b18c46f840038d42000c291859713ca2af4347880f005a110c1aa831f06ca15442fb805908b2073c5dc80831be218343178e8d171e1b2440387a7085224e202cc5230006165c55e802d06520c7c34285510bee17cc1a98365064e1a3c4078a5d08c201642b9862f0c66198c33786a5093a0a1a02cc0030b2e2af40168a5d0d1e203c23085230d220c7c53d85510be617040a5835306aa097c221853713ca09042ad816f031215bc100808303fe1b7c02c40a9923e1224486405980b22c0c479894711460b1408240599b8e02bc0548843102a21b446f88dd11d6229c478888911b6124414d86ab00b21ffc10881ad039902be05488df11ba23c444488db0cee0a6c2ce87f90ffe1e6c3d3871d081e02bc21640a980c6201c22889b70d8e08dc051c88b11f2041445440638f4e08dc4458b5111f1000e29185970716018c001802d1bb20dac041818903e5020e2838a7e805b148c01640038b2e148c1c58003005b31642c840038dfe1bd42cb8523005a000c41e8685080a018c375806f00d60e2c4f28083014609ec09980c4814719ac5c785231c1a1ae44b0895f14ce26da041c06300a20daa001c003009e014403185230b2e0e2c69c400380c6148c2cb802d0716142c4f280a30006020c2fb85511c462a1c0298226800715cc0f986330005028e2c8863109d1020e2cb8523005a020c01f86810dd61bd4031838b0ade028c13d81890152014c0fd807301a60e6c35285e10b71028e04186eb0dea148c1c585970a16279414a825501d63684291836b072a014c172847b044e1a942f08a8680c7165c291802d14d2100434280a3019e0bd400189a90a0e04d42e085f30bee17842fa8083024210bc03186eb05de1a2c21a825501d601ca177c597085e020c4d4816f13ca307412f8433012e10dc35282ef090a23944b086af046e23d2357c2cd04ba1da450688fd12be19de14d86ae88671004039843b01a613da217c6ff0fb504d633b86750dfe2ee2067c5230716013c0c440a38b2e148c016840113ca15cc2ba862f0c6637a4051822b019e17dc1708134819f033c716422b89ba114c21d41358a46165c2a88a6913f20e2c28589e51772294c37a8135085e307209ac0a3089e1a2c219822b007e04d431f811a81731cc405c4713927223942c8862f12c2165c291871311662794489857502de18cc30682cd04ca06240c6827b112a02743b886ca8e271b9433087ba8d431bfc184442f8a462d545348161049a00b435080030c66141c21746a18802028c600843a874716844f840d98d521ab41d180d91b6d196632c8d9a856f0adc22789f114f911465ad8ecf0d950ade15b845114f912ce2428cc0856f166415b8689089e12cc6608067139a12d2259c5990b3e12cc339c44f07ea19ca15bc44f07ea))))) (q (q (q (ReplayFast.packedGroup 6 0x285431546318d321b9c313462d8df62d2452986c307da21d2315cb490efd012634d85e9100627a441b80f90091189e35e86bf0bfe2d222fac4df0be90a6634c8dcd08a6136c1908a2d0531187e13d845f05290d2e1a5843e8c131be450845f98b1e09bc10b829b058e1c6452745f78b3e00cc4ea411b8d3614942f489e90d7603e402181dd023630322f7c69b0bde1aec4e083b905dd17d627089ae8baf164c56845bd801a14bc5d145b788b2278218cc62b0c5a26ba122c6f70d75090e3bd87f9042a0a9c18c416984ce17542238807100a2c843b587a7141a204467e82a707120f2c11c823b0e1e30ec4cc81690a81064e34086830b6e0f642de417d8d060ffc1fe85b70b7e0ec41cd415788020ffc64d40c788ba09ec04680c681af04ec2be84870916055401c8c3b0e9614fc0ab824501ad05562be81550bae064a06bc13b02ae08c412180d702f9174657d8e1a8b3b11642b7841f17d2021464d4591889631dc206833b00f601dc63f458d85ba0b6c4d742f785ee379a2bac9af030e06dc31e82068ae714bc0c38b850ae5032e29683670872136421e80cb087115be6cb8de08aaf26bc2a8c4dd0c2a042428c4531883e139438b45078aa615440b38349008513a604784ad083d0bd61ed82f4897701d4335892712be28cc20744b98ae607cc32644b18d463b321d5cc2505d106760ce8516852f17cc69b426b991209264f38c90834b36d43b141038eba1bb444f89af09be3522017c8db0dee09240d2879f11c61a0434d86e511d6229c01788df08b212ac0818693014f092c053402f8492239c474858111e6187437b833f04d623842298adb1112112c01784b084d7130c6d342498dee09ac2cd85f30f3e19fc28585530d222d2412486c284d727ec47186f711e623a4476826b0c2609d462f869311c2160c22184c315ed09ae47988e911da184c37b8451100e2b3c13583ab11d612e446f8d43052e371a25cc4590d1d09ae37b88db11e623a4476861308a2203438e8807159e0b1446e857b0b3e229c13585e71186157452485c106aa23840df8453052e2b6c34088df020610e421e808709ba029214bc6f711b6114c347857b0b360dcc14b844b11122b6c42243738d32373426d87830c72118c14cc95d1b450a5e476845311b623a4479802f0c2615744dd880908a23174422402f91e61bdc349825f0d1e15ec474802f11ce166c2cf88ed114e184c46d8a71118609d456d88dd11122d6c2f388070b821d445678a4f02e60a5c0df869b11d50a5e40a886d0b56336414c82970b8e37ba017c8e906b20d544798537005e0dcc46d88eb0c3a211437b869306e623ac34785a1114e23cc12f857b10da210c13a8adb0f3e237416288890d0200c421c843d097e137405286d100ca201c590873913b617345f1801489632ac43e982330f16230c1bf8adb0062222221bc4c31c2d00be37b868f0d26169413c802e8847163c50b878915962ddc1bf440784ea1c0c34b43df898626da1d5c5250bd21a6c35d855107721f821c3c45313390df634d86bf09622cca1b9c69b0f3e29f21b7c4630db60f7c36e436587fe10ea01ec03d01ee324a194c8eb1986239a193c69b045d0c8626d878286330e24387431380620bfa0dec60f03790bbe2f4852518090b265978562816f1cf439380b70856047425f8da2850f32442618ba684471e1453e421b866a00042e841038956107a065c437022e0bd2050c44f04f612640468103018e032c37c80a08403148c5d081ff9b3215d20f4c5170a3e0676079805e82d30b24118823904ba05d40ab4135870e187c2d6411b83ce03e429885570aa60ee4190801d008612ec0e9869b0b7904462618afe820b0dbc142410387ea117424c81111b6633841dc84b881ab0dcc4c440d397420d9c29185930c9204fc0ce8168819f11645e1405587fa0152057c36d009a0b94189404d8a5e0eac025804d0f41029e37a8dc50d021b0c2fd8a1d0bf2023c2118c93001a0d32031c485000a1bac335869902050166471823711f501562958a40805b08dc44540078612000e001859713ca1bfc06a842f157a1a3c348844308b2097c016800b001a14b402c8055000e1e7c0d282c501a61ae42e085fb0d66324c03a8135019e2e645d88c5b06aa130c5b887a7100e1b44306857302de062403183e10105018e3d487ad0f121dbc1a988e7114e22242c6833f06f9001e2cb842f0dfe2af4016800d0a5a015462d832706aa1a4412f868f08b2110c06a800313ca001c313857302de062428381fb0cea16fc2e086a3058a05ac053806311ba238447188db098635aa031c2c502d61ae4031835301461fe43b68727147e10b46778840814f23cc4a388c1020a228a003c5970dfe2af4016800d0a5a01540038e8c80ab1bfc2cb862f0ae60624100808303fe1b7a003c0030b2e1bfc3478459157a27940038435050d001e2cb86ff0d1e11644f28abd005a00342968c5b06aa015406a8443085e000c0b586c505c201641b283270016029c057860d0c66001c08d80d105de0a4c78240af8d8a0b1462d83550ae605bc0c480630146141c3fc83290cea1704355405580061bfc2cb80d5085e2af4347844308b200b4006852d18b60d5402c83190016279405780550c1a15cc0c4850716da19d430489dd03c23c12057c8df11ce229c1ca82870b1a0cfc38582930cad) (q (ReplayFast.packedGroup 6 0xb841ee89af03f6061c0368e8d0c1a11444aa88050fb2256c66e8958809b013434e804b005a006c0078593048a256c4aa85c312b1013634e804b005a0014122825b070a0b14746895b0c9e2562025c02d0036003c34e80050762009c2c9860503c21afc3448b7b14f9009e013836d009a0482013c3d90c9a2bcc027804b10ed006e34e802d000a0fdc2508a2f0dee009c0a78cc104e611743438ecd070a01c436085c1003628542ff808f010a086425f84e7190e02bc4b08ea11cb620143ec85ad12b1006e25083f70d3a009c1398ecd00e21b041d8814f08ba00b40a38bfd01fe006a0a3c02d004e053c51784a10d3a01c436083f704e63b341d8860503be1a2c6664071804e053c22e803309420fdc34e82731d9a28bc345868704521bdc37c802d000a1ad4038855903ba129c2d1838f0d0a326c0a381a70c5a3a320eec4a107ee1a747668bfd00362d1407fc86911a901c607a81dd049e0af2013ca2f0dee009c1a4807110ea320a038c4a10d3a0fdc3608c9f0d09009e250869d1c0e0fdc0168c1917fe11e403884a10d3a0fdc0138bfb183211e451786f716762ffc27186f9097e1a2c3438333005a0f6c64f8ce70d822d1412b814b132e001474680ff16861b4c4038b210b861502114ca2f0dee1be448942278d3a2c1a00dc01b195e2a62111c55b118e229446c8be5059a341a103c6f7070e00b414c83730b49015e16687f30ffe27bc38e8a550ea61b2c17880df0992186c02b41e78b3e01620ebc40d0c62225a0cfc051024e13746d140a78dfe029a0ceca9104622ad206ac2a302a603520c9c8d1118e234c42f88cc80bf017c26a83d3033905f602f810b1b4505765f1848b0e2a1cda0a1c5db054a314a02fcda301e6017a083c34f079e01440f440a78d1e31b4349406d840e05240eb812e80c7055c34081b702f90116377840102ae1a043ae8c4b08a6136c3798d0f0695007e022802d0d3614942f4806d0b26018c00780a702361b8c37c86870dee050c08383ff003e3a2c5fc881303260e6c01f83af15d5007e1ff869b05de0c8c00f8b450e81050e2f485250d3633941778c3f0b69041e21c843d022e13c427b83d70b69029e031806d00921a2469d815707a901b6083806387ea0f5202cc52902b9011601e8a7d0b3e291c036403d8c12167c523802d006605b453e403b805a11641548692805f0d7c43e8aa0805b00ec01e819f005a168401a8045044500b601e8597132a29f401e85970dea00ec54b8699005a00bc472402d807a16840228247005a01641af8cac80b336243e9872716a2371a022c6f514fa00ec2278693014e0c2201dc6b914fa00ec01e8597008a16842bd86f504ea089c15982970d8609542428a2300ea110c02c840f0f2e277c54f40598a220ad201dc699008a00f437a803b04fe29f414b822e8077011434c887300b226bc20489bd007611842364059807a011434c86f503ce197c1178a7c808b102401e8597033e1bd4022803b0d3201641b78a7d0f3e018c30b81431686079c19f860d081a1e5c4ef8dc7109e265202cca7d008a07241844045808a1d6c02c40458452109c23f8a7d076a00f42cb85a10af61bd4184879f08a600bc34d869304be0b040168ee1008a091e11b88a8808b0b1419f8179006208dc3f788f510e2211c40c84bd12063a3c0a880450b9a091c3e9422988fe29f41da875b007a165c2d0857b0dea38ac3748229171e10da114c03d0b42165c114802e88ff29f41da875b007a165c2bd86f515b611fc5c78e8d086f10245d4843688ff1bd41d0443792ae24e41af87f7086e12144018958876b067c5a1424784de112c018833f0e361cf43c5841117c6091c6f9404584de112c01887bf0f8e27bc4ef871b0e7a1b441d48be3098e132402240a7833e12ac0538c22807b1bd4347803d08b20c2201ec6f50d22169c37a868f007a114c1844301846e238a01eca7d007a1bd434784610d221a6400186e5005e09d43748229805a08dc47c88a905d6240201ec6f5007a371453e407380e6326a0f3c6db02322c220a1c9af09c618dc4e340f992022a3447b403d94fa1bd434780f90bf612d44d8819f0bc62a2c0f38a1d13ca1b940a1803b0079050e2218485000e3a440a58e8d031629d45a58954807b3a4401e81431a550316062846083f324f4261894c83b330f44a540f98dea1aec35e80f90d1e07e402181d90cfa143411441f98dea1a4407c804108fe0ed41808a530dca0af20cfc6f50b3617cc33181f90cfe1a4435d86bd01f20764180804307720ed45a0819f14a5198e33181f983f229f2331c5f30b361bd433e867f0d1e1aec286847f0451198639988c48ad7280437684db0e2215ac21f46578536335231ec8bb116a221445688b1117e22e419f844b1c0503ce6d1803f01e635ca15acb49056a35e2319c13b0ac118c619f888e8c5b23f4163867a83ff07fc2b8462b85661bf436145ef837e079c401459590060df40f381be86e71b8c229837280bb1bdc02e411b8bde046a0edc66900661184381816d8a4609e40b285950356076c0b6462788a620aa285c6950d22114c383416d82ca05b21eac69b144904f6006852902790aee37b81bf0c4e0aec50a43278b3e2af2083c69b020d0a5e1598a1d0cda261412a42278bc60c9a0fcc2970be634b437a859b0a1618b41ea81f9044d0ae631882b90576) (ReplayFast.packedGroup 6 0x26bc0a581251d220482055c3610156031448088a9022723e417588da818b0d8414d86b10ff21d443698237149e229a055c88b113a110444240898a4a01bc068869f0d0a1a540c6869102ae1bb4230883d10b6326a037c52501a21a7c342838b008e17b453185eb0bd217842e081c90112044c13d83c70d9e1a5416981fd06c20314335806f1c9e02ac42b86a9022a1fec37087e70c1a28da090c5190d161472068ca6301a212bc068804714c617a42f08e8d0b820b140908707064e0d844ab8e4b0da6202430987e7146d04861628e8d011e170425684590272109456c83611c9e153c65e82930d5604b43f981f913de04846448dc6827309e42fb845f170503462f480470bd617842e08525071604e41e386950d22110c06888170e0612ec12a40d1871604e434a84430a1603444c1898b128a25d4088895281a30e2c1b082c51d1a1ae40688489024216ea09cc275058a3a3472780d101fe1ae4244895111621614090c951116223ec48886130bcd03fe2dd892a81a31aa40e887ff17b21c74369861313fe2402057c31701fe0c42023c0470611022e351852507ee022c41e89bf1935025616a820d16d5011e0238bbc81170fdc3518399068e0692023c6a30a4a0d142f680bd0d4614940238c9b080630bc1cc8add0b3a003c2c981fb1069011e531804701160254007808f019d02560b086a30a4a1a142c983f70685011e2f686a314c617ac292804701a2033c00785930d0a11dc04a863b028a07ca045c5ed017a149404583f707fa003c2c9812108f616cc05741218d46043626b84d308ea02564d781b71069022e2f680bd0d46298c240847d1dd2116c2d984bf09a226bc086800f01160254067410d801a061c0d1409594c603bc2f680bd1dd200142f585e90bc2170404a845901221484381882314e6235c4638d6b118903fe0fb8dda818f130c48e8c88813f146c29084df01210206046827b006a1264040809f0f0a0d2451a860b04ad027e1fa809f15b50206063827b08ba2ba408480811b6602aa07dcc19107232a42da40eb82f209842c08c2681431174349409f84f6115c67080a10a262ba2036c06d0ad2027a074c11908e1024e0058459009602162d089e080b32d9c02c8ab08097006c300800b010a0a1400e8459009600144f8819c810b0014025801b0cc9016625f83551b9d012e005801b000a166400c802708b200cc53e8007157a09e40c18e550c021c1c0c280590356052c0b18db500960a4c1278c670666257c04289550b12256a042c95500d32fac29e404b9632012c0b18c9b04aa36d41fb808f0832010c1df8371028101660028305009612e40cd825280972c64036403d8c1a0742013cccb14f9006622e828118dd002e005800f00320c22012c00714f90066140845f18dd002e53e800f0b32001c665800b00da012c012801908c100960058027003600140078007009609e402c847b1bc60092013c00f000e16640028027007a00fc049807119350166034800b0096003c13c8007000a006c012c25505260092025c279001e332c2cc8abd000e006c281850f0e0600cc0c18c9b007a18fc23d403d800a0e3c013400b84f2003c6658599157a001c002801b0016101418485030a1e1c0c229863f08f611f433f82e506d6080a012ce8d1caa257c35587f313de0d045da88fc8037006c24d8308803700b400d800f0d3a009418486f708be27ac3498a5f04fe0f12012c02d0036012c002803d0dee009436982c51d1a249c02c8c7312b101664038b210a6a08dc194404d865223b2012c025080a006c113800e807b012c012800b0036003c34e86bb009a164c29183250bfa28543488121007a0a0a026c02d0036003c002802500961a741e28669080a1aec17184bf0b821b4c74684f914de3bb42828807164208dc29a404b8d3a012a012c69d004a012e37c8a3b14f9009600d800f00da1a740268593004a285420b86c10aa61a142a48b44804b006c007804d0b2601b40258059001a00941ed81f308f604e407480eb1d95009600d800f00da34f400d804b009a003c02c859300da1a74042802501a226bc2b9816114f90216025802d0036003c036804d00b20034042859301fe04fc7068005097e138c273810d01a2321c07d81a3058a3a3435c807502721b3453d8bc5100d04fe006802d0036003c2c9800501d61ad423d855309ce04fc64381a281ff006c007804b009a01b401e8593064a0a0c3484085801e164c34e8efd037501662c9806d0d3a326c323848117fe11e407582f507b62f841b38084807b006c00785930d3a00f402c864709022ffc23c80eb07b62f84042c6f709c501662c9800d00b101360268a7c80db14b42978c9a809b00b434e804d007e2d5c2d1404d8036003c34e804d1936100c17e404d8036024c007869d0a5e34f402686bf04aa0964344813f0b79013600d80930d3a003c02580051c3636f4021852f1a7a0034026857b061206fc14685c1097e134c26b836b135e20cc1628e8d094a18345a1814b157e1b42026c01b001e14bc69e800d009a0edc35a8309051a3b7c2698a3c809b1a741228308809700b400d800f000a1a7402586c104b60134013803f071e2d140498c9b0a5e01c41d685d700d901c613c898e80db00b4002801b001e0134013838d071e326c297869d0096091412d8d3d1c3611dc23a803f070a))) (q (q (ReplayFast.packedGroup 6 0x277c41289030a4a34c434f8e8d0c26114208ccb9b120203ac4548113120a161446d8179006e09d408c888b11fa1164646840718be242c08288f90c2623ec1af844909860b2208ccc3911f9044e59e88c5023200dc2cd890101d622a446d8bbf11f2020444582eb13ca23d2075c50901d6044c08cc6ff11f9044e01b859f141223e4075890111b6241447e86ed0e060174485888b0c26114429d880681d72bb401b40d78a4e021a01bc0eb01ae236c01b8867134900de06b80370dda23f201bc0eb006e044c2278b3d0d2609e44624113806e035c075811311b60714445890111fe24142be88f91d320d7c224842d0f5226ec2378ac70c1a1a7c36c86db06de046427185091919044e07580d7006e09f464688fc81d700dc47e845901d623d462e8b9a81d700dc06b88fd01d603e4484888b0dda240445482e702261a7c0d1890511b60bac47c84db1b9e21341aa83f11b4a33043f984851d45044e075888b01ae23f445480371202044c37684db14062f746e740f98dda1a6401d40eb81ae23f40e48a7c813711241af87870f4a10b44f1809b05fd035e46d80d7006e23f422c86ff01d6168434b8279134903ae47e88a901d6240447f8581006e116446d80f911f2035c016890912160d7c6c487cd0fa61f043938d0311f60fdc5e18285092e0ccc60c84b11d7903ae48088ff1152160401b88db01f223e41af84491b12222c3e687d501021f043ab88c5147203ac1bc853e81f323fc06b8037120203e4454858111b600dc22780d7120205e40c284bf1b9e274c47e8355012e1bfc2b086930faa097c118876f118a097462e82c4830b240446d8179006e113c1fa80d71216061404b843d06aa15844dd82311012231451889b6830b035c01b844f08da240446d8179121623d416289b704ca1dc207cc44f074629f206bc90111de242406b88fb006e28bc37b88fc81af24044778909121623f448089050c2600dc06b81850dee1164349803b0d3603e20c2c90100ba281a07cc905006e24040d18281056e23e42618f0881af1164688403791b606ac44588f70896240400788fb01f2242c0d588ff11ee23f440c8871108e29f401b802d030a242447a8489034a1aa415383cb0bba00e43878339100e310c4db845109921cb201bc88b121623dc47f881910e2211c48288ef0afa184c48481e711ea1144699880710122034590879b159e08ec3f3871d148a05ec06b840f081a01ec01b8c3a83cf23fc482857d11ee09d40d9c2b306b9061662f818511f106ae00780f9121623dc48088ff03ce06ac22b88db11fa23d4480805d115234cc48286ff14be26920d5c8f9120223fc47b800f11f603e40c2890a834723d4481860f11fe170c454893111b503e600788fb11ee23fc48081a3036603e448486e30d3206ac24286bb11fa011465d8b9a835723dc54685c1035623f207cc8f711fe355424480f88367110c222844b11fa23e444586270dda2b4a0d1c8f711fe068c221844b11161bac4f641a3801e23ec47b802d12121224375833f12022a3420685c10b961e5c4818a510e7e0fcc34f8629097e1b6c23488bd070a06cc0d141e791f623fc13f890b030a23e422b89f7121211b44774185898615fc3fb8da70912184c0c2890883bb117434a41c591fa017648081c5120a079c485861303ba242437b805d08a2315c2cf8807159e11ba0eec1c508be0a040ee41e7850227620eecb8311dd06ee048805107a20e9a022c6e70d32240c0db81e7120a011465a832105b6240447c89070ee61b7444584bf1989011634c81b70c7223fc48181e7120a170c37385f5037624040ee860f120e1a6431c88ff0dce1dcc01d8a5711ee358c47c8453008a08720f3c02d120d077634c86e70bea163436e41bb8bea28ac3ae8d92836f241c0db88ff057229f20dbc02d120a240c0db8b2b09b623e40dd8485095623dc29b84f5067e111454e41bb836e2cac26d84bf0d321b9c29b802d120a240c1e281c9007620ec47b87a50f8213d20dbc02d120a240c2e185370dce1a6430681ab16ae06dc1e286bf10ea07241db803b05d223dc2298bc911f214746b185f50dae36e448041b79206121425588f714e623140e4888b0a6e00b448284f5067e112c54e41ab91b61a640df89a4834f121440141a591ee122459141a389da13bc6c9419d831a1c8c0cdc2d116a5063630d82cf0d95061e6aa86a8830b00b448241638ad20caa0aeca630a0d043e2268a2109a2125c087872482ab02441e784d91609053e37186990db502e605c840e829309bc2794037806e05520a3c07b02b9034621380d0815702940554141801a079a065c3ff019502961fc80a4810f021c64d406b80d6326a052c3fb193501960328c9a80130024052413f9162122445640a98152244209cc449022104963648c091d110456757898a81e323a445b8917103e2402077caaf123d0346550825080df01bc53e40ab895a167204fc84b111a22ac13488dc80df034453185eb0bc201bc2a583c70d1a1a247488309013e03c4077825880df01bc184408982c20522037c08904ea01bc29280d10d3e1a141c580470bda298c2f585e90bc21704376862710560dbc22c8091027a0cb40628d8f015616fc24286410dae048409289ae818b1bb434f86dd0db619042fa40ab84ea1a7c376836f0586363c10f8aaf0b7e183432086d70156) (ReplayFast.packedGroup 6 0x23f437b808b121603ec34d837d14e617bc46240fb816a2414481801b0c220a1c47d40eb870e23f206fca73118a09ec34a845f11f902d600f8b3d000e2312056c459144d006600c8a7c8117007c0dc81b68033007c04580190101022e045801f11fa000c4828459015a09d447a8279115212ac07c86f71006242c16289eb1206217c47f408b803e23f4001890508b202b413a88f504f222a412f8909016a164c291882b12ee242c16280ab0b82022c2f689030c2231cc4008ac4811702b412f827904ea23f400f8003121202d42918593015602dc2aa834908b220ac485888b11b6181c045804311f613a41fa88f91d32112407540b788b209340b3854f1b2e1092055c5530a0e059c0b080aa807b085c01e874f0e9a285c50689ef0efa1aa40c68753038e0bcc2d4403d8062148c2c98cfb1596052c0b78553161a170401e40b5915223d4482821708b2222c46d804b103221c442388ff1aaa162c4d087f90ff61ff43ff8b210ea21f9c38e8afd0cba0bcc1e180b5016e0c6c06f870f006226640ba8aca81bf012c1d281ea816f183444588db05860b1437686df09b6137c29c88f91d320dd41bb80b6816b0b2c08f82f0815b23f400f8007120a222c025881910e2211c22c8c8d18ba332c14a869312160b1447a809f115225dc37b8217006224246aa81d1030e186430d87f90ff61ffc3a887e70e3a31d405682f101be0f946f6408f850a365c352815f036a2cfa025c8db134a23f404786ed0dee007c02588f708b2289c05a83f509d203ec2c98523160e05741e0810f0d4903ee00f804b11ee23f422c8ccb144e02d424283f519c225dc660833309d2023c38188f511521bb448582c50dee242448288ff1aaa217c4818e0f0a56330456c83f508b2289c4db8451097e18346ce87eb01f630d42a840b591f2236c47e808f0e0623d400f804b11ee116466588a904ca289c48282170dda0b1448586f712122064438808112ee222c74c8031089203ac47d8bc3050a01d419980b50e761ce43c4877b1796037c18d83e5092903ae12483de811f236c00f804b11ee23f422c8a27120a121434789eb0d2615ec2cc825f115229f40408c5d111623d401880e111f23a6422480eb083a10943408075011e00ec05a82e912121cec1f08d551a3903ae19980eb07f20d3401f83b305d103ae01884e9083e0ba403a83e115e202d2070c45918ba0fd466084e905d20ecc0aa40ad8b1e1972051c4b10c01017646d88f5003e206443888470336063422880e1133218344d3824280972e6c00f88fd0006012c62e870304ea110c3348cff12ee23fc02e81b31211017647e804b0e06007c5cd827519fe23fc19f866911523c5c4458031000625dc62f88f918ba110c48284891aaa23ec05186a3136a23fc454888b081232ac46d814b013a09a40348d3f00b9028e47f853513720d743fd8acc8097007c47e8b9b0006241447a804b08a6332c45480a311fe164c30f8627070e222c4858909058a112c0718489101223ec3c78c731205028e00f8b9b11fa012c2298ccb115223d40018905090a0cfc05180ad1212122447d83fd09a21fac21c816301d502b600f8453199622a447a8003120a1bdc1038803015903ae002831d015b242c3ba89028147007c5cd88fd08a6332c4548003120a189c1c3890b12121dd4244890300aa23ea025c01f11fa2e6c00184090146332c13c85990cd2117c37b803303b624240c1848911f6012c3518e571369028e47c8445081223d400f88fd1736000c48288a912ee085c05185930a46187c09e888b006209bc05680eb19f6065c0a5816f139e2de42aa40eb803e22a42c9861f111600c43aa878b06fe0d5410040ad803e2e6c47e8003120a23d422288a90b26187c44580e30e7609bc018840b015a02d2071c26f0062148c50b8423175633ea051c8f9088a23d400f88fd1736000c482881910e2211c47f833f01461bdc37689091216124c2488d5506b61f143fd880907960672051c8ff11fa2e6c45488f90742222c05180ad813a236a051cb9b01d623e4222833f003e23f41d0888b006209bc0518003120a21c4423805d01c602b43d4818519f61d3c3e0853e830b23e4438884706ae0052075c4850922121c48488fb1006006a056c031142e1e2467d8aab17960f9400a40a3813201dc02ec4110e6202d202bc621013500de2228110803f23f405180eb001e23ec47b8901003e00dc47c8a7d0392242c16280c6806f29f405188f5003e0174454803708be044c482821711b6099448081790b0e02b4075800f11f623dc40c8871108e2b6c0e486f712160b14484861300ae050c3f6823b04720a9c1c4872106b21c2200fc90111b6028c47a80eb11ee003c47d8037103221c4423888b0066099c0c28453022624142c18b9b13a222a4018817915961d3c3a68799141a277c4128903003e24242448c79054a08e42c84185814623d446d888b0066240401b88f905d6068c45440a3806e028c5498904814723f438180a304fe275a051c8db1202061417380eb006e00cc05181a393a22692051c88b115200c447c835f11ee11142c18871108e05e41348da516a2028c39a87a917de0b645fb41858f2223f208cc1b503c62cfc0fa822c8227166c4f040eb8226241407588a9023223d446d8265173624042c28179006e0204445803105d62b2c47c874d13de)) (q (ReplayFast.packedGroup 6 0x226c475866909122d442068355067e25942c9813d0401049e05a8a0d0f821164011814f008a00642e28cf7035623a446f88dd1986049a0d5c23700310696353882d11022534495889901fe066414f86b0824f1bb4502827508be049c67f8896816b1bb4221845908be008c0a78045003203140028779016a226c44488991126223c3348489110a163c6948083111a225c0cec27519fd02d600c80c51e321bb422184590142008c0a786a7008a194c00c80050b8a265405a86690cfe049c50284b7033a05dc1aa8b5111c6229c21a88dd0912038c3fd86b0833b29bc786808309120c02093c6ed0886116422f84530142053c002857b0b26049c36f84bf08562b2410888df11ce05d62448082824f164c346857b0dda19a4022814f0b8a1a9c3298019018a116430686450c8626bc03084cf017501860938311062a0abc0304023829e011400c80a1018a116422f84430dda00142ad81750046034425f86df0c1a068c0ce87cd1a85068e44d8c6511d506763ec87990b8a16bc11b823d035a238c444886d102a237c0ccc4890b2105d63d489bb1a861ea44dd87a5141a1e6442e88831062253c496889b09120d7c2c186330b220a7c2ed86b0829f00645d280a1033205d40228653018a114c22c845f0dda1a640a786dd0c1a12fc27e86bb0b82349453e82bb1ac62d0a0ccc175030b263400c41778cd204f40ff4175816a04d634c8123974a006205ac6ed01690116022810e80bb254424486a712f201744b3833f01061034537879b0cd21fe424f86b0821f0d4400c4083867e399a02bc4890f32283411e8591053e174c358404580320284062845f08b20014016804500ae25f44b7894f125a226c2448083046623444338d2d1172246406ac2eb11d5020e4b2808b1ab9015e022801900ae2632022c6ed0c5e283c02286df0b2e19fc280808280af0284229845908be1bb4221805701a9041e4538233157a230a06ac01914fa08dc43388a680af00b400c800501aa08dc01688f1111221b442188e311be161c24480570f32103419f86910b36239a06ac019000a097c69081910ab603bc3c6829b046e222443688151086238c46f85870062015c24481470f32283420686b1047e08f410d40b59b7217d436e40b38032114c49f84591246001449b8443091202cc0458a83067e10343ce879b13721fe466186b112820a7400188c88167006422f84531122110c3768cff0b2608cc46480030cd209d44a088af121e2384071877d1a5102862298dc680b32b144008ca4800f028404588e711d6001c47280b300b223ca059cdcb14f9016644488e508b2325c4538031015a23a42c0870105ce194c30e805911c203ec34988c300ce097c0a9854306661efc3e487ef0fae1d5c0bb85af033208cc0e081af02461d643b04059815a23a430e8449156635843e983330e4e0a1468188e2800f239c47580a10116061400380d511ca016445340578062015a02cc0ad11d2116437f825f11ba2224421881510da1a9c018810f07ea05d40ce87370f9a201402c88f3000a280c26d88e3016a213421a80971b9e041c67b834f1ace10843fd8b59067a01d43ee85cf01fa02cc09a82f8833b1f0450685390d520ccc259417591ba05dc105819702ea1d3a087c03111d22374421886d0ca6238408788f3000a238c0ba80578f9a015a0bac6a7141a10d4355410f88920d7c17d82cf021d03562d085b711c9001e0c288e70116001c2d088e50dfe116434b400791ba229c06a8175000e230a0bac8dd01aa230c0ce88e1089e05d4349419d91d223ac1af88e5191a23cc2b3887e830f357c00c418591ce15fc47480ad11c90286050827b030703ac46140a1814205d637f88e482d315840f8855c82bf33b43564155807e0fb41dc82e8820f373c18f8106803b0074142410f86be2ac417d87d313760b443c5880909960c4a07dc44f146103ae119801881bf169c0ee405d8d4e0c3400c86a710920c34119800700b9034e514857681171a9c1868e55072a08dc05a405d949a2332025c705102e0c44187812b044a010a022c5f50dbd00f624686a8803f132416886cc8033236c47e80b5120a007c01e85991152022c47a821704ca006447b859311fe0cfc2bd804512160b143ba89030096242437b837d0d360a4c176877b164214fc29c8a390b8206fa025c0b5120a007c01e801911ee164c47f833f0af6012c3e14045803223dc00f803d0b2623fc19f857b016a241402581b9008a0172045c03d0116006447b80d3089611144458bc711f1034e00c88f7003e00f42c988ff067e02d4482804b081a1e744dc853511fa2c9c5c889088117006447b801f0b2623fc19f857b016a241402586f900bb1f0c484403d807a29f4502803d0e0623f201ec08b01be23d448480b500ba03ec075850b003e148c48582c51116099c482801911ee012c40c8871108e112c5338c7314aa1144481860d161a19240698165063a22a44bb88fb099200f207dc88b016a241400c88f7009633e447f40eb80ba189c47e405d816a022c48488f501be222c482801911ee012c00f88f9088e23f402e86ed03723bfc53e87f90ff619a459088a901c614d202ec01911ee037c44588f9088e3a6405a808b121223d413389050096007c40c8871108e242c162805d02d223fc2918a668117037c445801911ee03ac47c8e99088e) (ReplayFast.packedGroup 6 0x192c02f407d8dda008c02b89eb132a015c01186ed13d6044c03e890f10f622341af87d30e4e2d4446e407d80ae008c415859f022601f445d88af117222146a1835f0fa61c9c5a888a680fb015c011882b0b3e15ec37689eb022601f449f89411536085c0508ef313661f92050c057128a0ae45cb407d803201f402b80231056167c2bd86ed13d6044c11b80a101760ae407740bb8dda008c6358056814323b40ad8d4280fb035444d405780461bb400280570c1a29f462e81c910561a4c2bd827900fa06e400186450c8600642fa817d0dba1a0434c8e5501ea039c72a8019017606ac05040bb81763954054848909062542073c0f301ce0104074809118f903d6376805700fa19142fa8a7d0392008c62e8643000605f409a86dc81d308dc05040e78086365c28b83b30839028646e88ed0c06229a03eca7d0dda008c3498279105615ec62e80a100ae183402485a5005a18dc31486670bea145c24280191c9e022c03e81ab000d01f603e829b0d621fe45908539067e12da069c8e30912237a059c3a114f90286376802300ae189c05084db01661914321856b10c226ba059c6ed0046015c31380a10d2614242d240a189b618dc31a8667135e147c08581090c2a1ee202bc0230dda29f462e81c900ae136c36f86d90e222b9402e884d0c2a000c5b1408396b20d3a02bca7d0dda008c349827904be20ac2bd81c918ba006402481ab10da205445388dd111200c402b88f10106237c05088eb000e169402e88ed0ab617d410b807303ca1fe43fd87ff16421d442e7871d155a05fc1798746814301240d586ed004629f402b88f111c2072444484490d2609e4453803110862054415857b003206e434f85a511d21b64329835f097e10a457a823f047a1e943d487c10f122ab455583810e1a0f0c3c983e6810723844448449000a238c19f84890f5e020c3ce88eb0f1206e452188e880af1bb40118a7d035623840e4888908921a4c13c801900921a6401681bf01f216542e0805711bd01ce2ea8cf680d7253449580b1122d017636f846302f901267868018804700640748f0d0dda114c22c8019009206e453e866901d2008c34c84b7037e1704001844301ce371c02bca6f000a08dc471886d108623b4453833f065200c438587c70f9201ec03b871b0f161d5c2068aab090a121c00a8d1b19f61ba2011c01908b212dc37680490046015c16d85f505ba26bc515867f0c8629f413a80e90372000c72a80b30cd229bc229845908be110c02e807504aa095c14982f7102e052c69183e90af214741aa848502d61ac43fc80e716421e9c5ed8b5111cd01760248a7d00061bb433480e914de06e422c8443000a12740e7879d137202840748459088601240dc86ed14fa19a4002849d039e1e6c3fc879d13721e5c528802300ae0b6c2fa82dd135e28ac33f864304ea000c72a80b314de122407386b10526094c0a58d2317b615e409888e680af03a402481b914fa000c72a86ed0cd229bc00c80230586114c22c845f08860014231805706aa017433f86830a5e14b403580d30db21d0c3068c211aae02ec03980751e1a3954537813281a7138436b80d280d719a400c84430d1a16c403a8b43026612da02ec0050dda110c229845908be008c1618049037229f4001866901d2015c1aa810300d6118c16f8a290c8a15e202bc09f0dd2395400c86b902d60a6c02e80570c7a1de45db406b8046013c34680e900921bb453e866908be1164229800500d6174436a85791a46094c12b80f5036101ae63486d50d0a209c655806b1bba3342081c6e908c60014238804f020615c40ff86d50ba1040e72a8a6f00320d541b586b902d6003402e818913fa120a074c04914fa000c0dc802308b2114c3768cff0b26148c15c827502ee118c23880e9016a388c08583bd024102ce02481b908a602cc4a240e788be128a05aca950121012622980491b8d02860e687b680af28343e08cf7065e2432024c01908b2117c22186ed014201243c387a50f9a08dc068800511be238c444886d102a23a41af84c5098210b404c8057114e161c018837f066a266c2b040578322167c08340498142006422c845f0dda001450681ab11be238c444805711d61a7c08188dd016223c44b880488163122450c4057800a238c421881510da015c53e82b911e10126024811a8143006478684530032116422f8443000a0284016818501621e640d588df11c623c419f8d64816300b400287a501a212fc1f981a306be15fc2168211046e237c0ba88f0814300644c6845f08b200641a884430dda15fc050823711be222419f835f085a02d43c387cd06f60dfc42780b10caa04ca05ac33f0f821e645408329081a29f40d388f08143116422187a50f521f043c489bb0356237c19f835f109e0dec32a85388047008c53e404581ce2fcc44340238046053c0228019018a116422f84430dda001405087a50f32283405a85c5024e216411e81a4824f116400c8045029e02843d280050dda110c22f80c5004602d450687990f82049c66184b6824f171467b81271252067448641278b8a33dc093894b0a66122463b82751a7e1ac2093ccff04ea1e3205ac7a50f321ea44b7894f125a226c33484891172103419f896519fe164c13a80e312310286011814f0142031422c845f08861bb400280b50f32049c4b7894f125a)))) (q (q (q (ReplayFast.packedGroup 6 0x232410b88d106fa32241498cd680af1bdc22f869304fe008c0168c5507423a344f5805681db18442d58193119a231c163866080d701ac07d40dd867e27d45ed403f8d4600fc3ef8393158205145ff40958c360252064c5d5042e3202061ccc101922cea019c14102ca039c06e80330186349a06ec1650b3e09e40b6818e817302e40bf40c98cb219ca035c3b9186201aa03ec45d04f601f2044c08d096a1adc13b8e0080fb023403e8dd70149011e22c8112800b001474681d503be03741a381e104b2021c023881b167e010414482530832032426b84d3135e06041b084d102de12fc12f8ea10112396c403876b159e0d4c2af88e881bb0a145de40898512077c0ea81e10082011c0028547068e09641298087083202240b780c9097e135c2698e5b135e201c0c08acf058a0d8413a81a88193125c064839d079a014428b8519061635fa064c49701d9031e04586a881731d2c07c409b82f200c4134879b0ea22b3c0ca819702f6070c0aa409784d21f943fc880704261ab44d1813501ba01ec05c402f813600ba01ac6d306c200d430980c7059a025a063c90f122222ac48684c302f20d7c22282c8812f184c04b8d07115d025e063861302f20d7c3f64035806a24f44a681f91256245c77788b7088a099410b826b024a025c40680c90e3a047417840c79162031c4564117915e22c445b88bb0272221206ac117026603520aac133022e06620a4c133022e052206cc11701b1054e0998117041d005609981170029053e08b813317390536099870c827f04cc08b899881f304cc08b872e8137045c099872a80f3045c3944045822e1c3a017c1170e41000608b813309860d7c4538153102a011444480310892026c07c802f0f4601e419e8337046a1efc000814c8277003c144828508b205541a64135822e1ab41c482ac8267218c0d58842826311ac14586cc81ff25d407f85e4822b0b3408a8d75122904be295857113561944417411b823623c2093c555063e273a08dcb2711cd00860d588e28023045c00880210e4504660368554822f21b411b887081430d9c05040bf856602fa085c5250bb1041e4948489129501161208045114e098c44240f19602270c67d40cd819a2682072c90f01e20392081c1d9112e239c63d893a80730ea431282cf0f9d00062ee85df007208d409d800080fb023403e40fb889e2c6c07d806680d70fd42278dcf087a045c035409b86be1d9c3b289bb02d2026a07cc587143e1ed207ac6a31cae1a12079c69b0b2903c6261891080af0064119805681df014c02784fa81d31c0c50840e784f22e0a070c94512462c9c49d40db8e3a03c2062c0c50da5035e0cd89e719f9034e296852f010d03163088996815302a406280d31d19035619f8d750922124c787845518361cac7188b9d099a13aa069c02301972ebc00c40c58c221b4a05dc45918b902a678c80188143114c1ff8ae5087a13745ac408f856602bc129407d84ae059c50d825480df06ac46e406d8a52035a02bc8cf114a1b14469858500ad017e53e805d87ea00ac229802300ba2efc34980e104f212a425585a500da30c42b483670ada017c210406d87ea114c572843d09ba01ae6cd8b59069a108202ec45307ea00ac02e8ae5087a137427f8d9b15b1017637b80230166114c02e869507ea032c1b4806b19822b641a6824d010e0ecc2b985571c3501ae22980cb13e21a5412f86f707ea317401184970952365c1a68421049609340438e1b00320b1435281190b821e3436980db046e23c421a8cd519ed017622983f5005601746fc8421083a114c1fa84e90dee008c6ce805102c602cc37b83f500460d9c2b6805f810e023c342405d8dee114c62e83f50056008c618831f008212a41d983bb15b20074043805d09b213740b1834f0d0a166409782e100bd017622983f509d231744e987b118a100ae2298a7d14be09ec01583f519c236cc046851309fe12a467a8c311b9d00ae53e89f90af6114c52f86f704f601f4369802300da2a9430f8397006a003c00c82c51d1a393c050806f0a4a02ec02e80c502c2059c2a6802b00860e44198835500d6184c4c6406b9c9e11444038805101a2b3c506871d00d6158c13880a9053629dc21a40a995ce31e409f80a91a52238a062c6d300fa29f42298a5f0dee01b4552861f072e003c00c8023058a3a3472789f90af6028403780c504f6094a062c293057e059c5e681d31d1616e43068ae7046e034a05dc3ff02ae05841298e591819028616b8ea1014204fc05480ff042e02ec24488df04e224b41668b110b8a119c1f740bb91c6253c77987cb1765028605088dd114e23a44758a7919d206f2050c0a11dde0b347558ae1133d02867508ac303a2201c2e28acf12de159445c406d94fa114c52f86f700460064050801908a629f452f86f713f201f436980230b32031405d868300d903164c5892112da23cc46081ef00e502ee53e89f908a6297c37b80190af601f436980bb122a237448f890d0baa0cfc718891f0ff2201c35489a301520c745ea40bb8dee00642bd86d3046e239c47888df00e6175421940b38032028611b8ab480fb1c0c5e3405f8aea1a9202eca650875015e46782231185008e37680b30046344402b80230dda27ac089805d018a1a7c037852508c639242fa817c80bb015c01186ed13d6044c03e84db00ba) (ReplayFast.packedGroup 6 0x7e53e80cb055615ec62f8f171d9209d400187f91cde0046149835c8013000c35384090196008c74680090022007c010800f00320154062803f0ff2201c73789a3086900fe0018b21046e0132014c08b14de24542418966803f29f400180cb002200ac22980090d4e10240118e8d091200fc3fc87fb0fe61ffc3cd87510fce27bc38e8035122a259c75c8897081a073c19d833500ee01ec0208ccb13e2258c2bd80291886007c0c68d0110a901064b389150912004c53788b516be09bc0188cfb159604dc0aa814d0286340410a87490c360b340bf40358912000c19f80350096103201fc489000600244d04035867e12240374011801229f435384090196008c7468011006a117c13d86950af600dc0078c6f00320b1401f81ab11ce205421a88a70baa0cfc2228d7506b602542498491025a01a42668151005d00fe487893b11c222bc14d8265019100de065845f14fa09ec34a857b0042122401b8d4f127500de01084890196008c0018e8d0986033201ac0110196008c00486a708123a34764803500421224070811b09860454366826b100e02743cd81d6806b032c011800900063a3400c8035011603146af86e8806b032c0118409058a00640078ec90022002400186a71d1a06ac47388151112237447084350baa01cc6ba835b01ae04b46af87ff0926124425f860d0e3a054c01a809f05d900d635185991b0600fc09740098006002408740118006043a004c0cb004629f4006861f0b2610240018033027a0804093814b1d1a006411b8008801b29f420480030066032c0118e8d001e0d84010800d08be09ec369802b006a23a401b88e0801b000c0088041001a012e225889c8083112c44640118812003c010848914fa000c01982410196008c74680111156223446e8917103a2f6448d80310136025a008c0030da6003606580230812003c010848914fa000c0198e8d003202c414d8f030ffe184c06d40099112229c2fc88dc8007032c0118a7d0006002408984530dfe34b4204800f004212240084009881229f40658003001e008424486ff07421b940118e8d0012281413a8a3118be110c05f85c101521ecc3fc880718f20a4c006825500a63262006c041044a012c00682c3161e3912029c2930dfe008c74681b1003204ac07b8131062e12fc3388c5080130024065802314fa000c2298409001e008424486ff00230e843728e8d00320b1410f8d690986371a004c0cb081229f4001800f00421bfc008800907d626bc07e868f00a62c84525879b07421b9400c823711ce222445388e9047a2fd40aa405394fa032c00180230812003c01084890d4e3a343fc880719de31e40e58019058a03fc626845105360a843a985dd0c4a20740174011801229f4065800300461bfc204800f00420e8437280111d9202a43fc8c7900320b1414d821e8023004402884dd0a3e04241b28f00802326bc26c81e8801329f406586ff0dca000c0c58409001e008424483a100463a3402780090c1a0c6406387f90fe62b3c4f786c9194a12fc20a8453085e317c33381e88013102453e80cb0006003c01086ff0742008c746800904ea28c462f82210886003433c85c1017d003628a83ed086100260278053081229f40658003001e008424486ff0742008c746801108a600240ab800d097e2b94041843a801b032c0118e8d136e10240078021091220143af846b00f20062004c04f00a60034004834f087a10fc03184bf00e9004606a80cb14fa1bfc1d08ec90812000c007802301de079402780211d1a02fc00880eb07c207a2008c0cb004629f400186ff0dca062c204800f004212241d08e8d01521fe44038c7908a2072c06e85dd067e10343cb879d14a21e24072837b07060a9c00f83c9002103ae065802314fa000c37f86e503161024007802107423a34221868d01521fe44038c7905260d7406ec1d91cd902a601084890196008c0548e8c81ab102453e80cb0006003c01084890dfe0e8437280231d1a1a3c348844304be02fc2e0867504120064162821f0cae286205fc48919de1fe4054c79b0f4e103419f8102812313643f5408f86b6035200bc4890196008c74687b3100e023a009c0170026104a047c131003101e64028a0d051e1ab203ac0c714b2397a037c5890f85015e62186cb00320a840a7403b900e20243cd8acf0fce00b60b9821302a9006e091802d0dee015c03782e701d601d400d803b09561164340841d083e0eac1d981ba808b395c295810c80372adc01186f701e6006c010802d01523a3400c82e7008a1a4c221845308a2201c59087a7096e08dc4708329098633fc771404580461bdc079801b004200b40548e8d00320b1c173805704be09e40d588eb11be222440a88a70896163c10b885f0062051c58085e7101220342e485c70fce1c7403c80450cb60bc43a280f1142e0f8c08f815902e204fa03ac123005a1b4a037c123003201bc03a8a7d1e1a09d462e86f7005a03a4047851102562854315407597220064016853714fa02ec62e82ab04ea110c2bd8237017e29ac46f897f029601d406e40578dee117c1d0869304fe024402b86f081231bdc22f869304fe0e84016849b0d3a006c55d8245168a17c4094851b0a42134c0484057805a1b4c02b86f708be1a4c13f825f005631541d0802300423a3437b802d00320b1411988a501da)) (q (ReplayFast.packedGroup 5 0x2c53e8f170012148c00640118196008c7468003018a29f4005827b0012102404580110026003c049852f0a5a01fc2d840138196002c22f8a7d04f61a542bd800300561b4c0118e8d004212240228b0b06ea1f0a008c08b0196008c7468003018a29f40058f17030e2452005c0090006032c0118e8d0022004c29580c50032002c4b3896503420c1a005c0cb0052114c0048013002e008401980190a56004400580231d1a000c062808b003e00d2014c0cb0012004c00b80210066006429580110126002c0118e8d000603140458a7d18ba00a40168035806a2c8455140358ff2201c67b881d1236243c16a808e805b14b429586830cfe00b2019c52d0a561a0c33f84431d9200b60488a2109a2030200bc0110012004c295808b081233bc3fc879b002e00d475c40178196008c74680030012004c29580c50022022c67787f313de32943ff871d0ff61f9c3fc87510f361224232852f0a5a019453e840d002e225c01f8a83066a332c02040178912004400480130a56022c5918cee8017032c0118e8d00060024009852b018a00440458a7d081215ec53789f10016110c229802119de01143f9896712ca07645ba40138196008c00180110d4e02ca008c00914fa032c2048523001e008400887f918f20a4c00682750a8a0aaa008c409019629f4001801700222b3c009401781d200ca009c0090a46000c1b080cb00463a3429280c514fa003462f8414802310240048523001e008406580231d1a000c29280c5098632942228049100d00260018a7d0196008c7468409001209d478b870318be0aac764857b0022284467f800f022e008424480170ff21fec3cd87a7159e1f9c009802d09860342016c941127a2244309802c802f102453e800904ea032c381801119fe003c01080231d1a284478b8c5f0006045c155857b18f233bc14981cb04a6059c057812b00860e7c00b8941127a208444886130076015a00bc40914fa032c0048c5f04ea1c0c0088cff001e00840118f171d923a34261801700931e9c06840118022012201fca7d0196317c49d8f1710520b9c120840900463a3401081d9020e00fc3d987f9100e11ac2348c7919120a2c06c403f8f4e040a008c0cb14fa0024155857b18be3c5c7648275007e00842448b231d92004463c404589122c8c67785d512820cfc4058ca4807f00240018a7d0196008c7468409007e031400f403f8e06003c5098f1704ea00fc12980af02563a7c0d880f4807f1a8c1578817056202f41c98685008a2b040278e3b00c1007e00c8a7d01960aac2bd82750006008c746808b003e2c845ed814b04a60a4c35587f313de268c2398cc311d5) (ReplayFast.packedGroup 4 0x13a429180ab016a04240ae856f0a62048420d8ab88033006400140138022003c00980030506006634a845311c9005e00b81828027000c00a88e51416114c3818597033d000e472801b0006237c0568459002631740c14015801a060c00a80178176239200ac0250022003c472801b0006237c22c801301420fd402f80910b26148c14a89af050613a4055815d016e14c42b980868027006c00188df004623cc35388ed0026164c47385d5002a0fdc1428497019e007460c80a2802b003c44488e108920044453858f0062237410b809f0ab6238c1ef805906b6035c403861b0ea202e2009c00f111223842248023003623cc00888a711ba085c04f801311c60f7c2618807100a202440687510f4e2834071871d19f6324460788e705e6026400a85d50079004e00780110036000c46f84590d2a0a0c453888900621a9c01188dd042e027c14280cf0666034c2118435058a1df4176401191ca006c008800311be11640134011801a239400d802308b202143538ab501ce060a007c183001a0204006807d11ce023400780110af611742d0807111da02946708421090a022419987c311e1004606f800c801f003422e8a5f0305003646f800b8006002600d88e48007032c2048a7d000600240058f170da600ac00680110a56003c01b400d8196))) (q (q (ReplayFast.packedGroup 3 0x404590871d155a0522002c183001a0014476804711c900160078003001a004c444800b11c2112447988e90ca6044401088e507ee1164067810509d201b405580050add002e001801311e6002c4748011114e003c00a859b11da184c00b88dd013e114421a82c5042e335a00bc0170019005653e800d0006003c0088013002a030c1368a0904be23a4453827511ba00640b384e504b2042c14988db19b223b421788e4803300346cb88e4802b28241fa844f00ce108412681188027008c472400b8d4e0022001c00d0016164c012800300be2392005c0250006005402880130032002c46f844f07ea239426e805d0456) (ReplayFast.packedGroup 2 0x238c246848f06c6035c017400191ca000c47480050d4e07b40068459000e239c02d8011114e160400780bb11860c0c47180150002238200ac06b0185002e472800311d2001435381ed0dfe003422c869304be239c3628011114e16040078889102a237414888db058a35a478184351432057c31187f90ffe)) (q (ReplayFast.packedGroup 1 0x1a9c0f6800711ca116437f8001014e002c35182050275002e00188e9000a003c444800d0002002c24280c311c2112400888a711ce237401c8291102a) (ReplayFast.packedGroup 0 0x2ef40d58001002623ca000c009000a003400188e9001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1866955 : (runProg 6 (evenMask 217) (s1866955,get4 s1866955 0) p1866955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h25 h36 h48 h60 h64 h91 h93 h100 h122 h123
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u89 := (R u25 Z1216 25)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u25 Z2918 25) 57)
  have u59 := (R u57 (R u25 Z2922 25) 57)
  have u61 := (R u57 (R u25 Z2925 25) 57)
  have u49 := (R u57 (R u25 Z2927 25) 57)
  have u41 := (R u57 (R u25 Z2928 25) 57)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866955 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3880,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1153 71),(R u121 Z2106 121),Z2800⟩,⟨⟨Z451,Z4003,Z451,Z451⟩,Z1421,Z2327,(R u121 Z2940 121)⟩,⟨⟨(R u7 Z695 7),(R Z4084 u93 93),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1624,Z2466,Z3308⟩,⟨⟨Z925,(R Z4162 u60 60),Z925,Z925⟩,(R u36 Z1824 36),Z2651,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3919,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1198,(R Z2167 u122 122),Z2819⟩,⟨⟨Z507,Z4030,Z507,Z507⟩,Z1491,Z2361,(R u121 Z3143 121)⟩,⟨⟨Z751,Z4101,Z751,Z751⟩,(R u65 Z1673 65),Z2487,Z3372⟩,⟨Z990,(R u6 Z1909 6),Z2691,Z3715⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3948,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1269,(R Z2222 u123 123),Z2847⟩,⟨⟨Z566,Z4047,Z566,Z566⟩,(R Z1532 u93 93),Z2393,(R Z3209 u122 122)⟩,⟨⟨(R u65 Z824 65),Z4128,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1710,(R (R Z2566 u49 49) u58 58),Z3472⟩,⟨(R u6 Z1060 6),(R u7 Z1967 7),Z2753,Z3776⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3972,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1377,(R Z2271 u100 100),Z2887⟩,⟨⟨(R u6 Z650 6),(R Z4067 u91 91),(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1582 u91 91) u93 93),Z2418,(R Z3263 u123 123)⟩,⟨⟨Z880,(R Z4146 u48 48),Z880,Z880⟩,Z1760,(R (R Z2618 u49 49) u59 59),Z3546⟩,⟨(R u70 Z1103 70),Z2011,Z2780,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1163,Z2117,Z2804⟩,⟨⟨Z459,(R Z4017 u91 91),Z459,Z459⟩,Z1430,Z2335,Z3096⟩,⟨⟨(R u71 Z717 71),(R Z4088 u93 93),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1630,Z2470,Z3317⟩,⟨⟨(R Z945 u91 91),(R Z4166 u60 60),(R Z945 u91 91),(R Z945 u91 91)⟩,(R Z1874 u5 5),(R u36 Z2659 36),Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3925,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1212,(R (R Z2191 u41 41) u59 59),Z2834⟩,⟨⟨(R Z525 u91 91),(R Z4034 u93 93),(R Z525 u91 91),(R Z525 u91 91)⟩,Z1499,Z2366,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z778,Z4116,Z778,Z778⟩,(R u65 Z1681 65),(R u121 Z2523 121),Z3378⟩,⟨Z1002,(R u6 Z1923 6),(R Z2699 u100 100),Z3721⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3952 u93 93),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1306,(R u36 Z2232 36),Z2854⟩,⟨⟨Z578,Z4053,Z578,Z578⟩,Z1539,Z2398,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z840 u89 89),(R Z4132 u48 48),(R Z840 u89 89),(R Z840 u89 89)⟩,Z1736,Z2579,Z3500⟩,⟨(R u6 Z1074 6),(R u7 Z1977 7),Z2757,Z3783⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3980,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1383,(R (R Z2297 u41 41) u61 61),Z2896⟩,⟨⟨(R u70 Z664 70),(R Z4071 u91 91),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1589,Z2422,Z3294⟩,⟨⟨Z892,(R Z4150 u60 60),Z892,Z892⟩,Z1789,Z2623,Z3574⟩,⟨(R u7 Z1118 7),Z2039,Z2784,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3906,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1174,(R (R Z2141 u41 41) u58 58),Z2808⟩,⟨⟨Z468,Z4022,Z468,Z468⟩,(R Z1452 u61 61),Z2346,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 Z726 71),Z4093,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1636,Z2474,Z3321⟩,⟨Z951,Z1884,Z2674,Z3689⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3929,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u57 (R u25 Z1220 25) 57),(R (R Z2196 u41 41) u59 59),Z2838⟩,⟨⟨Z529,Z4039,Z529,Z529⟩,Z1519,Z2371,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z787,(R Z4120 u60 60),Z787,Z787⟩,Z1687,(R u121 Z2531 121),Z3386⟩,⟨(R Z1027 u5 5),(R u70 Z1941 70),(R (R Z2726 u49 49) u61 61),Z3735⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3961,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1316 u89 89),Z2253,Z2858⟩,⟨⟨Z610,Z4058,Z610,Z610⟩,Z1544,Z2409,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z858,Z4136,Z858,Z858⟩,Z1744,(R Z2588 u122 122),Z3510⟩,⟨(R u70 Z1089 70),(R u71 Z1993 71),Z2761,Z3789⟩⟩,⟨⟨⟨(R u65 Z412 65),(R Z3987 u93 93),(R u65 Z412 65),(R u65 Z412 65)⟩,Z1412,Z2305,Z2904⟩,⟨⟨(R u70 Z673 70),(R Z4075 u91 91),(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1612 u64 64),Z2429,Z3299⟩,⟨⟨Z899,Z4154,Z899,Z899⟩,Z1798,(R Z2641 u123 123),Z3591⟩,⟨(R u7 Z1129 7),(R Z2060 u100 100),Z2788,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3911 u93 93),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1184,Z2158,Z2814⟩,⟨⟨Z478,Z4026,Z478,Z478⟩,Z1484,Z2357,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z732 71),Z4097,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1640,Z2483,Z3335⟩,⟨Z977,Z1895,Z2682,Z3708⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3936,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 (R u25 Z1231 25) 57),(R Z2217 u123 123),Z2843⟩,⟨⟨Z553,Z4043,Z553,Z553⟩,Z1525,Z2379,Z3204⟩,⟨⟨(R u1 Z804 1),(R Z4124 u48 48),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1701,(R (R Z2562 u49 49) u58 58),Z3434⟩,⟨(R (R Z1051 u69 69) u93 93),(R u70 Z1949 70),Z2749,Z3756⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3967,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1320 u89 89) u122 122),Z2261,(R Z2881 u64 64)⟩,⟨⟨(R u6 Z641 6),Z4062,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1558,Z2413,(R Z3258 u123 123)⟩,⟨⟨Z870,(R Z4142 u48 48),Z870,Z870⟩,(R u36 Z1749 36),(R Z2593 u122 122),Z3519⟩,⟨(R u70 Z1097 70),(R u71 Z2000 71),Z2767,Z3803⟩⟩,⟨⟨⟨Z433,Z3997,Z433,Z433⟩,Z1416,Z2323,Z2909⟩,⟨⟨(R u70 Z679 70),(R Z4080 u93 93),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1617,Z2433,Z3303⟩,⟨⟨Z907,Z4158,Z907,Z907⟩,(R u36 Z1814 36),(R Z2646 u123 123),Z3615⟩,⟨(R u71 Z1146 71),(R u121 Z2098 121),Z2793,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1155 71),(R u121 Z2107 121),Z2801⟩,⟨⟨Z453,Z4005,Z453,Z453⟩,(R Z1422 u91 91),Z2328,(R u121 Z2942 121)⟩,⟨⟨(R u7 Z703 7),(R Z4085 u93 93),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1625,Z2467,Z3309⟩,⟨⟨Z928,Z4163,Z928,Z928⟩,(R u36 Z1825 36),(R u36 Z2653 36),Z3623⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3920,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1200,(R Z2168 u122 122),Z2823⟩,⟨⟨Z513,Z4031,Z513,Z513⟩,Z1494,Z2362,(R u121 Z3148 121)⟩,⟨⟨(R Z761 u48 48),Z4113,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u65 Z1675 65),(R u121 Z2516 121),Z3373⟩,⟨Z992,(R u6 Z1915 6),(R Z2694 u100 100),Z3716⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3949 u91 91),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u25 Z1271 25),Z2223,Z2849⟩,⟨⟨Z568,(R Z4048 u91 91),Z568,Z568⟩,Z1534,Z2394,(R Z3210 u122 122)⟩,⟨⟨(R u65 Z828 65),(R Z4129 u60 60),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1724,Z2570,Z3491⟩,⟨(R u6 Z1069 6),(R u7 Z1968 7),Z2754,Z3778⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3973 u60 60),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1378,(R Z2274 u100 100),Z2888⟩,⟨⟨(R u6 Z651 6),(R Z4068 u91 91),(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1583 u91 91) u93 93),Z2419,Z3291⟩,⟨⟨Z882,Z4147,Z882,Z882⟩,Z1763,(R Z2619 u59 59),Z3550⟩,⟨Z1105,(R u36 Z2017 36),Z2781,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1168,Z2135,Z2805⟩,⟨⟨Z460,(R Z4018 u93 93),Z460,Z460⟩,Z1431,Z2336,Z3097⟩,⟨⟨(R u71 Z720 71),(R Z4089 u93 93),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1632,Z2471,Z3318⟩,⟨⟨(R Z948 u91 91),Z4167,(R Z948 u91 91),(R Z948 u91 91)⟩,(R Z1876 u5 5),Z2660,Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3926,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1213,(R (R Z2193 u41 41) u59 59),Z2835⟩,⟨⟨(R Z526 u91 91),Z4035,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1500,Z2367,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z781,Z4117,Z781,Z781⟩,(R u65 Z1682 65),(R u121 Z2525 121),Z3382⟩,⟨Z1003,(R u70 Z1935 70),Z2700,Z3722⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3958,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1307,(R u36 Z2238 36),Z2855⟩,⟨⟨Z579,(R Z4055 u48 48),Z579,Z579⟩,Z1540,Z2399,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z845,Z4133,Z845,Z845⟩,(R Z1741 u100 100),Z2580,Z3501⟩,⟨(R u6 Z1077 6),(R u7 Z1978 7),Z2758,Z3784⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3984,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1386,(R (R Z2299 u41 41) u61 61),Z2897⟩,⟨⟨(R u70 Z667 70),(R Z4072 u91 91),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1595,Z2424,Z3295⟩,⟨⟨Z894,Z4151,Z894,Z894⟩,(R Z1794 u100 100),Z2626,Z3575⟩,⟨(R u7 Z1120 7),Z2045,Z2785,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3908,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1176,(R (R Z2142 u41 41) u58 58),Z2811⟩,⟨⟨Z469,Z4023,Z469,Z469⟩,Z1481,Z2348,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z727 71),(R Z4094 u48 48),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1637,Z2477,Z3328⟩,⟨Z952,Z1886,Z2675,Z3690⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3930,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u57 (R u25 Z1223 25) 57),Z2201,Z2839⟩,⟨⟨Z548,(R Z4040 u48 48),Z548,Z548⟩,Z1520,Z2372,Z3193⟩,⟨⟨Z789,Z4121,Z789,Z789⟩,Z1693,(R u121 Z2532 121),Z3390⟩,⟨Z1034,(R u70 Z1944 70),Z2729,Z3737⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3964 u48 48),(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1317 u89 89) u122 122),Z2255,Z2859⟩,⟨⟨Z613,Z4059,Z613,Z613⟩,Z1547,Z2410,Z3247⟩,⟨⟨Z860,Z4138,Z860,Z860⟩,(R Z1745 u100 100),(R Z2589 u122 122),Z3512⟩,⟨(R u70 Z1091 70),(R u71 Z1994 71),Z2762,Z3791⟩⟩,⟨⟨⟨(R Z417 u89 89),(R Z3988 u93 93),(R Z417 u89 89),(R Z417 u89 89)⟩,Z1413,Z2310,Z2906⟩,⟨⟨(R u70 Z674 70),(R Z4076 u91 91),(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1613 u64 64),Z2430,Z3300⟩,⟨⟨Z902,(R Z4155 u60 60),Z902,Z902⟩,(R u36 Z1800 36),(R Z2642 u123 123),Z3602⟩,⟨(R u71 Z1139 71),(R Z2062 u100 100),Z2790,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3912 u93 93),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1187,Z2161,Z2815⟩,⟨⟨Z481,Z4027,Z481,Z481⟩,Z1485,Z2358,(R u121 Z3136 121)⟩,⟨⟨Z735,Z4098,Z735,Z735⟩,(R u1 Z1647 1),Z2484,Z3337⟩,⟨Z978,(R Z1900 u69 69),Z2684,Z3710⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3938,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u57 (R u25 Z1232 25) 57),(R Z2219 u123 123),Z2844⟩,⟨⟨Z554,Z4044,Z554,Z554⟩,Z1526,Z2380,(R Z3205 u122 122)⟩,⟨⟨(R u25 (R u1 Z806 1) 25),Z4125,(R u25 (R u1 Z806 1) 25),(R u25 (R u1 Z806 1) 25)⟩,(R u36 Z1704 36),(R (R Z2563 u49 49) u58 58),Z3436⟩,⟨(R (R Z1054 u69 69) u93 93),(R u70 Z1950 70),Z2750,Z3757⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3968,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u25 Z1334 25),Z2262,(R Z2884 u64 64)⟩,⟨⟨(R u6 Z644 6),(R (R Z4063 u91 91) u93 93),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1569,Z2414,(R Z3259 u123 123)⟩,⟨⟨Z873,(R Z4143 u48 48),Z873,Z873⟩,(R u36 Z1751 36),Z2594,Z3524⟩,⟨(R u70 Z1099 70),(R u71 Z2002 71),Z2768,Z3805⟩⟩,⟨⟨⟨Z434,(R Z3999 u48 48),Z434,Z434⟩,Z1417,Z2324,Z2910⟩,⟨⟨Z682,(R Z4081 u93 93),Z682,Z682⟩,Z1618,Z2434,Z3304⟩,⟨⟨Z913,(R Z4159 u60 60),Z913,Z913⟩,(R u36 Z1820 36),Z2647,Z3616⟩,⟨(R u71 Z1148 71),(R u121 Z2100 121),Z2794,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1156 71),(R u121 Z2109 121),Z2802⟩,⟨⟨Z454,Z4015,Z454,Z454⟩,(R Z1426 u91 91),Z2329,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨(R u7 Z706 7),(R Z4086 u93 93),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1628,Z2468,Z3310⟩,⟨⟨Z931,Z4164,Z931,Z931⟩,Z1852,Z2654,Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3923 u48 48),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1204,(R Z2169 u122 122),Z2824⟩,⟨⟨(R Z521 u91 91),Z4032,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1496,Z2363,(R Z3155 u93 93)⟩,⟨⟨Z769,Z4114,Z769,Z769⟩,(R u65 Z1676 65),(R u121 Z2519 121),Z3375⟩,⟨Z998,(R u6 Z1918 6),(R Z2696 u100 100),Z3718⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3950 u91 91),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u25 Z1274 25),(R u36 Z2225 36),Z2850⟩,⟨⟨Z574,(R Z4049 u93 93),Z574,Z574⟩,Z1535,Z2395,Z3211⟩,⟨⟨(R u65 Z830 65),Z4130,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1725,Z2571,Z3495⟩,⟨(R u6 Z1071 6),(R u7 Z1971 7),Z2755,Z3780⟩⟩,⟨⟨⟨Z368,Z3976,Z368,Z368⟩,Z1380,Z2276,Z2890⟩,⟨⟨(R u6 Z653 6),(R (R Z4069 u48 48) u91 91),(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1586 u91 91) u93 93),Z2420,Z3292⟩,⟨⟨Z886,Z4148,Z886,Z886⟩,Z1784,(R (R Z2620 u49 49) u59 59),Z3564⟩,⟨Z1110,(R u36 Z2023 36),Z2782,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3886,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1170,(R (R Z2138 u41 41) u58 58),Z2806⟩,⟨⟨Z463,Z4019,Z463,Z463⟩,(R u25 Z1433 25),Z2337,Z3098⟩,⟨⟨(R u71 Z721 71),Z4091,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1634,Z2472,Z3319⟩,⟨(R Z949 u91 91),Z1880,(R u36 Z2663 36),Z3660⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3927,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1214,(R (R Z2194 u41 41) u59 59),Z2836⟩,⟨⟨Z527,Z4037,Z527,Z527⟩,Z1502,Z2368,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z784,Z4118,Z784,Z784⟩,(R u65 Z1684 65),(R u121 Z2528 121),Z3384⟩,⟨Z1013,(R u70 Z1938 70),(R (R Z2721 u49 49) u61 61),Z3724⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3959,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1309,Z2250,Z2856⟩,⟨⟨Z580,Z4056,Z580,Z580⟩,Z1541,Z2401,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z849,Z4134,Z849,Z849⟩,(R Z1742 u100 100),Z2583,Z3508⟩,⟨Z1079,(R u71 Z1988 71),Z2759,Z3786⟩⟩,⟨⟨⟨(R u65 Z405 65),(R Z3985 u91 91),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1389,Z2303,Z2898⟩,⟨⟨(R u70 Z668 70),(R Z4073 u91 91),(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1609 u64 64),Z2425,Z3296⟩,⟨⟨Z897,Z4152,Z897,Z897⟩,(R Z1795 u100 100),Z2630,Z3578⟩,⟨(R u7 Z1122 7),Z2051,Z2786,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3909 u91 91),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1178,Z2154,Z2812⟩,⟨⟨Z471,(R Z4024 u48 48),Z471,Z471⟩,Z1482,(R Z2351 u48 48),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z729 71),Z4095,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1638,Z2479,Z3331⟩,⟨Z975,Z1889,Z2677,Z3696⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3932,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u57 (R u25 Z1226 25) 57),Z2205,Z2840⟩,⟨⟨Z551,Z4041,Z551,Z551⟩,Z1522,Z2374,Z3199⟩,⟨⟨Z791,Z4122,Z791,Z791⟩,(R u36 Z1695 36),Z2537,Z3432⟩,⟨Z1037,(R u70 Z1946 70),Z2747,Z3746⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3965,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1318 u89 89) u122 122),Z2256,Z2862⟩,⟨⟨Z619,(R Z4060 u60 60),Z619,Z619⟩,Z1549,Z2411,Z3252⟩,⟨⟨Z863,(R Z4140 u48 48),Z863,Z863⟩,Z1746,(R Z2591 u122 122),Z3514⟩,⟨(R u70 Z1093 70),(R u71 Z1997 71),Z2764,Z3792⟩⟩,⟨⟨⟨Z421,Z3993,Z421,Z421⟩,Z1414,Z2313,Z2907⟩,⟨⟨(R u70 Z676 70),(R Z4077 u93 93),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1614,Z2431,Z3301⟩,⟨⟨Z903,Z4156,Z903,Z903⟩,(R u36 Z1810 36),(R Z2644 u123 123),Z3603⟩,⟨(R u71 Z1142 71),(R u121 Z2093 121),Z2791,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3913,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1194,(R Z2164 u122 122),Z2817⟩,⟨⟨Z484,Z4028,Z484,Z484⟩,Z1488,Z2359,(R u121 Z3137 121)⟩,⟨⟨Z739,(R Z4099 u60 60),Z739,Z739⟩,(R (R Z1661 u41 41) u49 49),Z2485,Z3339⟩,⟨Z979,(R Z1901 u69 69),Z2686,Z3712⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3944,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 (R u25 Z1234 25) 57),(R Z2220 u123 123),Z2845⟩,⟨⟨Z555,(R Z4045 u60 60),Z555,Z555⟩,(R Z1528 u93 93),Z2381,(R Z3206 u122 122)⟩,⟨⟨(R u25 (R u1 Z809 1) 25),Z4126,(R u25 (R u1 Z809 1) 25),(R u25 (R u1 Z809 1) 25)⟩,(R u36 Z1705 36),(R Z2564 u49 49),Z3437⟩,⟨(R (R Z1055 u69 69) u93 93),(R u70 Z1951 70),Z2751,Z3763⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3969,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1347 u59 59),Z2265,(R Z2885 u64 64)⟩,⟨⟨(R u6 Z647 6),(R Z4064 u91 91),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1570,Z2415,(R Z3260 u123 123)⟩,⟨⟨Z875,(R (R Z4144 u48 48) u60 60),Z875,Z875⟩,(R u36 Z1752 36),(R (R Z2615 u49 49) u59 59),Z3531⟩,⟨(R u70 Z1100 70),(R u71 Z2003 71),Z2770,Z3806⟩⟩,⟨⟨⟨Z437,(R Z4000 u48 48),Z437,Z437⟩,Z1419,Z2325,Z2911⟩,⟨⟨Z686,(R (R Z4082 u48 48) u93 93),Z686,Z686⟩,Z1619,Z2462,Z3306⟩,⟨⟨Z919,Z4160,Z919,Z919⟩,(R u36 Z1822 36),Z2648,Z3617⟩,⟨(R u71 Z1150 71),(R u121 Z2102 121),Z2796,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3883,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1158,Z2112,Z2803⟩,⟨⟨Z457,Z4016,Z457,Z457⟩,(R u25 Z1429 25),Z2334,Z3095⟩,⟨⟨(R u71 Z714 71),(R (R Z4087 u60 60) u93 93),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1629,Z2469,Z3314⟩,⟨⟨Z937,(R Z4165 u60 60),Z937,Z937⟩,Z1866,(R u36 Z2657 36),Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3924 u48 48),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1210,Z2170,Z2833⟩,⟨⟨(R Z524 u91 91),(R Z4033 u91 91),(R Z524 u91 91),(R Z524 u91 91)⟩,Z1497,Z2365,Z3158⟩,⟨⟨Z775,(R Z4115 u48 48),Z775,Z775⟩,(R u65 Z1679 65),(R u121 Z2522 121),Z3376⟩,⟨Z1001,(R u6 Z1920 6),(R Z2698 u100 100),Z3719⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3951 u93 93),(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1295 u58 58),Z2227,Z2853⟩,⟨⟨Z577,Z4050,Z577,Z577⟩,Z1538,Z2396,Z3231⟩,⟨⟨(R u65 Z834 65),Z4131,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1727,Z2573,Z3498⟩,⟨(R u6 Z1073 6),(R u7 Z1976 7),Z2756,Z3782⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3978,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1381,Z2278,Z2891⟩,⟨⟨(R u70 Z661 70),(R Z4070 u91 91),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1587,Z2421,Z3293⟩,⟨⟨Z889,Z4149,Z889,Z889⟩,Z1786,Z2621,Z3568⟩,⟨(R u7 Z1116 7),(R Z2035 u48 48),Z2783,Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3904,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1172,(R (R Z2140 u41 41) u58 58),Z2807⟩,⟨⟨Z466,Z4021,Z466,Z466⟩,(R u25 Z1434 25),Z2339,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z723 71),Z4092,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1635,Z2473,Z3320⟩,⟨(R Z950 u91 91),Z1883,(R u36 Z2666 36),Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3928,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1215,(R Z2195 u59 59),Z2837⟩,⟨⟨Z528,Z4038,Z528,Z528⟩,Z1518,Z2369,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z786,Z4119,Z786,Z786⟩,(R u65 Z1685 65),(R u121 Z2529 121),Z3385⟩,⟨(R Z1025 u5 5),(R u70 Z1940 70),(R (R Z2722 u49 49) u61 61),Z3733⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3960,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1312,Z2252,Z2857⟩,⟨⟨Z607,Z4057,Z607,Z607⟩,Z1543,(R Z2404 u48 48),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z854,Z4135,Z854,Z854⟩,(R Z1743 u100 100),Z2586,Z3509⟩,⟨(R u70 Z1086 70),(R u71 Z1991 71),Z2760,Z3787⟩⟩,⟨⟨⟨(R u65 Z409 65),(R Z3986 u91 91),(R u65 Z409 65),(R u65 Z409 65)⟩,Z1392,Z2304,Z2902⟩,⟨⟨(R u70 Z670 70),(R (R Z4074 u60 60) u91 91),(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1610 u64 64),Z2427,Z3297⟩,⟨⟨Z898,Z4153,Z898,Z898⟩,(R Z1797 u100 100),Z2639,Z3579⟩,⟨(R u7 Z1127 7),(R Z2059 u100 100),Z2787,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3910 u91 91),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1181,Z2156,Z2813⟩,⟨⟨Z474,Z4025,Z474,Z474⟩,Z1483,Z2356,(R Z3103 u123 123)⟩,⟨⟨(R u71 Z730 71),Z4096,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1639,Z2482,Z3333⟩,⟨Z976,Z1892,Z2678,Z3707⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3933 u60 60),(R u6 Z263 6),(R u6 Z263 6)⟩,(R u57 (R u25 Z1229 25) 57),Z2214,Z2841⟩,⟨⟨Z552,Z4042,Z552,Z552⟩,Z1523,Z2377,Z3200⟩,⟨⟨(R u1 Z795 1),Z4123,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u36 Z1696 36),Z2541,Z3433⟩,⟨Z1043,(R u70 Z1947 70),Z2748,Z3754⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3966,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1319 u89 89) u122 122),Z2259,(R Z2880 u64 64)⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z4061,(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,Z1550,Z2412,Z3257⟩,⟨⟨Z866,(R Z4141 u48 48),Z866,Z866⟩,(R u36 Z1748 36),(R Z2592 u122 122),Z3515⟩,⟨(R u70 Z1095 70),(R u71 Z1999 71),Z2766,Z3801⟩⟩,⟨⟨⟨Z425,Z3995,Z425,Z425⟩,Z1415,Z2320,Z2908⟩,⟨⟨(R u70 Z677 70),(R Z4079 u93 93),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1616,Z2432,Z3302⟩,⟨⟨Z905,Z4157,Z905,Z905⟩,(R u36 Z1812 36),(R Z2645 u123 123),Z3610⟩,⟨(R u71 Z1144 71),(R u121 Z2096 121),Z2792,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3918,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1196,(R Z2166 u122 122),Z2818⟩,⟨⟨Z504,(R Z4029 u60 60),Z504,Z504⟩,Z1490,Z2360,(R u121 Z3142 121)⟩,⟨⟨Z745,Z4100,Z745,Z745⟩,(R u65 Z1670 65),Z2486,Z3341⟩,⟨Z988,Z1905,Z2688,Z3713⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3946,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 (R u25 Z1235 25) 57),(R Z2221 u123 123),Z2846⟩,⟨⟨Z565,Z4046,Z565,Z565⟩,(R Z1531 u93 93),Z2382,(R Z3207 u122 122)⟩,⟨⟨(R u65 Z821 65),Z4127,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u36 Z1707 36),(R (R Z2565 u49 49) u58 58),Z3439⟩,⟨(R (R Z1056 u69 69) u93 93),Z1952,Z2752,Z3775⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3970,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1375,Z2268,Z2886⟩,⟨⟨(R u6 Z648 6),(R Z4066 u91 91),(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1581 u91 91) u93 93),Z2416,(R Z3262 u123 123)⟩,⟨⟨Z876,(R Z4145 u48 48),Z876,Z876⟩,(R u36 Z1754 36),(R (R Z2616 u49 49) u59 59),Z3534⟩,⟨(R u70 Z1102 70),(R u71 Z2004 71),Z2771,Z3823⟩⟩,⟨⟨⟨Z450,Z4001,Z450,Z450⟩,Z1420,Z2326,(R u121 Z2939 121)⟩,⟨⟨(R u7 Z694 7),(R Z4083 u93 93),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1620,Z2464,Z3307⟩,⟨⟨Z924,Z4161,Z924,Z924⟩,(R u36 Z1823 36),(R u36 Z2650 36),Z3619⟩,⟨(R u71 Z1152 71),(R u121 Z2104 121),Z2797,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1866955 ok1866955)
