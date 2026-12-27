import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140203907735783) (lf 155653) (lf 155653)) (node (lf 56628003282983) (lf 1089553) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705567) (lf 66526963769369)) (node (node (lf 139273) (lf 8389500989) (lf 139273) (lf 139273)) (node (lf 3288703019) (lf 16912539772) (lf 3288703019) (lf 3288703019)) (lf 125907840344261) (lf 1004422578034032798)) (node (node (lf 118209782210711) (lf 3490073) (lf 118209782210711) (lf 118209782210711)) (node (lf 93089501971846011145191444) (lf 139649252048936) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 129207314800843) (lf 128108608643271)) (node (node (lf 6375596055) (lf 3490133) (lf 6375596055) (lf 6375596055)) (node (lf 136901614280873) (lf 126458199326806) (lf 136901614280873) (lf 136901614280873)) (lf 14295916691) (lf 109412288176132714901618730))) (node (node (node (lf 172037) (lf 9372026984762097385646) (lf 172037) (lf 172037)) (node (lf 127005875298467) (lf 14362001413) (lf 127005875298467) (lf 127005875298467)) (lf 140200551866527) (lf 122610379350227)) (node (node (lf 10403094675) (lf 17114579134) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 14362484822) (lf 1433647) (lf 1433647)) (lf 98531217821735768159698950) (lf 6778806339)) (node (node (lf 119307280507029) (lf 3457321) (lf 119307280507029) (lf 119307280507029)) (node (lf 846776247694688404) (lf 109963377180726) (lf 846776247694688404) (lf 846776247694688404)) (lf 14832738507) (lf 57731273498697)) (node (node (lf 10625473221738958618640) (lf 3457381) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 94905178124558541550665754) (lf 15704342624) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 119311307530389) (lf 62129722712165))) (node (node (node (lf 110512261243017) (lf 8892402629997261095088) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826477860678565896) (lf 16912449541) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 104465954111648) (lf 68725987057749)) (node (node (lf 46732801155093) (lf 3219847) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 17046683665) (lf 16040583343) (lf 16040583343)) (lf 1646665) (lf 1876069)) (node (node (lf 1270031589472165906) (lf 3408183) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 105015777091735) (lf 12483035194) (lf 105015777091735) (lf 105015777091735)) (lf 14027448523) (lf 62129453998121)) (node (node (lf 12013854883) (lf 3359091) (lf 12013854883) (lf 12013854883)) (node (lf 846779546229620890) (lf 131957099724906) (lf 846779546229620890) (lf 846779546229620890)) (lf 12617969311018801217558) (lf 130307900350637))) (node (node (node (lf 1679517) (lf 1693419987324829752) (lf 1679517) (lf 1679517)) (node (lf 10994520702001000833058) (lf 14228185172) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1613893) (lf 1135028616360984732)) (node (node (lf 30238247673875) (lf 3260685) (lf 30238247673875) (lf 30238247673875)) (node (lf 3557187619) (lf 138548666662936) (lf 3557187619) (lf 3557187619)) (lf 7969930299079227113608) (lf 128108474179749)) (node (node (lf 10537361557) (lf 3375433) (lf 10537361557) (lf 10537361557)) (node (lf 66524279119913) (lf 136352864600136) (lf 66524279119913) (lf 66524279119913)) (lf 101553901283135817486237712) (lf 136904835899561)) (node (node (lf 99517413499043) (lf 3391869) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021045) (lf 48934106603593) (lf 1957999)))) (node (node (node (node (lf 1204357) (lf 140203907735727) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 11274616837) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12819325111) (lf 136903762043081)) (node (node (lf 1187977) (lf 16980476124) (lf 1187977) (lf 1187977)) (node (lf 7315365933) (lf 11274616849) (lf 7315365933) (lf 7315365933)) (lf 8412634141899923931268) (lf 6510338141)) (node (node (lf 7896026205551489900678) (lf 3244315) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11363464594523139899412) (lf 116560312827956) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1053962173398221003) (lf 128108608413863)) (node (node (lf 12819112095) (lf 3424599) (lf 12819112095) (lf 12819112095)) (node (lf 16711622809) (lf 138552827412566) (lf 16711622809) (lf 16711622809)) (lf 14698569923) (lf 130307900334283))) (node (node (node (lf 1220741) (lf 7584210993) (lf 1220741) (lf 1220741)) (node (lf 8486322024707362447494) (lf 786437) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 12819341497) (lf 121510733439131)) (node (node (lf 12013723795) (lf 8523849841) (lf 12013723795) (lf 12013723795)) (node (lf 3154468903) (lf 1187936) (lf 3154468903) (lf 3154468903)) (lf 118211393167559) (lf 7181459523)) (node (node (lf 101715094446217) (lf 3260715) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339772698647) (lf 12214599734) (lf 31339772698647) (lf 31339772698647)) (lf 15906513101) (lf 62129454243881)) (node (node (lf 10805813401) (lf 3408231) (lf 10805813401) (lf 10805813401)) (node (lf 105016045559979) (lf 17046683744) (lf 105016045559979) (lf 105016045559979)) (lf 121510330671253) (lf 59930565189677))) (node (node (node (lf 237573) (lf 1007715) (lf 237573) (lf 237573)) (node (lf 128105521160359) (lf 1187847) (lf 128105521160359) (lf 128105521160359)) (lf 5033730115) (lf 68725718556749)) (node (node (lf 117108257235091) (lf 3285391) (lf 117108257235091) (lf 117108257235091)) (node (lf 11216124826914795126800) (lf 100065759117336) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 99135164195684672269221896) (lf 13134568226422340206660)) (node (node (lf 102815008776339) (lf 3522871) (lf 102815008776339) (lf 102815008776339)) (node (lf 855785096552530070) (lf 131953878499386) (lf 855785096552530070) (lf 855785096552530070)) (lf 13893198023) (lf 128108608659657)) (node (node (lf 8338730055520019054755) (lf 3506547) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 33539064504349) (lf 136355548954736) (lf 33539064504349) (lf 33539064504349)) (lf 119311441748119) (lf 132507057823949))) (node (node (node (lf 9961593105864873607174) (lf 16711876792) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102815948431523) (lf 1785991) (lf 102815948431523) (lf 102815948431523)) (lf 55531042021443) (lf 53332690001951)) (node (node (lf 47832447000599) (lf 3244303) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959840787) (lf 102265856147496) (lf 3959840787) (lf 3959840787)) (lf 8560262142083443753096) (lf 1062975421309026468)) (node (node (lf 12684894365) (lf 3539273) (lf 12684894365) (lf 12684894365)) (node (lf 101717107974313) (lf 14631469140) (lf 101717107974313) (lf 101717107974313)) (lf 132505178579145) (lf 132506789159081)) (node (node (lf 125906229469349) (lf 3539325) (lf 125906229469349) (lf 125906229469349)) (lf 12685058205) (lf 66526963769431) (lf 62129856897103)))) (node (node (node (node (lf 1335431) (lf 140203773485263) (lf 1335431) (lf 1335431)) (node (lf 96218610196643) (lf 12214255621) (lf 96218610196643) (lf 96218610196643)) (lf 12819292335) (lf 119311307448473)) (node (node (lf 1204243) (lf 139104060407996) (lf 1204243) (lf 1204243)) (node (lf 15906218155) (lf 12215001142) (lf 15906218155) (lf 15906218155)) (lf 1630279) (lf 6510321745)) (node (node (lf 48930482233367) (lf 3277089) (lf 48930482233367) (lf 48930482233367)) (node (lf 103915996995733) (lf 125356405981236) (lf 103915996995733) (lf 103915996995733)) (lf 6241755211) (lf 1071984270166999238)) (node (node (lf 14966579355) (lf 3277149) (lf 14966579355) (lf 14966579355)) (node (lf 34638710399019) (lf 15436824678) (lf 34638710399019) (lf 34638710399019)) (lf 48933972369429) (lf 131407411765419))) (node (node (node (lf 188423) (lf 132507192107185) (lf 188423) (lf 188423)) (node (lf 26940786663433) (lf 15435874309) (lf 26940786663433) (lf 26940786663433)) (lf 12819243169) (lf 999920078253867210)) (node (node (lf 7748434236364146507923) (lf 8523751521) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702695) (lf 15436226662) (lf 11879702695) (lf 11879702695)) (lf 127007486173379) (lf 15369789635)) (node (node (lf 6789122479188201341064) (lf 3309873) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11437260579666835947558) (lf 131953610063926) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 8707854109071898132676) (lf 66528037642341)) (node (node (lf 2885984291) (lf 3539303) (lf 2885984291) (lf 2885984291)) (node (lf 103916399583387) (lf 136354743648356) (lf 103916399583387) (lf 103916399583387)) (lf 990909030104334484) (lf 68726792429645))) (node (node (node (lf 9887797121271134814212) (lf 811059) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560081976655523119240) (lf 11275395112) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14161584323) (lf 139103053766869)) (node (node (lf 117108525703317) (lf 3449251) (lf 117108525703317) (lf 117108525703317)) (node (lf 16174686383) (lf 117657945423896) (lf 16174686383) (lf 16174686383)) (lf 119310502125765) (lf 13134568226422339960868)) (node (node (lf 837756402579759250) (lf 3522875) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515577) (lf 116561655005256) (lf 1515577) (lf 1515577)) (lf 16040714439) (lf 132506789404841)) (node (node (lf 55528894275619) (lf 3408249) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723570810909) (lf 139654620758136) (lf 68723570810909) (lf 68723570810909)) (lf 122609976533143) (lf 139104127590605))) (node (node (node (lf 1302663) (lf 8523849851) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 15435874311) (lf 129204361715875) (lf 129204361715875)) (lf 55531042086981) (lf 122610245099727)) (node (node (lf 84022336846697872777953286) (lf 3522835) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170899) (lf 14631108648) (lf 12148170899) (lf 12148170899)) (lf 1486246156249423938) (lf 61029942616103)) (node (node (lf 14832607389) (lf 3457357) (lf 14832607389) (lf 14832607389)) (node (lf 12416639129) (lf 128657088397396) (lf 12416639129) (lf 12416639129)) (lf 5839167571) (lf 8855486620552901755048)) (node (node (lf 8412526037914533249156) (lf 3441023) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100905971885) (lf 66526426882073) (lf 61030076833839)))) (node (node (node (node (lf 1597603) (lf 9372026984762366017742) (lf 1597603) (lf 1597603)) (node (lf 127005338443943) (lf 13422362629) (lf 127005338443943) (lf 127005338443943)) (lf 17114325151) (lf 977398781112287384)) (node (node (lf 1812127763) (lf 14093884496544365527102) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 13422960712) (lf 12684992677) (lf 12684992677)) (lf 56630151028807) (lf 106389051217826615441096736)) (node (node (lf 84628054252196339615170568) (lf 3211559) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 103915996881045) (lf 136351522422836) (lf 103915996881045) (lf 103915996881045)) (lf 7315628109) (lf 1071983720075411622)) (node (node (lf 8191210140627843104918) (lf 3514795) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 67624193450011) (lf 16913219708) (lf 67624193450011) (lf 67624193450011)) (lf 12544182333624451366932) (lf 1071986469458493610))) (node (node (node (lf 1237127) (lf 132507057660081) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678582308) (lf 16107044869) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 855787295642878112) (lf 990912328639266970)) (node (node (lf 46731190509587) (lf 8121098337) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819226795) (lf 16643981329) (lf 12819226795) (lf 12819226795)) (lf 8486430125394151096454) (lf 15504007331)) (node (node (lf 7969822190145161560200) (lf 3473717) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11437260579116744491030) (lf 109963645616186) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6375989319) (lf 66527500738601)) (node (node (lf 11476967587) (lf 3285391) (lf 11476967587) (lf 11476967587)) (node (lf 102816351084699) (lf 131956831289446) (lf 102816351084699) (lf 102816351084699)) (lf 52232641470487) (lf 132507057873101))) (node (node (node (lf 1286277) (lf 1859763) (lf 1286277) (lf 1286277)) (node (lf 1400875) (lf 12482723847) (lf 1400875) (lf 1400875)) (lf 15235342531) (lf 139103053717709)) (node (node (lf 7822122132367603810436) (lf 3383707) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8855234388183685070992) (lf 126454038577176) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 119311039013061) (lf 130307497681093)) (node (node (lf 4093911069) (lf 3309887) (lf 4093911069) (lf 4093911069)) (node (lf 31339772715033) (lf 125357748158536) (lf 31339772715033) (lf 31339772715033)) (lf 53331750412361) (lf 136905372803301)) (node (node (lf 55528894341157) (lf 3506553) (lf 55528894341157) (lf 55528894341157)) (lf 12685107357) (lf 999917878962077846) (lf 8855504637150434525356))) (node (node (node (lf 1695903) (lf 8523833403) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 16107233392) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111747289283) (lf 140202699612319)) (node (node (lf 118208171548823) (lf 3277079) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550824099) (lf 128654135607336) (lf 12550824099) (lf 12550824099)) (lf 129206375243971) (lf 108202919607636519910162470)) (node (node (lf 4228128799) (lf 3375445) (lf 4228128799) (lf 4228128799)) (node (lf 12416622761) (lf 139652204838996) (lf 12416622761) (lf 12416622761)) (lf 5839151123) (lf 1925227)) (node (node (lf 25841275035683) (lf 1089543) (lf 25841275035683) (lf 25841275035683)) (lf 34638576148527) (lf 48933972287513) (lf 132507192090855))))) (node (node (node (node (node (lf 286725) (lf 132507192058063) (lf 286725) (lf 286725)) (node (lf 56628540153895) (lf 1187973) (lf 56628540153895) (lf 56628540153895)) (lf 69823216672815) (lf 119311441764553)) (node (node (lf 270353) (lf 68726792364093) (lf 270353) (lf 270353)) (node (lf 3020251173) (lf 17046683655) (lf 3020251173) (lf 3020251173)) (lf 125908377215173) (lf 1144036915530088606)) (node (node (lf 6715326495144419672198) (lf 3522841) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11363464596172608782372) (lf 100067638165556) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129207314768067) (lf 128108608643239)) (node (node (lf 6375858207) (lf 3539285) (lf 6375858207) (lf 6375858207)) (node (lf 136901614280857) (lf 128657222615126) (lf 136901614280857) (lf 136901614280857)) (lf 14698602707) (lf 131407546245347))) (node (node (node (lf 303109) (lf 9372022478413690945710) (lf 303109) (lf 303109)) (node (lf 127005875364007) (lf 14362386518) (lf 127005875364007) (lf 127005875364007)) (lf 140200551833775) (lf 122610379350219)) (node (node (lf 12013707411) (lf 140203706269886) (lf 12013707411) (lf 12013707411)) (node (lf 3288719399) (lf 1785873) (lf 3288719399) (lf 3288719399)) (lf 113812943986883) (lf 6778806307)) (node (node (lf 119307817394327) (lf 3506473) (lf 119307817394327) (lf 119307817394327)) (node (lf 846777897163456660) (lf 116560447045686) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906480331) (lf 57731273498665)) (node (node (lf 10625756950164884652048) (lf 3506533) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 94905178115550791936065562) (lf 16107044960) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 121510599237829) (lf 68727060930667))) (node (node (node (lf 6198790635083801870468) (lf 1085498367919390896) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335525) (lf 16912523388) (lf 101716168335525) (lf 101716168335525)) (lf 103366442483872) (lf 53332555767837)) (node (node (lf 46732801187861) (lf 3227907) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 17046839422) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 44535120453701) (lf 59930162520133)) (node (node (lf 120407194837147) (lf 3424567) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642841239) (lf 125356808634426) (lf 105015642841239) (lf 105015642841239)) (lf 14027448519) (lf 66527500509225)) (node (node (lf 15235080355) (lf 3391859) (lf 15235080355) (lf 15235080355)) (node (lf 855786745484361882) (lf 136355146301546) (lf 855786745484361882) (lf 855786745484361882)) (lf 12617996333166656798742) (lf 139104127639757))) (node (node (node (lf 1679533) (lf 136904835801273) (lf 1679533) (lf 1679533)) (node (lf 10994736874783114616866) (lf 14362001415) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 46734143692867) (lf 1826911)) (node (node (lf 47830433718291) (lf 3293453) (lf 47830433718291) (lf 47830433718291)) (node (lf 3557187603) (lf 139648178307096) (lf 3557187603) (lf 3557187603)) (lf 8560226109437932765320) (lf 1062977070778040516)) (node (node (lf 12684861595) (lf 3408201) (lf 12684861595) (lf 12684861595)) (node (lf 66524279119897) (lf 138551887888456) (lf 66524279119897) (lf 66524279119897)) (lf 101553901350691461298487312) (lf 128108474212521)) (node (node (lf 125906229436579) (lf 3416479) (lf 125906229436579) (lf 125906229436579)) (lf 139100906021037) (lf 66526426882133) (lf 62129856929895)))) (node (node (node (node (lf 1335429) (lf 140203773485287) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 11275378728) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12819325103) (lf 119311441666201)) (node (node (lf 1319057) (lf 16980476092) (lf 1319057) (lf 1319057)) (node (lf 11879686315) (lf 11275477032) (lf 11879686315) (lf 11879686315)) (lf 8412670170696942895236) (lf 6510338129)) (node (node (lf 7896026205551422750854) (lf 3277083) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11363464596172608667668) (lf 117659824472116) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1053962173263995074) (lf 131407143526599)) (node (node (lf 14966595743) (lf 3473751) (lf 14966595743) (lf 14966595743)) (node (lf 136901614182553) (lf 139652339056726) (lf 136901614182553) (lf 136901614182553)) (lf 14698569875) (lf 130307900137643))) (node (node (node (lf 1351813) (lf 62129722499121) (lf 1351813) (lf 1351813)) (node (lf 8486322024707295297670) (lf 1089632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12819341489) (lf 122610245066955)) (node (node (lf 14161207443) (lf 8523849825) (lf 14161207443) (lf 14161207443)) (node (lf 4228243495) (lf 15301640209) (lf 4228243495) (lf 4228243495)) (lf 127007486189767) (lf 7181459491)) (node (node (lf 119307280490633) (lf 3309867) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638307680279) (lf 125356540198966) (lf 34638307680279) (lf 34638307680279)) (lf 14832738501) (lf 66527500755017)) (node (node (lf 725166411895472272) (lf 3424615) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 105016045559963) (lf 126459138850916) (lf 105016045559963) (lf 105016045559963)) (lf 990910679573217476) (lf 68727060930661))) (node (node (node (lf 368645) (lf 1007699) (lf 368645) (lf 368645)) (node (lf 128104984289445) (lf 1105937) (lf 128104984289445) (lf 128104984289445)) (lf 6644342851) (lf 68725718556701)) (node (node (lf 99516339626131) (lf 3293443) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702701) (lf 102264782405656) (lf 11879702701) (lf 11879702701)) (lf 99135754527523827993837576) (lf 13134568226422340206628)) (node (node (lf 120407194820755) (lf 3359035) (lf 120407194820755) (lf 120407194820755)) (node (lf 828762948696850582) (lf 136351925076026) (lf 828762948696850582) (lf 828762948696850582)) (lf 14966972619) (lf 128108608659625)) (node (node (lf 1351717) (lf 3539315) (lf 1351717) (lf 1351717)) (node (lf 68723570860085) (lf 138554572243056) (lf 68723570860085) (lf 68723570860085)) (lf 122610110881991) (lf 132507057823917))) (node (node (node (lf 1302673) (lf 136904768684216) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 786439) (lf 129204227498147) (lf 129204227498147)) (lf 46734412161093) (lf 69825498701903)) (node (node (lf 47830836371475) (lf 3260687) (lf 47830836371475) (lf 47830836371475)) (node (lf 12282405043) (lf 109962437656616) (lf 12282405043) (lf 12282405043)) (lf 1663051) (lf 1062977070777794724)) (node (node (lf 14832378013) (lf 3162443) (lf 14832378013) (lf 14832378013)) (node (lf 101717107974297) (lf 14227865684) (lf 101717107974297) (lf 101717107974297)) (lf 941365585509941392) (lf 136904835670185)) (node (node (lf 125906229502117) (lf 3359103) (lf 125906229502117) (lf 125906229502117)) (lf 16980091061) (lf 53332287348761) (lf 62129856897071)))) (node (node (node (node (lf 1597575) (lf 140203773485231) (lf 1597575) (lf 1597575)) (node (lf 100616656707747) (lf 12214902838) (lf 100616656707747) (lf 100616656707747)) (lf 12819292319) (lf 136903762026649)) (node (node (lf 1543675923) (lf 2089087) (lf 1543675923) (lf 1543675923)) (node (lf 11879686309) (lf 12482723857) (lf 11879686309) (lf 11879686309)) (lf 47833655337027) (lf 53332555735073)) (node (node (lf 48932092846103) (lf 3309861) (lf 48932092846103) (lf 48932092846103)) (node (lf 99517816152213) (lf 126455917625396) (lf 99517816152213) (lf 99517816152213)) (lf 5436448837) (lf 1071984270166999206)) (node (node (lf 12819095703) (lf 3318163) (lf 12819095703) (lf 12819095703)) (node (lf 33539064487963) (lf 15705260138) (lf 33539064487963) (lf 33539064487963)) (lf 46734814781461) (lf 129207851638955))) (node (node (node (lf 319495) (lf 132507192074417) (lf 319495) (lf 319495)) (node (lf 57727649128487) (lf 15436128358) (lf 57727649128487) (lf 57727649128487)) (lf 12685090993) (lf 8191345281055680184474)) (node (node (lf 1220629) (lf 8389599345) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 15704662122) (lf 12819243183) (lf 12819243183)) (lf 127008023044291) (lf 15369789603)) (node (node (lf 7969714099905612644488) (lf 3375413) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11437260579666835947542) (lf 136351656640566) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 1695823) (lf 62129454227529)) (node (node (lf 3422855203) (lf 3359083) (lf 3422855203) (lf 3422855203)) (node (lf 105015911276715) (lf 138553766936676) (lf 105015911276715) (lf 105015911276715)) (lf 990910679573102740) (lf 68726792429613))) (node (node (node (lf 1286289) (lf 679987) (lf 1286289) (lf 1286289)) (node (lf 8560118005452542083208) (lf 12080701492) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15235326147) (lf 121510733455517)) (node (node (lf 117110136316053) (lf 3482023) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686313) (lf 14630977560) (lf 11879686313) (lf 11879686313)) (lf 128106595147973) (lf 130307766132963)) (node (node (lf 981871590655615122) (lf 3178813) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 31339772813353) (lf 117661166649416) (lf 31339772813353) (lf 31339772813353)) (lf 16040845519) (lf 136904835915977)) (node (node (lf 29140078370853) (lf 3424633) (lf 29140078370853) (lf 29140078370853)) (node (lf 11658900734477227884572) (lf 139654889193596) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 999917878962176198) (lf 139104127590573))) (node (node (node (lf 1433735) (lf 8389615723) (lf 1433735) (lf 1433735)) (node (lf 129205167055019) (lf 15436144742) (lf 129205167055019) (lf 129205167055019)) (lf 112713432342723) (lf 140202699612375)) (node (node (lf 84023517546408279781031942) (lf 3178773) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550856883) (lf 11275075624) (lf 12550856883) (lf 12550856883)) (lf 120410416455883) (lf 57731273252903)) (node (node (lf 8117414157133615939732) (lf 3359055) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16711622839) (lf 131955623329876) (lf 16711622839) (lf 16711622839)) (lf 5704933443) (lf 9150634525732254580904)) (node (node (lf 8412526040113556504708) (lf 3473791) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100905971869) (lf 53332287332425) (lf 69826438324303)))) (node (node (node (node (lf 873787397950718084) (lf 9372026984762366017710) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875314855) (lf 13422862408) (lf 127005875314855) (lf 127005875314855)) (lf 105015911309487) (lf 1117012018962530456)) (node (node (lf 5570224147) (lf 140203773386943) (lf 5570224147) (lf 5570224147)) (node (lf 15906218149) (lf 14227767313) (lf 15906218149) (lf 15906218149)) (lf 56630687899719) (lf 1859683)) (node (node (lf 84628054252200188107210760) (lf 3227943) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 846777897163571364) (lf 138550545711156) (lf 846777897163571364) (lf 846777897163571364)) (lf 100344827939109294114947140) (lf 1908841)) (node (node (lf 1318945) (lf 3375461) (lf 1318945) (lf 1318945)) (node (lf 32439015923739) (lf 17047437438) (lf 32439015923739) (lf 32439015923739)) (lf 12544200349672429617172) (lf 1062978719843958954))) (node (node (node (lf 1368199) (lf 132506789224625) (lf 1368199) (lf 1368199)) (node (lf 89464347790445215167578120) (lf 16107217008) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 104466222612656) (lf 999919527894007962)) (node (node (lf 46732801122323) (lf 3162371) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452267) (lf 16644186232) (lf 16040452267) (lf 16040452267)) (lf 8486466154191170060422) (lf 15772442819)) (node (node (lf 1269787) (lf 3506485) (lf 1269787) (lf 1269787)) (node (lf 105015777091763) (lf 116560715481146) (lf 105015777091763) (lf 105015777091763)) (lf 7449731143) (lf 57731139051561)) (node (node (lf 12013838499) (lf 3408241) (lf 12013838499) (lf 12013838499)) (node (lf 855787295844221098) (lf 136354877866086) (lf 855787295844221098) (lf 855787295844221098)) (lf 47834326425623) (lf 132507057873069))) (node (node (node (lf 1417349) (lf 1728691) (lf 1417349) (lf 1417349)) (node (lf 58827831877675) (lf 12483354682) (lf 58827831877675) (lf 58827831877675)) (lf 14161633475) (lf 139103053717661)) (node (node (lf 7822230220957683957892) (lf 3178765) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466419) (lf 128653061865496) (lf 1466419) (lf 1466419)) (lf 128107132035269) (lf 130307497681061)) (node (node (lf 4093878293) (lf 3350935) (lf 4093878293) (lf 4093878293)) (node (lf 66524279136297) (lf 126457259802696) (lf 66524279136297) (lf 66524279136297)) (lf 62128917192783) (lf 132506789388489)) (node (node (lf 88253503491431971867082756) (lf 3187075) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 16980091067) (lf 999917328870719638) (lf 9298240007368015970476))) (node (node (node (lf 1695919) (lf 8255266875) (lf 1695919) (lf 1695919)) (node (lf 1053944579064430763) (lf 16643981319) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125907840311491) (lf 140202699579599)) (node (node (lf 118209782161559) (lf 3375385) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550824083) (lf 131952670539816) (lf 12550824083) (lf 12550824083)) (lf 129207314784459) (lf 13208337187768711561254)) (node (node (lf 2080595991) (lf 3391829) (lf 2080595991) (lf 2080595991)) (node (lf 12416622745) (lf 14631485526) (lf 12416622745) (lf 12416622745)) (lf 14430150867) (lf 67627415085163)) (node (node (lf 30239321546787) (lf 1106053) (lf 30239321546787) (lf 30239321546787)) (lf 34638576148511) (lf 66526426865689) (lf 140203907735787))))) (node (node (node (node (node (lf 548869) (lf 132507192058031) (lf 548869) (lf 548869)) (node (lf 56628540137507) (lf 10200743941) (lf 56628540137507) (lf 56628540137507)) (lf 69823216672799) (lf 136903762043093)) (node (node (lf 401425) (lf 14020088513050138345532) (lf 401425) (lf 401425)) (node (lf 4094042157) (lf 17046757502) (lf 4094042157) (lf 4094042157)) (lf 125908377247941) (lf 1144036915530023070)) (node (node (lf 7895918115861830975622) (lf 3162395) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11363464596172608782356) (lf 102266661453876) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 981897982156300482) (lf 131407277777095)) (node (node (lf 10805829787) (lf 3359063) (lf 10805829787) (lf 10805829787)) (node (lf 12416524441) (lf 131955757547606) (lf 12416524441) (lf 12416524441)) (lf 14430134467) (lf 131407546245323))) (node (node (node (lf 565253) (lf 1974385) (lf 565253) (lf 565253)) (node (lf 6715398561535624495238) (lf 1785861) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551833759) (lf 122610379350171)) (node (node (lf 14161191059) (lf 140203706269886) (lf 14161191059) (lf 14161191059)) (node (lf 4228259887) (lf 1786001) (lf 4228259887) (lf 4228259887)) (lf 118210990497987) (lf 7181492323)) (node (node (lf 119309428007063) (lf 3522857) (lf 119309428007063) (lf 119309428007063)) (node (lf 1499191) (lf 117659958689846) (lf 1499191) (lf 1499191)) (lf 14027432133) (lf 66528037642343)) (node (node (lf 10805829789) (lf 3539301) (lf 10805829789) (lf 10805829789)) (node (lf 94905178124557991190806554) (lf 16643981408) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 121510599237781) (lf 68726792478821))) (node (node (node (lf 7379382255801213173892) (lf 1085498367650955440) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402149) (lf 17046683653) (lf 128104447402149) (lf 128104447402149)) (lf 1597507) (lf 68725987057741)) (node (node (lf 83418980840616371454885892) (lf 3252619) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1450033) (lf 92369177608216) (lf 1450033) (lf 1450033)) (lf 40136939708425) (lf 57731139018789)) (node (node (lf 102814874558611) (lf 3473719) (lf 102814874558611) (lf 102814874558611)) (node (lf 100617327796375) (lf 126456320278586) (lf 100617327796375) (lf 100617327796375)) (lf 14966989007) (lf 132506789404901)) (node (node (lf 12013887651) (lf 3424627) (lf 12013887651) (lf 12013887651)) (node (lf 1548349) (lf 138554169589866) (lf 1548349) (lf 1548349)) (lf 122610110882003) (lf 139104127639725))) (node (node (node (lf 918828892453732484) (lf 16712007896) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102816082665643) (lf 14362402902) (lf 102816082665643) (lf 102816082665643)) (lf 55530236715075) (lf 53332690001999)) (node (node (lf 30238650343447) (lf 3162383) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959873587) (lf 98967321215016) (lf 3959873587) (lf 3959873587)) (lf 8560262138234951729288) (lf 1062977070778040484)) (node (node (lf 14832345243) (lf 3457353) (lf 14832345243) (lf 14832345243)) (node (lf 66524279021593) (lf 139651399532616) (lf 66524279021593) (lf 66524279021593)) (lf 132505178595533) (lf 136905372803273)) (node (node (lf 99517413531813) (lf 3441021) (lf 99517413531813) (lf 99517413531813)) (lf 139100906021021) (lf 48934106603545) (lf 69826572574827)))) (node (node (node (node (lf 1597573) (lf 131407411994831) (lf 1597573) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 12080021509) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 12819325087) (lf 136903762043033)) (node (node (lf 1450129) (lf 16980345020) (lf 1450129) (lf 1450129)) (node (lf 11611234469) (lf 12080021521) (lf 11611234469) (lf 11611234469)) (lf 8412670172895966150788) (lf 53332689952801)) (node (node (lf 1253401) (lf 3178785) (lf 1253401) (lf 1253401)) (node (lf 101716973740197) (lf 14631206964) (lf 101716973740197) (lf 101716973740197)) (lf 5436448843) (lf 131407143526567)) (node (node (lf 10671579287) (lf 3490135) (lf 10671579287) (lf 10671579287)) (node (lf 9150418326558640242840) (lf 1785952) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 8043744303020015894674) (lf 131407411962059))) (node (node (node (lf 1613957) (lf 111225344864161882050265136) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 15301640197) (lf 1384489) (lf 1384489)) (lf 12819341473) (lf 122610245066907)) (node (node (lf 12013756563) (lf 8523817073) (lf 12013756563) (lf 12013756563)) (node (lf 7449468967) (lf 15302008932) (lf 7449468967) (lf 7449468967)) (lf 127008023060679) (lf 15504023779)) (node (node (lf 119309428007061) (lf 3178801) (lf 119309428007061) (lf 119309428007061)) (node (lf 30239992635415) (lf 126456051843126) (lf 30239992635415) (lf 30239992635415)) (lf 15906480325) (lf 66527500754985)) (node (node (lf 1335331) (lf 3457383) (lf 1335331) (lf 1335331)) (node (lf 103916399648939) (lf 128658162139236) (lf 103916399648939) (lf 103916399648939)) (lf 990910679573217428) (lf 62129722662989))) (node (node (node (lf 630789) (lf 1007667) (lf 630789) (lf 630789)) (node (lf 6789194545579406164104) (lf 1187975) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13356277955) (lf 12839492374438441746460)) (node (node (lf 117110136283283) (lf 3350935) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702697) (lf 109961363914776) (lf 11879702697) (lf 11879702697)) (lf 99135754527527676485877768) (lf 13134550210374361710628)) (node (node (lf 120409073901723) (lf 3391803) (lf 120409073901723) (lf 120409073901723)) (node (lf 855785096552431766) (lf 138550948364346) (lf 855785096552431766) (lf 855785096552431766)) (lf 16040714443) (lf 136905372803303)) (node (node (lf 29139809902627) (lf 3252619) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723570860061) (lf 139654083887216) (lf 68723570860061) (lf 68723570860061)) (lf 122610110881943) (lf 139104396091597))) (node (node (node (lf 1433745) (lf 136904768684216) (lf 1433745) (lf 1433745)) (node (lf 129205167038635) (lf 1106016) (lf 129205167038635) (lf 129205167038635)) (lf 55530505183301) (lf 69825364418639)) (node (node (lf 47832446984211) (lf 3293455) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550840499) (lf 116559507521576) (lf 12550840499) (lf 12550840499)) (lf 58829174317131) (lf 1892455)) (node (node (lf 12684861589) (lf 3260747) (lf 12684861589) (lf 12684861589)) (node (lf 136901614297269) (lf 125358553464916) (lf 136901614297269) (lf 136901614297269)) (lf 1080978823360118928) (lf 9150666052579048063176)) (node (node (lf 6641602578041397330052) (lf 3383707) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 16980091053) (lf 66526426882121) (lf 69826438324327)))) (node (node (node (node (lf 1335443) (lf 140203773452495) (lf 1335443) (lf 1335443)) (node (lf 127004935774371) (lf 12482723845) (lf 127004935774371) (lf 127004935774371)) (lf 17114325175) (lf 136903761928345)) (node (node (lf 1812111379) (lf 8523735135) (lf 1812111379) (lf 1812111379)) (node (lf 12685025453) (lf 12483436602) (lf 12685025453) (lf 12685025453)) (lf 56629748359235) (lf 6510321697)) (node (node (lf 31338296188937) (lf 3326245) (lf 31338296188937) (lf 31338296188937)) (node (lf 103916265447589) (lf 128654940913716) (lf 103916265447589) (lf 103916265447589)) (lf 7315529805) (lf 1044962122311188646)) (node (node (lf 14966579351) (lf 3408225) (lf 14966579351) (lf 14966579351)) (node (lf 33539064422427) (lf 16107913328) (lf 33539064422427) (lf 33539064422427)) (lf 12544200349672429731908) (lf 1071986469458690250))) (node (node (node (lf 581639) (lf 132507057856721) (lf 581639) (lf 581639)) (node (lf 31339370061833) (lf 15704342533) (lf 31339370061833) (lf 31339370061833)) (lf 12685090977) (lf 999920078253867162)) (node (node (lf 29138736029715) (lf 8389599329) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040468655) (lf 16107044881) (lf 16040468655) (lf 16040468655)) (lf 127008023109831) (lf 15772475619)) (node (node (lf 7969822186296669536392) (lf 3391797) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11437233557518980268054) (lf 138550679928886) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5436465227) (lf 62129454227497)) (node (node (lf 2886000675) (lf 3391851) (lf 2886000675) (lf 2886000675)) (node (lf 105015911276699) (lf 139653278580836) (lf 105015911276699) (lf 105015911276699)) (lf 1761367) (lf 132507057873125))) (node (node (node (lf 1417361) (lf 1666398938913718322) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034123400) (lf 12214255623) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624729795) (lf 139103053766861)) (node (node (lf 117110136348821) (lf 3514795) (lf 117110136348821) (lf 117110136348821)) (node (lf 16174686381) (lf 10201333784) (lf 16174686381) (lf 16174686381)) (lf 119311039013063) (lf 128108474425541)) (node (node (lf 2214830107) (lf 3277117) (lf 2214830107) (lf 2214830107)) (node (lf 31339772813337) (lf 14631370824) (lf 31339772813337) (lf 31339772813337)) (lf 8781650092566125297862) (lf 136904835915945)) (node (node (lf 55528357437477) (lf 3449251) (lf 55528357437477) (lf 55528357437477)) (lf 12685107381) (lf 999917878962176150) (lf 9298240007368016167116))) (node (node (node (lf 1695879) (lf 8389615675) (lf 1695879) (lf 1695879)) (node (lf 129205167022243) (lf 15704580202) (lf 129205167022243) (lf 129205167022243)) (lf 117111478853827) (lf 122610245099679)) (node (node (lf 100615582834835) (lf 3162391) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282388643) (lf 125355600674856) (lf 12282388643) (lf 12282388643)) (lf 129206509478091) (lf 13208364209916567371846)) (node (node (lf 2214846491) (lf 3178833) (lf 2214846491) (lf 2214846491)) (node (lf 136901614297257) (lf 136353669906516) (lf 136901614297257) (lf 136901614297257)) (lf 5704933395) (lf 9150666052579047833768)) (node (node (lf 8412526040113757855876) (lf 57349) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9298010295745849426076) (lf 66526963769429) (lf 69826438291535)))) (node (node (node (node (lf 1089541) (lf 8855513644349823500462) (lf 1089541) (lf 1089541)) (node (lf 100617059360931) (lf 14227767301) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866551) (lf 1117012018962432152)) (node (node (lf 82814444134824463330082835) (lf 17114710238) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906349229) (lf 14228267092) (lf 15906349229) (lf 15906349229)) (lf 56630687883331) (lf 6913040483)) (node (node (lf 84628054252200188107194376) (lf 3375401) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 846777897163571348) (lf 139650057355316) (lf 846777897163571348) (lf 846777897163571348)) (lf 14027432139) (lf 62129454243941)) (node (node (lf 53328528793625) (lf 3391845) (lf 53328528793625) (lf 53328528793625)) (node (lf 67623924883483) (lf 15301640288) (lf 67623924883483) (lf 67623924883483)) (lf 121510599237843) (lf 1071985919098699946))) (node (node (node (lf 1630343) (lf 1085498367919587536) (lf 1630343) (lf 1630343)) (node (lf 89464347826474012186542088) (lf 16643981317) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 104466222612640) (lf 1810525)) (node (node (lf 29139004497941) (lf 3187075) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226791) (lf 16912449553) (lf 12819226791) (lf 12819226791)) (lf 8486466157489772093574) (lf 15772442787)) (node (node (lf 32437539397651) (lf 3522869) (lf 32437539397651) (lf 32437539397651)) (node (lf 101717107957927) (lf 117660227125306) (lf 101717107957927) (lf 101717107957927)) (lf 7449862223) (lf 66528037642313)) (node (node (lf 15235063971) (lf 3441009) (lf 15235063971) (lf 15235063971)) (node (lf 855787295844221082) (lf 138553901154406) (lf 855787295844221082) (lf 855787295844221082)) (lf 12617996333166656897094) (lf 139104127639781))) (node (node (node (lf 1679493) (lf 15168323762) (lf 1679493) (lf 1679493)) (node (lf 58827831894059) (lf 13422878792) (lf 58827831894059) (lf 58827831894059)) (lf 15235375299) (lf 995415378645057692)) (node (node (lf 7822230220957885309060) (lf 3195149) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3691421747) (lf 131951596797976) (lf 3691421747) (lf 3691421747)) (lf 128107668906181) (lf 130307766132933)) (node (node (lf 6241361941) (lf 3547567) (lf 6241361941) (lf 6241361941)) (node (lf 66524279136281) (lf 128656283091016) (lf 66524279136281) (lf 66524279136281)) (lf 53331750395977) (lf 132506789388457)) (node (node (lf 99517145063587) (lf 3219847) (lf 99517145063587) (lf 99517145063587)) (lf 103916399665325) (lf 1777753) (lf 9298226494919463764140))) (node (node (node (lf 927837191354318982) (lf 2072701) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064422562) (lf 16644104312) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125908377182403) (lf 140202699579551)) (node (node (lf 118208171532435) (lf 3408153) (lf 118208171532435) (lf 118208171532435)) (node (lf 6863008549520194945170) (lf 136350717116456) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 120410416439491) (lf 13208364209916567142438)) (node (node (lf 6375596059) (lf 3424597) (lf 6375596059) (lf 6375596059)) (node (lf 16711622837) (lf 14362083414) (lf 16711622837) (lf 16711622837)) (lf 14698586323) (lf 109412288176133265261609034)) (node (node (lf 56627600613411) (lf 139269) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705591) (lf 66526963769417) (lf 132507192090831))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 140203907735759) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540203047) (lf 10201636888) (lf 56628540203047) (lf 56628540203047)) (lf 11732696719070832476190) (lf 119311441764505)) (node (node (lf 663569) (lf 139104127525053) (lf 663569) (lf 663569)) (node (lf 7315234853) (lf 10201735192) (lf 7315234853) (lf 7315234853)) (lf 7822338331541218279556) (lf 1144036915261587614)) (node (node (lf 7896026202252887867526) (lf 3195163) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11363446580124630417428) (lf 109963242962996) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1053955576194228418) (lf 131407277777063)) (node (node (lf 10805829783) (lf 3408215) (lf 10805829783) (lf 10805829783)) (node (lf 16711622825) (lf 136353804124246) (lf 16711622825) (lf 16711622825)) (lf 14430134419) (lf 131407546245291))) (node (node (node (lf 1122437) (lf 7584211053) (lf 1122437) (lf 1122437)) (node (lf 8486285992611741450374) (lf 1785989) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9371806279240076607646) (lf 121510733439179)) (node (node (lf 10403111059) (lf 8523849849) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 786449) (lf 7449485359) (lf 7449485359)) (lf 127007083520195) (lf 6913024035)) (node (node (lf 119307817394325) (lf 3195179) (lf 119307817394325) (lf 119307817394325)) (node (lf 34638441930775) (lf 14631223350) (lf 34638441930775) (lf 34638441930775)) (lf 14832771277) (lf 62129454243913)) (node (node (lf 10805829785) (lf 3359079) (lf 10805829785) (lf 10805829785)) (node (lf 105016045559987) (lf 16912449632) (lf 105016045559987) (lf 105016045559987)) (lf 119311307415701) (lf 59930565189709))) (node (node (node (lf 7379454313395251101828) (lf 1085497268139327664) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104984289447) (lf 17046741118) (lf 128104984289447) (lf 128104984289447)) (lf 4765294659) (lf 68725987057693)) (node (node (lf 99516071190675) (lf 3260675) (lf 99516071190675) (lf 99516071190675)) (node (lf 11215841098488869093392) (lf 98966247473176) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 99135754527527676485877828) (lf 59930162274341)) (node (node (lf 120409073885339) (lf 3506487) (lf 120409073885339) (lf 120409073885339)) (node (lf 855785096552530086) (lf 128655343566906) (lf 855785096552530086) (lf 855785096552530086)) (lf 16040730831) (lf 136904835916005)) (node (node (lf 15235113123) (lf 3473779) (lf 15235113123) (lf 15235113123)) (node (lf 33539064504365) (lf 139653681234026) (lf 33539064504365) (lf 33539064504365)) (lf 119311441748167) (lf 139104396091621))) (node (node (node (lf 647215) (lf 16712007864) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 1785863) (lf 129204361732267) (lf 129204361732267)) (lf 46734412128323) (lf 69825498701911)) (node (node (lf 47830836387863) (lf 3211535) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691405331) (lf 100066832859176) (lf 3691405331) (lf 3691405331)) (lf 8560262142083443769480) (lf 1044961022799544484)) (node (node (lf 10805813397) (lf 3490121) (lf 10805813397) (lf 10805813397)) (node (lf 12416639157) (lf 117661971955796) (lf 12416639157) (lf 12416639157)) (lf 132505178595529) (lf 136905372803241)) (node (node (lf 125905692598437) (lf 3473789) (lf 125905692598437) (lf 125905692598437)) (lf 12685058221) (lf 53332287348809) (lf 69826572574823)))) (node (node (node (node (lf 1204359) (lf 131407411994799) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 12080685108) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 17114325179) (lf 136903762026697)) (node (node (lf 1712273) (lf 139104060407996) (lf 1712273) (lf 1712273)) (node (lf 12684992683) (lf 12080783412) (lf 12684992683) (lf 12684992683)) (lf 8412670172896167501956) (lf 6510338081)) (node (node (lf 31338296188951) (lf 3211553) (lf 31338296188951) (lf 31338296188951)) (node (lf 103915996995749) (lf 12080382004) (lf 103915996995749) (lf 103915996995749)) (lf 5167996997) (lf 131407143297191)) (node (node (lf 12819095707) (lf 3539287) (lf 12819095707) (lf 12819095707)) (node (lf 1531963) (lf 15302606948) (lf 1531963) (lf 1531963)) (lf 1744981) (lf 131407411962027))) (node (node (node (lf 1105927) (lf 132507192107241) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 15301910628) (lf 22542605918217) (lf 22542605918217)) (lf 12819308721) (lf 122610245001371)) (node (node (lf 14161240211) (lf 8523817057) (lf 14161240211) (lf 14161240211)) (node (lf 11879702699) (lf 15435874321) (lf 11879702699) (lf 11879702699)) (lf 118211393151171) (lf 15772459235)) (node (node (lf 119307817394313) (lf 3211569) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638307581975) (lf 128655075131446) (lf 34638307581975) (lf 34638307581975)) (lf 15906611405) (lf 57731273269289)) (node (node (lf 2617548835) (lf 3506535) (lf 2617548835) (lf 2617548835)) (node (lf 103916399648923) (lf 131956697071716) (lf 103916399648923) (lf 103916399648923)) (lf 972894631594852500) (lf 62129722662957))) (node (node (node (lf 368669) (lf 811091) (lf 368669) (lf 368669)) (node (lf 8560118009301034123428) (lf 10201653272) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624713411) (lf 121510733455565)) (node (node (lf 99516339658901) (lf 3416479) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030849705) (lf 116558433779736) (lf 132503030849705) (lf 132503030849705)) (lf 99135754527527676485861384) (lf 13134568224772871192612)) (node (node (lf 120409073868947) (lf 3440955) (lf 120409073868947) (lf 120409073868947)) (node (lf 855784546461073558) (lf 139650460008506) (lf 855784546461073558) (lf 855784546461073558)) (lf 14966972615) (lf 132506789404873)) (node (node (lf 55528088969251) (lf 3375481) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723570810925) (lf 138555109113976) (lf 68723570810925) (lf 68723570810925)) (lf 119311441649815) (lf 139104396091565))) (node (node (node (lf 1695889) (lf 136904768684216) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 15301927012) (lf 102816082649251) (lf 102816082649251)) (lf 55531042054213) (lf 69825364418591)) (node (node (lf 47832447049751) (lf 3326223) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148170915) (lf 117659019165736) (lf 12148170915) (lf 12148170915)) (lf 1486230763086635074) (lf 57731273482279)) (node (node (lf 14832345237) (lf 3342667) (lf 14832345237) (lf 14832345237)) (node (lf 12416639145) (lf 126458065109076) (lf 12416639145) (lf 12416639145)) (lf 1728595) (lf 9150666052579048063144)) (node (node (lf 8412490009117514285188) (lf 3408255) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 16980091037) (lf 48934106505241) (lf 61030076833871)))) (node (node (node (node (lf 1597587) (lf 140203773452463) (lf 1597587) (lf 1597587)) (node (lf 100617059377319) (lf 12483338298) (lf 100617059377319) (lf 100617059377319)) (lf 17114325167) (lf 1117012018962530504)) (node (node (lf 5570207763) (lf 8523604031) (lf 5570207763) (lf 5570207763)) (node (lf 15906250925) (lf 13422362641) (lf 15906250925) (lf 15906250925)) (lf 47834058006599) (lf 6510223393)) (node (node (lf 84628054252200188107210772) (lf 3162407) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103916265447573) (lf 131953475846196) (lf 103916265447573) (lf 103916265447573)) (lf 6241755205) (lf 1071984270166769830)) (node (node (lf 14966841503) (lf 3440993) (lf 14966841503) (lf 14966841503)) (node (lf 34638576050203) (lf 16644784248) (lf 34638576050203) (lf 34638576050203)) (lf 12544200349672429731860) (lf 1071986469458690218))) (node (node (node (lf 1122439) (lf 132507057856689) (lf 1122439) (lf 1122439)) (node (lf 89462576903014139050622984) (lf 15704563818) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12685025441) (lf 999920078253801626)) (node (node (lf 46730922074131) (lf 8389533793) (lf 46730922074131) (lf 46730922074131)) (node (lf 11745452199) (lf 16107315312) (lf 11745452199) (lf 11745452199)) (lf 7896134315035445444742) (lf 15504007363)) (node (node (lf 7969822190145161576584) (lf 3424565) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11437260579666835849238) (lf 139650191573046) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5436465223) (lf 66527500738633)) (node (node (lf 11208532131) (lf 3457387) (lf 11208532131) (lf 11208532131)) (node (lf 105015911211163) (lf 128658296356966) (lf 105015911211163) (lf 105015911211163)) (lf 48934106488855) (lf 139104396091627))) (node (node (node (lf 1679505) (lf 1859795) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034107016) (lf 12214919222) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14161600707) (lf 139103053766813)) (node (node (lf 6641530511650192507012) (lf 3547567) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16174686377) (lf 125354526933016) (lf 16174686377) (lf 16174686377)) (lf 128107668906183) (lf 128108474425509)) (node (node (lf 2214830101) (lf 3277119) (lf 2214830101) (lf 2214830101)) (node (lf 66524279136309) (lf 13422559304) (lf 66524279136309) (lf 66524279136309)) (lf 1712209) (lf 128108608430249)) (node (node (lf 55528894308389) (lf 3473785) (lf 55528894308389) (lf 55528894308389)) (lf 12685107373) (lf 972895731106496662) (lf 9298240007368016167084))) (node (node (node (lf 1433759) (lf 8523833451) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 16107044871) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907571876035) (lf 140202699612367)) (node (node (lf 100615985504407) (lf 3211543) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282388627) (lf 126455112319016) (lf 12282388627) (lf 12282388627)) (lf 120410282221763) (lf 13208364209916567371814)) (node (node (lf 2214846487) (lf 3342673) (lf 2214846487) (lf 2214846487)) (node (lf 136901614297241) (lf 138552693194836) (lf 136901614297241) (lf 136901614297241)) (lf 5839151171) (lf 9150666052578913616040)) (node (node (lf 1368103) (lf 1105925) (lf 1368103) (lf 1368103)) (lf 1564735) (lf 53332287332377) (lf 69826438291503)))) (node (node (node (node (lf 73733) (lf 9372026984762365821102) (lf 73733) (lf 73733)) (node (lf 127005338427555) (lf 14228168788) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866543) (lf 1117012018828214424)) (node (node (lf 10134659219) (lf 17114710206) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 14362001425) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687948871) (lf 7181475939)) (node (node (lf 101715094462613) (lf 3408169) (lf 101715094462613) (lf 101715094462613)) (node (lf 828761849185206420) (lf 102266795671606) (lf 828761849185206420) (lf 828761849185206420)) (lf 13758980293) (lf 66527500755045)) (node (node (lf 53328528777241) (lf 3424613) (lf 53328528777241) (lf 53328528777241)) (node (lf 94905178124558541550665770) (lf 15435874400) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 119311307530437) (lf 1941613))) (node (node (node (lf 40134926082057) (lf 1085498367919587504) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826477860678582280) (lf 16644087928) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 104466222547104) (lf 53332555767885)) (node (node (lf 46731190542357) (lf 3195139) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452263) (lf 16912621692) (lf 16040452263) (lf 16040452263)) (lf 8486466157489704943750) (lf 8634112179769926238370)) (node (node (lf 10404224882845128286226) (lf 3359031) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 105015777091751) (lf 14631256122) (lf 105015777091751) (lf 105015777091751)) (lf 100949364644900102929465414) (lf 66528037642281)) (node (node (lf 11476983971) (lf 3482023) (lf 11476983971) (lf 11476983971)) (node (lf 855787295844155546) (lf 139653412798566) (lf 855787295844155546) (lf 855787295844155546)) (lf 12617996333166656897046) (lf 130307900350669))) (node (node (node (lf 1417373) (lf 2039929) (lf 1417373) (lf 1417373)) (node (lf 58827831861283) (lf 14227767303) (lf 58827831861283) (lf 58827831861283)) (lf 8338874188302428700867) (lf 1135028616763637916)) (node (node (lf 1237015) (lf 3244301) (lf 1237015) (lf 1237015)) (node (lf 3959857203) (lf 136349643374616) (lf 3959857203) (lf 3959857203)) (lf 8560262142083443769540) (lf 130307766132901)) (node (node (lf 10805813403) (lf 3227975) (lf 10805813403) (lf 10805813403)) (node (lf 31339638497305) (lf 131954818023496) (lf 31339638497305) (lf 31339638497305)) (lf 62128917192777) (lf 136904835899593)) (node (node (lf 125905424130211) (lf 3375485) (lf 125905424130211) (lf 125905424130211)) (lf 103916399665309) (lf 53332287348821) (lf 9298240007367613317292))) (node (node (node (lf 1187857) (lf 8389501021) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 16912449543) (lf 1417261) (lf 1417261)) (lf 117111747322053) (lf 1144036915530088654)) (node (node (lf 118209782145171) (lf 3473689) (lf 118209782145171) (lf 118209782145171)) (node (lf 1482805) (lf 138549740404776) (lf 1482805) (lf 1482805)) (lf 129206509461699) (lf 131407277777123)) (node (node (lf 4228112407) (lf 3473749) (lf 4228112407) (lf 4228112407)) (node (lf 101716973658265) (lf 125358687682646) (lf 101716973658265) (lf 101716973658265)) (lf 14295916739) (lf 109412288176133265261609002)) (node (node (lf 30239724216359) (lf 1187845) (lf 30239724216359) (lf 30239724216359)) (lf 69823216705583) (lf 53332287234073) (lf 132507192090799))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32de1be8866996b2264347c68f145132ce38d87390e8628b450c86ad095a1c524afca21146227f40128023003e00144fa82411242248c46988d513ae259c6568a190943324c2658069094223a44e6895e995b3244656423382f60aa41308395073601240008233028132c650c849b099532be1808a0d193e32b64308a3c99570d9c64a4ca98af6180c2eb4ca7945a1ab43a48714994b1d3c651c8011089326e01180210602218462689349927009400f8c92992b0fac221423384660aa402589fd000627d44828907121622f446088c911ce23dc48c892900d2098c64a8c9b1419327e175836d0695326e496890d193e326a650c74d10c9327e162819b009601244fe81a305920df445b8c9d88860fac5204c9b992e28f264cc3eb1115325e496890d009601244fe81a311720b2264ac1f70222043c06f80250046008400f8301126624d446c88cf134e258c4e88c8f01d2080c5108a3110c228f46488a191927132c29b84ce992312b43a986090e2a215c2eb4be9895a1d4c3048be8991f000c00089f501e6083c24f86a50fde1bd2130c04b0092000c000813f04c2242c4dc8928991b0b7c1e5830299170b741a98203060e1bec644c933190f27b44d34c858a560192641c46f0d99320634e86ca98ff0f9c0324c5b8a42316a63ec57b0c0a175263dc6e70dca14b42434c6b8aa231aa63cc8170aa201f263bc2750f3931d634f87a10efd31ce10a87550e2931c63fc879c98df1a7c3d2877c98db27b44d94c6b858201f2634c6b90035319e28182750035319613783c298c7107c44f4c1f8fc62e7a3c5c78b174221cc5d38c1f18c30f6c4464c5f93da247262dc5231111307e3c58ba110ee2ea44398ba7171a2aa45368a2b0caa195c03283e3183e316c4508c330c4a317613283be98b7108420f807c983f307c17d8a6d14560be400d885b0f162e845c68877175219dc27e863b18af0ed44504c1f8f162e844398ba7171a19545548a2b0cae01941f18c57183e0eea62cc5950922118422f4c578f162e8443b840f1751315640a889c98a71acc42e4c51900e2272627c99d189b278c4e84c4b81de03b46214c4986621bdc623c945188b26fc4d64c43840a081c5f9cbf3000d307e148888a9833153444e478b98862e9c60c8c1f0f1609b45548a2b188a0f940328521111131166218ba71832307c3c5888f1832307c6218c45174d310e60f8c1904e609d41368aa914da28ac4388ba9171a140c28084fb183a006c03e80651886053c17d842102e20ef2622c26d155228ac29080650cae2e32621cc1f183209cc13a8aa914da28ac4388ba9171a140c619801b1883053c31a4c1f983209d45368a2b183e30745c64c3f91a6268261ec1d715e530ee07483329873080c1984c3789362b5430a8b56986b16fc2cb8c2b9856261260fcc1904e609b45548a6d1456307c61a8ba910e22e9c5c6814d029e051c03e8c0b17fe01943ca86550aa618c261acc1f183209cc1368aa914da28ac5c6814d029e051c6198c1718160194318852f0f29307e60f863b1719307e60c827304ea09b45c68aa914da28ac31c8c33175221c45d38c1f0cae0192619c6790cee01f2618c8cf126a0c12617c6b510b930b62ca8c2b91b225e2614c6e90dc61d840f64c238e362192602c00703b2301260fc6550c7230762c58589003530665548a2b1832307442b88590782307c6118ba910e22e9c5c683e507c618e4613c65500c9308e60f8c19183a21641e18857155229b4210841f00fa2e3433b863a983f306460e885907820f0c5548a6d183e2ea4210841f00fa14045c64c1d94da2aa460e8ba9184e305c3ce8c191456308c5c6850100fa107c61083c2984f30745d48c1914da28ac21083c310b60be417d801b18462e3433c863a984b0f945ff4c1d98322aa45368a2b10e22e9c5c68c1d0a06307c1e08c2185f20bec00d4c1f90e22e9c1f28c1e983b1e6c5ff83e50cae0f0442d863898332aa45368a2b1832058c5c6814d029e302c60d8c17175221c460f8ba717fe307260dc7970f3a0a7429180649833306c5158a6d1816308417c801b171a2aa45368a2b029a051c606850317fe1e745d38871183130865158a6d18162aa41dd818f18421e5c3ce85231846006c5c681470a02019403e829b057a0722611c503171930860c78aa914da28ac160807d102215345d48c1d10e22e9c5c6814717fd307e5548a2b10e22e9c5c683e309f6019260eca6d14561e6c35d86bd0036306e0a78b8c98332ea460bc813102201f260ac8e71827014446ec8c111b930463f186f6981f22ec0034c0d8d76140c3cd4c0b8d761af400d4c098186301e0038c0580a222ec4ed88da9807273c600c9ed127d25ae4b589db12e92ffe3e287c300c92ff628086770c612fee17683d507792fe642c8be297ef11bc5ab4bf589fa117a5f9c069117e27744734bf191ce01a25f7c8d113c92fb64e089ed139d2fae229844f0f292fa627384e50a4a15b25f3c5850b0e006a5f2c0fb0bad2f8e10d871497c3034c2d7455b81a60c7a29fc49f0cca156c29f4bdf97be2df42fe8b5297bf17a42f68b5697bb2f745d88bbb0e3a2f225eecbdd17561c945d74bdd8e3e1cc45dc4bdb96fe17a45ce4bd997b22f6c5b385e916d52f6e2fa85e316f92f665ba8b870bbe2e925ebc151001201925eac029014205840a8806b00c9) (q (ReplayFast.packedGroup 6 0x1f433a8a248e7b1c6c01280230042007c35687150e2612442568a190e7a28e416b8801118a29145068307126a233c4b188a7099229042ab87c7108d33d638d81f713fe00940118021003a1c9438f8a39145a0b5c51488c5141a0c1c49d88d5130222d434a8a410b361f1c50e88891116211c32d852719e70fb4032420b82f6012400089f5041632e2678c023004221844e88cef93c624d41834ced85d60da41a5420b841e2824088810f02f6037c196832f041628f4669876b0ec21d9c3aa8a19145a28e4518869d19d228a2675c8d5130133a60128023003e157c673c4cf12c6233c672c99d0d99338e0128023003e1b344cd899d11b2233c4e0896310aa132c2b784910bad33862cc8cdf934226fc4bf4cdd860e33664c08cd7933224ea669c38710cd32be4b18c9b93c625ea649c38110d514fe61f89388417288450481f7004a008c010801f04162124425886119ae27444eb8a2d119e234c49a897b12ca0c1c2cc8a0d143a324c3b1875d143214fc51c4c938af607a408689ff13ee00741bc8253049e011416686031952120c254891b00fa17542d586eb07d60fa433a852f0cbd082e086820a922f0c1c50688c586f207a4127426193da27aa105ca21141207dc02489fd0046008400089f50416285409f89071182239c462826114622184103892713a2275c0348a2d119e234c49a8965060e324c5068a1906f20f5448d48c583ee27f44fa8cd3118a01a41038a308417288450481f713fe27dc0118021003a082c48b8261146221844e789d111b2233c4a58935073e0c1c1e28a0d06f2249c51681e91236011412949278d3a335a48dc9f7003a07a418d885905e20bbc373847700350986012801f04c2286443089d711a6259426584910e2a1a6c3568cd71459245e50481f7009227f400089f519a623145188207195d2316012801f04c21d4450c8a3910c2275c46989650a7f133c1cac55f1451082e5108a0903ee012c02489fd000627d41548395193628341bc853f00d2239447388e9117a2304462890d124e246c0d1826304161a9466b8a2d03d2245c66c824e99b7321c4e74cd7804a008c3668c4f989e218248bc75d19ad14fe29f8916925319cc2ed491793d6269c5048c9b141a0de415481f700960124001800119a6245c51281410b06242c464892904c61a943f786f5092214e42ed88990ce6291248bca0903ee27fc4fb804913fa007400189f5041628c448b8261117a011448682550346336616b8cd7917228e2669ccd314620094011886113a2275c46788d3133a25946498a190ec628b466ac69d0d99334e1308a191926332e4308965137e275a107c0df041e1c6c66580e91422334c65a8a3c99a7284438d81f713fe27dc39f872d0e721d0c51c8a31145a286435687150e26129c255880500fa3344209834e99a327dc00e8ccf85ee0bd400d4ccb841e05ec024800113ea28846598cb8996b0dcc4334cb383ee08cc51e871b021e037c0118021065a0cbc1018a311922286439d8741145a28e435687130fc21fe44008a35148a21dc65a89eb11b224cc4b9ccad10cd08ce3968cb31461083e0fb810f02f6037c011801f046603a4508820f147a25cc120891f119e24d46658a1505e633361b9834a9997327c664ccc71419325e16f830692e728440fb804913fa00044fa82a312e632ba647c8d9129525ce29989ff13ee0dcc1a68413082201f2107c111021e008c00f820f048213c649088d3192d083e151823301d20444087817b009227f400089f5195e05ec10784f10a7f23644e7886089e30a8c0bd804d009601244fe8005000225cc4d38141120a241c48588bd11822324486892d11ee24644b681a30592323c3f484f10a7d083e1518049000600044fa820e846705ec024800113ea08cc65c4cc785be008c0108306997b0dcc434495f858a066c1e283730885128650c84ad19510e6e24184e88603132c1ce89228467288411981f70222043c0bd80df13fa009400f800513ea0cb4197820303fe28c44af839b147a324450c83011092212c65e88cf12c6128265ec0250046008449a897b133a0c1c2cc86cd141a287451686050e8e0df44354301809227f400089f5060232be0348cbd11cd0c06162819b00460084649896112c62364467894b126a32bc1cf8301142a28341ea837d088532be162819b004600841e28443195b0df41838a0c994f1d1c432439b81be05ec087811103ee07fc101839b12bd325e4eb8860873b23544b3439b83fe05ec0248001192e22f44828140872f1ef44454261804a008c0108cad095a274465488cf143a25ec4ce8599109e1b34653423383ee0444087817b01be008c01082a904c20e6c1ca839d04660e5c1018a11195e1c6c377872f0e5a1bcc50c8a3d193e2834180893311b226144e08cc31442331c2dc8854998f16f42b88a1d198b183c4324cc38c122192657ca1102f609841ca839b0222043c06f80230042007c120891f1242233c469893513ae32ba660c415148914f624f85bd0a7a1bd265cc0f3197a23da1cbc23302f60aa4130839d072a0e6c1cb8049000600044fa8cb9041f083c65fc919197b23044838140997716f444c898913aa27c265cca3103ee044408780df004600840748a2112be1c6c6598a3d1922286439d8741145a28e435687130fc220045228cb513d623644998301141a) (ReplayFast.packedGroup 6 0x102c2c1807d19d319c4671c5010c75305e4ff89f7081e105c20c8a1500fa21ec33d8a35182e22725f4ccc1148a21e44388a1514822fec1ed8a0d077a25b41798a1089e327fc00e888d1116196432d81118fa60192002c005144205ec024800113ea13c465c83f700060444087817b0276043406f89ff13ee012c02489fd0046008400f801d000227d41958ce3146233a452283fd0806285409f8bfb120a241c50688bd11820c1c49688e7126a01a44678533123e33dc5048043046e08f416488250e822fa450c4cf78eaa334a671c3f70276012c02489fd0046008400f800119d229141fe8403142a04fc48288bd121a24b40d18ce314122fec5068307126a233c48f823711620b2248dca19123628b2674c19b1981338e0cd838708820b5c51c88670e361dac3b08a19145a1a7467444f1800a0fdc51080030222043c0cd817b0276037c02489fd000227d451e8ce3146233dc07988f5117a24340d18cc109e133de51e80df19ee2824107871b0e7e1ce43a18a39145a286435684ad0e222004680ca4519fb22bc5144cf7947a0fdc0cd813b198229141fe88ad114e285451c8a4107b60b5c21f4cf19002227a671ca3d07ee000c088810f0336037c1058a0919c628441b786ef0692283416d8cf10e4a28e416b844099c7043c0888003147a082c50480df065628f41fb819b13fe00940118021003a338c506830719e224ec392871f11aa28e4516898105ae28a434a88b5087e166c52083ef07da28743e3806519db19644444ce387ee066c1bc8ce3148a0ff450a83d50879338e1fb819b0276330651289ff13ee160c33986350c76176c0cc88a508aa14842a48c170a0d1bce4f189e0800b28840028a3d00060444087817b01be012400089f50de632e264ec37313ee00741758c9f0dde0af41138015036e0c6c18f83e901b22f9e30288688de725b450686f314122f9c5188c9d06622144429837d1982334638d8866998300940118021003e08f448f88cf12f626742cc86cd143a28b43028cbf8e8e21aa64ec023003e24fc46c891d047a1c6c65b4be797ce00940118021003e08f448e891f11b2233c49f89a712f60cc442888530df616642488a1d0c0a15ec2eb4be78e361cbc6618a188de725b450686f3146226ce3aa891692db008c01082dd060e0cc448ccc011265245e1c088668de728a41c386f305b6214416e82e5141a28541ea8cfd0636219c0f4876b0ece28b450c8ce914711bce514802500420cc4379893f0c0a236450e89790d2a166a464c40f17f51e0646789a88de7008c0108331127e23644998307141a324c67e876b0ec22864516869d19c5001651080030222043c0bd80df009200044fa800519711bbe175836706911a3e660834c84171cb41074005800a282402489fd0002082c46c893f06620b9409f8905117a2434107871b0e7e1cb439c8743147228c45168a190d5a12b40d18711100213c64578a44841f008c00f84f10479082e4ff89f7004a008c010801f123a25e411e871b0e7e1cb439c8743147228c45168a190d5a12b46548711143a2014401859900fa15bc51286750bb500160cd813b009227f4000800505ba0b945068a15027e241445e890d03460de41ea88b91a02110a002c19b066224fc46c8933139e00141058a31003a27dc10a8be70432008c0108307141a0de41078a45114e22b45208a3907d60c3e16b8442841f27fc4fb820f0cf619f403e420f93fe27dc2ed84b50e1e01f420c88a2841721840cd872514720b5c5148209804600841838a0d116a0de464e400590c21c6c0cd89f70046008400e800514620c1c39e8a0d145a0de439887371472286416b84ad0886093c38a830f03ba0c6442b86b70162006a002c8610e36008c01087250e3e28e451682d7122d000e088810f02f6037c107820b01d233441048003000908361ba886680072134425871b142228240fb804900460084001800113ea33b45068307126623644c2868f0b7a1244379820d1462246438a88c10d6a241c51a887b027d08265088a0903ee0fdc033c36f0699001606f817b021e083c10580e9142216d450481f7033604340028a3d06ea327c1a58a0d05b60bcc50a8d071a09001606f820f041603a45088a09000a0b6c0fb8d02800b037c0bd810f0222083c10580e9000a3342026c3c5088500165088a0903ee05ec06f804900460084001800113ea33b45068307126623644d989c113d6001465f820c800b05ec4ff89f7009a01240028003000227d437786f10e4a215451c85b9144a050444c89071216291446088c9123225b4104806705420aa42778c330f0222743fd8a3499a328442da8a0903ee066c09d810d13fe27dc67b8a3d06ea327c1a5834d141a0b6c42d82f319a20fdc50a8d071a0a21e443d8a45146a28942118c331a13140c31d4d0793fe00741e283cb148221a4433888b111a110c3b5852f05a6019432d86189a0b01240118021000600044fa830b126623644a5839f055232fc1044cf7942228240fb8cf705b6340e1b7834a927b235c49e4cf799e233b4506420b82f6012400089f51972082c510820f1412044408780df065a33dc67e8a3c9a030b5c51c4cff870e0b5c12a4cfd8e36334a67dc801113933e6404807c99ef1c6c50481f713fe27dc67a8a310e7a28b439887371472286425687150e2e215c40188050bb6))) (q (ReplayFast.packedGroup 6 0x219209fc0df009628846928a311a3e286408985dd02f6344448388c111ee27d400080f3027604fc1fb839917f6285209fcd19141221341018331127e236448e8d0a8097000c0bd80df027e03a45088d3f0726012c51e4d53804a008c66a4d4389061b8a025c04b06c634066808a0c864f1f34423404b8276008400f811d11fa233c49a8d01141a331c1938a15078a012c6a188a71489353e1f587c71115340637784151a0135363e68d309a9310543774393827e03a450880031a7e037c1c983511a9e291420a8d4918ce0d3446c8a0d134e0d7c4338d4d14112fbe5f7897c9a9f037c001813f01d2284469f839306a2352446c89a71a9e28341af8a091aa3219c67b871b0ed61d9c3b08a31143228e4516849b0fce1a7437a4d4f81be0bac64f8c670822219c6a68d4f14621d3451c88b11451353e4fb86ed044e06dc18d83eb148222ac5144d4d8e3607dc10d876b0ec228c450c8a2d0936352e34e86fa9a930d440868961047628341af8a091057351c433423b9336258448e80250046007c1758c9f18ce08240fb841110ce1c6c6a38a09047632c451887530e8e1d3450c8a2d1472133c41586d0996327dc012801f003a1bb41138015036e0c6c18f83e901b2183c6584d478e36009400f8cf70ed632c45184d079a0e28721c9c01f0042047447f88d3124225946828a0d064e23f4467893500460dcc6868a1507260c1a686c4091a19351610d87129a0b0094011801f193e0db40fb88670e36339c11e8d051431350e179841d077935061938a0c9a7f03a450885dd0be232f451e4cb99a72247a09fc17b009200044fa813f064a32e269ec551108933e633d8c54923712b438849058e361cac38f891a864f008c010801f023a0c2c11988fc846f0af403e420986da21a209fca21000604ec010801f142208241fb8327065e0cac09f8a3d046e047447e88cf126a24145228cef872a28a2482c3f707fa28540118021060e2fec506439593fe27dc45c8a391142227c33e867b19f104fe01280230042007c09f811d11fa23fc46788d3126a24844b289730e36339c11e8a191412133c3b38395147104fe01180210bba13245068d2119de247a025c04b0092000409f8905117a254e4a983d29a4317746908d0b90ca339e011801f0e361dac68544c986fa21a2196c023004232a44328869092212b438d876b0ebe0df45188a09145a283434e8c8a8467278c49a42098006043406f8021003e339c0fb8329065a34d408e88fb11fa23fc48088d9119e234c46a89eb126a25ec4b289d90992291469e8a3d145222d452088b9147227fc011802110c20c1c1198a0d14120de41f582d708762234104841902d606aa69ecd1d143225cc68d8a2892e7008c01089729a37009400f871b1a36133c69bc55f14711326264873d99fa28f2378c86104661cac39b8a0914621cf451644c983ee0094010801f1a3a2864656860514522874458859b14721a443448d1b099e132444c86f109221f8438b8a30995b008c0108cad10d134763048d1c9a6b08dc6918a3c9a530094011802118fa198c434886506fa0e1c38d8d1b141a282451c820314621d1c5168307126624e446c88d313d6268444c88270da1349669485dd0af6175c51484ad1a49339e001813b004a008c00f8d351a6e0d441ac835d141228f44338cf70e361dac3b08767146228645168a391452157c34e8ce69a77258c69cc9e3133934de0128021003e047447d88fd11b2233c49f897b0662214c16e82e50b32283450a8a1d1a6e28f467e88c9148934de3028d2e9a6b17740898d2f1a6708dc51e4d318f9e0192697c023003e21a4432837d070e1c6c5068a0905ba08f41988d2d98022472695c999120134a650e85f71451349e3b288649a4717746914d1d9a3a2192692c5ff1431348e4328d1d1a43286468fc5ff145134760fb8c911a39346e3a687671a3628c268eca310ed6346e1018a089a331dac64942378c0228a2087c67b00f900164ee89068007037c0878003000a03a411b4a35946a10542048d17948a30ce43c8a14946b27fc4fb8a35148221d44388a25142a291417983c311420d3c15b8c32946b27fc4fb8d15142a21e443d8a45146a289444f88a1102630ca68ac2f307b60ef2688c0490002050211bca11033628a411b8415082210245228a15115e28f468888ab1481344e0128023003e341c4338869143a1c6c307823d14322824265849b19ee28c2688c373004600844338245141a0b7c183871b0046007c49a88cf123e08f44588a09048f1d9c51c424586e6219c4ff801d07d60bac64f831b088606dc122829305b21d640f742379422008c010801f1a2228f41b98c6706920d3450682db060e24d4467891f0882219c1628247046d34465148d0f93fe27dc45788b9148a28e444f88a1101230cc5124237846e2822686c2f30691342e11e8a089a0f00940108cc09a0b132c504849b043628c2681c48500c933062b8859898cf0bac1b6834897d324e411e88e791a62482201c93313da2702002c19b02f604ec06f89ff13ee01244fe801d000227d4510800517d20fdc1cc8a15027e241c46088e711ee03cc6608a4510e221dc2018a41144a28d403483db0b0614cc1de83bf05f609cc633807d0cea18ea5f4c0051442000c087819b0276037c4ff89f717d2305c522887910ee28545128a35081a) (q (ReplayFast.packedGroup 6 0x1b3c466c8d513451cf61c188668de3326c2cd402586a2219a00fc9ed13bd000651e8001140a1cf45108389004a007c433871b10d2177430a88cd143228a44bd897f119e234c4b189a10de2133a466c5dd0c26341a415c7fb11391cf60008a050c1a21a4000838914091bc60878d368d1f27b44cd44f193aa2622250cc2b0b790e564f68984865f0e0c434420f8706082e306886882ef321c4cd410f8e361d343ac8a311aa628b2001c8eb1372255a000c00101d228440018a3d19fa291451484151a1d03ce3e7804b87e2222a024c49b0de90086357885c800328840018a3d021e0cbc5088001148a1054677400181be012c0018a3d1442043c1978a1106c601244fe8021003e00044fa820b119e23f408e8177115e03ca105c0250046008449a897b198e0c1c50a82db10a63434204859906de0d3c50e8a0903ee082c107432f800628f41b1804b0046008400f82dd060e24cc49a88d9119e24fc47e89d1023a21840258003147a1c6c4ff89f719fa291467783f7082e1064198807d03ee32cc3788a09143233d42548a31102a1c5a087c003147a043c50880df1a0103ce07981a311ea276c486420b8e5a1d0c250410f8096000c51e8a0d06ba1a3c522873d14820fac446863d041628a45188a2113fe27dc45c83951472105c20c810f19f5082e1f580250042082c430892713a228b446784f112f60cba39ec8b514511a3e001873c861f0de4187420b841628241bc890489431284518424785da0f5418d420b8406082a122c069119a23ba001c04b01be091c0748a1100060914506868f06a220aa347ca11048a2834426802300420c1c49a893b119e235448f896313020dcc6868d13142a07dc43c868e848b319c1b68d0d082a345a001c2470096000c1a88245141a20ae1af8a09004a008c4338d4719ee1c6c3b08963146228b4467869d19c9091606f824701d228440018351021a28a46338415148a104c20882eb13fe22ac52083eb048a0c740b381aa86030f2c1d0423b934e27b44b04003803e008402580df048e03a4508800306e6343450a88ff023a08ec50683731a1a285416f88670e36008c010801f060e24cc49a893b11b2233c46a894b123e258c4c08d13105607dc504834d04820fdc4af83a08477091c0748a1101be012c180837310ce1c6c00f80211a1a285447f811d0336043401186ef193e0bac11d8415082207dc46c8a45048a269c6a88a41141208f449188d512ce32c4518874d115228e247fc023004223f447f88cf11a624d449089651a0a325c506432f8b362872180ccbd1421091e02580df14420c046118a29109a212c012802300420cbc3028609143a28642cc897b1302233c46a893b060e28341be8973048e305c5088a451a1a30ca197c84d195a24e449d88d311aa28d44c0832f14390c06510804b01be0c04611c32d0c1228645148351004a007c433871b193a28341af8a0919ee1d9c3b08c23146132761a888670e360cb43048a190c0a2874514810d004a008400f8cc90b3625ec4678963099e157c51c87670e9a282464e83591421332631e864111822902611ca39145a157c6a98d3b099d0cb61a8886886032884025800301be0c0430286091452287450c832d07ee25ce197897b1302233c46a893b048e28441b98d0d18ce332450a432f93fe00940118021003a166c31e86411482223444483c507d60fbc1f6879f141a019418587d10b3224e4516884f11a626843674247848e219c4b9837d1845091e4b1891f004a008c00f871b1a3608f42678a090abe091a196ca290c0a28743048a19004a008400f832d065e1a5c2cd897b1302233c46a89631276133c38d886712e60dcc1be8a1118470b74506432f8046008431e8641148222341e283eb07b6283450a830b05be24dc1d088d1129d0cb60128021003e047447e88cf12f6166c31e8641148222341e283eb1a810c06510804b01be00940118021003e132465e8a0d14220b746888a4519ce0cbc1808a1d060e24d449d88cf11aa23f448f896313020474685859b143228a43498c23099d0c0665e8a11004a008c00f857b065a175c4348865143212441c3871b14120c0411e4d118992283465e8a1105ba009401180211a222874183893b11aa26042cc8a250ade19cc2ea4d118992283465e8a1105ba28d446989391959339e2648a0d197a284416e80250042007c6978d29195a287449a893b119e235447e8981023a166c34a8a28946b219438d857b0bae1244012801f124225942658a19197a339c68e8a1092db113425c492585ba0c1a025cd3f0095241e1f0888e91ef053c1e148d78f920192460c3eb1119012e0258d32872708f409fc8d71249044e3da88408097288408985dd0992283465e8a1105ba012c1978d21123e233c49a8cac8097177406f81131a6a34ba001c0df0276012c00180e9146a2842001c04b1442000c51e8a29115e291460b8cee800704fc0bd804b1a22241c46088f713ea00040798a2100060e4c4258849004a008c010835106b20d545048a0d0992219c30286090e361d8450e8a19145a0e666708c828727213442580250042007c08e88fd119e24d44bd8599143a1814656413f9a66012c06f817b1a22241c4608a2111ee27d400080f3022604fc5068399109a008c0108307126a233c48f8d1f14320cbc67383928733348c4b643938bba) (ReplayFast.packedGroup 6 0x27844e181cb08de11b42328a9d1b4a2adc1be8aa915421b04037806b00ae015402985a10ade013455287dd0ca222342d883e1062203340a886390a0e117442e45a18d82184c559869f00da01ac526805700aa33046cf87dd063e0c6c2d080cd07c2041454a887b10aa0b94548834b10ce21743a681c3044d27763a68ca2809b29244ff807f109615e40038aa5117622f446d805113ba02340458647009a2212660caa90c262acc0358a4d1b3e0c7c2d280cd020a222455f887310aa22ac56182471a9233026d2c46f153a1b0402b8055104a366e3ec8d9a9b470f8454a8da190f60b9442a4d9f85b60bb442a887b1529367645b8abe9b372aa45528d99916e277655f8651111105e60e5808d011205e455889dd15761d541c382569b2f18243028a9908de2a726cacd95156d3056047808d0f3e211a4eec1791b2e2ac245fc9dd117d23ce60a8068818b23cc0624d979b1e2adc3a88d959946364e5618d91915e2aa26c0c0e9066905e64ce81cb15661a7c360806f00da015c02a86ed02f22adc3ec881d0f421c743648d811576363e45c8aa89b03118455b806f00d6360454c846f153a181455488b7198e2afc44e88891b1b19443404d8b8476131a6c0c08f011a0224037806d149a18243b5825104ae138c1ba8d808d8b0b74199455b8702095a0bcc6ed12f6072c559869f0bba023c046808900de01b42ad81790f3e1e943638843108e2afc3f088230ece1da455d888b11121b1412681f70dee269c46c89cf10c2361c6c4c3eb151d361e046808b06ae35526c1cd7d15391b1655d897b0ab61a7c2ee835110c2273c46c89a70dea1b146bec6511549330654882e515291fbe05e83048d8b2a6424d8aa1092218f42ee8a9d1afa16542b785db024a187a2adc1cb0bba0234044871b0e3e1c84362825715762a641c0860f0c1218545478a9d15422a1c0d9c0c1198105e6376899d03962acc34f808d0116022436484611b062a642378a9d1b0e2aec0bc8351049a06cc2208aa9082a13164578ac283670d440368a4d152208ac1ab835d03822a3c2ad8a8682f32acc34f81cb08c2360c54c846f153a361c55d84650bba02340448861139e236449f89a702f209340fb86f70df61f843f687f10fde126c5618aa10c0e2a1c44f83f70366105454841798bba2acc34f81cb08c2360c54c846f153a361c55d886113b2235448089cf11b2269c49f846502f21f843f687f10fde2b0c26286fb09362a843038a87113e0fdc6c581b3949227fc03f8331066e06cc17380e517e513163f7836f152213141fb8379070a2a3c54382dd1b120cca262c7ed1afe2b0a0bcc5dd0dea1bdc24d84c509322a843038a8702f2362e1b78a9082f336240bc8379151d362652489ff00fe03840728c4282f30b7452489ff00fe0ccc08d811902f202d46214d87811e023404486050c261d9c5508a87108a094412b849b0fc207dc1a8837507021be45488a8f1b0b26b416e80e911a6251419a4d838dda1774047808d011201bc0368a4d0ed2211412884e304ae1f840fb849106a21be44d388d9139e218455d83750c1236061158019097d35fe3f0889e9947023c0468ca29afb126c5508d7b8ce62a926bcc801108535de34f8861139e274446c88cf138224d44ce8855060a0c0c2ba85730b26030c0e881d9000e1b2445d87a7117a35d646d80509ae70d444304d71811e023438d87311aa535be45a8aba9adb103c21f4d6b916e2ada6b4c5dd0c1218545508a871acf15c46b2c0c10b2d358e45a8aa89ac31d5c1b28a8a9abf1cdc6aec46f0d91356e248846109c5303e45e8c0e9ab30fdc1e2843e9aaf126c2de4d559a6e2a426a0cd4113b1354e4238ab69aa31c6c0468aad19ca351e3988ab69a8333ac2cb4d3f95222b0c69bc415088134d606083049a6721841a884429a63138c54c4d2f88de1b24694ccdf0b2933a62c18ce888b7217422d8d0f0c4e2222692c53f0d95348e227851f091934862be863499db347c67987cd19d9347e446888b0cb6353268ec30706120d440264d1b8152040a68cc21b04a933ce1f78cf29a2f14a429286e29a27201410f87129a230dbc1a34d0f98b61412685c89d11421064635494b896a252a683c52b090d34162c284b31a021c442ed88051006040403e4d01803212cc3888715100a089267ecb570c122df267ac52b091928b65168cf515d61cd45ac4cf58e821ccc57a4cef96fe1c745c049899312294457d8aeb00fa1c9c40a8af6931333bc3a0872f14f226245dc4cef94ba2d7c03e8729102a2d6a673c039007a176c5324ce580aa015c04787dd108d33265b2873b176928b65168bae9867308c3e887d31865331e55b8cb391622b0a658ccad0e36325c046808f1532211c39d87c7155932b638d802b005a286c397873b146628bc64ec6ad0dcd325e61187cf0f9a30ce50c8065184f0fbc4464c239112222c1f68a18982f0d7c01f811c946b2e2c3028b78945b2d7c39d8afa944328845ad873b15ed2886390872315d528762c1863b0c62176c053865702a1286632b8c26942315342a08844941b201c2b38844941310544504a0587d60c724fec4ab0e2127d642b85ae9313205403e4973989a21824b2c74f0e25257e0b5852f1a61255e4df89649297200c38849278f3e1b8a490c22106952416248871891ff0a6403248f58d3607dc38948ef9302)))) (q (q (ReplayFast.packedGroup 6 0x2fc480879f0f422adc42388890e9a169406e80d90622005400b80a51b731afc42e4cd18a0e18e2480c10d078a02fc2da80b3009a2acc34f86c10bba015c02a89010e361b2c4cd89a111b2234c4c289a71272334454c86190b4a36e4558874d0fb222226dcc71b09361bec37a81f70fc21fb43f18ac3156e22743b38663151616f42e1820310a6037c5488309193e2a3a668c8630e3601b452680531406183c3b587650ea6037406c8a8b156e2ac41888015013e1f8c37b822704060d2c548490180a6280c480804d15661a7c5f786cb1342234c49c8cd110cd36de24d8d338fda1bd2668c3c501660d4418b830b151d2fbe39d8721151633dc55849019532183c06e831710cd02fe0598ab30d82177402b8055157e1f7443987a5155202fc54e85a5011e0234045805700aa22dc4558ab715862a94421884710c61104207889b17aa348205fc5710c82165c5f78884809b02fc55d804d070e0df454581d7151d013605f8abb19a202fc55d88671566072c34f804d119e26a405f8abb12022a2c0eb8a8f0d820234045805700aa110c22083eb157e1f74699874d1b47278455b4d7181d22a1a6a9c0e91a7f0b941994d339516013446789a915661a7c047808d00de01b455889e1156e210c3f088230dee10541018a9093c322dc5544901811a0224126825703ee1c6c3b38755156e3044558450986da0bac18d40bf8bba013446789411352274405f415789361bea05fc1cb156602fc0ab8a8b0d3e023404580890a120d441bc836f10c22a3c548871b0e3e1cc416e825115622adc0fb8ca306622b0c46dc3f707fa10fc1ed8a948a1302340458089049a095c0fb871b10c2110c1f58a8f06ae361c5488ac304362ac40bcc7ed0ded055e046808b03ae1ce454783eb1a6503161b38442817f072c559869f0d82015c02a8abf0fba02fc5458d71011e0234044886106a222cc1268257156e07dc3a8884315621f8437b40bf811a022c39c886106a20d6c4538d3e809b2acc34f899d138627840bc8a8b03ae2a3c0268abb0e7202fc46d80c5078a0c5c1b383eb07aa2a4455f8a9510e61e946d086c9110a15bc6db40c582f22a2c46d81d7151e03141bd8a86818b013455d85dd0a1205e4545873911b60d4443089d911aa24044e788d9127e02fc2c781d7151e073c4e181cb15661a7c52489ff1b460c8416d82eb1b3e2a442bb857901d20cd40038d53045e22ec08d88bd02ae03126d4c4650926132a6d1c1791516075c54788db0a12013455d85dd0e720d4443089cf11b224fc4ec88d5120202cc6a980e906ce2a426c4c577181d354e1a885dd011a022c08c822f06ce2a4419b83f7087d236e05f804d157614242da817915161ce40eb8a8f039617746a98a8706ca21844e789d911b2235449f890111b60c6c19182db05d602cc54880e9066a08bc08c48db82f22a2c0268abb11b636b26b9c79f1111354e045808900d62934069831f02620bc4175810a91b7075c6c440bf809a2aec284817915161ce40eb8a8f039e07544e1899d12f62acc54e87a7017e2aa22d0c639154902fe34f8a9d0ae2367c2da81cb0bba186c05f859701660dec18f40bf8d3e15c46cf85dd149227fc03f86410c862afc02888db117a22ec6a985a1063611a41f08007152a0ba405f4d53825a0dac1908da3152114260bc8a8b03ae2a3c5508da906f6013455d8dad039605e454581d7009a2a846d48509157601bc02b80531406354c06c8017014a02842838aa9154a18ec33984c49aa72acc4ce804d157605e454587390396075c0ea81cf154236a42848a9d150e2a3c4bd85dd1b6635cc2308d530c7a23026d9c583154935ce02681791516072c0eb8aa11b52142454788c10bba05e454581d7151e013455d87391b5235cc55981cb0d3e01bc0358a4d00ae014c32e8db30c46141c22a83eb06420bac68d85da8a132a845458abb0e722a3c559869f0bba01bc02b857b155235cc45a8abf07d622342d186510b4a14246d94db78c7a11842d84db39516273c46c89a71b6636d61f583209b672934501885905de0bc4175801b1522117c24884b3156236c610186fa9b53013455d8da91b5b358c55f4da982f22a2c0268abb0e72075c54781cf03aa26744bd81cb0bba2acc52489ff00fe36a4543860b0c0e2a6454e8aa908de1e9c6d680b30b3616643218daf8ae615d46034dad87d60c8a6d4c1791516075c54781cb1b520fac19185a5111936a608681d7151e072c1f58da89b570bbc178801a8f4f1a7c3d384710d9136a60298a0306360c8c17880d89aa71a7c364859b0b2a1e9c6d4404d82f22a2c0eb8a8f039e07544e1899d12f6072c559869f0bba01341be8d5315421824306860515322a1c54e873b0d921e7c3d287a7157e222431e859b0b2a36a62b980b69aa7177455985a1153a183c54c873b1aa5369e3a688669b4b24fc4f688fa9aa72acc34f86c919831e7c3d28abf1afa22222d0c69f0ae2367c2cc80b3063d0246047808d0f3e1e846a9404d82f22a2c0eb8a8f039e07544e1897b03962acc34f85dd149227fc03f80531406365c550804d1532183c30a8a9d15522a1c23884690ae202dc2cb86410c862afc02888db117a22ec003809101b2367c18f832106da0f845488a9505ce02fe43d8854816f29244ff807f016e02fc603404d9b2e1b1c23081791516075c54781cf03aa) (q (ReplayFast.packedGroup 6 0x2a643078867153a15c419548d395661a7c026859d158621dc33388b1156e024436589a111a624e44cd88d913d6023c046808b108a1f8444c83f710ce0d4460a837d087e214c54783c5060516760268ab30d3e16745618aa911622adc3b28dc315321b2c0bb8db68b3b1674559869f009a2afc3d286cb133623644d38da30eca370454c459d809a2acc34f89190d961e7c3d08889156e1d9454c8c83153a16746c149198bba266c46c89190eca1d3454c8ab11b7615bc2b88a9d1b07366c5524d5b8ae2165248cc0550d82015c3ec88891b0618f44d088d312fe266c46c89c110c602fc559869f0d821774037806d00ae01540298a030b1e15c42ca865d08de2a643a9876b1ad22074547889d1b3e0c7c31081ef0c3f06f442e4403809a2acc34f86c10bba015c02a84030c1e2a74554861f12321d9455b87d90f421b2c4d088d312fe372248ccd5b0c3e100c3078a9d0ae22aa40268ab30d3e1b042ee808f011a022402b805501221b2c4cd89a111b2234c4d3897f1b8a166431e864108c22afc271849111121f64651884515621f8437a461f88061854543804d0e36356c30f86631b9e328c43388a115620d441fb872315160dd41c08a91151e03a448c4dcf8e36356c201861f0cc61854543804d156e1cd438e8a8b1562373454880e910ce22841a8838107ee2a3c48cc2dd060e24641994dcd811a02241ba8d188c3f1c6c6ad84030c1e2a742b88615150e01342ee861f156e328c4338ab106a21c8c545837507022a4454780e905ba0c1c2df8dcb872a24ca30fc5dd0806183c54e8615150e2aa40268ab30d3e1b0402b8055104a1cd438e87d915162ac430f884d10e621ec55f8a95111622241f083c50c7a2a3c6e28cd90611187e2b8861f11b225e46e4cdc50c7a19046ccc889157d356e5548cc708062aa456186670c1e2a742b8804d15661a7c2ee808f011202446cc897912fe23644698985134216f46ad86ce9b3317743078a9d155216d4037806b0d0e15c4047808d011201b402b80531b8a166431e864108c22afc55284e3108a223441184a70a0e18c431b83db17df162c0a8440395322fbc2014cc18ca218c2201ca9919822a942b78ab30bba01342018a9d1b36366455b4d9b8c262a1c54c80bf009a1b042ee8ab300d6015c02a80531406366c3ee86510b622234244844f08a6005c31c885d075e05426cdc69f011e023442388430ece1d343f08a8b156200fc24d86f5134e23644b0899b09961b2c23087a50b62194455f4d99954a2acc2ee804d08062a7455486c100ae015441287d91b31330655985dd009a100c54e86c100ae01545f78cc11b362ada6e3c0e915213306554804d15661a7c60a8cc11586370c365899b11b2269c6db88669b872acc047808d00de01b43cf80910e9a208c4214cc19552305402685dd1566219c3a68ab11b7623644cd8cc1190136ee24d8ab30d3e26144d385bd0dea198c6a8c7e1113930560268ab30d3e1774047808d10c6024442286cb0fc2266c46c8985134e27044f5832b1586328c6df432b90ee199c42a88990b7e0cac480c3731521187e4c289c10b7e215406f80e905b62a4410d860b86ea0d2a201c69f0c1502fe0268ab30d3e177405980bf150e354454e84030c1a18545508a990c1715c4237859912fe234c4d086cf182a320a201caa915762acc02680bf150e354454e80b30c3e2afc096869f0bba100c550860b15321cdc2378c83133a268446788d313a225fc2cd863d120234764608a8e88072aec559804d017e2a1c6a88a9d0166187c55f812d0d3e02340458571115e2b0c2218441081e0fac20a8a95151e2a4416f8da1080634726a8c0b30c3e2afc096869f0bba184c06986110b4a2aec5548a8f15321cdc48089d1119e26746b986ca920321844578d871585187e34f87a50c3e2a7430988ee8c3f187c477cd631575187e2ee8dc30c2a2aa45508a990c8211bc4778dc4817f013436085dd017e240430f8d51157636ec5544dc58ae2165a6e1caa90bba18146cb8a9d0d9e19046dc4dc180ae015436087dd15661a7c047808d19ca210c3a687e11b7f01245584dbb957e023404588b7156e110c4318ce49aa31b04559869f011a022c6a886cb088626741a889728c3f1b0408680bf1b7636fc02b805500a6280c445888d0fb2169406e80d9002a005c05282f10c3e21725f6c85517da218230fc6bf19461d3c30f4dbf80ae01540298a03111622343ec85a501ba036400a8017014a0bc442e89dd0d7d36ee6dd8aa49b6f1c6c3a68db7156136f611087189a63023c044871b0e7634c26ddcab30d3e013408680bf120202cc2ee806f00d6015c0298a03111a18f42d28a9d01b2005c05280a10a0e18ec3438d931576365c3678db999be166a6cac5070c75240605f879f15661e944458abe817f2acc48087a5157e0fac48080bf15760f14059804d0bba2a3c1b1830b126a233c4e88861156630563d08ab70e363052480c0bf15760f14059804d15661a7c4808a8f06c60c2c49c88d313421b2c38d871f0e623654558490187d636b22d0c873110902fe08680b3009a2acc34f85dd00de015c0298a03017e2a843028d97153a037406c8311002a005c05280a10a0e240436789a111a625fc2cd863d0b4124063608ab3011e02343cf87a1156e211c3a68db8817f0f1408686c11566023c04680531406) (ReplayFast.packedGroup 6 0x6c08585370d56128443046ab811a022c044835102620c442214093957621642ef86630c7a29345018a8f01262a4417b801b0a6e23542b0c3511b0d024e547810d157621642ef86630c7a2934501835711aa14dc61080928a6f15c44e789d111b2233c4c2897b18b216f2049ca9515762a3c1ab83250bbe15c4331863d1172235455b89cf0126246446c8ab313821aac6d044478412186c0868a9d1576185c5508aa90bbe198c31e81ad05de0bd45478a9106ae2354049ca91151e130455d85df0ae229244ff807f139e27444e988d9119e23444c2897b132e16fc2de85951b8a024c07784470186001c45d88bd121a25d40d086991172144c29b8560982b2a745508aa90bbe15c431e808b011201ac5268053140630d46aa801505de0bd406d8a8f1522042c0988a87182a18626aac86710b22a842ef85710c7a29345018dcf155a16746e8880b1562358454c84d70c2a137422f8a871aaa006a6e8c85900da015444f879d076609da6e7c71b10b22a84046808b00de293402a8a030e8e1d7c3ac8ab1097a2a6455b849b0abe16f44c288d912c2131c230845f0036110c1788887185130d61c48c349aef015450181bb03d930d654e8aa11552177c5438619186a0df45474c358ae230d46b44d558ae20bc417b8a8f1522305660a8d68989b263422dc999128d04266cf885d0d3601ac03786810c4a2a745508aa90bbe08242b88663011a022c5268a031aee2ac422d86b10d661abc00d8ab302122aec30d877b0882110c20a840f07d62a4454a8a8f1b42361c4e18c4d11a91dee0968125016104265508a9d0ae201ac526805314061dec1c4837d06e6042406e80b08ef7023404584410886219c1fb8415081e0fac3b08a91152a2a3c545820306a60b7c6d083311386278c4a0445b95622a745508aa90bbe0824331863d011a022c5568d61153235543bd8abb0b3a218c22d477b8c7a198c54e8aa11552177c5588aad1ac22a646aa871b041215c4046808b10be186c3bd89190ede0e1422dc4410886226c207888708b51dee5568ab10d36022c0448ab3017e01346e48dcf02620d441c2837106f623545458a91151e273c4e8820305ba236446789a71382267437b88550ef61b2a6e7c08d011601ac52681251a6e042a6e4c015002e1afa6bbc85d0d362a745508aa90bbe15c461786ad18d22acc55680bf0162037c6bb86ff113e10542078a91152a16fc6d08dc3930e278c4e14d77955a2acc54e8aa11552177c52489ff00fe015c02a8ca3156e1f6444583c507d60f6c5478a9505be21ec6e08abb0c361cc40928d871aed3706201886701820e24543459d8e3616726c1c203151535862b8849b08de16f461585949aab023c0448d5508b2114c2714d55811e02240378a4d00ae280c25f848d09c5352638d871d0e46219c55b8a8b12320e2c1c08403150e03045474c69949a280c35b8c688e871ab442e473f908a211c40087c715621c7c55644a18e36023c046808b07d6110c21f837911362a2c422873e84132a7455084a11576178c10485710cc618f4037806b00ae014c55486870cc21d0c5438cd511aa273c4e888d9119e26144bd8d9b1b8a2a440608d49151d3356046808b06a20d746aa48d5811e023404588610e3622e455b8845108e226c443843e8e87178c2b8808f0116022409b8133070a0d440598a8b1b8a25e44bd88d9119e26144e885bd10c2124438d87431b051286434820915422a74331863d011602240298a0306a20df45478cd5150e04cc1bb838b0166036c5488a8b002e0b744328a9d1542023c044806f149a015c50184a1155a12340eb8307127623544c08dc50bc22a643a984bf09c112862b8875f0e8e2a6455885e1093612846e24cd586fa2a3c2b885e50182371461ac97911b226146cd890086ff1c6c248808f0112126c54c875f09c22ab423081d719a9082606f8a9d154215c4331863d011e022c0448209151e0dfc55d85e30b7e370c4c280b3018223645438979139e04e42ca835108c2218438d84e915321d0c1c28a8a86ff2a7431e866304122a3c06f8aa10ae20dfc54385e5018230d21bfc08b0112014c501837f01ea0ddc06d813886ff022c044806b149a042c04f838902710826045808900d629346e4837f15760824084838302710dfe06f8aa10ae2023c045808900d629342f185bf130a23644bc89cf0b2a11846b0810902720d441bf8dd09ac3118455085e31b9e0bc400b80f5150e374c6b08a9908de2ab418f81e915160d946e04d61811e02240378a4d09d2138438d84bf1ac221826e9c08f01120d441b48dd190c22a2c38d874309d22a626e7c08b011201ac526810502160dac09c4dc981be2a840358a4d0166027c08582091576178c6e1c571186937063a188609b3f1884552473f8e7e2ada6cdc0e90b7d360e2738a98814b014c50180a501b530564bc80e911b226142df49eb9b960c1222dc88900de01b402a89eb04ee07140e3845b0f2927ae03780570f321e5c311845d0a092466047808d0ff61edc42148d395661a7c026859d01221b2c4cd88d91382269c19584030d82023c046808900ae280c651884515621f8437a849109362a64307861509c62a74543848d08a215c40608453151e367c42e432b95522b0c559859d009a1a7c2ee808f011a22c455b80910d96266c46c8985138227ac42288d30fc2))) (q (q (ReplayFast.packedGroup 6 0x2a847128abb1cc60d04554445b88b6259a732c1d719150d062c185d30baa01ac526806f10d221941a08cc719421d9425c83730712005c081434190d2160c2ea806b149a01bc02b88a1113a0d041c484290206346c4458e5b0f062172731caa11c4a2aec5528583003e01ac526806f00ae2afc73185d5155222dc4558ab71586227469f88690ff60e2472d81029cc7389455d8aa100a6015c30286609baf1a743918dd69cab01b402a8a03149a3952730c6a50fda3502712caa118be364a4a4c95d1291375642e87950f2e140c0e28e248e032a942c1801f00da01545018a4d00de015c259870110ba3084727863b0a0e1edc3fc8797038a09da380c7010e16375262fcd8f156e2a942c1801f1b5a194439f8cfb15522a7444e8ab10bea024c62f4e5f88ba141a62fc89d0fc2228420a8a910d5621844eb89cf137e27b44d6893f0dea317c24880df0bb539765018a4d0036333c6294e5b802e029c6ca4e2f8e3e1cac5568a990c0638ba72cc8b5157d1e4e3c983c29caf2164552806d00aa280c52683f71ca62b0c1fe8a9507b60ef41dd814f1cab071c60582789ca70fdc728c01f1141393e03580531c9b02b40a84e4b8fc61bd2667ca03149a333a724c5830bb603fc17982f5143a140c00d4e4780da01bc42e834506861c64450881e9c8b202c44e4e4385d62172720c69d0f56357271fc46f0b3538f65018a4d1b56217262fc8a10d560fdc2078c5e9c7716f437a8e39988a262a71bc08f0112293403784e709d211d425f4e2b811e02343f087ed10861edc55948cf811e0234036806f1baa233c42349018e361d9c71548db811a022c1fb88db1202110271ac08f011a1f844218dd30f6e2ac43f68ab291b7023404588da9c67037c0998a869c63080c01f823c9c5f1c6c3958e2e87371d7c1cd4e2f87362a62716c0b306a204e21cdc08f01120e6a715cd830ded38a62f38e278936157c2634e25984209da711c88b10d210a44504e2180da01bc3de8ca71039387e036806f0d5e1ab440e4e1d8f8e386e047808d1c331d644234e178af6174a70ac6ad03d21d2c3734cd79302335c182497392e625ea709c80110162adc559804d0e6638463d08d869c1f31341994e0d86aa382264ac08d01160df464a4e0b802a00642c64e0981d2030416e8dc50666381e60089789b0f1a7c36546db80aa015c2e08337066612440fb82db05ba0b945478a9507c2222c19087d90dbe1b6c38a4d538666312c19846ab86a2361c3558a8e91d323a403445fb8a6e023404585fb10c22a3c4e783eb13da10fc49f8d529b7f1f8440080931b7d354e1fb8415081e2a446a98a949c0b126c2e04e038e8a1b8a29bc35d06c62a4429b8a8e9c03218c2204dff81d22a8239fc08f011a1c6c39f4dfd8fc2210a6fdc06b149a0d0c68d4df9802e053c6ca4df789c22a626fac7a10d95379642d8503181a0ee431d4d8d811602241c186131bd535c61a883891ae20cca69fc08d011610541b9844098bf34fc54a49a795661fec421401f9b1a2afc00f88ee812720043fd8ab10d4a2aca00fcd8d157e3794049863d011e023404589a710d2219c309871b150e2aa445b8ab70882110c3b3874d0eb2226c2078415078a2a2c5588aad10862a54548835904061a743cf887505ca007a4d3cde51b1a2afc049863d011e0234045835118be183c4318a99155222dc55b8373070e0df4423884515222a2c547879f113620043fd82dd087e2ac455983c50e5e080c43986a5003f221400f89a69b1b37d4049806f00d6363262fc8650e360d446f28aa9116e2adc1b9838709920e243a687650eb22a445458a8f150e2ac454c8aad05ba080c01f869d03ae317c11e4df59af637965618de51be72afc6f8c8ab155136c634e8db09bdf20843ca4ded85da0ef26f5c0d3027137a62048a949bcf022c04480fb06ee04da6f2c09300de01ac32886849bc726746404d37811a022c69b4de18fc6377e35286f49bb70fdc1984c5f98be269a6bfc0b31bb5269e49f89a706621bdc1fb8d7e9bbb03341904ddb88c216ba6eccdc910b932ce0eb8c808d1f1a3c49f409380ae014c0498cb30ce61972659c4a101262a74047808d00ae014c5618aa90cba32cc55b88d10f6e32c438d88af10862aec3fc87650ece1d64558888b15322a2c55683c507b60fac34e8a95151e0b7c46a835106be21a43068a869baf075c366478f8f1e0f0a658c7b7011e023442348d1958618f4047808d115e2aec6eb886710ca211c1c386090f3e1f1c5458a99155a32c44684dd78c7a023c046808b00de01b438d87650ece1d343ac8a991516208c55688430f3e221c46884429bab023c04688449ba7023c046874d108932ce6598aa89ba31d1c4104dcf811e02246cfc4ad0ea618242734d5581820c1a6a0c2030ded32ae16e80c115220ddc54347818406215437b8781138531664f88c1593aa250a4e9c9f111b327544d548d583ae0c0c29f8c8291a311bc1be8389151e2a1c0eb80c10bf236e436848cf8f6e208a45ec3f7113117ee2fd80c11a82218245dc6b50f291aae046808b06a2325229bc08d011632aa250c05700a61982049c06f00d6024c3434447914e2aea049c05700a6024c33042099576042645c8ab6812701ac03786810c462a745508aa90bbe08246cf86630c7a2934501810910b2305455d86170c36111c04982eb05e2) (ReplayFast.packedGroup 6 0x22403580531406015c4578ac30bf62a1c250837f1816123469180170b1218ec0a8840f07b610fa1bfc37f01be1702250c987130a278c4f6897b139e165c716886086ff1a740458089026604dc059837106f60e145488a8f1cca2a2a1a2c41d069d044e4678ab702262ac461a894306822a9425086511552007c31e8345192a2a3a1a2caad0e3a1a7454e85710bbe022c044806b00a6280c02b837f158622841a2898118161bd44d489ad13c626fc4bd898b0b2e170405980c11c6526062468d23002e114c2c4863b10ba23361da815086ff1c7434e85710bbe023c04486670fce358454c8e3b0922302c27384610ed616545458981119a0dfa634ce390b7930d64678aa9198e250c46784a1003e22747108e229287233c55b8341154a12843288a9d0ae22aa42ef81131562007c31e894311420d141fb8c951a7e103c5478a91152a0b7c7068a870c2a0e2454c88670abe126c60e8727155a1d84545820306a61bf4616cc470661307638e846f098e32bc2ca49439552331c467caa50942194454e811315620d0470e8aad119e24644a189ab9a92234a467caa50942194454e8e1d155a0d0455485df02262ac431e8ac3119e199c3b28d611531250e55284a10ca22a7470e8aad068215c455485df02262ac431e88650e361d9454c846f185a36ea250c34102262ac400f863d157e128455488d1156e22ac561889d0126228469f882b0fc20fdc2078a91152a250c4328c1d188e24024a1c6130c1e2a1c54c8ab310e6023c04689ab155a1d6442388670f3e0df44a18a8f13aa0f2c4f2888493571c84469494386a2250c4d58dbf0e5e2a2c1ba838115222a3c16e8c3a98431d9471b4c1d9a7e228443484c915220fdc54782dd1ae1302e04780890922126c6fb4a1d8e3a1b224b3cd7710b91e261e28884868b1f843f3889d1585044e1a2801f1c8a0d140898aa90f1232c466344d1940629346d5411382262aa43c483450d6a2a941a0801f00a6015c55f86610afa21742688cc50d6a16d4526806f096e1c443fc8d6a89a31ad402a80570a0618ec72783b91bca31c43ef4113868a1e240898aa90d6a2a9403680551406293450e8abf0f7a1b944b386b50e2613446ea4a1d868a1e246d18113811e02343fc81128737183c1cd497d93aa25f24cfc3b910b91e263a68345003e399c554434586822a9431e8ab3068a1c6c3a3874d0ea62ab455b8a990d3e1e84468865115522a742f385711a5d1c0666f86c8868b0d14432459d85e62172268c1b718390d161a08aa5068a1ab455684d10b3a19443808a9c8b3b13441a286ad157e023455488b719ca2ada268c3450d5a2ab42ce8340868b0d041a284d10f122adc468c9e1157d1e364ea899e8f13023c0468845100237cc56146db91562afa268c3410b6a2a9431e865115520d142688ca310ce2b0c3338c3489a30d045528651153a0d143808aad10ce0d445018a4d0f120db41c18a9109a21b9c18681e3183a2172268ca87068203a42da8aa50ca2186454e85710bba01b40298a0300de18f423084d108ee16543888e3d12f2207c2c589ed1ca6036449f89850db51e2631e801f06822a943288a9d068a1c04556886706a217742da806d00de2a3c3c48389150e18640608d691302266449d878d0dce134438a8711103e22841fb833f1c122a423c6caa5140629340e5830705b60b7c42e8a95183a18a40dc83c08f130d441a08aa50ca22a742b8863d078a221c37186e508c2072c2ca8981133224ec1858cab06051c0664a8dc1151d0d163a3859d15590d06552801f00d6280c5268aa10b06389455d8e630682183438085db0f12217468d83451c921e3455887150e9a391a3c6caa51cc6194454e8aa11c4a2aec1a0860d150e160c3c4885d149a007c38085db00d6346c1758a8f0182280c7248ab30c7a1a944688aad009a1e32468ca4d140601ac00f8aa51542398c7128abb0b061e2442e87010bb60d043068d1b1c921bb46fd8aa900da01bc70e881d114a331a3c6c609153217746cb87211b721b323c4caa1003e389455d8aa50b061c042ed83410c122a643068a870bba398c3288a9d00d6014c5018a4d00de015c31e869b10b2234455887891cb631a408180d90d6211745568c2114391e2600f8aa51542160c7318e2515761c042ed88d11562216434d80df0682182454c860d150e17743288a9d1406293431e8c0b0d5e03fc053809f155a2a4431d8d970e42395c3c687891ca2320c0e58e5d151e0b7406083550666381c2cd4e5d803e389455d83411552023c046831f10c6211c44e8cc69ca3266c4d089ed137e24fc4bf859b0b2a03044298a8f06660d445024c698b06176c4688ab110b21a6c3048a990c1a2a1c2ee8a9d00d6014c5018a4d00de015c72d85070206036450e8e5d155a30866cb8721009a1b344d089bf12fe166c0608a8f06da0f8418e48d180de015c63486b51cb51c065508e2515760d043048a990bba398c5548a4d00de1244468869b08b212e438086b50d5a2adc5598aad0abe365c39987a1098e34ec36448d19cc62a945508583003e01b45018a4d00de2174734863b1c9e0ed41dc8c211ca212cc468879d181a1edc41048d195422a947318651153a2aa44688cc69cd3007c5508e631c4a2aec1a0860915522934037805708aa141c25c87011ccf391466349679016331a1a0c01f154a)) (q (ReplayFast.packedGroup 6 0x231a461c9cd118523b64ea88ec92bb278c4e1494d93c62532475c9ed11d502764ae809c92a325744a8490392ba240a4b8c9991319146e4df851a90ab272c42a48f193922152476c9c510a923ae4e0885491c3271c42a451b92e2146a04ec8f1013901a6476806891bf23ac034405191be0142465c8e100a1001e4658006918f231c00348c39186001a63bc6bd18ed000e3f3800291ab1cec46a49438d3a250a697c7211a5d34160098d049a03004c6804c4b8062312a621c0331885257e045895e815f02b40574e5b8b16396a720c7271c8137e62c58df89a1700f46854c218c1e3082672c08d19c939c61c58e709c930bd47244e73871639ca704c3711c1132ce3918cb29a271ae46894c79807a31e2164c085059131c635a8c708343020c0d041a38106068a0edc02303b531ce35c8c728ac7021c2b14c6f90e631ba436c75f10d93abe1be82469cd30de47344dbb811e36ea6f3c60d1bcd25b601e896c9a0f00b46834dcd8eaa373267ac02d19e9346e01c8d1a897f00f425f44b7807a12da25dc03d097512f601e84bc897300f425c448b805a122a023c037008d15ae047856a8adb023c2b640d78052035a06cc02901b1036e01480da85b3023416c4043806e010a022c037008906ae04581aa98d700f463541038072040a082c0390209041e01c8106845300ec114422580760892085c0390215121e016848681bb00a406e41f5805607d2115c03b0455089e01d8226891b00b42464489805a1222247c02d091d07ce01581f283df00ac0f741f1805607c20f6c02b03d9398e0458e629cef00a473b49818a3e2602691c02d1a453ab63b0886a9d5707740f282789d4714043184e5d8a021e6a497c3db12be110a46ec8dd081e2de472e8387125e2dd272ecea311ba103c5bc8b6b115e39745ba4ea98f6e222a753c5530a8a2112752c83f0a8e211a751c8dd081e3a865bc8e9f9cfe2dca406c5010d6a20343ca4e9d86aa30ea74dc8ab16d53a661c38e56936f26fc4db493793aa24da4dac9e313693a5e0af843c9d2b199c7424e6f83220ef246ece6f16ea24bc46e495f9116257c4464e938f721eec0324e91896a1552472c8e500d123765b58b791cde2dd454e88b9116a2dcc5bb82d707b610ec21f83851cc623741df889f05f20aec3fd888b1d1f0a4413c4ddf8936377a746c0bd07a20c12471c0511326238a745c84f0d9139be7378cd29d13062c2204e6f870e1d9c5b98a1f153a39bc5bb8e87916e2daa742c2dd01d20d5419a8c4d0b853a0e37989869cdf0f6c445888d087610f414b852f02d60192497c8af16d522fe45f800691bb39bc21f42c7858e014446e892e9d032de473fc8b116d539f61ed888a9cf722dc5b94e798ed6219a738c76b1ce139de050816101b539d60e081bf077539ce0208615026d39c630a886a8fd30a341dd46a7840a1a9c37b40038fd21fac0348003080d39be73183bc9cdb09d41dd4e6b894a175a734c1e9048d399e33988a49ccb160c42e4e63830a057c0d54e5d8ece219a72bc76110cd394e4548b769bb31dac436c60910d9306e24086e291af037c1a647d787860eec0b18c1a8f971f2c46b47d58faa018c3eb40af815e3762728c21b068d393e17283fd07413926110834e9c8f018402f87d89c6715f4328888d1a4238c6318829d02c6316c0324e2d8326065c63e4e2581d217bc2e04e238cb619640324e218bbe356a706c31f063605b406c4e09882603dc1a44c7b98f6370e01686e69b7714a42b54d2f8d3a34ba4cec99d1b85339e3b389169387270c42a499d9bee26742da86730b06228444e882b19ce202403e818f032618d431d85db0caa36ea11bc03b046d37ee4048c629bef19ec6284df388de2d526e1c99d1bc6370c4508c51083236e26f1c8091bab105c44f4dc38cfa19ec6dc4dc1805200b42d74dbf8c12349a6ddc4550a0d36e6534807c9b571d643754da1884a22826b4c76719a5352616f82dd163d34de2bd86050b5926862938842933b16d4046808f0682387448c8889111a2ab43cf83c51a6e2a544ce8dd3108a2ac438d87671516325454782df1a7e32c41a98a90933b1e7c559869f100220bc558886710ca0d4430686091b2e01345438a990e421b3c4ce89a113c626fc48f89390bf62a3c1c0836d151638c45484d378b6a0d046304cb9884a19f44504cb183ae26146594caf94fa01f2655c1930bb530d634e869f176d302e0b1863893b736846e18d9a935b32e411e48e593b623924c2c53f06052606227850692f72e5c3078b5492871bd40bb86c8927f00a40b68d4c926b21546e185bc91f315f45cc4447805200b42d8437f81222afc0898abb003e2ac42238ac311660dfa362c801156d111e0488abf0226111a048c1131576007c5548091156222bc45c8ac306ff33ec55b409186822a943288a9d0ae216d40898bd915522aec00f863d06fe186c048861681e301a407888eb137223e2048cabb155a1c7c45788b915862adc35586c51232218426b8ab3009a274404888cf93c6378a362caad0d3a2aec38f86ed011e023404580890d5621844e889cf13c627b44ce897b126a24fc2cb88cf0b2a02cc23084e30ede0e142218441026234dc1f583f701be2a443628a8e919f246402686cb0f3e222c1e283eb07b62a3c54a85fb85be0c0a250c59519be1b321bfcaad0e3e2a742b8808d0116) (ReplayFast.packedGroup 6 0x1f945d04fa78ae615d445f4693927634ac675893912ae30fc06085f7007e11bc7d38c170d26133a7dcc6ad1e7612cc63d446791ca2fc447488c31aea3dc42334fb7837e09da7dacf9517fe308a7ccc6151f313ece2b88b8a9f63335c6e2422f92ba258c4d484cd045e1bea7d7c8eb13361b2a7d6c60d1e613eae1cb8a3718660d044464fa9810202141204fa788de1cec2ca884f19050ab615382ad0471119e2b984670b29379e5488a871bce2a827d2c6091e593e867d18fa1155a38d43de8ab70fca2aca7d1ca2f0f7a1f1c51b87e514753e867ca8c33192e2ffc7cfcbaf0fca2eb27cec69f17053e6e1c4837315913e4e44588891f260fb431e893b143233ac004800b001a288c509837310d217743068609140e27240608e3e9f331d7c4324f978c1a281a7cac657184d3e4e4458889078a0fb4089830514323e460608f8f9446082c5034f8d95ae2dfc105c38904153e2e30a8f2c9f1315c42df4f878ae223b27c2c2df0792030c1824f83831610fa7c0c013001e00ea7bfc55d1efb00fc2674f7b8d5a1d143724f7983ae1b427bac3ef19e6316c29686391eea16c2718c88d111238c431a4e3397fe222a605c651111a222414e857d088e38cc60587bd0fa201940b1816d0c7216c47bbc54b1301302e328888d11120a742be84471c66302c0b6806518b618e47bac0a11dc9302e14e857d0ca2111c2d685b10c1e14b42448065089e302a7b9c7f90e213dc6321863f18253d5616f8f548b270c1c42785930d993dbe0e681d31b5d3db629f83069ed733642cd4cdd818233746b24f698e8e32727b3c5730aea303a6b2c5f71ac93d96302886494e32abc53888f29ec7075c6bfcd3904661b346bf83069ec303ec2ea4f5f840207f45f94f5d833610fa7adc6e70dc60a6c0f64f598fca2e5268bcd170ad53d5e07d83489eab0f1c0e983029a1f1ef46878e231111343e3e986af11160a6414786e90f2e1e6c23e854d1a1d3d4e35787bd1112222c371852b1ea305c432e4f4f844a00640db8c7a9e9b3d345b585e116ad3d362ef85e716a13d2e3528f49893638ea7a3c7590dc93d161c4886e9e870d4c61c4f4187fa0cca79fc551096d3cf66cd8b309e771ab43a387109e7315fc23e845e9e6f1ab43714f358e361b2a799c6131e630ddc4344f2f8c263c8a796c75310c93cae78e865b0cb22ffc679888a9b732a946dc4f2992920cc2793c69d0d3e2e444058b929e4b0b7c4ae4f23871221a2790c37710cd3c7e43c8b9a9e3b222444683ef17fd3c6e17a82269e3318fc23885949e2f21e459f4f1597362e343338b7a9e270b94198426784ce1e62788c5af089a175a787c67b0cfa004a786c5450a9e139a3ebc2750fad3c2e06a83e906393c2607485c29e0f2cbc3d28b2a9e0b0d9401f82409e07062c0d54f018f96019424286e89dff0aec15f81c89dfb087c38c4efb9d261e5277cc07b0a963bde3ce8a5d04ed3bd63a787109de721d44398b469de301c403a86809ddf00f401c85d69ddb153c25f4eeb90e62e4a0bcc6a502f13b8e7718ee9978e1e945da4ee78fc61df2772c19102a13b8e5e38ed917693b8605f8aac9dbf30d476ec7a50d913b6e4e589c11db31a7c3644ec39d862f043d28bae9b8700ac6e14ed78abe00fc2664db1976a2c045df8db1166d3b5603b86869da700ac014831e8d071af4177885c8cff1a0c03c867e9da301d403886869d9f21d44388b4e9d9b15fc35d885c909b0654082484b909621342df8eb1989a0cd22f8c5f11d613b2e0ca810a9d931adc3884c1f983e2e82763c2ef10ba06f418d4ec5863a0c8c17781ee808f02240234ec38f461eac5d64ec18012002c17e4eb595a603a459345f19d6a2df42f88ad49d7f1aec35e801a9d7b16bc0b785aa9d770bc42c0885c9d7303fc1a44eb790ea2cfa75ac5e90c022b42759c9e30bd2290a53ec01505e229f2758cba5170e17ac56f4d61961e2c2c2f48b189a2b0bf401c803b0699341603081509a0300ac0148322996300f401d8718950b257437d85bb8b760cd252dc1b914b52a060eb8c8c94fb033453cc31f063a0a640f74a75891216aa539c60f14df1d4c4354a6d83ae0c0a534c50308bd29963078a618ebe21aa52ec79505221e7252dc28d03d9295e0ea8c8094a71c8c6584a518d6e3412527c6b71a0129362f08d609497044c444401b9476006a521ca231499289e50f8a4a93ef284c4fb49ed948627b24f1ca2b13c5275651f89d4939b291c4e649cb946e272a4e4ca1b1391271e50789c6938b281c4e249c39466270a4e0ca2f138126fe50589be9373285c4dc4999944e26624fdc4091a2901f6501807c9327280c4c9498d9402263201bc027006d00be4fc802e92b700744ad4047804e011a021c02700850116013804480fb27ec03e4013802601f2008c01100f9003e007807c803729e400d4a4d94ca006a525ca61003527de52b801a93db2a0400d49e394da006a4eaca7d00352736542801a939729d400d49c994ba006a4e3ca5300352716527801a938729cc00d49c194de006a4dfca51003526e652d801a933329a400d4993949a006a4c6ca4b003501ce039801a80e301c400d403d807a006a01dc03b003500de01b801a805f00bc00d495b93ee006a03ac075003500e601c801a922b256c48a4069932601a2003c993000d237e4dc88de919726e446548c79372))))) (q (q (q (ReplayFast.packedGroup 6 0x184c4e290a114362f5c51785dd119a270c24d87210d3a009c0158cb514263c244c58c450df607dc1018a0b070e094a466d09d10b6216402c800d0012429438884b700f219dc2a488a5119a18ea852c00d001600244008cd0a1432f5c006800b001242843a68cd0a14300340058009212a1dc4850909ca1471bec0738f5ea143426433b86792137378c03e509990b6003402e889d1056228440488070a0e01f40c7863a97af2164016800d0016002401586e7088f1d64668422f9456288c42d800d001600242238a1f17ae27b41179099145e3f8c66850998016002400682eb138e19042ef8571196a1c6c84d89bf03ae426450d846f0942165434e897f146630fc3a68f79213f1eac00d509b801a002c00490958ece33421d3c00d001600243a687670eca270c4df8fd1143508be5118a1310b6111c50f8009001600345eb89ed145619042ef9095078a0e9c507837d10ce426450d822f13ca426c84ec8ab148d08be16d85710c820bb450b88752132286c38d85df10b200b4006800b001200ac44288b70f3e28ec3748ce70e9a28bc4df89c308de126c34e8a4d09421a2c117509b8e3615c4006800b001225f427888d90b2a11bc51787470ec2270c4df849b1aae080c3318d510df94266006800b0012425e3b28cd1916e006a1d3ca2b10b6111c50f8009001600345eb89ed212a284c3208a2305fe0bf41d783a71156291c4508cd10cc60e2484689c499a3284c42d8447143e28ac5118029004e003402e80091142227c3318ecb0aa642345038131034e01f4340881319a142565098641144600a4013800d0016002484789c705fa22ac523840f1142227c3318ecb0aa642345038389026210ec0d382b500f9423e1be8d00a11b177c2b88d9b185635925ebd08d10b6111c0058009001a423c5238a2b196a32f45eb861921231d947d1c8b100352f5e1b9908f05e6216c0058009001a280c02d805900ba42445eb90950c6a26627a5c71b001a002c0048a2f1f461d1c3de89c31e9628da84ac85b0cfe1a1c849c54b0c7142460148027034e03dc098508f90b6111c444908d14120dcc20a8cb5197a227c4178553211e424407b812300fa0ad422050918052009c1a68131057e069c03e508f86e6016c02c8009109a3c0c30c834d08821dac15f82d8a11b2234845c00b00120fac1ed82fca113216c3028dc0a10f3b041f58d00a10b280c006800b001203a4199894712e23e245138c0b1331420e3398998a1030e0c1f5907f9a0222340898a189b0f07646c3507d8f821efc032507b81a60c7283cc5c11c721bea83bc49b0e5e00fc37d907584761332839c4570a8612fa838c3f107e60192642c88b11120fc41f98c8491ff222c44486e502e223fa837c95d13521bea835c3e307ca41aa836c94910a941ae71180650a5a2222834cc0b0ca2223444483e307ca14b403250298ae2179481450678ae217940608cd70b3141962f586651e11418e0748ae2a0c326a437b505f82ca0f0282ec5e51acd30c66188940a0b70ef414783c280070b7438e869d1966080c4cd8c8718021bdc19a833102fe000a82ccded07820ae474750418d36215c82086c89f531a7c7d48e10a0af214418150559f521b22829c8750f162d02828caa90022003c4f14c0583a230127b9c6b51ee5413e1b68346830700d46098182848f0dec1234539831a040a0c1c53903062fc2155c33305560cd2826c57709261702825c21b06ea094a171c0b505c60c12681c5ad0b5e05c46814c7f9e1631fa608c6a51821412636f86e10a613bde42c8ef6a08f00440098038a08b1fe438950438bae153c4b6504188c216aa701c4851c0540fe16a843ea07b0b5442142838bc63e22131c1b10506098a81dcceb11e140e62b88aeca06f134c2268488a06b1cd4708502791b213c42f790269c23075c7084cd999b216627d4cc3f11c104463e8811095573ea40eb8aaaa0671abc3de802b005a1ba2818c57b0b5940be352895ca05b11c43d68f78a05733cc4464ff58d5a3fd2814c0c10b31409e24d90258dea213c2de4ff985ea3fe2811c2031e254086227901f8a3e12224fac60f0ebe120c4fa86e6a01f403c263501d90ae16c280dc57b0c0616aa80cc57d0ca216b280bc61514c1405628f8638a0271b94374875f090d34d61af8d34a0232cc456e8b951fae2e12807c39512c140362b885bc94df1854537500b86be10047aa8c12a0133b9431c50078c1e3f7246fc8df0c6140163da86e2a0071ba4800ca5b0f353ffe31f8f6e9ffb162c17b885c9ff70bd4488c6bd10b9237e0c886388343068446f89108447088c38c4ff9843a0d1a7fbc1610142035a601cc031e253fd63a4891a9fe71ef444747ef9ee22fc2200c2df07921fba1ffc40107fe2fc27f8c559092e13327f7c7b314ad3d061728f409fdb14742b54feb951e003c0098011138d05ee3208b68813305ec04c81409fd31a7439186cc9fcf00444df4fe5802227527f1c75919693f8607d81348fe71fcc1314fdf927634ac08c4fdd890616aa7edc5fb1eaa07346034fd988fa16aa7ebc5830c1a3d827eac5750176165a7e9cc4511c13f4634e88d49f9f21a43af86189f9b1ec46034f758ca22224446857d1eea38c27e5c69f16293f2658a87e5162d3f1e31e8fc5878a22327e1c88d11161f4c50c4fc1973e3efe3f68ba09f7b1d6c41f4fbb9746) (q (ReplayFast.packedGroup 6 0x27144339089143e21646e18a2f0bba18241a880c1004a27b450d846f088e05641c38a0a82b3286c16d81d7195a261208ac22f0b6a00340058009022a28bc3b089bf132a1d6400d8747138600944f688590056017484490130f7a28dc3f186a50f3e0cb450d871b143e0b6c50089f9003a3e3c06085f9007e1bc4231846b02b20bcc50b887b1456157c7b68dd712f225fc4c18c6d12ae240c49e877f099a305c805825d093206745f84f6d85b618f444683c5060a24ec6958695182d375e01f85f9018228044fc801d0b2e3f5466c89391276255c6228d2b099a1bdc60b8499033a3d7a66cca0113f200741838f851edd05662fc80c105b628044fc801d1426422c101888d0dee18f44d489af193608cc6958597060a0c1c60b81591edd1bc61968a1b045e422450f85b51f1e17e4060800d0016002408a8a2f0eb2006c3a389c3004a27b442c802b00ba404c3de8a370fc61a943b089bf0e363364509908b0406223437b863d0de226a266cc32d143608bc8448a1f0b6a3e3c2fc80c1001a002c0048115145e1d844df89950eb2006c38d82db140227e400e82f3142e28ac2af8f7d12c6326c11985990b360c1c7c28ffe932b0d7c7c74115865a286c38d80090016003401289ed045e422450f85b505b628044fc801d08de3e3c06085f919b20d541af89f714161d9c3aa8a2b0036270c34e81150c7a190c31f8889111a1e7c1e286c913462694675893d0b320c242ba8573180904562af85f90b3625fc64d8957132a133c08a86991162198c5048a4699b30cb450d822f2112287c2da8f8f0bf20304237871b0012002c006802513da0b6c501805900ba111c4c281d714161d544e1869d0d921e7c444888b0cba422c1928f92930b11bc6418307109e3362441c00d001600243a687671386375c4df46d19f2e21a2223c2db13462694675893d060a3f1c2cd43a78c1a0cf61c58868865b0024005800d004a27b411786090ebe1dac3a98869145e26fc4e181d7065a2694659879f11160dcc845432d86a208bc8448a1f0b6a0b6c1d34025845e422450f85b505b600340058009004a1c6c196833d13921d7c3b587530eca28bc4df89c30036075c3d58c81134a0e9e49e8f91060d0cf61179089143e111c517846f21220cb4012871b0b6a0b6c006800b001221a41d38f8f070e03042fc89bf067a075c4418f6d0da10e9e1179089143e111c517846f065a009438d82db001a002c00483a700361eac84a8755137e075c4c28f78a12b00340058009003608bc8448a1f088e28bc23784c1004a270c3b88e410716268c4e28ceb0182429a223ca2b001a002c0048447004942461968025045e422450f82db001a002c00485dd0c12183450d89c514560304320833d088e28ba19ec00d00160024237859b12fe260c61f893d060e075c50587670eaa006c72089c2865b0cf41964fe18052009c7f050819152006a19ec025045e003400580090c1a2714515835f212a282a012c025045e330c42c8dc3145e08bc8448a1f143611bc8408939127630fc6759091067a282c853886b0bba4292853c22f2112287c006800b00120e2c4e285f9214b166c3208a2a867b21646e18a2f045e422450f8a1b08de00340058009045a075c6568f791fd21b343cf87ab0f4a28cc4278a3b139616643fc85dd0f2e1c4c43582b7067a0892848c22f2112424450f50998d421a8c6035081845e422450f908121230304503908f8c1a3d12840c8591b8628bc16d8027001a002c004802b060e075c505838704ae28ac16b8cd09fbf3f7c1834bd78eb20e9c51749eb89363782129c5710bca03044f58d9a845f4244434909114462f5c5238a2b0012002c006825313da08bc31e85dd21023e8c50f909910b2219c8478765145e428450d509194462f5c52380090016003412989ed045e41fc5158a1f0ae20d4484c863d05b62164006800b00120e244e2909110c6370c51790a506fa271c17e8cdd06ea075c4df50a5801a002c00482ed05e6271c8468a12a12328ac50f85df21322164006800b001221948478a2f214242444e450a1801a002c0048a4d14661d347d1508f943e15c4006805d00561b04809875f1e96286a843c46f03ae1282840c22f0012002c006825320fe27b25ebcbd7045e0024005800d04a627b4847907f00b2017432e86770cf2189403e841f113e0f6c15d83bea0ff19444cc4bd7845e0024005800d04a627b4847885b00b2017483f889f0aa62f5c4058817100201f433c81950cba370430784b72102421c43387070699421e42c833d10c61c52840c85900b6017484590871116218c6e187d897af0024005800d04a627b48478bd71ddb19e44cc4bd794460034004800b138608bc12989ed211e3bb483f889f0aa6285c515909905b600b4013805d00fa1a044048813057e19442b68a37143e21ec35285710bbe2f5c4ae8935130e126c7c489c901be138c2708863069941fe511822f0012002c006825313da423c515909905b6016c1fb8197214201f434084230ca2284c760908b143e420483f85df138a0d4484250a1801a002c004909d8cee266284cc6630cce291c847c8a1081e10545ebcec12116423a129c22f1456288c02c800d00160174004887d0cbe094c3318667148e426466848cd881e2282129ca23145608bc02c805d10fa197c42d86611b82183c00680090016) (ReplayFast.packedGroup 6 0x3b0652388ab1455016e006800b00123b04765805aa1170c7c214832088931124277405b80b6227a842c94906693ea62f590849d97105c20c909d00f93b0602d889c9bfb177c2fb8f8e989303bc2df49f5993a28ca349c6790c61176633c88a089871cd47d442838052009c1c4813080b7016c349822f8832228202dca1300b6202415d84171026205c15a82bf098608bc00680090016270c00d8a13146e1a94141908313a90a0e2b78029001a002c004802b1d3222844df82830406289c6e089f51e5e17743028a1b138a28ac511855f20ed08be51b8c4921160034004800b1386006c013802b0bb208bc3698251137e1e063948780845f3124845800d0012002c4e1801b005a00ac11786ea8bb30034004800b138628dc624908b003600b4006800b001200ac373822f8e3608bc38d86a521361e044ae8a0b13a21d8c43090a51435130e509805b10120aec40b82bf001a204c51b800b0d7e1764624908b0fc2130a624c025001a002c004887310f627b485389b8898728bc00680090016270c00d8a132106130c51f45d9804a16de2b7885c8507003400580090ae23b2a02dca1300b6002c03e88070aa615442a68547102a204411582791d8237f4006800b0012006c4e18283146e1f84012805b00ba422c84887db214e285c43d85b6850700b4013800d0016002438d8727050516de00680090016270c35288a10fc20034005800907ee31245058e9913aa426c42a895d129226a44e883330dea218406f85b70bba17645214c498406426462450a7881e0f6c1dd4db5804a00a40158db4a14b17f4515509b804a0d441ab8a0ea13300941a88353141f3b4c50750918d4a00b4013800d0016002401586eb0e3642444f6888b07b60fac4508a17138e0fdc2158429049a26fc10183530dee311c78950918e360034005800910e622cc117ca3f1d3208ba845c00d00160024172908b081e26e26fec059001237f2760c07d102228dc00588150456003400489c3100e006c2a685530fc2284c02c8a2f1d8228fc8488dfd914237f42078150a12322842078a1705ca21ec261c7a10e3a1a94013802b0f0223b44ae9055141626f44d48cd3070e1bd43b5824d14360b14261882c9d8301f42a98ec11141422e012800d0016002417282dd1372283c844c3d507753b0603e8811100e017402d87d9102a003400586bf145e28dc11580091386006c509840f142e0b9443d90891d8137f62b7800d001600246fe50898e3a0094013802b10ba222c2b7842b08521e041268a0a845f1e044df402580160034004802513aa08bc00d9083917228aa3c0c7e30d4a1e02816c2b505b13e462f18dc49ddb0eb413b4ecba106290a760c8b313d9370e40b807c9a03085c208834c867709cc3cb428389c62722117c22f001a002c0049099148e0a0c404880700fa106477688a0850700340058009113a227c331819707ee0cec760841714260dec03e89c50cf60a0c51144cf993625743618594845f00340058009004a27541178a471d96002c00680091b86289c016802910b63402117c4cf045e40b48448009001a002c403909d113908be004800d001608ba6e1c4cf2132291c6e18ec1113e2284404880710623a2403e4ec1881e10547604dc3a132291c2c78f911b853f3620a8cf09f23016402e888b1112422c84884151412227c404865d0cf201f26e1d09b10b200b401586e9145e42645238f910016002400684cf138e00944ea805b00b227b46e1836106ae282c4fb82d705e610541fa843a9b87370c006800b001200944ea82db140227e4013801d005621844e889d71a7208cc6228303060a075c0e881d90176030c50582d71f2e1da43a8824d1436270c0fb846f0d3a1bec36484951f99426e84c8a470016002400684cf138e0f1444589ed079626e42078dfb113e228421e8807031601f284cc00d001600240128fff93aa22bc5154f97804e00ac7cb4dc3801a002c004802513aa2164013802b0e36370c51787391ffd42560cb8191077d424602c805d18a219dc32e508980fa37ec2118ec0a05b10842128ec09f2300340058009004a27542fa8a2a9a0341fc2d844cf899e291c006800b001200944ea8f911a013ffe5058f9785ae095a7c8c3eb1d97229c4f644cf899e3b2c7b6c67b0cfa426a765c8a1113a2024403841900f9133e006800b0012216c02e84cf1142227440488070ff601f4283818f1bfb18ec4cc44cf9446133c1758a131a0200a401380090cc63b2c3498283140e04c42168dd7913e2656404880700f90a0e006800b001200944ea82db10b600b401480e906ba0ccc4a389710506289c4cc85b10ca227b445a8a2a8d27003400580091dd9133e1758a1305da285c006800b00120fdc1fe8a47045f227c4508809100e3bb403e4025845e009450782ed05d6285c5098995099e0fdc1fe8a47113e228440488070cfa01f2267c9950d26009450782eb14260bb450b822f2112287c006800b0012219c4348dbf19ce1c6c3ac874d0bba183450d89bf145e270c4e28359099d26560128a0f0d263404006800b0012006c1f586f193da22dc5154693804a0df450744cf807e11bc223c69d04063c4c4a089451a72239c4ab8c450d9208fc26786f70f3e0cb616285571bf905660eb8a0113f200748169099190504560eb8693060d0096117811510ca0034004800b0c1a))) (q (q (ReplayFast.packedGroup 6 0x2c004800d0056271c38d846f00b226fc0eb86d100ba268c4d28ceb127a165431e864113da3b2c446405d803a28bc237871b001a002c0048883130a3de400d80c301761ebc0ac4059803a28bc237858f1456002c004800d0056271c02783251406016402e802712aa270c00d869d0abe28dc72086c913da1e7c73e8a1705be222431e865d1f2615c424d8c1c946f0074517846f00160024006802b138e268c4d28ceb073a24f4263849b148628dc4e280c10b36166431e864110a627b47e28304930b075c4c2885119051b4600e8a2f0e76002c004800d0056271c4298571022a1b445214c9d997a013a51bc04f0c1a3f824fac00b13ea3e8203ec55300f9283e2378a018c82356a015c0251da5009e0278027005627e63aa904a918f15c44ae46f18ae21702335c8b300350e96318817d8aa61e5204bc811005b19dc452401d805a0034005800900561bc44ea801d13da22cc51d8c9d001a002c00486f113aa00744f688b3147637f402788a7148e10547cb401d801a002c00486f113aa013c0128a0113f200b400e802b206628dc8418a3b0cd61f1c4df86e90dd63dec4638a0f0d361d6c4e1888b14360f148528e3f1e960f6c1d289c7142e218416f887b13a2275c4e78233129a25746228261060a025c37b86f503ee125424c83471ebe0fdc20a83a1148e05f444c43a5a10628ec2148f9707491bc602783731f523da43789033001a002c004801b009e009451588b1148e282420a889f068e0afc2a9881c8de3003400580091f521bc400d4fa99fc6013a7d3c2bd044d3da6016802b1ed13e8615f82268053013c012802900560db418f462b8c5614127cbc04f004a002c44f88a1132a20240ca8227069d3d2e3f0804f0d5e28dc3f68dc3148d3b2e1e283db0bf6285a71fc04f004a00a40158367063d283e012835106c2283a6fec04f06de1d747cb4dc3882a227a335c7c70cd5359e06089c4993b1d1464e4cd790e640ba656c5e51b35288e3ac8864942709cc1e149f5902a370a4c8c2730f39232e139841f0785125e33684970b79193646589910c99146e3aa886a8553181414142638182179466b8d6680b717e471f404f809e0024005800d1d9627b41ed851b147e223431e8e7d00563abc4e3805b148e284c016802914560aa413189c513ea16bc2bd8dfd144527d61aa8a2b0c7a1e7c16e802500b20034005805d0012287c32e80c113ea290c2c1886910ca21741c3871b0da61a6c4df8a2f03ae349418342a994560f6c446863d1cfa002c004800d00563abc4e382dd004a016402e85dd0552290c7c786050c120d5450f865d143603042c1885d1e96219c1c389bf195a045451787c71f45045606081149e971a6c3cf871b0da628bc23787010b350aa62ee83db111a18f40058009001a00ac75789c71bfa281c1c486130c2a287c1548a1a9bfb0034005800913ea13b26e0c5f7145536963b290809ab304646d2833499b3080c8304bd7840628ce24d8e849417066c1628d5893eb199c846498583ae1cec4c249558ece3e5a495c2250e25242e1128718918f00b4015871b0e5a27d23f9c40501ca0cca335c02d00561d74375451b80b60e92276ca27133200b401484938ca20f4e2be85b0878f0f4c4658954809f016c02783c68793124c5f943a5874a28aa1e3ca470012002c0068ffe874b22bc52342838af63702027ca1300b6291c004800b001a3b2c4f68a2b1b6a271c50b887905ca280c4cc8c0b143e37f4027835506a6281c7c78a0b0cce15c467b8e711386286c24d89351d321a74517404f8012002c0068ecb13da284c02d8a471456280c4cc8c0b143e37f46da89c7142e0b94141804f0182281c7c783890c2a286c15483c510ce2f5c7d142a9911a222c31e88670ae2199c8508f4a8507002c004800d1d9627b46da89c71406302c50f8a1300b6291c5158a1705ca009413189c50506290c2c1886510ba22c451d8bd719421d641e28ea90d7d0a0e50b83fd05ca199c7d442638052009c0048389041604e40d7c135034e042a027ca2b1bfa002c004800d1b6a271c4cc82e5148e013c5038f8f0c2a15c450d81af1282326c11985971f8e0c120d7c571148e28ac33383891bfa002c004800d1b6a271c43c83fd05ca009c01583330662037c0fb8283035e0f1421b8305049a24cc4df8261072a23ac10188b1113216f434d8a3314761f842488bd70e2106be2b886671bfa2234445863d1b8a25e4130839511d622646ab85bd0d363e84519849121421c52027cdfd001600240068db5138e266443c83fd05ca00940278305078a2234445863d0f3e06bc6b28979180223ac199869b01d2399452141af85ca0c141e383071f0a003400580090ae2290c3048a1b035e250464d859b08d611bc66c8a2f1d32282a0d7c5750ae60b9450089f9003a0ccc19880e5035e3e9c7b388c7000e35d4485892b08d6157404c859b12f225fc647851b074a0aa413184ed17e1013e6fe800b001200346da89c7133221e41fe82e5004a28044fc801d127224cc49d89b704c230046478ceb06660cc407280e901c2290c30485831436217434d88eb0ae6013c1e283c707922234445863d0f3e166c235846f00a228bc7d088c31f5606d43bf404f8ae621e450089f9003a0e841cf81b505523e9c463800717e2242c495866b0132226402787f2a12308cc5404ecb80b6) (ReplayFast.packedGroup 6 0x16aa7d5c58b0b1227da7d4c52f02e201927d0c3e311153e5e446888907ca30a27c9ca3f07e622320d2cf8f087a06940324f8f85aa10ea7c0c67d045d375640b8dd49eeb2a44008800f002627da7b6c6b10d6627da7b4c2d7108d3d2e2be90931a413cae54380110026003c4e24f2190b60d1c1a5819302093c76274907309c93c060b680d69df72c1c58b8b0b0e4e126c71d8ef18fc62c52777ceed06620ccc10180e915b13bb65c0902316793b4e26e8d068c571d843aa876710c6044c046808b00da01ac02a805300de015c3ef87d9111a18ac3c28d3f07b61104115889b002a054431b8db88c571d9c02a80570ec21f643aa806d00de227444f8415045600640e086bd037e1e74315885c9da318e46dc4ecb811a022412888630499351e39f8d469d8301b4035806f190b15f46dc400980123212759c00920d13a4e004906a98ff002463f4e4b801241c2720c009208d044600481109c7f002483e4e33801238ca718c0091e5523fe00488fe9a0700246814e23801238c2706c0091f8537f60048fb4984700246114dd780123e026e0c0091ee936d60048f009acf002478e4d0f8012343a3ebc0090fad01ce00480729a9b00247784d1f80123b4268ac0091df501c600480708073002401c4cf38012345203ac00900e900ee004803a99db0024777403d801200f2658c0091961257e004895e925f00244974ce18012388a3e5c0090f9532760048e92992f00247064c338012347a614c0091a9930960048cec980f00246194c05801233ca5ffc009192d28660048a1894af002461440658012019251fc00917fd28ae0048c24943f218445c873f156d0a0e0b88165077d000e1a98002822f2164141401d8012264c00e8ced00350076515801d0c1e045a00ed07f111a216c83f8a1f003a291c2d88a2b132628fc0b683110036035c3098116948f14b42444a3f90b61f3449f8a3b891216c251bc8b9003528ae004801d20fe287c42d89930b5614b42448a3b1a9a2ffc515888c803b28fc004907f10b600744ea90071392285c5218a1f0f7a272c3e3801b1326044442c803b007a17744f1855f146e16c423086dd0e2a270c39386a50936362c7254a3f8012287c4c98111147741fc42d85ad146f05b4446401da0fe287c3e887c7003a006a517c5230a0d28ae14e885b0fb2391c23f85ab0b62184418880d6942f002442d8a16943f41fc4444a1b851e3bb250bc6051ddd281e0b18150910709f414f42ad851a09da027c009055a0fac0398883009e0de416c82971115265645689cc809f002444182ad07d601cc4c988c11116013c14b852f05b201943ec816f03d20c8a441c3eb111a00241f589950886264c4418e33055a006c038888b022214bc3ec829b064606ac09389e3099222e44ea4995855a006c1be8117822e27524aac3eb02d62232441cf95133116360b3843e89db05ac0d543d182ca054a156c0091326325c4cc428390161c6208bc8b913c501f635a8718809f00244c98bff07e61f14027405d863a0c841c081ee809f223450c8998805711c42348c04804f320452b80268053080415686f6804f073c603401d8012264c459902b13d90036004803b00720b6c16e82df13ee0d144dc400b81d2045a004c00b0012003400e8a471ffe00745238027009e00340058009196a1d947d18a2a803b013c006800b0012007401489d521063f3451d4029803a013c01380258ea632d200ec04f005616d4012800d00160024515801d13aa420c0148a3b06e20dbc5048415109a227c1a78809044d0076515804f001a002c004805d003a006c1b983d0803b013c013802b0b6a0074012800d001600243b287fb132a219435f84250c1e217445086790b1901766e1804e804f01f4006800b001213b450d801d145e00340058009004e275439b802b08de15c403e8283009e01741a8886113a2326c2cc8db506e2359c4e3405d801a002c004802713aa28ac014c8af00b9009e00e8a2f08de00ac2b88283009e003400580090052271c0138a0706ee3c8438d8a2b07a228ec441874d1336268c4e18395073a126c6ab868b098d0f46458805d80ba291a013c00b0012003401489c7003a28bc237802b0ae20a0c0608599004e26fc1af83d0804f25fc61f8979190e013c00e8a2f08de00ac006800b0012009c1ba89c310ce1a7424d87210ece1b2437a882700350aa606083d080fb0024005800d13da3b04515804f082a0024005800d13da009445a88b7147e28ec1b98955068e01f41a4402b809e00340058009148628ac51b8a3b005627b445a88ab147e291c1b98415142e375a015c009001a002c5218a37147628ac027802b13aa22bc5238f6d141100ae0058009001a36d44e38a43146e28ec141804f05520dcc50f8dbf196a3e3c4aa8a1b00560d7c4df4a379456013c45c88b1147e291c1b9805c942f013c012841302020d22501c76710dd0a0e027800d001600242ee8283140e280c52183711fc1280e006800b0012280c4ea85b51d65280e1418a070bba3cc402742838506370450f42838bba0a0c2ee800d001600247598c9d147d27d635a880f06751b46405889e87a31cec2378ce113090c2e25c85da82b30f4405e830a80fb227c450819513e901760278025082a282402e8195069101760278025082a28241a3889f057e01f202cc413020900ae515801d145e)) (q (ReplayFast.packedGroup 6 0x35c646d8a9d185b183c79648db95521b6c6168ab100da01ac0378c9511b633dc7f58a8b1bd21d346e98ca110ce1fe41c48d71150e1cec0608a990806429a715c35f1bcd35c60eb8aa906a20dcc1c48a91150e0b7408a8d55153224cc6e78c011ae22a82616cc2d1bd3224c5ea4c2d80de01b40358df1157e32547f588db1c561a74449808d011630b422084431bd20f141ed8a95084e219c43c8325204a1c6c3b28a8b1532075c46a8c8306be266c6f3857111d530b61a88373070e2a44545907105ba1c8c61690ae9c572aa471586daa163139c226848ca15f1a7437b50ad85d6413a855c1b703dd42a64f884f11f11429e6e78aa09c571f9c7158ab6a14b115425c50a38f6e2222850c7550456093284ec6670bd630ec6268f08a13716442cf847d199e2172813d02713e1426641087968c9319242358594a127022c0448053027204dc04f80da9e370d2478d834ca1071d1c433507f8b12217283ec75f153131061b78e50924f162c62046a188c2249a05bc84f0d421a8c05b8598a0e7140c3184be38e962f8a837c797156541a618f809f192d406e22c84be818f031c0984f49a03612fa768c14f0781396e1a085e9155139563d286ca9c6b11bc54c40dd825a037270fc7ab156d37d60fe88c29b6f032430e4d938bda3d22692c6631a4935ee2b88f489af30e0412a4d6d956601346fa4d5d88a61232698c7331ab934963188db899ab053c31c49a7811e02343cf87a5134d317e22984888d9f02340458d6c8b231b3c3578aad1af22afc2c88abb022622243db86b515621e0c35e879f111a0f14046808900da01ac02a806f17aa227c64a8d3f07b610a47f581f3152208ac6a4824d15161b4e1a98a528d9f1b3c3698bd5998e2aa2369c6cf00aa015c6bc8abf0b222aec08988890fb21b4c4338e1f154b2234214889e8e171a0444e46cf9af22afc2c88abb0226222442b8e1d0d9e2b0c385882f10ca3b844d58a9d0c1e1c342d849ab93ba2ac44ce8aa11c3a26ac556470b9af22afc2c88abb0d9e2b0c4ee8ab11c3a26745508aad022622243cf88570d36023c046889d108a198c38d87651532126c3858aa90bce1c342d58a9d0ae211bc2de86c9147734e44c3470d88a6291a385c591157635e455f86cf15862674550808d011e211438d8e1d11a62ab2367cd79157e164455d8e1d155a2acc08988890f3e1a6c047808900ae224c43b8e35154a1adc35c8ca11ba61d342ee8ee1009a1c343858a3b153a12342718a9908de1b3c4cd89a317aa09841ce8a8b1a620cac550860d15522a1c7be868b11b622625eac05519ce07cc7654a3b90ae183c51d4aa59af22afc2c88abb1c6a2acc43b88931c3a2ab408988890f3e223442b869b011e0234036806b00a601bc5588dc9104621143b3876515162a645528aa11b6e26a469c89b519661df454784eb07c205447684aa5878a01b4035806f192a0f6c1058feb152a2a1c39fc2df06be294a2c8cd930b22185e6c78ab68b23217c6bc8abf10ae023c046808b0112015403780571232349455885910d621acc3e38507132622244238c5f0682007c552875b1bf2194472d863b17be2a6430b8bd50266335454345919af22afc04888890f3e22341e289191a4a372472a8aad15622acc39f885910ae1a6c047808900da01ac03786ab1182429c7f58a9510f60b7c5298a8b0b221b243658461009a16ac54e8d5f15321da4274459190ae1a6c4cd89a5187e23ac49e89d7060a0c0c43080b3009a16442d68a9c9a4b35e455f873f1232216434d808f011a01b4035805500de1bb435686b919462004556837f04f21d44421888d15161e7c1e286ab1182429c7f58a9503ae34942fd4d79811e023402a805710fa37c45618d7b0d6a1ab43ee9069157622cc6bc8ab6a0d335ec43e90691b4535ee6d18d7b11dd397e1728fd299ab335434d872b093621844eb89cf188a0e5437a87e1113a227c33184151e122a426bdcdf115862ac434d808d011634fc54890711af62a3c1be84c919ce110c220886715160f541fb871b0eb21d9454a8aad153221d41728e5f150e184c3068a9d154215c424d906e9cbf0b942ee8359007e0cc422389451b2e31140ab8aa09af72ac472f8d7b154141ae220840f07e935ee6df8a9904162a1c43e8d3f152241c417f82dd06aa35ec69f8a910d360234045805500a6227445087e107ee103c19883f5128a110c62283870dee1cbc5454e5f956234fc54890710226215c036806b00de015c2da906b0ae22a746dc8c211e5e2a64543849b0bde3a14331882b1cbe18c2838c08d011207dc1018a8b070e1d9c12a506b9a7e2a4416e869b011a022c83584411142227c1c487fb150e2acc66b90710cc6261c6cd50718bd62aa2835cd3f15220b7417f887d011a022c02a805307ee103c54a83f510ea110c4ae89411ae141a635a86ad20d137a616e82df1bd22a42834c74d19c9418673a8224a09702ac085504789223dca819c08b01120dac09b502f81a616b2815c2d7107d40963b3820c8b77214c2dd501f97d6407a7d3c34b1f4e0d221efc2750f350f761ee83df00c9408e17786b3063e0c6c37286e702da14b414e8064a00f0be417d89f69fff321c1ca8fe10b7a170c3fa884f0aee15e48514fe1990e0e548124fcd87020e0c021417387b2051c0b94fc38c32010c2714d5d8f4235727dac57b0c0a) (ReplayFast.packedGroup 6 0x101c40586c51576373c3a98aa10e2215c439b8a8b1b9a2a4461080e905ba0cd46268d788e6f0cac56184071016164405b8a990d8a2aec3a987110922373c55081d5153a0d7c0eb873705ba34fc54847378ae2030455485f7060e24cc1ca85bd0cc62272362c32b1586101c40581d5155202dc54c810d0d82217c30b868d8e9e042230bc591011e022402b87111236129c30d848d09d1101e0ea8a9d018202dc54c832b15862aa455984031576101c545875719460422201c6c1011e022402b8dcf0ea62a8420190b109d1101e1af8aa903aa2a742fb80b715321ce4627840683ab02dc54c832b15862aa4047808d03aa2aec45c8ca5156d101e0eb869f06562b0c047808d1c221b2c55b879f10021d3c42043a38afe11d40cf42e785ba0cd20eac0b7185a2a620cfc5ab1dc216c205bc1d5157602dc55b819f00d20cac5618d3f1522308467b8a8b007e0b9c67b8a8b06562b0c046808b00da01ac03786d108822acc1be8feb03ae26b470842e786562b0c05b8ab71552103c54a82e71b390dfe4998c011e250b9e1958ac303aa2aec69f8a911842067c03486c10dda0dfc036806b00de325467b8feb151600fc0eb8be91f8907565548109016f0cac56189dd157620040cf8aa90bfe130403486c10b22023c046806d00ae211442187510f3e2a2c1b2803f05ce1c6462783a3044a00640e08861091227444eb8c9b11ce255c11e81d505022a746af846f1efe02da140c32b158601ac03782810af615f438543a3811a023c1958ac3100221143a88a8b10861e7c4ee8abb033e08841d186cb0d92357c0eb8461153a2a3c17582810af615f42c0857f1a9a22721d1c32b1586277455d8aa90d3e2acc48c8e5885cf00fc1b2819f155217fc034849105ce2a441d18ccb09950e8e0cf846f07462a72140c6c10dda0dfc14085aa8747164443089d711ce08f476081d71c862a3a173c491007e0d940cf8aa90bfe01a436086ed06fe21844eb89cf13b2239c4ab83951a5608f426684cb03ae1a34230846f151e2a8454e857b096616ac2688281985e01320cfc32b15861cdc3998abb13ba2ada034c32b158616440fb8617153201a438d87330d8a1c4a034c905152230845548617153217fc0fb8591011e023470987190e26124468887510e9a2a2c55d81fb03fe00fc43089d713b2255c69584cd099615642ae8465012a046c034879f10850256524807f13fe03940708bf280d32aa42ff886113b234ac4e78c0113ae239c4e8894d1a7200fc1958a4900fe27fc0ce819f17e201a460988bf12b2075407082e71e0a1b2c08c8333050a0a0442480950746101a346c0e91e121a3408d4d1195522adc6c18ab71552185c54c855f03ee16441958ac31c261c642488713120a2a4461085ff0d821bb41bf806d00d601bc3aa8a8b007e13344b182331a2222dc3688abf081e325454a8fc51fd5344655b86c100aa015c6884e1386562b0c36086ed06fe015402b880110162adc688c7d9199f2aa445b8d98920b0cac56189051a7e2aea482c617153207dc36086ed06fe0cac561810d15521644036806b00a601bc39b90b71a22241442d82db05d6333c17982f71fd62a5406b81151f8a2a7449c85ad0b6230fc709844d0e3124161958ac3082a185c54c8d11007e42dc39b8aa90bfe07dc2c8834f01be387c47e8963023622e434b8ab7099a20044824e1f9a2201bc036806b03ee0cac5618415068e0d9c7f581d7216e185c54c87370d821bb41bf8d3904663f1454a90b9078a0f6c82b8cf1157e387c36550b986561b3c5614fc583ae2a042fd8fc5157d34460fb86c1011a022402a8a8b1a220bac17a81f306de0932688ca8b03ee0cac56184151a2142de1a8836506c62a2c547841505d6394230bc1f70c2e2a444b2caa90b220cac5618965156e360c859c32b1a7e2b0a30bc61706562b0c2c881f712ca2adc55480e91542373c6c1461786562b0c2c881f712ca2adc554861710a2214c16e8a8f1ada360a6bcc491095a17045504d6d8b220cac5618965156e2aa404780891b9e1d4c55087130e2a17ac4058491156617043d089871a7235e454587351ada1b2423084e89af302340448d7898430d641ae8a8b19ee2aea30bc1f71552308454e85f71bd2185c55d4de9953a16441958ac312ca1b04376837f00aa015c6e7875315421c4c38a85711016124455987d90b821a7c4c3895d10e636626c1c8b91575308630b8c2d1575185e2c8832b1586185c4b2c80112c9236e0dd81f286570cac6c88aba8657308446d8a9d02261b040298057065642ca696c5b30b5a15fc2444633866a34b411e432b91b62a743028aa1155218cc6108a99112633dc545873b0656331c047808d0e9a1fe442246339842236c54e81130d82164402b90b70c66005c2c084890b621b6e051885c8c671b6c76086328db72aa464a86da8c67184c6f4806b020a2ac45508aa90cce2a642f3849b150e224c0378687022601b402a805300ae3fac06b85b10912006422781f31b060dcc68681510c6636e26c1cab100da2a441158e851d96360a74ec2dd1d3942de61086c111b62a74089805300ae42ce53a90b3091215fc85ad0a70b5942ce2d990a79e5e132406b4a75802e160453a4de98226014c02b8d370c0a3ed410584c90912374e00b80d69ae332f410581029843236c54e8893155235c46638dbf1841)))) (q (q (ReplayFast.packedGroup 6 0x21a443381310c1a1854055877102161054368440786562b0c02681131112045c2c8885d00d22a1c045808900d60e2c43488670262183431580ab021610541a34403992a0132188c04d02261e7c29b8d98822f013408984070e1e0c4408b879f111e14dc55f4117880e01340348a87065e101c177806d08061c3c1898561044a2a2c0598069150e01346c68a9d09a20bb41958ac30bba183430a80bf15422a642b8873b08de16644bf8c3f0d921a74558880b022e115477b470f80d22a1c026840707060bc4201808b011201ac09881390c2f1834085440788062a441958ac3009a044c0348a870d8201b4035805500de3fac30b8889111a1e7c1e28f2f07120f6c54e909310ce2a5430a871b153211bc3628a8b11b6101a362c35303ae3de429f85fa8c2f01340348a8706562b0c1c480b68ac301340348a87011a0224036838b2142095a201d0b300990e8e0dc81ee854f18442d6428181660c8a026cabb06562b0c026871b0e62351c153404d95762aa40268e5883ab2aa42ee85f50bd2396c54e8aa101a640c20cfc583125102de046808b00aa014c8358442809b2aec554804d0211025664d8d39080502461098346809b2aa404a8ab106562b0c651874f153217f4046808f1002210c3cf891915661a7c3608091016e274469c86c91abe1b2c2308a9d009a16ac42d8280816f2304036806b00de3fac2b08860812b0cac56189190d820244554859100da01ac03786ed012a17742fa85e90bfa2a745508a990af6210444683a310ba16b44d283c505b61344059893d1fd6158418240958dda0cac561891915661a7c360809100d22a1c0478089012a27444eb89cf1a7231141ca819f1532210454e88890f3e1b243658461009a13842748491016e1da437d8a8b1966080c5478a9101f640ca0cfc32b1586246404a89d11a722acc34f86c1012222243cf86c91abe118454e8ec1033d02561958ac30d562182034c0691562075404a871b0e3a0a9e3468ab6812b0cac5618aa900d22ac430b81d5157e22d455d89a5027e266c6008c870d3a22dc55b868d1a7e1d9c3b28a9115162a641ac9071120200fc37d87e10a7608fc11e8495054e073c04a87368a6f0cac56187ab134e2ada001c7ab0005075630b8c3f13ae01a45588aa903aa2aec300871f0a6e21820eac32b15861b040488889111a07541e2879f0c2e269449e8069156201b4035806f07d60f6c69f8feb152a35242fd8a5303962a2c1c384068c2f01a4558869d0c2e2adc48286c5157e0cac56189a71e6a1a32362c905157e185c55b8aa900da01ac037868d0d8a3fac0eb8a8b0ece35ba362c06915621a744828abf0c2e2adc1958ac3134e1a3438d86c908c21c3c3628aa913b235bc3fd859100d6014c03781131f6a227475d86811dca15f44ac863893b30f543674965893e41924acc5910afa140c71e491b8ff62346207889e8e1f241455f804d0e1e2aa40898d6e8e1f241455f8ab30f4a1b1430b8ab700d22ac434e86c1011e022403788d115320e8c346871b0e1e1b22468c905157e2acc3d286c10d8a01a4558869d00da01ac03788d0920b1b1430b8ab700d22ac434e832b15861b04036806b00de024448c88890f3e210454c88d18e421b242308c85033d21061958ac30d820244444879f12322ac4420804d0c1e2aec38f8c8090832104360809111121e7c558869d011e022443284e91c6e2aec2308e2f0d912106360809106562b0c48c83a311121e7c558869d011e0224037871b19021b24026870f88c23d2427046c58d821c3c0488a9d0c2e2adc1958ac30e1e01a4558869d0d8a2aec38f8919011e02244208a991ae63204364804d08c213a43b48a8b19663472420ca9d0c2e2adc387806915621a743628abb1ae6357a362c32b1586246452589ab0f3e1b14432470f953a185c55b806915621a741958ac3157e23bc4d3868d0d8b1c6c3b28e350d911a361958ac30d82023c04688450ff6339230bc8d100d22ac438e86c10122363c55d888911821e7c0348ab10d3a04341958ac300da01ac0378feb196632043648a8b0396101c34683750c2d1a36360808d0112014c02b82511d961dac54c846f153a34b453a80d68c2f2a44230806915621a742c8808f011201b403781f70456092400c81c110ca21742ee8d970ade2a8425f80e909c641e424d8a98880f0234044886710d218ac12641d580da01ac0378d3f07d62a441aa8fea816f2a842b8849100da01ac0378aa1097e16f422b84551a4901a65548069157602dc54c868d03a9100e745859483ab01a455d81d5016e2a641958ac3021a1b04554861710020422034c841016e2a640ea832b158601a4405840301662acc34f8a9d1b9e2a842b88407151e1b0416d86c5120a1c3c4b28dc71ad924163a98591011e022403680570e2a138c2468019120a0892420c6c5016e2a640ea832b158601a440584030166101c54786c11082259411082eb120b0db453c484180d202dc54c8dcf15421d4c55481d5153a17dc360808f011201b402b8a9101d237a4387822509c60064246406983aa02dc54c8407151e01a41958ac3120a2a446108840920b1d4c1b6886690831d4c2c88711153a373c5508571155217dc54880e91af2263c4a48737913e0fdc19b46c5816e2a642038a8f0ea6245a203caa903aa2a742fb80b7153201a41958ac30b22) (q (ReplayFast.packedGroup 6 0x126c554855f0bce1644036806f08d61ba43cf80bb156620743f186a513d622744d789b111b2227c331839d129226f41fb84151c7613344168a9110a608c411a833088d701345568759156e1b7c0898cce822f22c4554401f95520134556801f0e8a042200fcaa9003e042205dc04d155a1e7c3de80ba81270bcc20e8346803f02ac5508ab109362aa42f3871b009a2ab43ae80e1003e2a446c88ac3012622d464c8abe81272a2c1ad820301c20134556859110c2275c62286e90df6024c52d86a520dd007e0708d911586358c55f8889003e2822055c0ab009a2ab455b87590b6a0d0408b8aa91cb22aea08bc88901c30134556879f0f8e02ea049c7e101261bda055c5b506821c6c0268aad00da01ac0378d8f15761d843a38fb5151611ac7f580e1022e2ac4101806f00da01ac7f582dd064a2aa4412804d155a02ac3cf8069157e1ef4559881d0fc61a9437b8cc7136225246ed889e815701bc036806b1fd62a740268aad0b22015452b86e9002a072c2ad8a87071202aa2adc03f17d2355208bcaa9104a045c548446b955232546ce43438fd61fba152c2eb192e41a400a8fa6822f34fc66340e186a638aa05dc069157d01fe1ed86ce80d3358c55d82a500d20d4443e8aa9115602dc56140699ac62aec03f8a9501c201bc036806b1fd601a454e8aa910fa260c49e88ab158602ec08b8a9115161b3c05b82dd078a0e2469a8a8681c3358c55d806f00da01ac7f580e100d22a74554864110fa16444558ac310ba02dc2b783891aca2a1a05dcaa9009a2ab469f8fe3198d01fe6b18abb00de01b40358feb01c201a454e8aa90c82164443a83cb05be22144f2897d126e305418280b3018202ec2db807e81772a1c554808b011217742f985df026604e454c8aa11bce037c1c58dcf066a2a2c1018ab080ff0b7c1e58305017632340e58f85155219040268aad0b22292403f89ff0b2a1184373875f0ec22a64545864908c63f6a070caa91ade0b6c0348a9d15521904036806b00de038400a801701460bec05482f105ee2a547f58a9110ea0f2c44289e5126e0d0c543844581820d541824343809a2ab42c8808b0112015409881330716218c30a81ed18f5038607082a5809a2ab455488b7156e09463ac8cb681c314dc5548069153a19040268aad0b2201b4035806f1fd635dc1a18a870bee03042ad86e708c23dac2c885371aee01345568a8b06862a1c0348a9d00de01b40358feb0ab61b9c55482db06be03042fb8641149227fc69a82511d1a0f2c1e781cd152a0be41798993044a2a44222846b12f225fc4c18c0111ce240c23b844d15321c5401f8ab102321cbc10180e113c20cc411f8007054a158649882c88ab7013455687591b4511ae0608aa90bee01345568591149201fc4ff8d650b363dbc230846b20fa1b9a1a1c06910fa014c06d808d0116022402a8389026202ac1a182f307ea10e2055c05301b6022c044806b015514de0268e991559094616d80c11aaa0c241aa83cb15220bcc54a4117822e0e1c05b41c180a6045c06d808b011201ac1c580aba126185c0984069809a2ab46b18abb022614dc03480ab1d8216c42d6806d0ec21644046808910ba426c0e0822b070e09520e0c04d155a023404481df0382094229bcd63157601a429b81170b22014c06b85810db514de0268aad08071d842014117809a2ab43b0808d011214da055c069009a2ab455481170156005c23e857f1ade044c7da8406815702ac08b8069009a2ab43a58aa90b2201bc2b084b70ab61c422b0c069009a2ab43a58aa91eca35ba2adc8011ad514de0f4855a880f0134556806f0226101c2d8847d132612dc6394407809a2ab402984070c26169c70a80d6880f0134556874b00a632fc649838b01ad100e309832b871621aa08bc04d155a2aa41cd8d6e80d32aa46b78aa9151601a41958ab1009a2ab41cd8a990e82045a195c04d155a1cb43978abb07362a62034caa900d235ba188c1c1044902962dd8d9a80d32a2c03480a515622aa44f08117956e27744558ac2814b368c0268aad07362a643028aa109360294543808f011a01b4035806f0eb23f8c433884515220d441be87e1040603a47f586fd05ba02fe84289b080d301340348aac815737c456140a5809a2ab4309806993c2288c55b404d862201340348a8706562b0c554806d00d601bc0528abf01563fac05f89dd0d1a1d9c3b28ab115162a6465989a319d6045c2ee86130c1a2a745078aa0822f01340558069150e045c1c49092822f0c44037806d00d602ac7f580a5017e1a34026876715160cac56189dd156232cc4d2893d03ae1d940898069150e1b0402b8f331a5a21a454880b306a2249205fc0a5009a044c360805500ae2adc3ef8cce8157029455f831106562b0c0268069150e2aa46c6832f153a177430686150c822a8454c85711a5e2ac44ee8d6a814b0cac561804d00d22a1c0558919014a363419789ab15390296026832b158602ac4ce8aa113ba2ac448c81170b2221740348a870116022403580a5080e2a2c39188d31e62412c09940a5809a0cac56180ab133a24640898889022e164442e806b00de02fc05288650afa20bc38540ab809a045c2c8885d00d22a1c20180ab1e5e0292055c04d00d22a1c1c4840700aa0cac561804d0226222402b86c10fb2045c2c8885d00d22a1c045808900d6) (ReplayFast.packedGroup 6 0x1484283486d96922d0c5748b4515262c7c52c800290832d0c0eb8ae8903718ec318816502a120663d485d48fdf017c33047eb814e05423d4c01f114216ec44e47a38e421c745af4737803e003c7204731962e3bc4589417b82f62e320e8c57303a23022387cd230c7618c4386c1650a561982385cfd31bc1085e10b83468db70dd41e181bf044d1b666cd8ae08d9f15c42ef893510aa127c24e89491aa51b0621186488d5719ec346c81111391926409889e8c57177c2b8871d093611bc2af900f1aad186e160881c8c2f30c461d4601803e0044009800f13d916ee0c98c6a8b6f075c66e45918082095a29cc04104a914de15f8053803e014a015c35f0055068616e81a086cb1d1c1b244d18ef23b7a262c7a91b0d11ae17b8eb888a3007c0b08064880f206403d881a822b1cec4c2402b8e760452011c02300550f7e0198f5e87371cac6c942538bde41da0d0c35504a5020e04181a086cb3fd47dc43418afe3c4218aca3114e10c4e3e48e02855b179c7f842378aa63be2118c6a51a6507563918fee82271c9c4f541098d3e34c2070c6b91df9031e43c8e4e81771af41ef407d901601f205bc36f1a0102ae3588f38811f0adc7db408d8a924292045c6d90e1902260dc82ac80df029c29c406d803e00440078013138501ae4fe8069803e003c00980111961015600f823680a700446eb404d86ee405a00fc06f00da01ac0298feb003e2a640268aad00aa2aec3af806901122a1c1aa8cb5152102260348351009a2ab400f8a9900aa405c55d406980de01b403580531fd60134556801f1532015455d839b153a1d7c554859101120dcc1c48a91150e0b742fb80c101162afc03486410f3e1b9437181cb08c23dac6aa408b80de01b403580531fd6015455d808906e62a4416e8389150e0134556801f15320e6c54e875f1c3a022c1e2842917aa228443286630c12094c550408b80aa2aec089888c81130134556801f153201540ea8aba80af190466e405580aa2aa4084808f011a08c202ac01f1532013455680b71551014e1898abb003e2a640268aad1552014c0f180b700a9014e029801f15320134556899308ee015c554831315760134556801f016e2a6202bc04d155a164402b86e280a70c4c55d8053062a2a2c1b28a8706b62a441a8808b011203d40634057862602ac55d405586262aec029831515160d6c54882eb06a20134556859100aa015c18d86e507d6038405d87da862b014c1a8801f15320134556808d011207a43b1825686270134556801f1532014c1a881d58ebe219a029c04d155a007c54c8053022f1d7c65b4053809a2ab400f8a9915522aec02980b78eb60422029cabb1552131455d81d5009a2ab400f8a990b22023c046808b0112015402b805309d21b8c07080bb0fb623041f58d7d0c360dec2214053816e014c4608dac80a70134556801f1532120c230805300ae045c33041d5809a2ab400f8a990b22075423b84d11b6621720eac01f15321644047808903a908c6070884683ab13a427185c7094a38f20e0c6411c4102de00f8a99009a2ab455480b715760e6c54e85df0bee2a84543838310d902de554860103aa2a1a03fc2f910b9007e03f801f01c22f5203fc1c100fe007c5ea407f809a386c556401f8382007c2c880b7002e0064228844f10ba34fc089805500ae08c418980e101761f6c460807f05f90c4e0268aad02261644047808d11121e6c55f8ab300d21e8c70c8ab6846301b402a827714361b3a05bc1c1009a2ab474c8a8b1a7e2a44089801f098201b40298057090e3cbc54382310626216c1888d77062a1b7444480b710c616b405190a6862b2aa42ff801f00ae1304243804d155a16440378f650dca2a8425b80e101761c5455b8ab31562157c10186a520ed0c4e00f80570982121c0e08591062621942cf885c8627070469f8a9100de01b4035801f00ae130424382311fd60b740268aad1d322a2c7978a8706b22aa42ff84610b221c6c3ac8747156e2ac42af82031efa25846008335041237fa118c04d155a0df426484d110ce169c370831e841315ec42e41c195522aec4778abf098a2aa42fe801f08c21aac08b80ab1111045e554863d068235f450f8a9d13a2326c71040ab95520384084401f803e01345568aa90b221b8c0708ab71b062aa42c8804d155a007c37180e100aa015c05d87db0dce045c1a08aa100da01bc055881d0a6e331c2c8889d10ca223443385c5062a259a055c1171542007c0558cf70b22013455686e71eb635dc0db871510ba171c43240ab80aa015c2c8804d155a007c37180e10155045e00f84c10b6a045c5588209038208c4432873d0c310706260801f0b6a045c5588591009a2ab437382090626072c036806b00de3fac7ad8dcd15220b742358491096e005c22b8407153a07042b88a8701820d547128dcb060d11ae0268aad0b221c541218e56862716440378019036e12dc38a423180aa015c2c8804d155a1b8c07080bb0fb6044c44686e7046216ac2d8861310ba028c1898f0084132aa42c8804d155a007c37180e1041108c62c8806f0b0215fc25b8993036e1c5208bc6ed003e01345568aa90b2201b402a806f00ae1b8c07080bb156e1f6c40e88b9198e2aec0898aa510cd02ae05d8c950fb5007e00f8abb0e3602ac550804d155a1d6455b876115161d1c55881171586))) (q (q (ReplayFast.packedGroup 6 0x244e17687970f7232741ee89129e6b0634053810a9e631e84788c69f20a93c3e24d8571098e0e744784f0580c2018c1fa4efd8b1241ca0f4c1e906f20c8a77cc2010fe21bda717c0111c5d1c2e352870a8f4f104422041d188de34e464d87a719063f542cd81d10b2927ee50c83ed0cae27ec204814d087610fc1b881aa814b261c4a080a49de315f47a589810c713b86328857d1a6622243de811102c605b47a58639130216c276fcd5b16f537c60328de71be10f361e6888499b71bd466d886085d30ba44754edd90ba0bbc178803c9d97216418f4ec181a6181a75cc6ad0e961c4a759c2bd04493a4e356874915153a2e5708bcb1dae2e9a737c2f500e1396e444888d07de044272cc809113d39560d584409c9f01141264e4b884610940094e418b5e3af406b4bf98eae129c5fc4ce5902a339271fc42501ee0d32718c4b3007938ae7158e309c7b14dc38a4be38d5a2f8a71bcc05112138d607f8e1a9c6722cc5e64e31832e154c1608e2f801e004c4e64e2b8aa6065c16080109c47104c02a82eb06ce104439b834a9c43140c5504e1f896612d4007803c9bd3004c007801114850da617583691bd13876828800f002228da70dc6b90d6e00e270cc29305b1385e2a184b69c2b078c18f4e13863e0c7453c90491bcd18fe17882ef13990f1e8468d5503421904321863f03b20f1a708c71f06ae2182707c571126938362978e0d087e10ec0b5838900ca0a4473183be9c1b14bc14b806502ca0a0c1de82af05f20b643db82789c0b0e1c21d843d05a605ac0324e038f321e540e382769bff106444f439b8fda1a941cd4dfd9bf6227c40387369be3033c18e4de984360d2a6f3c3e907ce01926edcd371f6a05b46ebc52d00c9373e2be8d210c62051c27d80649b9b215c3ce808f94ba023a6e5c5890b16270a6e3c73d065e18543b84dc18c0a385a6d9c87b167d36666198d991b6536d63078d269b67222c4448dad8cb2358a6d1c75310cd367644688891b331f346b14d978e263cfc38a427184e200421f8c6811149078642d81e107e20c826c9c817113d084e11082130ee936461ec83d700c9363e4478d8d87ca0f8c0324d87911a22241f281109b07126c49a42a7854e1aec35e89be854f1e543cd82bb0ffa2b0a0d2c0c9054d007e00f81a49afb007c7d44d79803e3f326bbc01f1f8535be00f8f969adb007c8114009803e00226b5c01f1d65359e00f8e9298ff007c63f4d63803e392a088c01f0221357e00f8e3e9a9b007c7194d47803e38c247fc01f11fd340e00f8d029a7f007c7114d33803e3832605c01f181534c600f8dfc9847007c6114d2d803e3702692c01f1b69347600f8d669a1f007c68747d7803e1f5a68ac01f1a29004600f8010801f007c0074013803e004a688c01f1e1d24be00f892e99c3007c67047cb803e1f2a64ec01f193924fe00f893e94a3007c5284c33803e30ca614c01f1851262600f8988984b007c6124c07803e301a685c01f1a15301600f8c0497ff007c5ff4a19803e286263cc01f18f1010e00f8042808b007c0224c6b803e31aa032c01f00c928fe00f8a3e9457007c51543d187820eec0c783d085131c7c0ec8c8105120c0a680c74f100633962558716999f007c029800f0026004401e87169997007c329864f00c9181e2bd86070b5d331e069816902d641ec42d85ac995f17b47024ca58d3e3952651c6b90d6e275264ac01f1c96222c14d83209927007c0098fe4990b007c33b8679195d313e44f8537069d30c66438c011406214419a4c219652080c5cf4c099bc2311c19943dd803e0f725f6c29d05360c8a5f4c0cf06f63b1226fc01f0ea6138c26f861500852f5600f83e507c60eac0328a1909f618da561c01f00263f9a2ddc01f06961c542dd8712935b15342c1863b033e18c44a9c1650fd515662ac88b3116a2e8a2accba5116e2f2229dc09f02050a160cb8e6e82ff26b47f4415b89321564266402986a6080c391869d03ae1b344cd89a5190e300409f893d215e1bec1988335005208e418183070a7605fc142815b11ca254a55fc2bf04492aee5e988b1174d2ade2f38d569567193c31c4ab197362ab64388b9895532e5c552c8b917292a863cd8795057609da083c10703312a7600f8011001e004c4dc4a958f2a2a543cc4a99803e1fec68a8799113e2a5635e8a91857209da547c01f1f262222545c01f09063f7437186e71d7a14bc14d80649407080c39786fa917f0e1c501413d893617bc08980b99c72170a04ecc13117e02e409e809c950f03fc1a74a7583be3bfa538c0170209292e40b88a48fd706343f54a498e8a1c4a489c147078114e63b48538840b10942118fea83b7080c10281da800f076c003891294471a7c5f64a1f8832105c7f54a1b85ca2fb2507c79f0aae20f24ffc3fd05ca383a4fec3fd05ca0ce24f5c8b7162d260e34e838715ca1cd44c149e191562c724eec60901192406237890093b325744f78898935722dc58749a7916e2c6a4c9c7ed128526161b98346930715c41b98389070e2c0c5638ae5040617946cd8e390ded259e02a889e924b11bc2f085710d3a355c492898692b31a7c76e49318a0612da494c46f0bc215c434e849b0e4224944c389a91aae225437a49259a72326c364887f0b292466237890589362406390894291df15c42f08d2e91b72c141728b0291a7) (ReplayFast.packedGroup 6 0x438e871887910ee2d1a871cb4f10f62f1a867d0cf082e2aea870c57109853f060508fc09de73bcc5a6887b1789435e17290d38ae21e027cbc5890b1601ca719cf971c662f444548bc8a19f0b041598f7f10853f76245848f002e34127bfc4db0a4a123a109c4d3089a122a09bcf7f042604dc86a8fdc9eff084c09b90d500220acc15c82c1219e1acc3708483090a1e5c86989811de23dfc0b1815f111e435c4318442a1bf2d8c5e28bbd17122f2c57090db166943765dc8afb16be2cc456e8bd71709435e86b80109c67229c71950db81d204f286cc5cb096d435e15982c10ad6431286ac197031e3482869c57d002a16b47e08ef0a18f3b0c8638bb2a1a30acc1608842a19f433c35e904aa19f01dc09b857d0032005477881511f8243360309009a172122209bc213003204dc80486b30dc243248668011029a065c31b898109f609d424387970e921d6c41050cd85f20af4865c26f0391432620f84210021402609b82131a4640240cb8fdca18f2f143d08bcaa183215c44783ab0c71402631b814d1fbb102c0084f938eca2aea398cfdd1f2504de00c8015026e215c36a848d1a4601848048630826f084c86087310ebe04da861cecf10f22d32825c2c105721e5a398c2132182136c26984dd003211842468d2320de01847bf8063002a00440a882c10c6e1e5486186390b060384398876b099207d2398c889186a0acc16081cb07ee1c6c825884308221cc2825cecf1f27412c5e947318ede3e4c0ee873117662ed44538bb08e63198c366899b04c2431c44c87311a9223ac8588571115a2e1a863cbd31c662f42862c8430ab1430e20b8010a183006424584870d661b84030851f1eff3dfc837c197031e18da7bfc015002201540a882b90c72216c0e4439b884a108c00842138736084c7bf84dd00f215f400a8f4b0b5a3f060b081509eff0e6c7bf82131f8215f403c807b084e1acc83750bf961e2c744588b16a17b15344214b6197be2d845c385e7174941be17a885c9f8301e41cd821300320054244806102a23d2a61ec8ab1f8230f4837415797162efc0ab8b64a0d73b8c83590bb91562e724f0c9e1161d3dfe109857d0cee3dfa85cc4dd0b5942de3d28fef87961b12109c0191fde1acc370821309e6404c24381378eb63ee206dc135026e059c06d50b38d4a1bda858cb730ae22e12852cb710d4a2dba849cc2115e541f62c185d284273fbc83e821311123f0e3ac8abb9fd22aea109c39b1fde01e403d907d084e1b8435990931f86154c3ca8213090238dc2ac50a19bce0d9c18d509b967a15c459d421385ea0064243821321353f0e03c80150c6e05440b18fc2a1370724031827aa12728ec83ecfef0dc21acc1cd807900320054831815100c2058c447901320ef121c834c75b0ab13fbe1cd807b00f2006400a848d1a46122c03084dd02a2418c2138cbd00323fbc7dc50638cee18da7f7cd231e9228ee5ff907287370be41cd857d18a60e6c2be8fef05f2006423090690eca122428f8f490c3e28ea7e0cfc1186a1e3446c86cd20dd30c65b28b01178e2f4c5da8b8b177e2cdc571849b09a2080c07483591862266a51dc57d0c6219c43a6866301761d9c3b28f4b0756223c1c783f70e36102475790491e5e3f7451d90631f8327c444c88ab1f81418e3c688d920d641ba51dcb8b1476418c59b506b986a41aa837cbad16fe2eac5ac849b046141ae36684d1162a075c57c4a3b96ca2f4c5c58bbf1752126c77185e71476170a834c39b1e960eac4479057881e41ca825c87110ee2f127e6c42f1085363e1bd907a8e132eb43f68baa87373fbc00c839b0eca1d64245439b9fde00646c786b30eb61d14243851f01761c247e686630ce2222417c885d0ade41bc82b9065179e2d8c5c4839b17893f367f78d8f00321d6c243851f0e8a1d7437086b305f201ec31b83b720d51c263ad8677100e3f343844d8f9fde0be400c8461091a348c245806100c61d3c3b4906910ae3d246c7862d209607d40dc83d50781412e17c838f00f6005483b888f048e1024825507785f20ea4835d06b0391363e00c8fef1a463d246c790729e9319dc4038f48a0d318e431883ab0cee41a2839d06f20e341945e788af174d41be5d48bd1116a2f4a835c409045141a617c838f002a223c204904b0c3e091a825d0492096419645388ab1749415e5cf88af1775412e5d488b517a1091e190824701b1264e55d8fe71d862f345dc8bc1175e2e148078992a0932ecc53f8abd177a2bfc59a8b1b00530b74014503397a62e243338ba69f6f3edc5bf5031979a2e143338ba2a0471ae442e500f9772126c5af4ff1845207227f7c40f1fd2222455dcabb179530d661a8bad0d4a2eaa7f4cfe7179a22ac5d14fe791523f9645b8ba8838307045c54fdd90e221cc5e341c1975207045bc4fcd8d660be47324fc5970e199c5d24fc3911e15627dcc8890ab13ede3338b9c9f53241c2ac4f9797962f4c4568bce9f272de45b988ad16e93dfe60c86309ef33de47bf8acf0bd62daa7bfc5df0bca2b527bccb7d16ce17dc5684d8f9ef213cc6c74f798c6e3dbe1d5888e9ed72cc47afc8b716511c2637086b305f20064243851f0a4a18dc2aa83b709761c240e445598ab22f2c5e788b9174d3d26318857d091a122c29284d30aa93cfe1a8835706963dd279ccc430661345603284fb1a29)) (q (ReplayFast.packedGroup 6 0x444489785531ba241ca682d13303d2069436a86e111663bf468284fb2222404c88d4ca987660082438c3dd0641069645990c10afa069444783e307ca0eac80a8064834b44cc86090d5116643cc0d2912903d204dc38d887108ea27344f68da520e521c686a91290cc615f41fb9021225e18e43f085531c560edc009860110e21e6c4e490730d361ad4036889913e22364024910b1bd1069687990c121aa15f445981e9026e01ec160841f08363a8c897902109ba134c0d285ad0a7632a434350f3a18243542be88b303d204dc77e89271a4218c4039807507564084447860122662734454801b0eca43ca899c40f1165430645981e9026e348c8378cd51a0a3a8c897889b0aa6004c89990c10f360ea44475133891601d483987650ea62082897c7950f32215c1db86389d470b045f580729a0b18c431b8857076e1e6a459c8891a0a22cc23e813721aa07a436a904b1d4608dc00789ed225e41cc3ac8fe8a25f22cc86a81e91a0a1b54825813708fa3a8c11b800f11361e5c867905104ee0a2c4218cd09d4715f48258d210c623a8c0a8850100be058c548888f0f2e27b489789cd114e27546e8c7591ba144be75186310a021fec896c01b116e4142459c1e91a0a1b548258137225a065c11b8013001e407c3af875b003622cc44486009167065c00788b31925441e2c19106a25b07a468286d5209604dc77e901f0ebe1d6c85c8ea31112415a751c58b1d46003a85cc18f00e2162c31a505793da19ac4ea501fa222415c2434d05911244bc09b81e91a0a43542be9131225a005c0078f4b0aa63f0485c901ea25b44bc09b81e91a0a4354896857d2266137423a91071a3d44ce810863902a2018402f8c5f154144b6897813703d2341486a857d17fa180409b81e91a0a4354897857d17fa004c00791311136414480f9117212e275288bc013222d407e80f912d091144c62be86310c6a40847e090b8a25f04dc0f48d0521aa15f403d82c104ce2fac80f807309ba134c2d68fc1013e348465484170d0d3416691906f04ce34148318631046e154c6ae912d80c62a52682cd231a0a004c31c848d10ae415e0318aa084cf0b041338a9483d322240f44d29876a21720f4cd2903d2415c3ac912b881e2aea82bd05703d140264939008a253003c2a58cd58b1633520f4c88903d137766f382f11bb931fe175836718fe0c6a893cb4f178e2de45e68b01163a2efc5c58b3705be434a86bd0d7161544965a3909b163e2d1457487811691435e58b8b0516062c545848ae521ae2c4a891c5db0ba61834037512186463f0431c511b8eb638ca0f4c1e91a523f0c88d511f903e01a288dc1e920e544563a28e329f933f2458e51118a3e113c2435009a04e18c20f4cd29026e44542be8483090a3bc48888fc1082e105469486e10daa04dc804885d0cee226c0568069219e0bf46f3832303d23f341be8774a22b105c20a8ef322221b5488d91149ddb2c947768aeea23b2e8c5cf8ba1165243c4579511b9de615bc2c4858b20c63eac4f689cb13720b9488c87590e8e1d8400d806d0f022b0a88ccc93222f22d48285115a2221184804885d0cee226c33982db0026003c300806920a237a44e589c3144e177c32085710d4a444e81d8d5aa18b0acc862511180f22604837500990ba18d431880ad204d34a609b8d290afa43548048ef1029e0eac0a3888f204e18c42058409081e4444839899388c21c6c3438d1f0aa6153c2a2847508f2114c032890b207a264a888c6711c5e004c300910f9156278a885c60519d9409e4c0844f00e940264449009204e2aea884c2eb063d21064208b049a7734ec7be4c59978a2cd458d8b89177a2b843f68e9d18b22262882c49b1285409e8048d2921aa409c8808426a04f40247798d2921aa0fdc230871b220a198c88484dd0b4e442c34385530a8a3f3483987670e9a184c42182d508563b1461e8bc517a62e245de8ae116c61fb48138898987b41ac4f0899b134a321c49e8c3d221b2ed45a78ae316020d7c540510b8c0a41ca884ccbd20e5441e3388013001e33b2882c57d20e61d948108630a207134c87f510185660b0403d90cca1ff113425b50fd978a1fb45de50cda19e210a804cd290afa3bc40c78fc1201219dc20b8013001e43340a850fb96b22cac5d68bab16fe436c56b50cf89b614942b550099a523bc40c78fc10afa18c428f844f201134a64448d29081e433c55d490b8eaa242a87cc00f003543de2f98b7ca1eb27b484089cca19f04dc69490cf20ae103c1c78d2320de3dfc230871b0eca1d9c3a6848b091e011c2c4801300c618e431886710aa607bc3318843086210247578fcd1e6a39dc82481311862439645590e516d543ce4538c92a1e3080c60850cf9a52348c09b82c1083e0acc7cb8639075622447bf8843157534a609b90cf111234a2502c2eb140943b64578ba29fbb2f345d488b917a134a6691906f04261c6c69490ed1fba43be7c99072a1db348c31c86370b12160c2c58d1e9a53348c87584611a0a34a2875c6770c62418e2c4858b00e934a683186390c6e004c00780550c02215c2b785831136289c52190511396270438c85df0c8234a42684d058026003c682848c9fcb2f4c7f28bcca1d343a474d8b76a1d343945a68b6317122ef458d82df21cf126c70750e591562d5c5cf8b9d124a2df2867c889219d) (ReplayFast.packedGroup 6 0x33d209bc13709b602a445089931a532024682c2d11085264e33b86791c551a4e00781508757379c6c78e63087d099e318913100f2260209bc0a919e24084244848b0ee60184292852b15663d243498151001e20241678842815304dc29580a904ce44ac2c4844f08a634146d283ab08fa1d6489b47e793261f9c3f28bb693272ee43f68bc0875702a48958d050b123694229844f026e450c32883ab1a522aea1d5c0a904ce44ac09b9143199616a400c876707ae0eac83e81f106fa0c721d5c1372286332c054826722561624229859d1a0a3694227844d223644042d190cd0ca2194c00c801713260eaa88dc41f223643bc44e85470025450e054912b1a0a16246d28453089e099c09b852b091e1d9489bcd29226e017c7d08660a26f286455d512b826e14ac1338f3f015244dc36a86e12256404a866c57d1b8243342eb5137826e14ac1338f3f01521234895c651225541f6176907c9e7f1d643b2848884cf02a409b826704523cfa694c58921de34a21d5c5890c760edc1d5829f107644da8a0c63b02ca1982682c453089e16243cd904b17d60edc31d81971a09099e09b80a9227a02a4133840f1c6543be20f86770025099e09b90ef04cd44fe136879a84cf099c0548137227b3e8450c4d299a5218ea89bc29f21a220cc2aa801284cf02a4133844f089a3dfc839911b883e10840098677100e1552133c13704ce43be3288f3f9e7e41ca866c6710e6d36960cb8da49f3b3e745bf507d85f207c279fc40f01513b4e5c48b1b166a3a745704e5d8ce641f2438c2ed10e1226e0c9873684cf04dc67a8d070eb602a467a8559045328640f4c3e31a6502a609b852b04ce1b5437081e9209602a4114889b0eb243bc8094a3396822c7c5748b4f160a2ce45a28b3d1596080c33385e7146508a600c8229046e065c0094ca98c461e542a9882092e7168c769489ba23602a60f482670daa412c37081370a56226c11480a9202615f432985a31996217420a84c908323974654489b8c46226c3ca420586360c8c17880d8815304dc0f482290152099c36a904b040a15f42418651199610541d989730eba1562654c2fd1c9a338c007497383d2099c36a87750ff61e543cb8501051643321d9c6d5101a1d2c617880b22060c4438c42298b120eca102c0a917b207a413386d520961b8409b852b0c7a118438d8d070e921d8c3ad91371952216c2c586270f2a204410282290832287c0088972840b1094102839b0a6e25ce39b8de919263cfc4b98a269953412c2958419180e19840b2863b0a0232a289dcc9320a244e645a8600a26f44dc42d862721821e6c3308065051e0e5a89bc85d0d060bc489ac9d5226728dc4f143e590ba1a0c1788070815307a413386d5209604dc2c1885d07660f942d18ccb0baa064c0548e5d00710ece00b850307650f966838ed309a641f20f4c26703d20f946038fc2a25f2c0458e8d3515c5446e1338c0720e50f961338c0707c922ce5e488b117490f9683981e9916607a41f248b3826e099c459865122363f0c88d81371fe622ca88dc1371166332c32885a304ce0f940cb86e10cee433c88d8869082e10a421780111105446e44d903d0ab144663388010a2172ddc2b88b889ba3301c2ac43e5826e0f9400b85891ba143ce06c837b063543060b7817106410f9609b88b307ca4304877c65115753a8e03c8ea2a1830f9409b88b30ca2099c3ac907287cb04dc459865304ce15f436a8da510ba39341f250a1967a03a45654113978a2d8c5c48bbd02262f2a459c2670dc21b5409b8d070eb622ca60cc2eb214122ce60388b292e725cc6ad48b38a56404c2ac43e58c7630644c043a985ca1e02133c13707520f940cb862304ce22cc5f58d058aa6004a459c3a9026e0f943118267032e22cc6658e5d0ca214ac24484db1a0a2aec32881970cee43026aeccd10c0134163b29073113640f2459c52b19ea357400c823700250f9609b83e51166194468290ef1575397613580110d7a3972877c6510eca41ca682c13707520f9445984750ca2341420c8417113a2044862c0112183180484bc00f2259405632885589a0b20ac1d44ca98c02003c88c43e58a560f9424743a9826e0ea42d18d05212e065c80a8ca9026e34141d486511576425c3388197026e14ac81b83a90afa168c2eb87370582433c81e8ccaa12f341409b83a90ca240547c981370a560ea41f2c57d20420f942445015826e0ea46828ff38ca241ca751c07b084d341609b83a90ca214ac68281970cee433c75184170026003c300801120a2425c2444ea38cee226c0cb90c51c57180488b8c849a0b0ea42be81371a0a005c6e8c44f076534161d4857d1b4a04dc66586510ca614ac24484db1a0a37447158753113a153431d80af02a138ae2ac8807207937466d28981001e0eca6d2c079031e260431d4d05858222721d4cc23075132a6343807b197a109a1d4c1370a56123c67a8d23075243ba459cd2319ea16241f2c0170767069431d43a9802e06942c4863b03d3065c33b8417002506960b2818f02a104de09b81e91166069436a904b0752341423e857d21aa0ecc1f2912900ea41cc3ac8747104232a43cb43b38afa0f9444d8797076621721f2c57d1a420ed401043a99fe60f8c1f283a900ca147c3cd4d05834a44cc682875f20e5341668288b303d2069436a904b2266)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x241c230871b1f521234245821300c230f43b28753234243d472e8700a3430f5417683bb03720c82500c64116e11c0651389c31382006c4f689e314861a743d585df0e0228028b8cbb3116a2e7261ec0a5120e41cc7d480a9014a04dc4838cd5187a467c1768f4922e200441379088a33f27548c1c9ed116a278a7d4c0a50dc23abc7d4510198ce0db48c19144a197432c0084fa9814a02a409b8c3d19aa1b843ad848700c2091e17683d5048d20863ca915b104130f67d480a4826f0bb428f8d2307ba1b841dd8ded10e2053c228826d04d2409a052c4d32202029409b8c3d23331d3455d50f7a306041261ec137233215f426980a5233e1d9479f902100c2018c29591a30c0a18c431c88df1dca1a1c00a80af00f61ff48d04a33a1ee28cc4558c3d234b0ff45944ed580f63b527f7c2e51fdd468e2be914b0b59468613b8798a33f029455d519d987635fc4a0519989a6029409b8f939f26122a87bced918b1134e2698ee109a604dc3af8d07111142765728d411605407e2be914b1de2260403c8fc09fdf0d6484e4defa2b60e946f744d3826e3f0c052c1370152134c05287470ea64084244848b00c214ac2be827d10ba1bfc44f44d3826e302c444888b0a5633d450c82990daa404a052c0a9026e118438d901f0afa43dc8cc919d09ba134c3b58e5d10d23cbc1a8837d06e6228446d86631fde2ecc5d38bbd15fe2e2458d8b35014a2b827f7c8db1fde21b64368b049fdf467c7f78bb8a33f3fbc5d78afb17462e1458b8b3115ba029634e81d7040617ac7428d7f01493fbe45b8b9d15e62c3c59487ab1fdd46762be9021091244ac0308ab30cf219dc77286930c9202ba8ccc57d0eca3cfc450902100c22acc44f86790cee2024349516785d60db4884885d037a29e287bc137203e15f405486d50dc21d643b0875f090a217479788a1113e198c33c86730cee459c87b8cbd2332332c311919d21be436e86e88b7173e22dc5ab8b7d16522b5486d8ba0a1ef25cc43190f704fa3a5c31c50dd96be2e8c5c28b170bce43728ced15b04d6003c17e51998afa16b48a580a3005a0bf44098010a2cf13241be8de70b4e0c8a87bc8631142227c01686790cee204c8c7800f00220bf280fc0a9026e407c246848b00c2018c26e87650ed61324450889f1e0a19e4816843b087e0e240d5506983ae12862b885df0941407e09b80a90daa1b843ac875f2026341c888806104fa2174450889f0cf219dc8b4901f1039336e7a68b5321ee2d9a5fed16717110e365e5864117450c86190831b0706036213ec85b0c72237c7264137826e301c13e429f9936356a13ec13704fa1d142ac427da0e62ff44b9852b026e1b84054871b20d2120c3298ccb232e2d842ac875d233a1f8440487fb04fa379c14f8c8511410a7e1c688b5177a2e2457f8b63178a0a7c58d438d96ae2df45cf8ba115e62c3c14fc6a519b509f616a843f08760a7c8cc919b04fa069c1c6519da07a228c2a290ce84fb20243fd8807002209f28cdc3711e0628228ccc37b1e0622828cbce5d1cce154425c4e27977a2e245e58ba71c4e2d8a834d0691a0d2ff64448bfca32b03a47a051938ae23f4a8c5cb4f178e2efc5808b371f660b9410186a52316238266dc3610936336a8c8cbc517062e845008b70a31f014c39b834ca31b153c25c51738b1645ca053c0a70071462e6228156a3132d345a086411675460e0ca91829f8b3f145e85187831a176a8c2c8ab1681460e0c686369f673ecc5bc4bfd97fa41ca8c0c15f1c9945fe169843e874b14041d242cb85960a7a033c0390076019a0bec50102f90a5614a83f4a2fb058c726517b8a6e0d325fec88917f945e631a86390cee26028bbcb9f00922d5a8bacb811b362b628b9c85b069e014c10e803a83672dac5be8b0f03662b526c5cd8b0df92ff65fe91718cf202a4450513b8ff6228a5fec559227615f48b88bfd219e04dc36a87fb04e21e5c42182d505a209da8b8d1710ab13a5e0b18e96a2e344ec778857d026e1b54054916f90ba227c726883302c6057c21f516d8936280a8b1cb211aae2cb289dc0a922c6162c450913b0ab1087642d821d069d44ee33b889f101244ea8b5cb6f16ce2dac55b8b50a2d3216c77f8f968b1b05b42c6516796fa19045b3501fa222407c8ad8010a2c7458c2ac5165887610fc1c28e62805b26048a9802ca2c704dc3ad9111090e18c431c80610a4a19dc6948692a2c301a40708cb0a2bf027c01c4137a20204da8aec379063d456e3ca82bb0f35420600786010022420471750418f5641028accb8916ee2c6c0d98ae09cdf0bdc7374219902e086438c5157914a454c3184137826e15628aac2cd087544de2b8905484cf099c77891370b59454e2a68980a2a3099c77885ad0cf23f028a7c7fb20e5453621f843b06f613b2138c6bd04e21e5a135c6bd04d61e6a8a5c631226e18e28a4d0210ee61fe445d514797122ef46ab8b6291b7352446d514586920d1c01c821d0e6d450e1fe8b22a0333bc480c913783223f0209bd101026d3c1e5b18bbd17123b6402489d393a6226276ccb4d07fa2cd24acced907fa256209bc13720e506be09c8a7d035d25664ac8b429db33b64595495992b22d1a76ccb2f1e0e3b62895d021091214ac3184137815204dc2be88a119ea222472c8992a237075c58d4137826e4406444907d8ca2) (q (ReplayFast.packedGroup 6 0x6a1d8c88915760294014821108c204dc44482131eee33546c582f9204618e40a388df071e02a438d87590eca1d9c79f848b00c614940fa83b10776265403d85530ce2267c42181c308663cbc1a38c3120920b3c0bb906a87630e3c13781c700221674338904920d6266c64382cf177e2d945c5849b1b610b3e4558ba1212605e45cf4213815202941d982cf0426227c4f189ed0ff63342167c0a9014a0ecc1088d8f059e0ec43c84d8f8eb21d948108cd51b1727b488789cc9acf2ebc632cbb511622e7255bc7711e5e0b341c38e4e93ab2cbc5c181a115b5267e2ce8ff0932b3cbc06b8d370d0d21c60398747103a227a406c71b0eb21d943a689c11392270c44f87a509361f844a1479399da347a167c0a9014a0ecc167879199aa43d2167c791015202941d982110052152c1d690210ea60b3c42e4791815202941d9821100521b543a383a5059e0082317c3b90f35131e230871b0daa1d843af80210b3a26fc4e490070abe179c24d8203098e258464383950df6213c55b44db933e1e6a1d8c62f077a0bec87a42119f7202a405280290422136c3c8863907621e64444914e8f23147c6c844db862e224426d892713aa27b4453913b1399136e18b84db19aa467a26dc62f077e1e4444f9072876702ec31781dc875b21643178792862f0be473642cf85f60eb4039909883bb0be40ee42138cf20bec0a788cb225108464449073062e0ecc1098029014a02a48bc814d1f7208443b9880d09b619dc694801084231da48108f49002220241378211059e0b0a406c0290152455a1d9c6d507660c5a3a7c5450aa6210a1d9c0a5005201fa18bc029014a40247bb8cd5062e27546b79182875737d40284317814a00a48048f7719aa275418b8029014a45e40a79134842702940548213101a27d41d5874f07660be413a80110fd305341e1474f8e9e1d448a443b384260ecc35a8029014a26543a4c2fb10b90ece05486d0875722240148213014a27d435a859d222a02a44058e670765084e05280a90e92084c3a7848b19e20eaa380c2f920450eae8398d671121084e01480a50152084c778814d029e0eac38047578a9e154c38c43aba2ae19cc33b9103226a1ae4008881722c1084e3a48029014a04dc246848b1a46084c031875719aa237c31881f50e0219dc3f4885907551fa689a86b921961c1c8b047498052029436a87450e923bc40a7885d075e0be444790568e931d2405280290daa1d148888cd507551c064448e328757217417c9134805302941c781370152118442b885b0afa162c1d587e910e2122c69187650ed61c0405d915b138e00ec01c89c1005e263403a80711b96006c4df834f1eea000c0144701911215f41d5870110e23e4a380c3ab0afa21c4245876b0eca123403187e9026e02a4230888903ea15f42c5858310b6215c38d8c650e0121c62be83ab0fd2162c2c1885b10ae029405484610e361d643b0875f222221c405d8795144e00ec4e480391b96290c00d89bf0fc217841a7849b13c63eac2af82031b1521c644483ab0afa1fa43af8759026e02a438d887115761d64370885b10ae3192651ce27047708ec0894c659142227c33b8eff103921c62c5858310b615bc4e3803b139200e44f68dcb1486006c4e5834f093621cc7d582dd0e151fa63a3875309150eae44480a9014a0eac839462da2362bfa1d5c58b10b622848cf862d18ca264a1c6c07300ea01c488f42a7871a2dca0eec275078504de05280a905da04dc0ee852b0b52332c1ee87e910e1077609b857d014a0bb405484610e36241c0ee83ab054e13742d3860510c64084244912b063e217466a88df00c606f40f789c900e627044f680751486347c3aa876700da227c00d849b0fc21eac4a142a7814a04dc2be81dd0756241c17684610e3616b481780cd054e1d4c3a6875510ba408c00d89bf0d6a27244e089ed13c627143d5855f0bfe34ec76d42a7826e15f42d680cd205e02940ee83ab05da02a46519021091244ac55982a72082363c68f50418ce212e4880806f0bad363e0ee80a5026e15f46c78fa8854f198c2be88df0b5a0334817890705da1c6c8cb867710ba440434d8d8f139227044f689e31386271452186bf13ee17fc24d8f09130e262c69c8c452082280c00d8767054d363e0de8eae9a4b43ec5d74ca381aa0eac176847f07ba01941dd885d04d209b435f43ab85da091e36a885c83bb029448381370afa0bb4054824709ba169c1d590210912335403181dd185e328c03982792111328e2be82ed204530f617683d51b1d07761768773187a07748cf4c3da2ba1dca1d5c6e1090a21c2123c0a5120e04dc2be80a90b5a035406682470756349481088df1f521ae461e8ca29f530bb442e4c3d80e630f2692c2ed08fe0f7403283bb1bda09a4132814d13aa30f64f68075222d0eae06a82ed090a0f7403283bb1bda0a2c1d54247826e15f42d680cd014a241c8cf80a5026e15f40548907205e16b406a80cd1a4a30f428f847f008a1dcc46f8559048e3d248394c3d85da0f7461e80649a4b156417686d50dc2121469283dd187b0eec134919e932b275418bc9950035091e17681dd002209bc10882cf07760c5c1264137814a0bb405481370a5633d41ee86e11bda43040a78246826f02940548137187a13742458cd5090e01843708246987b0294054813719aa) (ReplayFast.packedGroup 6 0x29405488a1005208a40f484d38a561d3a0f4c1e9015228ca0f4c1e909a6005c014870d0cae113c2c480a50c76054403b8079143211dc00c86e10daa14ac5ff8c050eea208416988829b9740fc0324d8195de2e045c18b25040642ca386c1e909a6113c2c480a5005208a4386863a83d3029405488a103d135c6039881c83d307a41d24cd196d62bcc5d090d3165107a611480a5005214ac3ad9111090e162431d816500ca07a411480290a561d6c88880a5090e16248a04c5f95da080c5914229814a02a445083a504520294014852b0eb23cfc00b87652042332c329857d015218ec62f8cd102a201e403b90cf1047208c81e4cd185aa364421f843b0712398a62fc2290eb21d94810857d014a18ec014852b18be3cfc66580a917d630348ad87fd10660a3c0098185087d328e34e8048845302a41148a33814a2282438c6a50df504de3a38753091d0296014852b026e02941a080a910e2328c247876b1465328e43880a9005204dc29580a506821d84519cc23146531765be8b0f20ce2b52519c66100be05ac0b88d8e90e300a42958137014a1d3e1a083a598462aea1a0c7590eca123a052c137005214ac05485a30b5219441d280a50ce619d455d8f3f002e35c41a043a58e8e1d4c3a6848912e62aea052c0291996194c2d181370c4a14ac054874f10d221c41d28f2f070e3c0c3b88475014a131c6c8828b087d21c66c08f3e8e9f00a43288ccb026e188c29580a9157628cc76a82d50eca317c3a790cf0d0e40f40c58823087e1886147879a898f36441df40b99bbe126c05c43a58052332c33b80a9026e189431086630e8e091c23e80a5074a0bec4f1801b1486270c2638870946700a431280a908fa332c05283a520b60bec68f4137984604da4b9c6770cf2364c0094453915a43b2165c3e318b904de09b90730cf20b2a114cff3005104de01480a9014a04dc114907c826f14ac09b9077091904de31289730c42332c1d2905b05f604da1d2c2f904d20f0a09bc07313261e4a014c0290b12113c44481370c610b3e66d8b4d16c62ef45c48ba7166a2ddc24d866705ca383a0f8c213163504de1678029089e114c09b83a50b12005c05481f1194645e433c8ee5140e017c0af8a3319a21dac6c7c43f205a227a668d1791dca0184247915110c63342519c6790b1245e400b8ee500c2113c00c86e1048e28cc1b98cd0946728cc17e4ca3859e2aea519c37d1bce4482406c6710cea004a377c605219916862a9881e83e30b3c014844f08a604dc1d285890152118438d863911be051c55d889f0cee19cc3f080130dde24946c982b5218e30d440681f122ca1dac46e83c519b6328c23986c91336268c61f8c8719d6279c8c885a117fa19048bb4473973a22dc5d7421396c62ddc57f8bb3174e00ac57041f18dde00640f8877108e6084a406c47508f23cbc3b88d911cc62032500cb290c822c8a4caca011741249617683d506fa0abe1dd82af08751bbe370847b042736441098064859f222416783a50e9a1d9c3b287590cc600a42278453026e11342c48019002e02a4230871b1de636046c78f7f091e01843778b79178e2f4c5b28ba9176a2efc77187a50c82249461f8b8b13ce19c433a820b110a004c0d583c505a210fa377c06100c607bc13e8ef3186a198c38d8a3306fa325c70984c90c1a048487286ef132928ce0308ef3186a1c6c7828dcb197a28ca6e5c6630e361774431843d1e0618348744a338cc621a41c48a330cea372a6c7c453089a113c2c48019002e11e43b387591bea363c8bc867922dd363e71987670eb2118438d8d8f169e2f1c5e98bb516022c7485b8b369c670dcc66886389beb379c1be8f8f003e07bc8904d8f8e9a1d9c3b287590cc6118438d8d8f0c2618145194d8f8e9a1d9c3b287590cc6118438d85ad10d20e2461882d1146619d48664a339de628ca6c0c6770cf2227c404801299a33a5c77242cf91120e943a687670eb200a4229844f0b1202a4230871b071e18e446f8137186a33443988d811b1e218c2ce885d05b60bb41d7904920d6266c64388eb059e3ecc3068e630879363e1d287591b0200a4227858911be33443a687650cc6113400b871b1b1e2de45e98b65176a2efc4928dcb1715363e1d287670eb200a400c87651b02123c03181ef1d5e162422788df19a21d3422680170152118438d8d8f1b9735c42eb4d8f871e198c343807b044e439482482f31309360601483a50b12113c46f8cd10c72051c23c80651b02181434382d50e9d3606014844f0b1218e40a383a5002e42d2668c6771bf6004a618c58d214d2ade2f085e51599267e5ac8b6d16fe439c5d543a58052113c2c483a50c6126565e28bbd0fda3c1a406c2cd087d147e6cd8ad489172c8c6c08ace876710fc1688012874b22241d243b19612075c57643a58052113c2c488df20e60b2e2ac86770026433c694421384ca0b2a108c5711aad04de2c488df074a456c0094029815200a41088889026e18c428f8f3f11422aea09bc0a504222224014838f026e02a4230866304263ddc66a88df076219dc339889f0a6e0ecc17c90230022091c1378dfb077621746c881bd091613743b5847f10d232f41c490490f2222dc5358aa7161e2bcc5948b9f00062e723c8cb1717462e145b982a71662423456e448b956e122a1d9c9cb13da278c52188b7101a))) (q (q (ReplayFast.packedGroup 6 0x96c12f800682bb0574326513797562dbc5c08b5b165a1e9423782e5226d32be24d85ed0f4a335c82a898713521194657853d1896352a194c49b065232ba8ddd1a9222d46e62ac8a3b113a2024403822f110546de17291b59fa6280a4a9c9ad0c35245631889530c75189e07483590669076e4b7891503b509ae50c86270f8a09aa8d9c4170832220a7c3cf87170d46c62a68506a35f2e0c61d8ada9ae3162c2c490631ae146b6020906aa35701e400b84fd02a218ea28ccb2916462c0c6b28ac88a2f145c28c436b86d604128d4c07900ee20724d6c55113593b9677e866b0a063bf47728e209dcf1a947734a5d8a0229728d3cd5f2095468e1608419153a01b400980111bd2003c7ba8875144e270417285710d3a23aa84fc00f0022427c4e048c785ca231a627d0b1189e2cc28d0c41708321802898d1312251467e5a68b7717122cd42b882e511d54666030852f17dd465e5bb8b8920ba2c6a867d0cf113d464640484171145448621080711f27162c7c94a998d5e1d3a138c6af0ff61ed454c91210f2e09c481e8d2904ed057e0c2815f0d25460e290863aa2ff2cec62f8f131645122e5b78c5f091545be7f583cb15390e7e43a839ea2cb34841e9818f1f81412e357904b0f2e0224374432986521bea817c501205d457643d8c4e8da70b941e586d2988715e43348c42a2af32743a75151831e44a2867c425084638cc4414dfd90f6433a627c2e512b92abe1798c4e950b273c60089d7188a27441ad820305ca2a1254bcb770bc62e22040caaf01022a5a627c41d1bfa313a8a7c0110026270244dc6731136453a6cacd9516b11b8631286e0932b26545e2489b8b06446c26b8e331142202444d4d9597562db41088b7e95272d1459e8b392136355a52ccb6f16ce328c5a84a158d26004c6ca41d19686285452c8b0515262d1c59c81d11675453e2c18673223638cc450880922920c2a72ec423113d20662ee8bd91cba160c3398818a29319cc0c9818f0c76135c3ba51418afa28ec88d858d07a616b426e861d0ee606a489dc385088144d620f87d700e544a62be86351f8216c2890c82b0cee15aa54cc06100c62a624bbc05f12ed0b0e20b82c2a23719cc44e4a999532019288bc4190cf2228a534c58914d1445621090c90026003c5134a9989f62a6251dca3b222a3f72881c26d220630344e651159476114c45951138ca215f4446888907c2358c296852322960f4a887c69d221d28ae51f865714562232887cc8100461b22881c26d1925440650c82d3087543ee0a780749e4b21e479246118c2216aa835c37907d6195450c81e505a641ac60c831b05de08ac15e843a840b0de41f586511432195c0f28204a1db13cc27b84bea05f29746e741e98afa40bc0698a3303d2332a454c8a9174543a60b381690639394e7298b729fdb210c7f68798a13309f431a808d213140be308902e83d32fb40f44f6796f22e2c7d9911285d33d9c1748c0ea1cf1ee405d4f83832e3e0a872c2dd10ee1a740eb83531cc2164c4d450d385720ef2867c2df11d52fbe3188bef0c6d30ce4d88949066d058e3288c3321462224614893f02c63bc41e950cd9fee0f4a865c9d11c2142de2b88b22a16b1f3c1f68890a1331fac2ed50898026414283bcd91081610fa2c9cd390466164c4ae506b86f2079412650419b921d2281fc57d0b552a7e59e82df161502465a082df161d021e17a80908103021c0408a9f09361332803c2f308120e8e6c883a29b5f166c2ca80c31b5d3fce03a85068503072c1404e2180321aec71040bb89f602ea7f8ca270c82278a7dcc6bb0a061d3c19d828e9f57051c31d473f87961cfa496c583029e0bec4968ce9078619d4139800e8faf1af417c87d6862f02ec18b84fb1b213e4e17d892c8feb1fd424f86f49b9f332c6e74f8f801e2b0a1d1c3bd0776051c1d14a698d7629a23fbc2010fee42ba28cc5190d910e8e1368064851b0a341d14f7f83ae32927a4cb450fda2d1a71bc4fb1c6d3b9631d81651abd28ce3088a3297c3033c1914a338afa2f8226bc5db09ae17524bbc57d01aa28ca289c24512ee144a76dc0b507bd3b4659a8ed918710e7e1e582df073d144e26584cd0a26158a74bc6dd03d139b66658d209c9f2d8c5a8864116ad0b0e40482d1058538ce33b8c509c272d8c24d8b889beb004c6f6c3b509fa18ea691c5651085324e17d8ed097d7140c22f87950aa22082519cccb0b6124b60a7892720b60ef431d8ccb02e2148433040a594b602940f64883801e324a411c571195d1fbe179900686771ffc19d4775811a176a185c0130e6e0c2a3a7c5010ffa1e52386c5ab0b62034c30e46e1a0b6332a164c8e5125a0b2236ac4fd002519ae03187ee89a72bcc5d08e61165108a66f683c1057209e2054c35305ba080c2ad40a585320efa014c0a5015222840f48229005214ac09b8651233108a605280a9114208a2246c6010cd6324a147c5890026053431d4229984641ca0f4c0a5015222840f4822909a600a20f4c0a50152228411481e91a4600a4295848d0b12029436a863b0cae286400b80a90dc205440c2828f0ede30148bf428f845207a469180290a5612342c480a50daa18ec00b86570dc205440c2807700f22864054870d17d63034419828f087d1c367bf88228dc300a489e86d5845207a4014852b091a1624052870e83d3) (ReplayFast.packedGroup 6 0x7a4268817903d2001c3ac8c351de61d9c3b2871b004e2d345e98bc5148229fc55e8b6317662bfc5d390fd00b240cc5c48f070936179c0248f331fc202e46228ae11266258406f89f3007e226426582ad07ee0ffc2368c6720162c6a02ccbd30c0a31f46e0886901be12441a88231136225247a083731669009e0bc81e9000e1d6461a8ef30ece1d9438d849902a22c045b28b4f178e3ba45d485b91716126c0138f3315c6016439f8b1c80b30dcc5808a7d00b1009e24d8ac1150629145808b371b62143417289a9188a11b423288e11a721bcc2bc80270c8e0f3202cc37d16ca2e2c2f38f3305d62b8c01f8059135226bc69c86f3073a329426681cb0d221e2418d405982ae07dc64f8059209d16e62be8c7d0e1237020a8c495000e1d9423887ed0e36001c3b287590ece07a40bc84990f4a30d42be877f1de646144558af316fa45dc88289a9136231142308d39136a25244f98ca5196631bc0e589e109d60df453e897702a2308459483fd05ca27f42dc889882a33ccc63f864f0c6e43dc0a8818f18cd1dfe63e8dc10922125430287a50fda250c2308ebd0b5e027c853417983d205e4268cb9f177e06d64558bbc82f307a40038759186a3bcc3b387650e3606d45a68bd3178a2ddc5b18ba721fa17cc0bc903304c335ec5c4417996ee2d8c5d385f3176611bc57f8bd302f22cd4174820b15c105e65d38aff17662d8c5bb8bd306e6082c570817916360b7c10941798be611bc17582a50396320c4cd89a304c2321c1ce81791efa07dc34588bd209d06d6003875903d206d424cd0bb176906d600381e90eca231c38d80070eb21d9c0f4876512de1a9c2c18c3508de25d47798825036a12564558ba085d300fc1fe8359088d06d623787a50fda1344480899b134600d42488499092a321c636839d0ba605e4637877f1156177430681b515e628a45a082e915a925d62c180070eb207a477987670eca1c6c5a78ee91dc62ea44d18c3f0c8217cc67589e70b36221405983c507962c741be8ec5063a017c335909892df1a9c0e088c796ca11c64558b568383336c61a81c1176a2dfc2388fb71af5070623781c1118e2e0c5d0899512b3199c52648c78f4a1fb4882889b91562df20e0c1c119be3b8a353cb6b0be322ac5bc415d993605746ad450d8f4a13444a1899b0fda321c6d842e99efa0ba428689750ac511a600b8102867330d47798339231611a43538ed9009226a46228d3912b21dbc2b8846f0be223823b7d143167505760ae85988ec7174c384c08d12290ce62da8c351de6462c23486a700920ce44d48b4d16ee231c59a46a795d62d745a88b39164215c472f8e60867301244d489b1188a25244f98899067215c4494895d0be32cac1728b4286732cec5918c5f05ca0ce42dcc5b911c111a623485ed1e921fb42b8849b15f246dc59745ed96ba1fb45b244718e122ed2234cb710fda2de20f4c8a11c662274404882f005207a42be91650c9e194c20c8a1483d3001c44e8809114238cc44d87590eca1c6c5048419234207a46f48011001e004c7f889c91382272c51387a511dd07a661a8ef3168a2edc89b8bbc800f001c69881e888931064008800f002644ca04ec2e50d3a15c4470885520aa311423884690dea1bdc353849f040e312c04e8bf083d31564003882b1475076e4519191222e4684008800f0026278c45a8882800f001c12281db03d2301c3b742458afa194469f41db800e28ec38d85ed0ed21d8c1bd8c351032076c51e8a7b15722d2c5dd8bc316ea2e1c5d88bc9174a21ec2b887a114122ccc17288e112ba1c2c82a8c45136e261c24f849d08e230447738207189611242df896f0cd209120edc37b12a6076c5dc88b9173d076e3b6887b186a282454b81db0be222e45be4a97966222e45944953969222e45a041db8eda21ec0ed476d978222e45d041db986a17c445c8ba1173a1e840ed45f1989e2ebc4e888611c220d7458b8add235a23020edc2e517462e845ce8b6b0fc615c447088eb20aa1c2c61f8c45136e273c238849f190230447738c751c22112412d81da8bdb001c0f48c070ed90dee44e895311410ca63e88655111107a65ff800794761c6c77991b90ab2226c504800706522a5c3ad864d195e1d7450d85ed17b617c42f48ba715e62e843d286d31ac20dec0f44a97947646e42ac8a09000e226c779871b17be32bc3ae8a1b0bda193250dcb89116a2df23aecb35116a2ca22f6c5ed116a46f45e245ed95e61d745d04329947646e42ac8a09000e226c779871b06521d6c61a85ed168a2bdc5b78b81165a0d6c2b885e3143517b661a8a97116a3bcc5ec8af3195e2ca42f68b7c865346e438d8a3b0ab2226c5048007152e22d47798ba116822e7c5be832916512a5e7798b4d17122ef45e28a97166a46f657f875d8d4a17b61ad8a8510c10ca635282e50bda15c42f188e111d6335c62289cf130e21841ad832915d517b65768b5106b62a142f68860800f15643ae8c351476226c8dc864d195e001c5e288b5174132be5a688b5168119365cf88b51779001e3b482d723222d84779871b000e2e2459a8b63113a097e3f08807009218048d08c4513ae21841a8835d0882069c57040078ed21d745b0822d0e3622d45ce8a2914d62a9c5be8b5716521e941728caf0aee15e444e87e1009226a46228d39136a275c640877f1c22)) (q (ReplayFast.packedGroup 6 0x126c2b8870b0b7316e45d649e786860794013871b113a1f844f387ab14fa2cf44f98b3a94fb1c6c01381e5068608c446d887514f92f7e379888494fb22743f089e70d3a3a1c53e8bdb916e2df253ec57112ba26a445b917693fb003c4e049f392322ce24f3c69d16922e148588b5f162e21d465182df1fa502362c186350c62023489149bd970a2dcc5d788ef16bd26568cb8ae092eb14bc3ef492996e62bec5d78b3115ba2c5c480c1d70182322a11acb791716098c57141e5846a079474b83431286001c1be82351996079400381eb0c9e24a236bc1eb1d962fb437441e5846a001c01386d70ed60e041a1890103ca250e8b288a083cb08d436b80070702193c66581e5125321a46f385a5064524062be9021225600a431884790fbe16a45f646d7846a001c013877107cb183c26442a78fce1f8c5e34235800e009c38d82a71d2e1d7c3b0834307ca2d345e58b7716c62bfc196837b178a2e2408986a50fc6178424d89b111b225244de8a09166a0b94101837d2376228444e83f7234215345d383310abe1bd411a882d0f3e240442b86d70c763f0476549018a9a1ba40f18d7121d618ec42e81651c990f961a182a7004e08c41f2837b0f5b3bcc00387610ebe009c38d889d0fc21eb445b8b4117422d5c35283fe87cb0a9c35782310686001c3af89010b0607a4772885d0c1a3b741f28d1b033d24061a18007054e1d7c74b8027117a22744098811097a29a445b88a10832414245ecd0b114222745348419082e204400890f88deb41d437a47ad96922f04352874e819f01946f880cf0352216c178813107ca042a153c2a70686160c00380270f5a1dac41ac8a106f622748a486ab05820c2a3d6c583000e009c3b887898c12135c3d485d28eff457c53c44dd88de2d921a1c027157505762b8846f0bc2328c88289a90f5e1eb40ae42a7804e001c38d82a7169a2f2c5d98b77171215c4143876b15fe137455d8ef3178a28241d48b34850f2e9c5c485df0ae21a745e58abd14fe29045b1846f0936157c3158e27183a1994334896312c234e46438c830d92328c143834289bb0a9c0138abb065b228444e881123410a9e01384dd004e11cc003877f0ed6009c55d832d218e0a9c44e87e10a2a22dc5ab891916f90a9e5c28b7316be0a9c477477f804e2aec1968ef30e3630d4504889d0fc21d3c45b8b7d16520b94668474f95f62cc46278cd88a2b39ec5b5432d804e001c196876b1576145423945b99142227420b841910221666007914e8a2b228444e84170832204400780111bd2004c84f8ff1139223bc513432d804e0cb426ecb49116e2d021d5c8a1113a105c20c881115390cb6013847310ea009c3b880070d3a2aec118871b06fa342c43488a1113a137420b84190fc22044534800f1eea00446f48ac305ca35048c98a268463009c5048aba84272efc0a8c8ab173d009e0a88bbd004e2e7c415817991562efa0a8c027000e20ac3b28767008e1d6438d815116022d945a78bd3176a1a740bc857d0b722ea45c5849b0bce084c58e82df03ae08c43098f33166e36c41a9877e84632ed458081d7169e0f2c16f849b15c6443401f835f1272294c4738957188a1e7c12084cd065a328a109cb8b1602016459b81af1b620b941018ae313620d64074908482f3001c3ac8027105605445da876516ca2de4237869d17a62d3c3b38b010e362ea43208179163a0b7c1e581d7005623542508ae306a62e2c7eb8b3682f3001c013882b02a22de45e98ba90c821d945b285f30eb22ed4237869d1d9e2d3c3b3817904622cdc1728f6682a3009c003882b0ece1d643b2871b218605445a68a4114fe2af45b18bb315fe1a74109857d0b722e9c8198b890936179c2cc8b1b0c5a0b7c49a85770af20eac57086131e661e2459a43ab893600fc1af8fff133624744998961196608f47aa8401099a14541d545998afa2bfc5a680591e5e2cd476c8fef15c1084e003875902a22ecc34e8b77000e1d645d9876516c62d34013882b21861d9c38d874f1636166416f857104262e2430681e88b332c6c31682df0b311d3e0038759004e20ac86187670eca05e411882ce835f034c1c18613035d054600387592176001c3b2802702a216e441587670eb21c6c4558af316ae2d045be849b0e9e278441a90931652352c1a99091135120d64558b5709362a9c5358a290d3a3ccc65e8ad50bba0d7c5408939126631147ff889522ed1d3e579857d0e360164797909316522b546a583fd0e9d1e261a98a030eff35fc4d44763940638e4784474f81d20d64619473f92e223c2140c37d1bce0a02384c35f11a91666475899b19050ba623782e8850311bc1cc82db11d6266c4bc8c83050216621ccc46f063a0c6c05981cb073114360db803a82a3001c3ac802710561d9c3b281510d3a22ac5798b5716d62d044948b7d02f207a44f080910c1a0f2c46a835f15a90ffe5798b7d16d62ca424d8571236d0f3681c8aee84630df43b387590eca32f417580590c32215c2c585891c1212ec11885010ffa1d3c41a855484630bac711914483d3160c3b185d480b30db402c41798b060df4341805902f2023431d863102ca19ac64e81ef1c422a8401e80a11d9505e62c186830e1e176c8918a69122a18d48af84fb0cd619840b88ec482a3001c3ac90ba80b31a0c175916710ba3e9c35d915e804f) (ReplayFast.packedGroup 6 0x211a66fc1f10be2337c67ac8ab169d337e4558bad13c22ed45808fd116c9210646d85f119b208d484d8b05108233745654cd997a62e2476c8cd8846b27844558bad166e2c041a9823499b3236c5208a7f157a2ecc5e98b3515fe40cc58d869d218630761a986ce975b0f2c4f045f18be22dda5b8c867071218644324af59cee04c23a7c007196d1bde3978af489c32e9c5ce8b4120a62d5c34e83fe865f40cc8a341138d4e2dda003c0070226302c0e8c1d1180e044a11dcb3d15d22ce4565849b0abe00fc37a41e98936157c60e41d1800e13843b381e90ed61d3c66d832f0226228444e87e10e36282461183871a62106446d879f10d230d430d86190a9a08ec8cc863d1432221c63f827f05a60a6c0d284430c7604bc2b7824d03ee07445a28b6f17562d6c5db846f10f626aa0e8c6f7135207444ae887b175a2dc46978b5c937b26f45dc4c8b86a6337263fc0af09ad138663f877103d2044c00388a1113a308c6858f951a62106430d854d0a8e08ec50c8887052e320c43183890086138467a85892355320e43484430c2a06aa63fcbff0225245643481310c31135e00b858b236218ea11dc8a11112391c1d542058caa28646b1829b111507a60898c0703d103fe07f8fa683d308ec0898007040a135c3b5808d03d2218c3068045143219546118c0505a60a6c880824d0b73110c751818900a9135e1028583000e044c2dc84d70c1224542e984550a9228be6118d31145d1c2e58e8b65160200ac571420584760cbc46d8113000e1c6c385876b0ece23641028c6591b623640248c6491b32d245e68bb916e62ebc43c869d17b51c2e1978113000e16e43b28c2111b22ee211dc0070476044c38585831fae34fc62fca190cae19541ba8c0505a64404221841303551c2e38588251ace001c11d876b0e160cbc10281130e36012634e882510fa34c487190bf054e317c5a78b8b16ca3ecc16f804898bf39fc4588c3394522a9c5ab815d16f908ee3858825065e001c08987711842160c26b860901fe24542e984550a9200f417a8e650d7a08ea610cc651a62302674090e313e622c45a78b1d16023ecc5e382df098527ce0488af3161e2df48708ba08e170cbc00389f30ed61d9c5b98baf162e2ee434e8b49179a21e416f8b5f08de001c19281130e362f6c2da85832022030469f863d00b625fc61f870b0d912f6e5af8ba30be62e14818900f1c1d27ce08989f317fe2ee24f9c00711b216e43048cbc935740ec2ca48d9865e044c00385b90eca2d245e68baf162e2bec85888790d3a0b7c475899b19661c2e3cf8c228b73044c5ff877086872c745b28b011f66421a197c113000e04ac1a14205977e22c45cf412b8702308c460820520d62864197812b17d90eae8378bee8687001c07981128477141c03086550fd618d2079c0f318460df47ca83eb118228646e3829b17da08ec18d40f381e628646ce423b81460362118cbb903ca2ef2089c113177a009c5dc81e5916e2e7a089c027000e1c6c089875f0ec20d0c3a785b903ca2d8c57f8b89174e126c2f38f2f065a08ec74541e583ca08c446d8007022616e4013875f06861d843858ef3117a26ac003857d0e9e1c6c450889d07ee186c2a6863b02760c0459e8b1f1672126c1d543018602253c46c88b7223926ae3a78007170a2bec5af8ba316622f0479782030d4a437456e868b04a522f64d58b168e17009c08983431d2e1c2a3d6cd81188e3bb23c4c35306be2b222dcc1e5004e001c089875f06861d3c38d823111b61e245e58b7716c62e242b8849b065a16e23c4c027000e044c3af83430e9e08c474b87ad0e1722f445b88a1113a342c20b8419102229a482845b99de61c2c5e240499fa60122089c0070b72044c63e8dc10f520d0a089c0070b7215f40f280270e36044c307876b15761e245a68bcb17662bfc58d862d0d3a0b7c5048b3506a60cb46bf8bc5135243c23c4c02708e6009c0f2800702261dac2dc8abb0c1e1e243d5823110da21d461988db0d3a001c38d8f2f10d2228444e835107ee30243f0863d106a0f2c529888515ce2b144f28c151d3920d646d8ae5160642746238eee8f131a742be871b16922e1457d8b1703ae0b7c5048f2f10d222845988add06a20fdc8ce41138b72079401380070e360d0c3c48b4d16360b7c1188b3517122d8c5d98abd14fe29041968f2f11422274863861b02262b841fb853306aa27ca3c4c02708e620d400385b9068607941188bdb0e361e22604d0d5226127ce34e89a9136234e44a486c908ca354a1d5cf2f075622845658b4707ee03a44f3c35518111e2645b88a1113a3cbc5948b57161e0fdc3f0878915a920d600385b906860794013871b170a2ebc5af8b1714122cc479788a1113a2b741fb87e10f133a746238ca28b73009c00383430b72160c3c4874f8b0620d22dcc1e50462236c1a18027000e279c3b585b917962ecc5bb8aff17122c6c2b8832d1de6130c5e245b9800e1dac46d886d10ea1d3c5d78b6d15ea2cac5bf85710f0216e23a7c0070ed621b446d871b0e9e1eac4f9889d0fc21eac34e876b0e3621d46108c3396162bbc3698b24984315c44ae89a90dee29f645b909293e72cec5848aed0da62c8a3a7c69d169221d46a8874e93cf009c38d89e717660a1c5bb49e7804e08c40f288db06861c6c4f38baf16da2d0c5ac8b7f10ea)))) (q (q (ReplayFast.packedGroup 6 0x376a543c2f7150d343e7708d0e9d0f0ccc07780ed1e710f1e1aa83c6888f1c84223415d8e660572167cd63059d099e13385aa93070df44c14a858e5a2a12138c24f04e107a62f981e883673de40d9455b86be156a0bfc72302fd03fe17b80fe8593354c8804085810a0b22157c40b055d08a617682289d0340646ce4e0d80264202443c8871c1932560318c9497d3017c5f44e7f85da416273dc013213d249620589248fef1c8c3fb45a98b52407a73bc1972171397e2c49172855317e41544e439a1e3d4a108c5e10421389e4099134854f1bb41534e218f9e40f270ac19721dd376e14e8dda9b7b1ae46de4e078e3e218253ac6b314e92ace2be8ab29b3b194481f4d8990ae45a2502c367140935f62a790d89aef0bbc70a43138d5a0c4a6b6c3af22f9358e44990c29ab306148c04d53853a35f2632cdfd17df34c45e14a99870a1642454c0c30c863e420bacbc917762ae453d8bdd17621e84887414182ea05021bdc6a50e3e3c64144853d1aea23943f882072165093e3da8a9883a7074c698824e80930dec02488a918c90dee1bd8b1693bb17544ee85da92733de48588b8515ba40c479e48d9a2ea2cb239ec5230fb10dee5a482df11b10cb65bc8d531799093e0038cb503a6093c60381d3000e34fc43288671112223414e85890b060cb472387d918b614b42948bef00f212fc1c483871aed093e0e98c0703a60cb41bd800712721cf487188db0712082c127886f224e151c30a88b111b101263d180489aa72ed45c58bbf17523ecc0f48b649273074c0038939122e03ca49cc63d06f60cb40e9800711b6093c2a3893910ca182466ccea10b723166458870b975e2c5c56e8b5f00562bea2dcc70b1769093e50c8c23052e0a6c32a8c05070e44042dc824e9273438c893854721ae22c45b98b8515ba2cc4818908c8a8f358c5cf437f908e3a942b5437b83a634c40e9800710ca0cb41bd88671142227430d91a9180e308c1c383891a1610a42a3854d2332010c30c888d09c631fc0d2907d0b1218ea196cbff03a7001c4328d5306e60dfc196877507120e1c1be83510b6a001c3048abb01cb134446d882503be03945e98b3515fe2f145b1872f1da2311c73040e589a2236c4f086a701ca0f2c71040e593c2177407288ab15aa33f45d08b2915e634d435287ed0e5e3362072cba915062b045718b65178e2cdc580912f01821a94101872f007e24e42ad8d5911ce255c62281d301ca08fc0ad8ef905911dd6003886518b20dee44e837b11421aac409877498b322744508e3310121dd2393cc590e5e1c9c57d4c5996be1ca457542558a6e09525fec5791b11283e3578e4290db078c6b6432d800e32dc0038cb5065920d67778ac48c2f03041aa8616865b236c1bf8835177a2ddc5c48b350ae221b45e58abb065a3a647798bc50f022bfa436c83517122ddc5d385df166a2c6c1bf800710da2f4c81990c31db2283c35787b503be1b8c711846115c245647038e9c941f3b645de8bc518b21a9471182ce90db228471991a0906b20d455d883511b60dfc00388a1113a21944338e991a160fdc20b841906a20e2430c8a0f102221b2507c38900860d443f088db1de6207486b854709c611843d68a0f079644923d6cb81170a2bbc39487ac941f0e241a885150ae2419c7cd8ac515b62b743c08ad8906b236c1bf8007141e08d46ce8212846b236c35787b50dc61b9423081cb03be388c71c823515962cec5a0918921362c1458f835519b908d646d883517fa08d45be483593c2389c74d88ab165220d456a4e39917e0b5c26c88469c4f2de458e8b37106a2b8a711c6151e89367600388db141e3674710ccf51681367600388db141e36745be88ab1715367600388db141e3b3c35385711b3a337c45589e116522e8456a83fd19ae37c64a08e9c9b3b2ea458e8bc70c821a9447589791aca2b8c66fc38910cd283e450919110ce38cc20c8351071221b68b78013143e37a4008800f1e563fc41318a2683bf077c420c6af0f6a1b8c37291112001079e35787b50dc61b9488881eb03c62a820efc6af0f6a1b8c372911103ce077c5504089a2b602243cd46d38bc215c434e86d2906b0b941e5835520cd0aa61af82a88da73f4c507437f800e0dfc4208a09114222741fb87e10da62d345de8b7717660cb45e58b350d3a1c744338865050e3bcc1bd82e506a20df41c38ae1233e20d431689331aa91b4e1bf889d0fc228244208d5306a20df41c3886d08e6337c45b87ab173e2c3c3698b2899bf2ee458b8b3115f61a74540872319b332246a046d38da62bca143cbbd17961c743068615050d2b0e5ad861515b122a63938b5890830dfc003889d114238cc404886710ca0d443ba8a0906fa0e1c8d08419143e468c0078013153a00444998ac3150227023bac5830c120c2c0c781930eea18ea3a7cba711522ea22f8c29900c90dfe003874f1aa60d441c38373071213442f88ba7173a2d045d48b0f15e62ca48498a8107fa0dfa2f8c8db0be221943048cde8be317c466c86411081283e2b8869d11c230fc237872119463c3c36487e1141d36061aa86ce82c302840b080d892032ed45808ae3166e1a7439189009aff2d3c8c28b4c9acf1a7423789aa92b32cdc5908b2512b22caa6b1cb9d16d62ea45878af317422ca46b0c72321c935462978d509aa7001c4334d518a4e) (q (ReplayFast.packedGroup 6 0x366c6268e9c93ab2f141e589d497b70e1c16b8ea70d0e065c74449f389322eca467cbff02250a9e352869d0cee19e412682a7119e277e6038d311869235e5c18d351bd1233e352849d082e227c4098bc51782209e45b8ba0893b003c009908900223572153c6790cee198c5ff8de3118e003c0098de90022180402089c513820f2c0d08fe31ee909368528d35143906d64228dbb107d010600780130022272c24e89c0804707440118b9f00822efc0da8bff11622ee2020c6770cf201b420b889f10262edc6f18bb917022dbc2b88b45173e198c46b89df00822ef46038baa80830b7c43d8dfd0986266c57b81091ce22d6a011c1d100460934020820d97162df44588b84808309340118041169201265a088b1169d01064678571049a3b54011866305fe0b7c024820d157621f46038d311846438c3cf895d11c2261c61f8211054e27cc4588b9d0082209a4f9cbb516ca01060208c08854f2f6c5d7804113e5083616f857105fe3de455d8c071a62308c871879f12ba23844c38c3f1f12037c1538427041a30845d789f399662bea024c8cf049a3b54011866305fe065c0ca818b054e0e2455d8c071a62308c7ca8441087a0a5c6a9873d05b209f40208e0900910a9e16f85711ef22aec69890e311da25744f8898713e624e41538de1113222c48d249f386e6083478d48cf849a008c750462b91622de2126c6790cee008c33188cf049a2cf45a48b41153a27cc1c4861f180e21a45a186150c562ce24f9c2ff0c3e281c7ca81aa8c3f2d0445b8b4c849b008c33b8679119e198c17f82df11ae04341c489f3170a37a420b889f0a6e0ad4409844108762e0c0d4887b1822301c6118867180a0fb44348f8d19de1e7c6a985230c2a04bc13e8b530ee211bc126905503e615bc30f49f3871215c44f98c0710ce21a438d861517de1dc46408d81211132061c488690c2a1774433871b18461e7c6988c0705fe105c50382cd113e04bc3f08537049a38ec0e5849b16ba2d646fe899b190136060078013002235cc31589c093e715c41c482df05fe36045d18ba7211221d420b895d113e261c409821116ae39c480b89f308e536062b883890bbe277c8d0886710d2227c38d86150fc238ec24d8b6293bf177c2b8838905be0f2c43a864111d624d445b89df201e221480b8e7b1d8634d620b864891af19e433b866305fe235c6988f951e06281c844881d113e105469a8de8940f308c6988c07082e227c15a8441087e0e1c60283ed1aa607d42918d89015f18e40578a069a6b3cac6328f7491af3de446b8c1196fa29665c488b71709235e16f857114b218048d08ae1113e14dc4098ef3178a25744ed8987166a3e241b988d694b315c416f83cb10ea257442a8987127a3e2406f8a5915aa42246cd8d35165202dc5794a5985be15c443a88eb12f2190482e88b715b9233e59d8b73143a0b7c20b889f0fc214dc15a8afd180e308c7ca8b6d0f3e1c7460881ab0712219c4348615025e29643b8824d1352072c4674c11888210fc1a88387078a294c5764afd96d62dcc45b8b7680472ffc0118b4d168233d4463c6770cf2378c54e402385fe2ffc33182df004630446c0853d19b63a9416f88c717a62bf45b148c78ae20b7c43a89350936231a6c0cc1107122ffc33186770cf2378c0078737002642246f480110c0200dc2ef857110ea036c49a8615093635ca608cbff16ee1a9c325c6770cf2378c50e402397fe198c60881131b023a947f18f7905be198c2b88ee114d62a9c56a8ba9174e2e7406088791e4a0f2c42a88eb130e24f44bc8f89061240a482e80e30c96008a770cf7905be198c7708bd310f2383c24d8b631dc71d9465a4ee18ae20b7c320887511d622ac4bc8edda0ba2b8a6c0cf791b023a965c58b7d1ce722ac5c44d819b022b545d38b29079606826c0c2df1ce6290455e8a7f17a62b8476c8b3510f23602739c57105be21d44ae88ab130e37865718d9b166d304633186770cf2378c6f48f2b143a30447ba8c3386e610548c74c1183420f2c5ff8600943b003c0098c10904f1c745ab8c33042211bc41389871a7228723d1cbaf0f462fba020c61500821dac7868687032a062c7394dd1930e3e226b9c00f002600444e44bef975e2d7c2378211149a2fbc4c34c6583423f1c8464c118022289a106c375041a1864434420d8ed608325f7cd390d9218f46b94afd893621e47074adf802e006417e46c78a5215b210ec01105ea0e6c10e885c8a7b1d94711449d9f3209c20e8c1d31776074434e8bb11ba22ffc34e8bb10d4a2f0c12790730ff6076a0e8c1d317b22e945c38b750ae22d2c5dd8ab9147a07443638825116215647ee8a0918ca2fbc6038d311666266c4bc898713522f745e180c30a7a37846088175093a312c7ea86890b7d1b1e5c38bc915be1b1a193c569064d2b7e5ff8bc88187030c32185968d8f2e9416f8571179e41cc43a83cb0c82464447589ab141225e44ef893308c22ccc82e888515be1e7c57e8c8d03961b1c3758bb095fb0d441a98afd05ae3a9444191b3034e1102609cf1903b2304c7b880c30b2d2fbe16f895d0f5f21ec5f741d98f5e07646404ed1a1c6462a133c57d04cd07a62b881e88c2f0b7430b40ff802a03fa740c6511d013b2e33a9106910f221c73e4be987d22fa2651c72119453a2e39490f0854f20941534ddb9aa6) (ReplayFast.packedGroup 6 0x25c8dd840f113e228433b853701261f843318c070bbe25bc45b86d70f222f0459882dd1f321a94439900f1269024e1b9809292df15c474c8b1b17962f1457f86a50e5235ec5b1875f1f3232d45708789166a03a416e820310961e0204bcc0710be007c489840f06ce192c04b83ff0c02004c84b4913980e2aea46bcdfb1c66192c6f443dd85da1af413a88d712261ff4008814d0782439c1ee48d78ffe09cc48943ff86ce004486483fe850f0a1c5d9470f8b12140c6f78beb22b632a438747c98f92306a3edc06100be1f6a467cfcf10cd1fbe1b3809707fe01b21a2c05300261cdc7ba87ef06891a3633b868c9197416c13c482185e60d1a39fc49b1dad1be616e8b368db72b746fd8e330c963caa020c75900811b5e58b8dfb1c663fac325c6790843108445045d985ba2ca2194cd3306523632130cdfb1c6609842ec8a1c8c170bcc30546499b923ff230fd13d1111138613f83670c0210841ff448184fe12041ff859906cf0d9c17d814f11950ffe0a681dd07fd120620f90c90842004c4fe43ff80ee19e489083b78a060a3a1b3c81304e6389c35d831b8a061e7213fc677012e14044088c7720c643ac31d866b12ea0edc3cc4261883e4452126c66b12e908d66b786550cae3634614888a83830bcc1a486db069d04ae35d907e81d71c840e0409d9ca62de2011c87510f22f4a00fc01f00462f445d280eb20e5008e00f8bd900462c645c38b4b013a301c095409d813a2ccc1758367019e156446083eb040a0c6a04ecbbb17621a745ba8571174a29ec55c8a3d05ca04ac5ff88c11a62308c5e48bdd14322f0c3cf827f10f61f8c04e895d0cd203bc6e8412b8ab2033e0678e33190a46cc72c40cf914238cc8d940418d5e401200fc02303a604ac4ef801f173e2ef40bc89df046a2ef200fc02304c204ac4ef869b03a61a743528041019e2ecc5e28abb06fa007a067c0230256098402089df1576008c095826100821a74128849881072cdc5808ae31bc2080c1ac80e91d61007e3da824f0eb21b8c34381e70902065c6f3801e80831a9434e89df10a21a6c42481d30cee19e4126804123422f143248600808313240e986770cf20df443380410e36020c46b85dd0cc611cc72b875f1d2e011c30c84bd04ee190445b8bc116622bec5af900f14d2080c10889871316326c6228dc50dfa02cc3f086d7113e469c03080ce84ef2e8c6688d35211109c6825889e8083378c3b280410c31098609589df03a62c3c39f89eb163505f633b8679143e19247f5412b83a604ac5cf8b1301e62ef411a817882572084079812b157604ac0798d7f025603cc0e9866307fe09dc34382711fc632d465e90250e361d942ee861917d205f44b78bd316c643f41304271825603cc75280f303a604ac1ff86630ae209c412883ff10ea15c409580f303a6198c65b87670eca336c270864112b20b9449a849b07d322ac5b242cf91562ed213bc3ff025603cc1be81d3032e06540c58c67087a11041f48de707ce094475281d30cc615c413b8271974e2f4c59a82cf0bbe21e413883398a7a2b8213bc2d703a63b54331861f0e361d944198837067213ec68a87990d7a09da30fc8750ae221bc2ee861f0a7a138432088ab12b22ed45b282e50da5187e43a864b1156187a325cb3704e22b8a2cbc97d0b2d187e594827115a90ffe09580f3022505f602c885722ad04ae079837d03a6198c33b867910ce05f41ff861f169103ce603812b01e50ffe041837d10ce132457e8c110e3617742b8864b1cae1d7c37c8875119e0ffc5ab48cf90ea22dc46746f9a3422cd457f914716c6227c101898b09361f8462286f8919f313c5988afb16be403c4d48a028c9715c42ee88cf10ea192c59482e504e230dc49a48cf8ae21774467464b90ea190445b864a81070df420a90ad0106463a467d1a10c022cd45d9889f050e204c5708ef304e1231e30a8ad68c9715c42ee8baf166229341388b5f0c2a2b720bec4c90bba074c33c86770cc62ffc32588c702fa378c3b286011bd23dd46b988750ae20b946c1482183a62c3c39f8b17104222c458e482183a62c2c39f8b1716122c3c2ef85710cc619dc33c8a1f1fd6227c3f088131df6269c6038f95140e2c440d589830c2a21a23d7c2db130a236a39fcbff1636278433b86791bc63faa34cc3811cf10cae507805884e30b9439f8d9a83a31e7c41f417d82ea1cdc0298c9e82eb108c72c4083857e227a011c02317760744041869b0d3a1a945d88bc302ea2f4476a90710f7a2ffc0be8821195238da0bacbb10cf23214603855910260b443da8fbd04e1020e0118bd9174a2d2c5ba81d101062f4483880eb97fe22c45e4408385be2e1c3318c850106301c5ff87af17ba2f245d882a10ae22eec53d8ab9147a23c4475893519d625c44cd849f01863e246098bf101de03ac59981750d822f0a041cc8505420b7c5c38571177629ec3318bcf079621d43208f8711e224d42ac899713ca33ac4b8849f10122214061905d1f12433c3cf8b331a5203bc2ab80830d310a9e3b3832a83bf1dac432402383a2008c4ef81df09a22ef45cf82358cee19e40368de3116e2ee20efc2a713be35fc427869d0d4a0a9c55d866317fe233c0ef853d046a3a920efcbff05fe27cc3ac81df178a125624a8bc6846b2ffc17f8f7913e63f8c3ac89d5046a2f4c5708b351db2))) (q (q (ReplayFast.packedGroup 6 0x40439b426199da040c73541d18b06448c31d416185f22442075c375022605841ba811303a101be2c185d30baa03ac254806e849f093c5a885f71599093e2f985ff159d092e2c186af00821ed4888833b09b618ec31c880d1a0d08e63e586e2842f139c27285250ad908363938bb915ee1d045ad406f80de07d631d88d30c69075640686be83a319c433a85cd00a6182a0d9c5830baa03ac0378103030718ec31a807911a50586338867500223b2a089c2f30836085a075c5830ba6175422a806f0c75036e14c81f4817728ac30f409380aa0d2a01bc85f003e00dc5be809311ae0cb452c4097888210ec0b481aa812700dc5be8b8b01262ffc7394093806e0832042c443081a13b2041d03b1ac900de42f801f012e00dc04182ed1d5e0f54042840f19ce0a341dd4085806e2ffc268803717fe044c041837d10be007c17683d5063a00dc4928eaf17fe025c0428b9d17522e9c34e809301d62e841e087ed0f4a058448c853d16ad024e04b8b9d10be007c3c5857101063abc01b83dd1ad2024c0f78a2119b62d5c0318280810b15c4041837d10be007c17683d5063a00dc4928eaf012e2ffc2ef80db01d60f040b0853d01760b3c04283e881d73aac14640db8bbe15c41be82ed07aa3abc5ff83dd012602ec6b481ef0f7622ac88140bb976602145b140938eca32da042c69d0e420e62041c03717fe209404b885f003e020c20782611bc638cc45086d70c9601b43008663068a16648448641149a42346b9853d0db5020e01b8bff09a2020c01b8bff012e217c00f838f010a044c3988c350ae2024c5878a29154e2e745d48ba1174e151c59487ed0f4a22fc16e89190bba335c470885511d62d5c4a08987136e24f44bc853d18de06cc56a850f06aa03a46cd844518763a3415585c1079e060a049c5710e6230d42ef80bb0c820b3c4558b1d166e3ba416e8d2f11d62d944bc853d1db9021601b8bff022600dc0418ee317fe025c0428b9d174e03ac5ab408590be007c179840906e60d2406f882103ee00dc5ff8083012e30d465a85df0ae21c6c3b2907909360fa45b14083806e2ffc268803717fe044c01b8093012e2ffc412885f003e15c40418b0f0f1629ac5ce8ba9174e2ca434e82dd12ba23ac48f89411352266c6b48af32126075c39183530fee075411c83310fea101404240838ae200dc049809717fe217c00f838f0bbe02ec3208d69059e1a740418667163a2c0459b81d70e460d4c16e834319ba14f457140839ad219042ef8571149a27844558b650a7a1be404140bb8bbe15c458d8bb3148240cc34e824f0a7a2d8c197846f0e42261c8248d7b1a720b5c3b387e103a21b22049c85f003e0bcc20483a30f7202ec1b983491042409465a8cbd0256089c3b2807301ea186201bc85f003e00dc75783d506fa024c2078867124a10ec1258e18812700dc0798aba806f025c42f801f071e00dc06d840f114246ec44f86630cee1f8429b881d01260ad419690c7050e15c413b8b9f161e29ac5538b9d17462e845d38b291232000c16e8b5715e6335c73889871ef2147a143c38f16de2a6c52f88dd16122db45b98b7715da000c5914277881e22843318277071e0a1c1c48791116e2c6c5d98a41049f2af459a824f15c10a1e2ef90c7081e227c3f08c3510ce21a421d84410e360f640d58d7b050e185472788b713790cb620783db18c219540aece05110d036e55d8037012e217c00f887d18460f6c6308f9514320a5c4fd80db173e2dac5148aa7173a2e8c60f854702ba0e1c1648b570886103473881aa81b7036c0bec62b16e5036e42f801f18c2308c50c829713f618f47ca8037012e15c42ef80db163a2ed459b832d05ba05f41a88387071209fe58085b715c505f66308c2314320a5c1ed8f950876103464140db8cce036c1c488b1162e2cc46328adc81b70f6c61a843b08860fdc20681ab11622ee45e08877147229dc55a8b170cce036c3d182dd1ce2307457d40db91622cc201bc09710be007c6988317081e228413f836709c2192c24087ef0cc605f41ff80132112287439b83450c82003c526908d006e35cc79583890c2a036a18bcd311575093e16e8571195a261c11983c6812f025c128809706fa217c00f82ed07aa0c7475781eb1cd2244c264840f1b1e049c46742318a02418c31c4097980e217c00f8097104a1d64118840f04c2378c36b88671c66228432583890cc60d1430090891e5619048464231812e301c42f801f049e3a640898fe30eb215c41188b9f161e2ea45d08ba715e6424c59482dd19ae0d4c4a089a905ce134c074872f15aa388c5ab42319fc6177c18b81791fc6177c18b85710eb208c44f088ab05ba2f1c58086a519ae0d4c101894113520b9c0748ae31c462d94397815686730e2430c42319fc608c218bc5710e622ef458d9033178a2cd416e86a511e225c41978cad0671093e7f18759180e1abc12780410f6a0cec37288731082296c29e87c908ee3644649896f12ea176450e8317144d25d6844831713c517662b886af0f6a1b940e585d90c8222ac58e8b0115c60b74645496f8c0227b418bc40d062d21ce3ac82d71c72345c42345d9966a08c64558b36812f301c57e8c07012e08c213bcbb9116e2ef204bc85f003e244c04b91bb081e227c45086770a6e024c74c8873161e1e2c2ec827690e715c442f801f1226) (ReplayFast.packedGroup 6 0x115401e40539f26014c14787f9193a01a465881471f2e34221d9c4ab09bd0e8e2588bf4868300dc19dcabb065f33dc033430d812a2b52184d03317122cd457081a116350b4e009801100710b3e35b86b900710b265bc8b65163a2c0457182a917690a3e7c9805313ea004c008803d051d0aae38a8711057e207a147ce3d22c10a063858ba284c3207c48542559f762ea2126c69f0685092e389821f037e1fa466741f1947e37920f3c7150a6e1c420eac54d0a921c420e9c7130aa21c520e8c4b700761c520e7c5ed16b506ce17d88f682fb28845ac86f7175505e614d81f282ef00647ad40f396f22e2c59b8b1d03422b8a072c38722a9032e0b38442816f011412b40afa16e2c9204ac2dd08890216373829b0dc5014e029814d1f260774038405380ee01e41db4037806e014c33988cd03a501661c388bf05ae1d9c30681b5008a0952029c037010a36fc55d8095006e02146df860900a6016487181d30cea198c2c18c2301e63e541058cbd10d2077c432879f011a151c46d8f0306a21c6c50c8d531d420a5c21f83f7015e2efc5e68b01163a2f1c59b8bb5196605dc74540af986a1f9c4588899162e2ebc57d89ef03ae164a04ac037010a36fc489408580b200dc02981d30cea19c40428bff1ad2082c05780b7019632dc264871b0bba06cc0be82a10d4e03945a78bbf175229145418ac116022cdc5da8ee915c62d943208203007e0d64697846f02fe15cc2ba8095088e073c4b183fb1186056c47440e591562d045cf8b2915aa2bcc5ab82e91739032e125828c816f02145ff80370416014c0e986750ce20dcc04b8601211222ac71740af806e02141058d6917fe014c2da8fe30eb20944433886506a20392042c059006e014c0e986750b06244c55d8c2301e63e541058f03010a236c0468a191aa60a5c221838719b2151a046c88d07da1cf4057408584163e5433a86710b0632f465a85cd0ee202dc62f880d0d2628bc31c4059806e34c40428d31006e014c0e986750ce2160c02c808d062e35a4105817906fa1a0c65b84c90e3617742e581b30196216417880730a0629a48ad852d0681032e09580cb14f106ce0d98a1c81971ffc1688073019632747818fed057211020d9ca9d1ae63dd47178f8f1e5601b4174859882fb2ddc5de8bd3169a2bfc59a8bb316c60ba4570417991b605e40f887ff05a206d438d89e10d4e074456a909315e62d5c5ce81d70ab502360298037062e35a40f387591081021e060830880b334c401b805303a619d4338858306e6021c0468d690416016404b8a9d1fd60b7c0bc409785a2104404b41799ae6422450e8f8f1e563fac0158598811b3834208846b1ff243d409586bb0a061c3c126827d00c2017c3ef40879a623f8c55d4053806e06cc02940859b7e2aea029c087011a00dc2c1817900a60bb41ea837d124a217476381d480a7014c01b808502fa021c1058179071e0a04125c54703a3278435388ab166e0b742dc4179806e02140be808d1576082c33a86710b060e643ac825110ce21942e680dd1b162034358840b05a23d6c68b884508f60aec83b8e63098d037617d814f001e02c419d816d01b90236125817d006e014c046866b010e02141c7858304160744820826105f221740de81c71d5e0a040bc840d0206176c24886a70a8e0a3c5d58af7165a2c4c5ad82ab15b105e61c782810786448c24886a70a8e05e4147c54713c222ac48042618416160c01c82cf10ba0984206840b1be909862c18039022613b408189dd0bb618ec2578d6d0765074601b820b011a160c3ac8867051e10bc206840b1aa20c2c3308a111f5500e601e80390bb5021e01b8087036736fc125408782fa021402980370b0606cc1258087065e074413040eb8f261834075426182c2082c51389bf139227044e189f7138a03ac101835908de00fc75781cb02fd074633a8671125a102c00740eb944e26fc4e489c113ee278c4e282ab138d021e01b858301d6058404340eb8b0603aa043c037010e13ec3dc81d11f7200f2125c17d157506ce0be803704962aea043c0370b06021c046417d810a014c01b85831a62301c033820b20821034205817d0c12098488c81b282fb014c01b820b010a019c2068583180e34c48208103081603cc5ff820d02fa12442ed8671101a004450e8f751c5e3e3c2cc8feb00da43944e5417d97fe02140798c0700a634c42a3817d17fe021410680f3180e014c6988547006e082c4ef82c9177222c45df42c9925222c44808b1c810b00dc6b4808515750a3e01b8583073219ac7c98113020627742ed863b007a051c167844d0cc214bc371411380f201dc0a68071051e09e429084c681d724b40a7840d081633a418540878cc2051c31d89dd0a0600e2042c38718460f6c630820b14320b24169808480a7102402982f306e600dc7ab88210b0616740e1822705620adc1e18e630881019e4438c6080a700dc1b98d0d02021024235882105e63d5c2c180eb0226021c029806709fa12bc31d8631028e317c33085270a5614bc2aa8a69080e0b5c3b38846812703ec1bb80931ead079e2c187590d5e1ed40f3885d0dca18241868a6087331acc03f433ba1a60f02197c6bb0a0620343ff8990859f117422c81d085570b74015428d96ee2b840f88b1b17662bfc5b1828790a60aa2140cb7717662d8c237904884ef)) (q (ReplayFast.packedGroup 6 0x19dc21ac89d0a9a206a06bc339027a10d42be885d05f2302c0dd82ef05ea005401e8f2f082e228444f80e50cc619cc3f082b501ae1114432860f03ca1b9437387db005a168c13e40d78b1a035a21acd350d1a004209ec57d10ba0ce409e80ad086a111c33b8f4b113a193c26b44478afa0ce409e885d015a10d417d8c0b01463ff475d8017007a3cbc00781f5082e198c339889f01ca1f8415a844510ca183c0f28f5b0b463bc2222c57d088a3a5c3ea8028888b16c42d784ed1c0110d669a800f0cee338a09ec3390afa04f433b807509fa233440d413d807a0ce479782cd027a351c69a8013225a1802203c8b72111101605f849b109e38921ffc5eb0e521cfa166c339141210541b98673113e21348bd413d807a0ce479783ff070e21a4302860f01ca004c795806d103a3dd46f48d730036272c44e80e90cc604f2072c387082e039416688a1088205a478143ff8afa217416d803d06723cbc19d841700e6228444f86630ce61f8415a838d097a0fa465b82fd065a079423e8f5a83cb437c86e820d186a349486381e5116e2bca0f2c1e51ed6350445e89a91a7232ca1f4c57d0ee202ac74b86230b6216ac2c688631ca90e3679784750c1e1324720433b9f1e004c795806d103a3dd400d89cb1d16227c101835913620fdc794403d86723cbc2be8e331b6a378c6b480111f1e1cdc009800f1ae63cac01e86ef148617bc11a806d09360cec42e82db071a1d644e083dd0d3a02fc4fb43dd882a0dcc78d40bf8936080c1ac80e9017e280a1c6ccb5196e27dc17e89c7040623343318e848677378c11a833b071908d63a68234871b1a6c0078013002201b435f849b04a23f8c7b68a03138e080c1ac8d8486771a6c2f78de3001e004c00886b50ff620ac0368dc30cc6126c3b189f6867319e4117432f98f63d6c0f68063090d0c2610d83750b763942142c1d508aa079a09bc037026e00a2134cb3b21362ce45a18b4708de3c42125c80f0f39068601d864b007600dc0d0874d1bf638cc11ac801199d068601d8037081e0cb44668d9312e619dc86240e18032004425b881701c103ae35c82f90022432440b824a81bb107c6c9405998aa0042029c41f149500ee01b805300b21adc35c86b5007605340cb82b6807700dc0d0874d196a00dc0d0874d00b21ae442b80531ad232dc4338865071200ec07586710b9a0372075c6871daa18641128d0080771ab435c86b710ae386c68f803b192203aa0d0c03700b2014c0d08671046a003c205833a846b1ae435b89e3003622c44e641a1806e016435a86b90d6e014c76a8d1f1576308c1ed8e8f192501fe62d8cd480b3014c331803704d21d3411a8cb700b219d403f885b196a219c1428389078a03cc18481a113c101fe0298059006e09a43a6867517b6065c0a680770b3a01fc3fc81dd125501fe01b826900b201dc0298675029a065c3a68bdb0b3a0cbc03f82b686130c245bb41a18d4e22ac5be8b2903422b5215bc07700e20bec15b432f8e9a00641128715094e32840d9c33910cd016601b805304d21d341ec86870366160c02c41b39a26004202cc03704d21d3402983d903ce1a1c2e5886f06e6329c25680590966041c65b838d036603aa18bc52b091d09a60298269006e065c19d4269862e014c01b8abb065e3184204840b0c4a447c2d082690a9e242c1ec426b9f660b220d9c26b03650f662a785530e210e965e68bb50e662d9209bc52d026d0e363438e1f03cd0ade46583c284d70adc15d871284c32c445bf8b2b1d3a2b5a10acb1716e642c45d78add15f60aa45af41f188de2d4c82e8acc837f2adc6ad411396f23b745c540bb9f3e2ed2029c037017608d402988570d721ad4089814f124e01ac31d866b00f613cc1c6406b829e09ac4934053806e02ec3a6805304c2005400c82f91a2607c403c88031296074c0358711042a08840db81bf1c2e011c0858eaf108a10c4217842b10de0f0457a861886832ddc5d385df1711098601b80bb0e9a09840f8880303aa1c4431d84b121f507c605d8053006e1d342068106817700dc05d807b03e2215c35b86b90d6a01d40a789270c7614841a0866b071b198413c817119250d0605d81f110ae00dc35c86b700ea053c31d89270a421ad403d8d8d19263a3c1d241f1957607c417c885d18c218a413442758a9a15246de426985f2195450c8d8d04d20f020f8c0530176418c0f8885d1bda01d205dc0bb157509ae8c18df884c316242c583c6820f079c02a8c6b0e2502ee029803701761adc35c840d08164224717800f1f4502ee029803703e202ec00c82f920463994083814704c21d4c25b840d22c10986029803701760be48118107028e1c4c2068054828f0b0440f410785f22f541358275111e0f040a38a3e817707c4083858901760e32083c1f1020e21742ce83b50c7634c41c6845504c20b0415e871883e3162c3a44107878e162442e828f076a195c31d81f108aa0aaa029c03706821d3411a8f93020e160c167894b0e02014a083c341046a3e4c01b874d0226041c40181d30e2212c42a180751cea21142198866879f11bc5a941138d6e1ae46c54107846a3e4c01b874d00a60be46898011029a0ef465a8867071210d40834053846a3e4c01b874d00a60f1c2c4828f0cd6044c0f38013094e0b4440281b4878f00ec01e8714851f18c431a814d03ce) (ReplayFast.packedGroup 6 0x7401e86770cf2351c7158d35003b007401e857d00520914016911b11420b040708558805b00f401482450ab2033c0148245007a28242ac919116c200742be8a1b0c9a1d7446680071de632bc01686531996193c07582d507ce0dfc3cf87cb053630d40568ddd00a61f84403848d083210fc21d818506a20de431d886109d6274454289b50efa2be2016c01d0052001c122803d141215648c8857d0c6200b431a40eb807a00a41228a090eba233465782e51de60074003864d0ab218f43298ccb0c9e0b541bf879f0f9630d407588b5173a2c3c70883cb17be2742075c0ad14121d742ac919114822af45b18b1b1766097c1ab8e0703b6228c4e889cf0a660fdc4ae8c010aee3a1a070ce3308320c2a029c845036a445c2a0881a805b3cd402985a9130200b450885ad085e0b5c218861d01af011c09840538afa00a431a803d0e1a45440b1857d0c6a228c403815f22520f4c2d581431fee04b402940ad8e3e1cac5ac4029803a00f433b86790072058c01486531996193c2b58e2b05aa02b420b8d291aa61f2c148843b0ee6092416140298072058c33c8677007a38ac01c803d01ae19dc339801d101202b41688417059a038401487cb0b1a0f4a070c57d0ee64504133861d070a110421d8127053a375c2d840d78072058c33c8677007a38ac6fd8038815b202416881b480d72edc5c18b5d22da2be202cc2f9002209bc86483ba80a710f414a8440807300e401e8d2d0ab100e601e9015076d007601c801d0ce6391201cc01d0ce615f402986ad007220043a28e67129607440834039803a014c02c8815102e00e4339806b0d5a15f442e86310c6a454c06b80ad225238c48c340398d5a15f442e867307320bec247803880a7014c00e88012235028e0a581f480a7014c035c65104c9014e029801d0ce615f410c4059a2360072029c01d00a619cc01e857d2236205403582cf202a18d4147814d01d5014e01e9015003a19cc2be86310c6a408402980590e0a461c89840598ce6028a029c57d0ce618d43188053124e053436a80590071007600e880b113a007440586b50cee19e403480e10a0612dc03e80550da1038635a824b05721b4200ec01d19f6038210cc6312042250a0e8c07908b9038600e847681bb1adc35c807081af00640dd91b10a461ba2014c6dd0051028e8b288a4803b00740b186770cf200f46ea8e2a803b19dc33c80e101ae1adc00e86790cee003c051801a803b19dc06b86b7096e007433c881712ce1c5a06bc01d0cf219dc0f3810718f2227a00ec03d202a00f433b867901c2007424040a3807a321433b86791172422200ec6770cf2038406e803d003a1adc356823b04ce01cc6db83d2803b099440b86770cf2038406e803d0afa3a0442e81d10432088c3bb82fd003a028c05680d685fb005c23e870d05f907462be8d7d089a11548a5849281bb0d9c06e40698cee19e403440dd81ba20040e8889c87471adc1d1801283a3037401e86770cf2038424e865103a238ac20f847b00e5127633c867701ba00f46b78dfb1c55123689c908883a3385467840dd807a15f406e805303a21ab41cc885d05f61234328889d102a123c82b448d8afa217462b863483a303740e8857d091a00a48108cc10fa9123601e849d202a00f406e805303a215f43188635124e0534253889d102a038424644a7894e217435c86ff1fe622942918f6e894f0be400e449d81ba014c2be86b70746123e325801281bb00f433c867701c20374240cc8507d2003c51b908883a3074467d81d108ef091413241d18cee19e40e8880108ed07460e883b798c2099601e855883a3103c33b867901d6332c32786250dc2131c42c82fb04ca0fa40e8438d98fa1ea46e043678afa30bc40586b502c20d9c17d838d19620fa41db447b85f61b8223bcc63199d1176452818f03ea18ec22cc4551d91111e3aa8866888b108c6c9443585ea408a203c70306950fa633b867900250e362be867710221404817863b0d7643ea19ec6af15150cee00b801905fa3b32196c0c90b5d022e81087992042022c3ce43018c260cf2166c1b50afa210c014856b0b6214748a5423b811600a20f2cd6b1b39077e2be8651222622346b58f010b6104f630781de81af15f48bc83d2807b035c01e80e58cee315201ec0d71baa0cb401e83390939035e196803d06723cbc2be80d70d36039403d8677119a2824450889d0eea001c1fb87e11022153465b886710ca3bcc31d88db06a20e1c2ee860f02761eb44c4813d177a2bfc5b18b35017e2b8209ec8db027a2ee45a28301162504f646d88bd027a2bec56e8b5f017e2cc209ec30104762d02072c13d01ae2164196803d06723cbc00784171a6a0394450889f1b92198c3398537056a085c4c281e4842f1d7c66241e5a1be079465b90da83cb437c22280cd21b504f619c857d027a19dc4668434827b04f406b832d007a0ce479782cd0676105c07288a1113e010c33186730fc20ad480d838d00e61acc0f2860f042e30c422241e58ee207921c6c0d71e5e0ce401e813d059a0cec20b88a10ce6406c44f82b50fc2198c072832d0afa1ac41c683e903cb32dc0f2433b80220cea196c32d1a590cee009881d1eea1afc44f8e99081e0cec17289b8827b035c01e8ebf0d761af46a389ed00ea34d419c840681af0ce42be885d027a005417c80d70022))))) (q (q (q (ReplayFast.packedGroup 6 0x27c08182b5a08631f2081c6050af6040c14ac079032a25b46e041038a76040c2d680170cb2122204fc57b0b5e390404f801718fa46342eb428f8c2616041964289806e2e6a137c1eb00c9099e1278b570bf22b52124cb4f167a2c7c5a08b051d2a2b2a0eac1d50a0d09160ca8204846b1ab46a28be3082631aa115c85910b6117a111c4a509460816340800d0d0d078644581d18a5e19720e2c00d147506962b88b7a82f705ec5cc4139801a0fc2070c37d1e1618fc23e80e081cb0df478540e192ee2e6a06ac0d50706184c6638138811b2c745a782df180e302c01b8b791b4633dc2dc407d83422e6a037c00d167d01b6006879d038a3bdc548807b00ee0fc2034c6af1abe1ba40f581e315421484032405388a63f72027c1f70e2d00f65bc84dd1769007e14b829d087d00764ae88f50661003600e800d003e00dc368880b0d6a227403e8068803f00f4006801f0ab2264c415403d9a6a0032017c57106ae38444e889cf1a72326c1198395051222a478c822f03b623ca00fcd31001b00342c18673113a228416080e10492103c4d6400d803a003400f803701ca375419c800f0026004484482351ab9007e0068559003e00bc0ba8e330349007e0068053007a007440c855900da264c0468007003e3bcc657875d0c9a0b9403781d1009e22d45e286a5233e273c1029171048a078457f42058da6381c5b1835106b60d7457f822b15c10746657875d05ca19347798b6b174e2e8411185710d4a2744475899b03a245c41228af303c30d6c396886083a31c7c3698e07194a2d5c1a8835b06ba072c5798ad505ae1642037c64d0eba32bc029855900de013c45a8571178a2c6c35283571bfa25e44e788610e5a1cac57f8b6305ae283424691a1019e2b844ca868913b5033e0d3913a80df2dac5d38ba1161e088c2b886a507960d5c6fe89d110c224cc396806f191a025457981cb15aa0b5c54c408d93262332036c00d1bc61562029ca1b170d013e5ba88b516ed00f62ac8dd501ca33ec06786790919003600e800d005e00f401b80e5088a30ca01ec00d005e301c50484150cee014c44f8537009e2ffc01e404f8c92074201ec00d141219dc20a889f00a6207401e82b5011a301c01785370c92308c7ca884d06e210ec1a38ff9180a354c13e84f719e500be33c8da0801b0074006802f006e039419c8c0717fe33dc6ea85991f1e3dd454e8a1d001e004c0088de905ca272c027801b0ae221ec2618fea80b317747968cda805f2ffc603805900da003400e801f103246ec01788c107d6222c50c8297229a230432a8a191f2a08141f591bb180e007444e861b18fe153440d885b1ae243cc0f0406d81ca33ec6ea88a1089246ca02ccbff001a0074029801f0cf2301c40c8059082e00bc46083eb1116286414b914c805f254c3b6887b152e30d401788b9175e2c5c62790cb177100be5878357005d016633c867707d23872029c6790cee37541f48883001e004484488b917fe006a017cb9f16d62e845ce8b0f00a6273c703400d803a0684194881904ce23341ed86770cf200f402c83e90b32220c1a28a1d001e42246f4806d131a256c017804f1396271c2b88357001a38444e889d7139e34e464d8233188a0e5445481db06f5099e00e81a101ca192c6ea88cd081e0fa4441800f002242246788a3684cb4304190425f92e21702125c14d03e9067e35687450e2103862c18193031e03840cf4249801e0b4a115c2d70a722a640db822a848b0b5c1bc88c510da08aa117c49f045d088e5cf86a5044508ee10d8eb8806b00d401886f114c508be332900c84472df45a08b290ae24572029cb7d16822e742b8805284332dac5fb8b9c83cf1ab452441db8cd231220e8c2eb068e0dac1a7418590f61a7c49a41698e8e1ab40f340f1806203c203ec01d006e1ad440986790cee19cc15e82b9020e01f43ce87531261057e21d84411b22379c14e816907e9052e1e28f5c811b00f460384170cf219dc72e8e5f0a6e0ad41a68c231f2a466c0468d53087d00f620b83db007a2232037cb9f0e562d5a029c69f1bf900f650c8625059500e65cf8b6b16ae08445be401d807200743fd8053007a2272029cd35003b00e400e857d00a6057c8c888cd00de11d423f82191bce18c431d865319960b54117814a80df00e40af88cd14124644029801d0afa25dc51981d100de200440381850c9e076a0c2c007146625dc2be91290c6218d48b28185044500f633c86770072058c01e8e2a80a700e400e857d00a611fc0af9191119a0864318865319960b541178a151b4a2282117c039003a08ec5064219803a11fc241803902c6260411d821880a700e42be80530ca6193c0af9191119a074440381db845e28520e8c8cd0072058c01e919103b6074411dc0e5000d069624680ce80a70074029815f8072058c01e86770cf2033c0af88090919057e33c86770072058c01e80cf113e105c246414b8296057c0d2843e8447088c6f38dca844715a429190ed108e138c16b80428433454c4c08567141a20f416a87dc83a300e400e857d222e44a43298ccb0c9e0b545068a148297028c50a40e181c218ea037c01d0c0601ba075ca8d15562a22070c54908aa07d2029c57d0c22014a056cbc50d3e2eca014c6b70d7201ca00ec029003a20ac014847680a715f48668634805b2df46518b9c8053) (q (ReplayFast.packedGroup 6 0x13541d845b9968a2ce46978b3a822732d40894457961a0b7c59d82a915950bee5a782df163909fe13f8b1c824b115c4ec4113996e219c1a8886509b230a40b581650f9e338450c82990f6e354c31e8125087e044c30482fb094e103446d833d0b6f2da45868b8f15a62d5408a8af089ab2c3426a8af9158a16d634f808289ab075c66e8ad289632ea42dc8b78867b2c0c5958ae716523e6c590802b16450bee0da807b096a252c38b86b90449044e2ee86190226211426a8ef50e2e1ae47594113834a0fdc3f08801094e3c5420688db0686044c44c89d913e225f460a851904c21a7c8d7412590ca1774433860d1f1604940d2833d10b2216c16d85b50e020bec1e38071092212c40da87e11002129c78a867f03320fdc12684570572276222bc84919763e72126cb01176a2de45e38cc904990cf619e80190d6e217422b83c6867b0cf42db88570d721dec03845b790ba382c1e345b590b22b7c19e8d970e220afc18843439b662e4a079cb01176a2de45df80f30e461a7429e834281af035c30c45a996062cac5368ae689b322244458c0510ce10cc6a842998eb21f1c14c88670866222a240c48111110a663e38759108e2194444888b1aa205c41bf806509b20a646d542b1857e0ac441f45a195f62bcc4588b010b33375467c859109d5164e45085918832003a04bc077012d16362a8889e89fb0b443d343c7878e1c420f0c1e111190fce1f984fc8aef1aac3608cb9001d0ede074835913fe366a009c013076d15d60068b0c8633350459340d9863203622b9c761122d032e1f58c290f9e20dc0658ec48ae31edc64c456b806e2e621cbc8891ea2222a0f1c6b303d901a617782f100e100260f187bd151e0e5c004817100d1159e0fb8176833b0d7c08d8119033a3b6a2acc8a1113e46a42a8c5530409151e35787b51e8d059e0b382b3887a110c15982d8876f1abc3de8397111205c40328299076e404a009c7c31112316c29580128a830bec038433d896e385c69e425f84be23c20e9c60f067905de0e987151b2e43fc0bb453f8ffa1ffc00745398e8e06cc653411382262c7229bcbb5177e2cdc580852586a60b74659868f1871147e172906d1e25144e5c688ab1735143e2c3858500e1106e20d8a12826b184c1c180d30269141e3098f44811b1dac0468cc516f102361c3858f0d322ea45cd8037007629bc04644df89be2c4a27ece47111513ce5878b7d15aa41746158cac89d733e44508d930cfa003a273c8b1172913868468ad289bf2c1c1088b0a82bb36440ae44dd8ca600da26dcefd124e01c226bcaed16da2dbc34e87230d95134e87481aa843f1ae410f8eff0e25134637286e303d612140324073881a003a02ace310e3201cc02a40758b1616240384073832e32aa038c07100ea01cc0074143828618e2257cd91081a10fa08ac0c10bf2075c1a982dd1aaa14fc08a417f841605fa256c35311a905fe59b8bbf0b6a2b8c2568b79146a3d946da88bf099221a43ac8b6516022c7404f8351176a00fc101846103ae05fa256c58f051112a63a68cde82270cb45c5811318563782253c8051006003a1fac3f517a5023e35a88031c8a246c2a58757011e31c2251c6b52089127e5688aef16a62d9c1548b7e893b00345ca4493971e1cd45784277801a2e5a11dc1b70449086e11d827704362f8c6358193069612cc73740338cfa19ec0074031806200cc1738a54891f103c033448d8d5e1ef444486e3090314ac47f447f8a5a16aa114c2ed07c20f04114805f00c60a4432e890688a30db418e42658b5616b4296845080bb0f84446805d04ca00341e8c651007501761f0888b111a14bc0f182ed002a01746a680651cfe028464a405d80be05bc02e426587c2222c446852f03c60bb41e8829119c20194132816f037201720f1c2ed07c2222c446839702221f4c0b290c103c608a223bc37d19320fac460847707d632641be8dc702221b7c5f0447788ee10f4450816b1e0511de20c841709da110c14b82d888a734d435584499f02112200dc03f0a25004e3de86af2005004663486fc801f42240088013001e114c00d88b108ed11ee1b98415069911de2248e2e88a71124229445f8ece33fa22ec74d1ee51016101835305ba03a42028c4d05cd114e71780110026003c4cc8bff211222ac3004449801a36e2218c5770d52257220fc5af0a5634da1fac00d17310fc65bc864117a50fa60068b5483a3230464c8e4703a10da6237873b0bee157c69d810886131d5417583691c6a0c221e9c6ad1e760f1e55f871484ef2f8c259821b0e961ab40e9823b150e0f1c17a8e4914ea09da1dbcd5302e21aec374852b089e188403243858afe11f42d88d530dd10dee0068b27172a2e4c3fd8dc286f32a8c0068ac086e3199c1b2cb37001a2c9a121cf3b09663fd4356874706ca06dc121832e85fb003417e436b80be197a1b3cb4d03422e6206ec6b901ba00a403a8cce86bb06840bd434f801a2e321a2cb6b0432099c2ca433996fa15c45b5432d9f6600340d24329844a1c5a190cf1321420cda185cee917a50bf65c78b990f4a2e4a169ceb516f5036606c816f11210b3e7b28dbf18f506960d28b68859b067c401816885971d3465b42c3856a25b403c853a857b0a5429d42b990ee2e4a15ac6050af60ad2081c6050af604f47b2886906021d843aa838106ea) (ReplayFast.packedGroup 6 0x163c0b1801d0e9a1d9c0778889072e03b42938d051e3503be65e801d0eca163c30c8c290352007441b83730b1e1d943b38047122a24fc22140ed8b1e058c4458889072e10ac4d040eb997a00743b2858f0c32058c06c8f150e9a17741b980c30ece011c14c87e1105e20cc64c8e7d1116222431e80ed01d61ff461a8343049a03bc78d83f7085a226448a89f10166165a077c5dd01be048c22083f713b222648548a9e81db0b0415f84fd02460d32075c00f01ee104c78d40d9803a1d343b3899d1bc603645048dc307ba201c12240d9803a1d9c14c80ef07120364065c0cb1931036600e8767091e058c6f180ed001e201c44f858f010231442a580eb068603644ce876519b6198c3a680c311b6257407e89870002137a077c01d0ece123c0b18de301da003c403889f0b1e0204628854b01d60d0c06c8545133a030c3b2871b0c3221a4264835108523f3446d84d9111a1e7c31e84d5171903b64ce801d0e9a1d9c247858f0186058c3b282991bfe106441788330ff6228466d80d919320d0c0c588db088203f41c485b681b3058c00e874d05321a6c61a90a30f6e1fec3ca8521072d030e0b18c25034a082c06c80c3003a1d940b18c2516aa06944ce874d0ece0a641748ad300ba17e40e140c382c630940d28fad15a600743b38af10eca2d543a68299171e0dcc07f8035161a030c5b440d982c630945b440c390a600ac5c6408180c6017c32e90b4806b281417580cb01b2325a018c853109e2d545788ad3164e02fc5c84001984a0b74000801d0e9a03bc06184d902c61d943b3871b0532020401a863d1a3a01ac4c3803122d500d614c801d0e9a1d940b184d905ba0004077808119b6030c3b3871b006a16e409885371e3e34740874081807202045b28b8b09ae2efa040c3fd167d00e63b78b78806b0b7401a8aed1e862dba01accdb05ba00c464d84cf1dbe3c5c01e403199b60b744b18987010200e4018803506a630e47768331066628c45ad8bbf03b6125c2de81ff03f603b41e441318532007438d87670e9a1d940b184d905ba00040778cdb0c7a073c06185b91e3e06fc7548397078a149c079850b07fa04c41a98aeb15de23bc57b41319d520f1416e801d0eca1d9c023874d1dda0ccc1318fb101be02cc41a8389026210dc0d3853f1085073e3cf87b70b720d0c0dfced107fa043e0e7850a81df058c00e87650e9a1d9c14c8c611cfa18f43cf87b7106e24bc1a883890689030e26c801d0eca1d343b38941128e34e464d89710186318473e8cdb22d618f43cf80310b2a32cc2378b5a8187136400e89411a72043c4a38971128a255c1198c9b0e9a000416e81630eca1d9c38d829900d634747548cdb22d600e431e83c501022a4c0188fd5006a030c78c859501e63c941a9844b1fb5000616e8163003a1d343b38299133a309424781a50002250403587b70ff620ac754889f1bfe08142a583ed152901ae61a834312b900c65758aef1aae2bda000c99d02c6309400e874d0ece123c6f182dd09b21d9438d829910be06fc1fb8419001e14cc4038c510a8a152c71080eb00020d4c578400199b6069416e80311dda0cc41999093000203bc035917f16dd03ae3db8a9480d70b7461a834312ba215447088eb167e247c4d4893d187e25e4075806b1f0a3c6436784c5062a07fc57b41bf933a058c61281a5003a1d343b3848f0eca0a64450889f0aa6081441788330ff6062c4448c350686110431e88eb06a20e244bc849f091607c40df44d98532058c5c744d78bc21a7424d8a4d126a18f4851834282c700743a68163006d0ec65818ae716462b241548b2085d316dc593427f909e3e7434f8198838705f45cd8b8f16aa2bc45698b3f16d22c9c1748b9083332cbc5a38af9076e2b6a00ec4d918520074613411395d20b7c57240b1816201c207ecb2d16522c94590849b06e224d200ec4d9022620c400e8199113d007608982d7053213643db87cf143203f46708113185205946a9879f003a32d465b863d0386219413f8f15173630d40d282b912ba26a41d88b11162a2b945898b030e4639821d8c95d130e17741d88b9d16da365404188c68763238461f85250762135a292c8f119d6238461f85dd20ba26ac237852519662b0a292cac50c2a2baa13fcb8b16162d9c5778b7f17022c946b08b8283870b6c46d83bd033310bc433401d853213643db87cf143203f46708113106218f46d382cb00b20d4478a81a506e610bc1c4806711b60d0c0cc804f003a2ed45d4827f16f1013e1b98b0316562ca47cd8b2f0b6a2c8a00ec8db009e366c4c3898f193625744a481c320ba1dbc00e41c39f962c42027cacb15ae2b6c1fe869f030a147c248804e83332c2c5b38b7d15a23e7404140fd89b2044c41c8831185205ac0b287cf19c2286414c87b70f9a1e7c6df886710ca32dc30683731ad20b44217806711b60cf42588199149e03f46be87170e22070c11241998332142e584876f0a490666586817d17262e3c5c890e515e103f6528850b1d22003c0cc85cf01fa386c38841139ad2044a2ddc00f040a4642292cb6f16da1494576411389b20a640898cb70f9e30a40b58a191aa61e7c65a85ba8b832cb44ac8b28839f30d44ec899f135611bc0e745bb887e0fdc5c78b27161a2e442928af0868b0b2415c817d186a23c46758345171e13564708c3f0d96))) (q (q (ReplayFast.packedGroup 6 0x162c00b8079014500f60068aba80770dd428d4039801a007455d402980f60ca200fc2ef0185007601e80290caa286431e800100fe00dc006803b01de301c6118c05052e33dc057837306fa236c00e869b003e013c7d28039067a168445880f716d5013e46d815c803f2dcc5d18add162e0a040418fa521610076014803d0caa301450c8c23052e02bc1b98351000201fc01b8cf705360a44603863d001a00ec077801f11b621742b785890b16013c0988071039207dc06e8bc116922ebc34f801c81bb0484098401f805200f432a8c051432308c14b80af06e6000403f803719ee301c32b800d0076216c16d8adf01ba007c75180f5020e3934213875303ea00e419e8ed50b423a7c07bc28111622b545ab8b0f022a2e7207acf83031e07d206ecf031cc6060c27640af888610ec0c484ec807b00a432a8a190c7a000403f8037001a00ec0898389180e308c105886710d2301418b829105360a5c080871b088610ec0938123034e2fb401e80af10b6356406e84271d462b7c76a81f481bb216c2088ffd05ea0e8c03840af801a21742c4858b00e203d40e482211d4500f6077803d0d36216406e88db02762dcc5d18b5f175e2bec5c28b1708de41a201ecbc7065a0bec01e4029815e01fc0148113024a082c1bb8001006e003401d885710b616242c5807104420d2c1a380f701ea09d43ab8f95075503d625b814722c102be092802900fe00dc0b1837710b2043c07a80ae82c701fc42e800d0076223460283ef18b609f2092c029041600a403f80370202049201ecbcd074a00f2092c00d0052044c03f803b000203bc6038c23145a1e7c44688c1078a236c134812502bb04ec1968130827722c419c8120824b28b458b8b7316be2ebc5988afb08de1b12090c8b1161e2e7457984c3174100f65da803d1e61044e03f8f8b006d00e65bc8bc7179a2ea45718b65176a0da458040298052162c000807f006e003401d8c07184633dc3cf8e47111a230469f8043078a301462d852d0a5218e446f827d02761fac42e869b01ba236c01c8d9f0962168474f8c5901b72c3c5ce8b57095a2ca201cc66319ee036c67b826b145a037446d80ef007209a206ec373015f101c65a40398d3633dc07780af196a00e206dc3b30d0d00e65168038815f1a6c077871b0ea61c0c6668039807202bc1e683fd018e253c4a6878d182a27bc13088990d96075c7e4403991da253c06383b1165500a6000807f006e003401d8029021e301c6118cf71c8e2234460827d078a399442e856f00721d4c1648619197a236c00082150c3221a4458835116d6086462e4039800201fc01b810f0052003401d8c071846391c13e885d0b1201c42b7888d180a39941f68cf71182036c1e280ef196a219c432821f11b60d442ee827b039207dc08982ab09220924098803901ba048409d86370cc6049449a81990d3e02ea01cc03907fa225c5958b2504fe383a098cbc7163a2f345da84c31601048646d83a1129e24dc60a83210b51044e03c83d92331043e35b86b900e103765928f9d0a3e2cf2014c889000201fc01b800d0a4600a43a387d9053a2232014c02908b203740ea40298a9a207c8d8807700520a1203fc07f181503be077800d0e62438c03fc00d07a206840f2888d0c26363403f81de82030e2c22340ef81de03fe7758b9881df0d0c07780fd98c239f4207852f02b903ce6c38ce10fa63e82077c2b9173503662c180d9171903b61c380ec81b3032c2c18b9b0b06036427340ed8a1e31cc2e3851a81b3160c58685830af603b47f1858510ae1d6416781cb10ce0d4406c85c70b0e143438a8d69000205ec2b78b6901de2b4c66e82dd164d03be5cf8ad516ae2bcc59490930e5e0b742ad40ed9ad20004065857b0ade0b2414689e111561a9c56a8b5701d72bcc1548b9c81b335a42c1857b197a21943ac82e881971664065857b0b06143c42d885701b2171433e867b10ca21a4007871b070e105c44f8eff039602a65698b9116d22d545868b2701522bc206cc0cb0b062c9c06588a10832105c00786ab113a201c46687e10af6160c2b78b910686236c06c8e99186a23ac4cd8b93172a2e3c5b4810916a9036610680d90d4a2e4a06cc95d1352350457840cb997a171450440139d32343c004c0090025030e17582f11c620f1a000cc25000100d656585ff168100761fe851e800300040b18b688003032c06c801d0e9a00d42c780c302c61d943b3829909b203b410583891e2a336c0758e7d1116222446d83c50c7a03cc2e08f1700022c4c6b38b0681db0a6400e87670eca032c2c7803502c60ba2065c01d0ece0a641be80ca81030d241a3884d002a089a01ac01d06e603ac4448cbd0b1e058c3a6876701023eb404b839718b6149c01a8f1b0b9a04042e7800f09da15544198440806b0a6400e8765018602047d680d90ece163c1b9874d01fe00d4164816301d639f478b88890c7a32f42ee841301da14fc61a8b8f01de37cc4d540ef8226115c5aa40eb8f9a20dc602895f088502060b1858f01020dcc65e80d9003a1d9478a867f0c3203ac0778121024603dc50284fd001e03f407687cd106e301422140fd86e613f400e874d197a17742c780c302c61d943b3829900ce10f42208c05107620dc62d88891c06155431e8c350686124425d8019044e1ebc4cf89ab1c1e0f3a077c0eb06e6) (ReplayFast.packedGroup 6 0x1c457988ab160101c67978261196a35a465e8605018a01c424a40c58e9a0dcc04b83dd1412370c2a9824480e3098465a874d186a32f430285dd0e360dcc7978db5104a099c5df8ae317162d9424d8071163a3dfc1af899b134a321c49e86fb150207dc0248409104101c61308cb50e9a20947978db51ad20dcc04b8cbd0bba18141338bbf16ca2e2c5718ba9186a1c6c077821b05d602040f78413106e083426981bd018a44241e2822703ee327c0c9807f00e1089e24d82531a9626a43798691110902061758373215a020411381b71d5e001c5cd42678e36054461a80ef043611c444d87ed093624144558ddf08da119456a89a9007e26d437a877d0a6a13bc4b5856284c32ca445583648217201c08541339bf637dc099424d9e66141c3b380d484931814264423b9bc608de6fb8448846b05345fd421f8a9e1524318421b843621f410f822f90fa0bf2110c36d1b4d087e455830a8437086c5ce421d9bce10ac691421b8f4a2e8210ac4110826003a0f7c4110826003c6d38cbd05d608340de850921163064152842b0aca16942d390bd0a6106f617581ef215606f464f807f0b922172106c2eb07ce0b5426980c482770b941ad813a831b200446840a790021d147bd81e7056208ea00bc017031a005200bc0a7031a005a0c1c6b50305064e1b682eb068e327c0c98a7083e3064c03f4049968201245a4800103e22d320f1c6131ba501be24186c70ada350c375806303c5012603780488413181443541f58d6201c2089c1131b5a2a3a0f9c6151e45077e0ef834283e301bc67a41e58e9608d462041df801a438a0edcd5f09a1076606b885c805f178c01741d5800215620e9c00108ed073e034877e82bf16140af41c98bbe08ba02cc05917b105260a482b683871c740ec41af80ea4022092c57d024906a6179841a82c7202c45d41538afe3f62029c85f00a503365fc80cc829f003479340ed9a62007206bc57f01d9033617a80d680e303340384145828a01c20a4c14900e103260648070820b053c03840ed8b0201c2050c0a100e1035e17b8070802f005c0a94015802a054a03fc0150209015602a830901da0dcc10d807e80db01b45c640ab973201b645b8b94806b05e401a8b9a809b058c01ac0d710ca02ac06b804d0f7a05e401a817b11261f043da879f0d5e1d7c69a886901a2114c16c83890cc601b41968cdb078a2e645bd8eb703863a0c44240ab88a602aa0b3c24f04ce2daa055c7c10f7e1ed4055415f9a22174a06bc45301ad04ce019810b8842003a06bc133009a00d43e08d5f0f7e1ed435780d7015734d416c80aa81af186469a81a90712034416c82b3088205b420c80d7001e042c00a82368267177402680351126059c0bc87c10f7e1ef43da86af0ebe18543048043065a34d443382d906a202ac068866300da0f14214889f10221b1c09984611eb6138c00c84be82671e4446d817b15fa165462e8979116e0e5459a86d91711034669a889d114220442c8406d9a6a3e0c0078551046e152c705806d10b902ae46688d11b223e0c2a8404d809a1d7c65a404d8aee32f401a87c10f7e1ef43da861906ee34d420a82d902bd00d66af86af006a0134104857b0c0a0bd417b8ebd08fa285a026c0350d5e04cc309804d10b616042bf8071015632d443180d1113a227c7908105043a152c20e8dcc8157204c408839b196a218c04088a0809b00d402687c10d5e167442e8ffb05ee01c40d788110f0a12f405541af80da227c27f8e4a826732f401a40d1884a227a026c04d0ebe183c24180431e3a074a01ac16702f2357c3de87b5042e06bc023820d006a228444f86630fc220442a8824503162e6406890dd16f6011c0e480310265072645b8b56826707245c8849b14fa0042068c0d10c2604ca0e4c5dd0bce17bc56a80d1026500d66af81af042e059c0bc87c10f7a1abc1fb8f2f081e34d420c800f10222274331854b00da1e7442e82590ade00d458d8bbd166a2bfc5c48ae1080a2d8a01ac8db042e1e7c75b81c90bba00d4434886506a21b740e78b0f158e17ac58541cf873e0f2c4a78951126e27a41828885016618f42d941c996f6070c4c3894d03922c341cf8b4515962ba45eb8b1e83932c1c1cf8b38838723648b185bf1aae03a456641bf86fa0aca0d7c6050af63d9436e8ebc82cf1efc6f3837d0f82357c3da8cb70ec21b7c0b3832283332f4c5a68b3517122bfc1db8ae0830f0fc45d441839ffa3fec0384179801a058e3de87b5157500d601a8b388047008c7678b4c804300840aec2f90a81051e297843d087605ac14b806482771ce45114131918214bc4454127801203ba092c0d10ca616b206ac0d30706184c02380d51bd604d40c38125041e042c0d782f1090a41ec2f8831e824b04d41c186131bd6061c1478ec10215048e16e869d06a61c8c7b14121893a2f32089c88d0cb63532087c415113e1c1c40a8e3f231d03ee16e81d71f5d024e00c84b307a501561bb80fb00aa216c490850e80ab0ddc3068f6117ca12d4087819700aa2164049410f88d6043a02ac60d17ca12d47b08197012631ac17a82f700a9043e71885d11c91041e0cb810681ef2e7c7df8ba881eb2b541aa8b2881bb129c38b40c382f207cc031837e81472ca41b88b24809f15f4027863b204e390203fc75506ea376421a804513f2346414981f2809f)) (q (ReplayFast.packedGroup 6 0x2d94009811d177e1ab418981771ef606dc0f6829306fd0476152872f1fc605fa034cb0102462b8c1af82ff00262e2c5b28b37080a03a416e8bbf066a1ab42b34041808201466a38bd28083014435782ff16022d940918ae3007e2ea40098b8b0bce04741ce8069026e1ed42a3804114b61184265872f177e1fe43cb40699752179c5e687410abe2e6c1ff8f7d02f201a45df411d90fa24ec55d80510d5e2c040918ae306be0bfc0098b650f6a151c02081cb14b611f42428c8d00921e5c09087f90afa2efc2ce872f02fd0146580812315c60d7c5b2803f158229145da8cc903ae351c5e98abb104a01444d189231276090411e815903ee04746598bbf0e9a128a08ec2a30f621ecc471856080a32d940098b8b1602048c5718bb51992075c6a38abb026e2f4c01f8ba90bce34ac1ce8971055a36a426684cb03d61b0c3d98ba916ca15745e9835f007e2e2c2f38ac1148a2a0c34b868b1102047408d8f09016a02f40738b3700a235d465a88c311ca1d3417081f9060632240ab41eb96ca2c040918ae3007e2ea40098b8b0bce33241ce8bb51a8e2aec09b84cd12e234ac5e9835f05fe1a5c345811b1e12037c59b8cb506e61d346868bbf00920bec5d68a52826f124424d845d177d04a66508cbd02fe2efa091cf2f0246007e00f8aba824712a4144403581a607aa009c20b002500ae08f82b48027004c00fc0ed1735004e0098b7916ca2b8c5d485ff17a6061c00f8b37006a0bfc16e80c109623fa43ac807d0092008c094813707961ab449d893719d627942cd86a11109007e0098bd316f22ea45b28ae316023fa47f18bb5003e0a1c015401f803e2c7201acb1d0026007e5cd8037003e0b2c15240138026181465e40138af618145718b6516022cdc1ac8123048612441048bbf0406004c2d78ebd013e07d401a8759047100d65808bbf0e5e00fc5d485ff179a0a942af8035099a1ba44b481cb072508260918605194d004e091848508fa181410480128487048c1218013854a004c55d42438af618142eb8dc1032a14ec2d7848508d2082679f8864824715ec3028123041237042eb81950a76107a104c12304123ed43278b9a847f18146508249013d0826302852b1a6e0b0c650818e8247048c0d5c57b0c0a37042eb819504cd048e091818f854a351c55d412389222c046648bb5166e15ec3028249163a32845df8db1024626a20bfcb37171617bc0bf884f0313214c05f417f97162cdc074849b0406389483c898f10a2252415b4015831e0052094cb01166e2efc7f4817f1716219414485070c1e2b8c2028b6482431e5c3cd854d0a0903ee3af8483041204a430340e381ce038c5f940bb86fa0fac21d8443031225540d5406988c201a2046c2a9024222dc14281bf01aa1f8405d808d04aa06fc5cd80bb801a00745e9408d847e090c0df80d5011a3314196408d8fc203541428243047e2e64046889d113e065c102807b07b2339435c8cf70449023613d823f024206fc06a80ef178e2cdc04680bb16021a7c3d0873501f60ae213dc23f050a06fc06a87e10d5a3cec255827b17350a66806829f130d09ee44e8107113d095644e889f0846065c433800f067e153c38b423f81aa090c5b8828519ee03541428507048604840df87e104f61ab479d8713092207dc14c835106e60df412a800d171a0034283823f15a50ac637381b71eb508fe653800d06a2217c4bd8ca70bba1f8479d800d15e2157c3f086ad0e2607dc2488741007e13344b4813f105208fa12acb6504aa2b8c5808b8b166e3f242af85ff0e8200fc07482e708b6133213dc27b037e0fa45b2427b837e035413d82b1057332dc58e42b79716189c59b42b1801a0aae65b8b0c84f7035465a82ff055209ec51682ab02410aa61a7825484f704840df88b707e9090e06a8f65050a0a641c483731f4a090c1c3837d037e09ec174429981aa219a121c7e101aa0a14356871310ce32dc7b28242850b0a14090c121037f0a6414d81bf17950a6e4498fe885331f9414d81bf803a06fc5ca40d5853200745c980d5053200747ac41bf8fca2e4a06ac299003a03540df8b90850300740e983810ae607444608c99060202ba0dfc299003a0a045ca40d58fc20a9444e80d51baa00ca06ac753053200745aa8b9505321d4c3a38755055200740df82b101aa0742158c1bf0e360a6415487550e8e00740778b9315e22e3c5938b0d0f421a7c07d8f2f065906fe38d8299054a1f8444e82a90eaa1d1c0df82ab803a2e4c5c7801d15e200741138b0d03ae40d44d2813f1052090401f8ad2815f33846a980ae837f0fcc1f58f03111a222c0df837d015f0a5c05742a98fc2370c15242858532007414242a5853200745cd4299807a0a6214dc82717890a660368b98851f22dc5c6428597220a063f18b9284f7003400e8fe484570bcc095857d0b3a3fec26d8105035218e47a5800f1cee0eb2049c747012504de1e5809480d31d1c79b401f8d6a3994034801f0a0612cc09b822a83d709ec0f58d030b5e0c7423e806884f70c7c13d832280df120c3af860f09d213942a1806e84ff126c2f78f0884fb0bac228427b90b20e1403441f58d6607d213ac1a1009109a66238c3884cf14ec23484890b5d094e14883be844f1e245638359160507be7a78176837b2b4c0608b6880e309847978cb5197a35a430280c50932) (ReplayFast.packedGroup 6 0x2be407485ef0d4a097a103c49b040603a42f783591c4a41e44c78851210907fe5c48b6315c2101458d41f993a642ba0b9caff11562bca09bc0e906b20cda088c111026d038e0b9811101c50676088819c803705cc088801a83eb05cc0888466805f05cc088802e81e3044407841f182e62ff20f6c111058d07ae08881731b5d079608881731ffd000e0b981110005076e0b98c0e83a304440b988e4839704446ba41bf82220f7a0dec111189502e607480b8836f22ac00f41b1869607c41a341af832215420cdc3e120be07820c7c00d03a1005e00b85d680970fac159817f0095061e0ff820715ed05fe2218297056505e61ea82ed119a0abc019417394ce05cc53d800d150605e453f88ad17fe29da0bcc17314f600344538a8282e700345418a6b116229dc00088ab14fd05c675b8b9882b31da48154157972a00045cb41438bd63a120a0cd69174504460a18ab90222050455e414386f2229c4568abd02862ad20a5c3eb12be0c3a066c0cd03c9050e5ff8aa2828303b455141399162007e00f8b9a81870e1c16b876708be339c12b81b7018504de24d80e906aa30041ca82e71c4a413413f89651885004e009906482431a745bf40b780260034045cb97116a2e32009c0a700da21d404586f3016e004c1e5888504361e7c4a687fb08a60482045c0a700da004c0538b8f011604a411980711e5e35a419280f515022bc2045c08b016e18f40948013129a08cc1e582df05fe0e3c0688f2f08a604dc6da87fb1ad2227c6e18dff07ee0cec07a8205073e291c182854b04b202cc80e879c826f029c036408b8c7a02dc09480a700262534045806c8243048444e408b9b6a20ac3fd889f07ee065c1cf82590f32022c2a58fb50b7502de05380b7173504a605380b71736029c009894d0de621d41e5887d02f622143cf821b025220ac3fd889f07ee065c1cf82590f2e1e6435d854b001e141428e90d0825311cc3d58b948243227c1fb8197073e081412c854b0f31029e05b801e802702dc00f8013016e217c11986f310ea0f2c16f812117362e345938129110a1e7c45b8e99172a2bc43ac80a706a6219c5c88305071208ec0de8ad316f610144bd4129944a04845938a67079621d405b801317362e3442f8111046621f416f817b0c8e1914302861312f62dec569835505c63a645788fdb080a10c45c88b930e8e1ab436880d1020f0f640834121851e0482091c89f07ba204412241219fc62e52009c11710ca1d6405b8013001a01b203dc43f05b240b403d80770271045e1c38eac81eb0bfc1138ae706aa2b1205bc11704660f2c14d88ab02422e7405b85fb02462bcc3b390250a0e03d2091c35f06a62b547998b28816f072c0eb80b715e5048614d88ab145229ac08b894d04660f2c3ac8fe3042e141c7b28b2916ae2b545be80c707fa03a41aa85ef073e3a74646840105c606c44a381cb1a5625c405b904d15e6230c01f89090282046a08ecfe3164d045e4498233079621f408b80371d3604744558abb173a3f8c8418b2907120c3208ec8931fd208cc08b80371156369c6b4835115022bca08bc8930a2502de45f8767070e0b5c309860f016d04461bc88ab154d03860768aba803f0034070801e81cb11d46e985ae81c300346b4801281630dd4223803681030034839407f80ea06bc7bb863880fb01d40b8816d0286140c0584023956206840114069957601a460381170ebe004c73e806707b631842468127196a01043e9811107ee18f40b581bf034a3c5444c82b313e20e244be84f10a3224e445884f316d501a6603875f002601247cc8cb50082069478a8f7900a222c45948af315aa0edc5be405195f62b7459883b7170901063af8cc28027014400980410ebe0a942468abb00a3004c020875f00a22c74034860f090629940708d790f9613a46d5856904dd01a60288b1d05960a22028c00117a601040098ba91602349c7f1853d1b7e17743078b370f122b8c5c58b79030e0b74060908d1f623c541e582748083004c020860f1a4e0a9402880130082183c6938fe880830104144405782ba2172020c0131f4a004c0f98b01176a010458e81d700262ea4571835f003e00046da8bd316f20cb402b807d05f5010600980410ea632da020c01307ca0a22009cb0116ca004c0918ae300822c741be8069176a332408e8bbf0d3a05fc0408961190e055c0fb8c9f215a064c209807f039d02060208b1d16022d94009812300d23324571811d177e05fc1758ba906fa0a2407283251716126c01f85e707fe13342658bcd0aae11840008129196a2f4c04b808100e208542098c9d0ffa0874106827d00ca169427a8530823b047430c84c8823b0df46d3818e80d30df45718b65023a0b2c3568747197e0a940348618823b2efc397817f1fc60a945cd80370afa283a034c0e103b50106091801305fe0104135853905110106580812315c60d7c5b2803f1752004c5c585e700820a945e3800117a601a45da8cc903ae3dfc4cd89a3134a3004695813f127a0904162807101d20b7461d811b06060fdc0a5406980820a940008bd301de2c040918ae306be0bfc5b2803f1752004c5c585e70eb204743cf87cb1fc6219459b8069080a03a44a08947177e1bcc69586ad02ee046c08c82b1033602cc5cd85a302e601245d686951109047602082a50eb22c040918ae305fe)))) (q (q (ReplayFast.packedGroup 6 0xc45698f2f041e2da40bd8b7b11de2934117866301a100c60548cb70eca2d541658b9100162bc408680cb16f603140188207164d032e11d80a881931c6c15580090016124c5ca80a915e22e3c39d8b550e361c8c5c8853d15a6369c1a88db51f4a069442f815702f62da45c681d719ba063465a8d4881672814593406f8be6421a025c00106fa0fac0258a8f02d6078202dc85f01a5011e00f821d10be22c40ab400b80b6000442f815700162da4023863d045a00245c78a25070e219c6308d1d088e1c6c3b5804901de2e4c06a8c3516aa04243d0899b1a7231b44dd877d18ea2e34288825d04b6157c32181ed1059016e005817b008d002e005830115a5002e023800b19ce18f403688c11731002e67b800b06ea40945f38b95042a007c20a806d1732351c0ea400b80122c345c7813d16aa33dc5c887210d3a2e342ff810d008e18f45128b271ad22e540268b7b0222266c47d89610386145c714846108ca002c05980b5017a16c40e580d7035a076a005c3550d2a002a026cfb5019234da023cb8d19a61d545c8804716d204f45aa8009171e35a45ca873306022b4c0268b0d070e2f9c5bd849b116201b400f8b991a8e075407e8b9301360fdc6a48b2705a6279a026c04716d20e04223886719ce2e545c688b1003e01b45cc81130501011e0048b8f008e2b4c5c68e7116aa016c58689b319ce083c5c8804d1729016e0048b8f008e2b4c7388b5508de2e342f9805b17320e2c17f806f003e01b43b382a701860b5c847812f1dbe1104221897d081e0f1478289e502e222143cf837e80df2e3410e805b808e2b4c7388b5510be055c5c68009171e04041d38b91009b07a45bd4047971a011c58689b31722011c586804d1732217c0ab8009171e01bc5bd81e900b501be0268b990002217c0ab8047161a22c465b801f08a60a0202dc69916a901360238b0d051e339c5ca404780122e3c060804716aa016c4bf8c3f1ad22e540848b93070e04342c788690c322e342298138808f1dac6694043809237ec085889c8023107444f855302ea2abc0ca81910381002674c8af101522e3407a8b5500122e4439780cb00de1abc026845316f6179c24d80ab164e010c1018b0d002237fc3ca854b0409004633180470fc220440088245006204d40d240ab88a634d420a812280df00240548b8d00de2c9c08e809b0155032e054806f14122c9a037ce99001202a45c68043161a32dc12881d30155002607a80a90e8e32dc5868009173201bc67d806c80df1d1c35681070e8e32d465b8ca70d5a3a646ea84eb01f607bc11283110562167c8114043801203d45aa80a9171a3a645788b9104061cbc021804d01a2114c3318b7b0bce101424d8ad31e5e2da40bd81a50532004423087e111a209c2021c00901fe2e4417f8b9905ba0c9407a8b5501523a640218f2f04122dec065860500dd010e07a80a9171a22dc5ca875910ca08ec0d9400981ea2e3474c885f0012010a07ac0a9171a3a64578885f042e3e64020875f16d206945698b7b196e32d45868b2701ea0b740818157091a049c5c98c650f02198c5c88c551142342c20c816882070b745b48b8d173205ec131908d0796198c46680488153007c42f8b8d0a2622c40ab8b988137000404d404385fe2e5c00081571162007c0818043013710545048cbd113e156401985cd057e11ea021cb9705fe055c458801f02062e44069804905be2e4c0778af116aa1d040008a25164e0d4c1d482031d1601fc4d489af13620fdc1fd83f9193608cc1ce89490ab23d5419a820b0086026c569824f16d202a401f8401039a056c0fa41038d5a1d1c6538dd5196a03ec15882250622120400c8c530fa2167c24340fb8d5a1d1c0bb87150066342a069cb9702ae2e3407e81388013343c004407b882a051c1b7807a80a73f7402988b281930af415a40bb85ea06c2052c52b206e06aa044c03501921ac452b40358c260e0c01a407f84d23a2a03ecf2f00fd010e02186050af601be04f8f65048e0ad414a8d1a8087040c000806f00fa010a042c06306d501fe05d88c1052e338201ac0d3006a35dc06b407d81f601ba03cc8f91d2501de35780890dd1013e03c8019029a0034206823500fa01dc6908e6d0ca2193c1eb84c705220a2c03f81a7009e10ec839860f10c60dfc55d407f881a053403b8d210c9e131c0428e6c80ef01f4206823500f200640a6857d0316029446f807f09ee16c42d580771b22131c02f828b1ba604b421c40a5831610340a68ccb0c9e131c042c28b095d01f62068079029a15f428188df1566332c13684c680f305340ae80791cda103482d407980f205742be8197032a1b8403e88de80f305740a680790afa092c0cb83c30292071c42e407d829a0ef482d84fb03ba01f403240218042071203bc01900ee15f4665827911be425427b8d908043053403b857d073202146658e6d11be065c05285b1004213dc281806504f205b484a4021873200840a440a58afa11f40108ef0810b05342be808508fa05740108da520b502162be8399029a103482d885905da02143b080a50dd20a74129407580ea041431c422784ee3f1210ec8ab1731086e10b8068842b22c45c640099c861d84004420d8cb2338460287d3111504860908b80840f1cbc10341ff83fe2bfa104c0310936082420291b50d4a2b6a104c49b158a) (q (ReplayFast.packedGroup 6 0x9e0368fe8800b21f403d8005161e0df42c780119b4e0102002c0450b1e059c56a8b5705fe010c036801f002200dc0d0804901220f2c09488fd128200145948fe300762e740138af3109e1c22002c2ff0b1e00440d08091009203041aa80950fe63d041fe8f13126607dc647845f018e2bcc60b81550132068c002890e80870d3c7f4403b80aa186401d4027808a2b545ab80c301d5008e2c78040804301b403d802700860b2c58d80470eca008c5bb8021176614f45708fa501822e2488585e52066021c57f862d06be01a416f836680df06840044069860e24cc1ca88eb0b7a411c056404780da02a4013803700da008402380b100d20a341bb8da7157501a60238027006e088403d4047804e002401b804700da12a455d404780422ecc5b1802716ee2cd40438aff15c2045458d806d001200dc1658aba808701b40348027804e36d403d402780422d8c0238f2f004e01ec021805b809a181411f80a510c9011e0138b3500422ecc0218bbd0d3a3cbc5708b89010e2bfc0c48206804f2e9c0368bd300f6010c02380270bba32f2023c0ef1ac62ab401fc2f30456013c2be812b09ba332c29f8ffb193a09b4082879903521404007402780862ef4036807b1e5e2b840108bb317a629048128cbd196a36d41b98aff0c0a1c6c5b18e13012e2e24819803f03ca23ec4b08da902b6009c4c58c450fee352c0fb81fd0176038c0ce8b1b193e064c0e7402780da2f4c5208aff17123cbc5708043177a079448e8021176616f45cc85c30af2037c0738f1b037e0fdc01381f9003643f2021c0211766021c57f80430e7630b45b1404380862cd403d874d1969010e03d874d196e2c6c0108bb303ae0b747978ae106b201ec3a68a41194236d47b285dd16c62e2401f80e90c663f7c0fb81fb017a128c0778bc5015a011c4d288550d9a13140f88042808f2b845c480e905ba0bfc1ac8325120604fc49e8949023609041818a0b1da501060368068804301b4054806d1576016c5de86ad00de01e42838ae1008e2e240208b63174e179c036903317a63f8c6b48cb71b4e2cd458d817706a203a40fb884b02860b9c2488c151e760b344f887e100423b6444c405b80de01e42838047008201b455d8fe31ad232dc02d407980da3f0a037c037008e010429c4047808201ec3ac8087008e1ab4165806f01b23f8c65080930c0a31ec19781bb0e8501be03d80470c1a3282023c06d00f61d645d38f65006e011a034c03701510106020806f00f60b2c58d807922162ddc0348b35171201b45d390330682021c29e8ae103320d7484640879ad201ee0368aba80f301bc307807880d301b403783731fc60334539806880df01b4037860f0ad501be69381170435016e0ff8b34805b2f9c7b283870ee1009e57f8b1b0c5a0d7c11e401b806e15f4195401380b601bc7f3801f1156050443e805b00de3c5455d801f1156006c65b89e1004e2df444b8173002630b429e81a10d4e2b54024809106be2eb41318617196a2802009c05b0036004c65a80a28027016c037801f11562d5c43e81731e2a2aec00d8cb713c2009c5be8a29064a0b741a9801303421a9c7a6853900922e7410c8bad15021cec36280db127621fc3d887b30d4633ac0f5401390fa016c037801f02e6006c65b89e106a60b741928f15157622ac0138b7d0cde19b451488970afa141c4328ad50bba00fc0748e9d128225144a382330026239c69589711d1a012408d8119209a013c38081a3016a129c48681db03a207ec0e682a1047a089439d81e71f6d009e5be8b9f006e141c6da8d69196a2b545ab8173080a028a00dc05b00de007c4558b7d0cde19b444a88971fce21f455d8f150cc61c6c3a68765004e1d9c3ac8b9f006e2d5c0b9802d1e5e126c4d789b115aa0e744a485ef0036080409b80a300e2401c0318dce80df016c036c00d0011016e43e822720e622d41a7404b85ae033a021c46d0395002e42f800b0bd207145c6400b90be2f640058c251435002e5be88b9170900260548043173200440648b8d00162bc40048b8f00b6012c586806d1a8e347422980d11a6a2da431e8b7b034a198c03d8d5307da301462d8e0302c6053c055806f164e2d5484681f315a501ee054806d01a2198c2298b7b00862e6468e863d1a8e2da4004800b0022012c5868b8d111607843e2816b00f605fc593838909c101b60058af100122e3c054801100862e640258b0d03ae016c0248b9501de2e4c0469035133626946438c6d180224f463a806d1e5e2b4c1af85fb078a0e44445888d015e0dcc5938e8b1d3a2e445bd8dd500660e32036c043173200440048b6900da0f1403ec88b1c8e0782036c009171e00445ca800b0152010c5cc804b161a2bc45c99035134a24f402d804905be075c181808706a20d4c5698867164e026c222810e8097326403e804b031d010e008806c80630df446488cd02f206bc468401180622c340008b99015220940628ad301962dec0088b9306f6246c3fd8049113e02dc1fb8df0802300c4586800b15e20314569835f00122e3c0eb8001173202a4064869f1efe266c4d28c87127a32340248043031a23440088b910fc20c62062c20b00122e3c29e8b551e5e2da4237800102f6002c5788031161a075c0648b8d16f6128434e8b910e9a2dc2018c001173202a40048b8f05962e4465b876516aa) (ReplayFast.packedGroup 6 0x2d5a00cc015000200842ba89e0802b000c0078017002a2aec2078558802b017407e8b0f02722c5a005c0570015000e0018001004204cc00286a7000636fc00c800f004e082c02d40038032000c30280150042001428a40158342005c1ed807c800700a400c800f002e000c00e805d04160f6c63080671cfa01f46708e2d1c8e15ec0168291006a039400a8022800700a400c800f004e00f41c78021000a00cc5b9809d16de2bb45b6803100062c22019c033157500d62bd800f004e0bb40ae8d1b0bae1294226809e806715ec00c800f004e2334797802d0cfa00cc0ae8d1b0446175a019c8d1119a00cc15d8f2f081e00c42bd83c307763fdc01f8d90805335a401d401980de15ec302802900321ac423e81531d7a010c01a84031eb61d6402280f3007101162d7806300d6022201cc0170072197a021c605005215ec23e85af1d7a1ac47d48dd2805315ec1cc8009005215ec8af86050b5e003c74b8f64805318142bd800f18fa175c2a782170971003e01d800900de013c253857d0e021d3467b80271b6a003c42281b50a8600a2007c06f1b4e013c2be874d19ee009c16882d5085e10cc830800f1996087c06e403b802e00e4004402f802e0074004401780de010c0b08017008e012a00bc01702c2011200bc04b1d9a0ee40178017050614bc51f8c9d004200ec32f401782c2005c02a8009009e154426d4057801a0022025c055005e015c76682ed00961e1c1df8d5300be11e4263405f8b6216ac0b681e280970584017805500ae011600480691819005e02a802f004e15ec0b0805f002e01140a28056808b15ec3028ebd00c21aec23a847d089e11340d5915b0bae174c092815f01f2154c342401780be15ec0b08055005e005c032803f008a012c02bc15d0f1e015a025c57b02c2017c00b8065007e011427c8ab3001101160508ecd0d7613e4317401780be15ec0b08605005e09b400b85ab1a6e011442c815d089e44fa00bc02f0af6181402f801707c609b4031804b20b60574606865e809700bc2bd860500be005c1f1826d00c605841d7804b0cbd005e13683bb077e21640ae913f181a115400b405f8af6181402a802f0f0601ac3c38ddb1f52015c1df805f00ca28fc03680730b5e082c7fb40738c0a15ec22685d30c4a0212036c6050af616ac69b844d1fee175c08f886880bf017c141826480ab00bc3eb805500d20022035c52f08fd01a6139826d009e373c665800f0a963d2c03a83b90255015601787d70012012c42c831b02b9012e76681050785011676680a1078500be01783b5008a3b34023c105001101160b080438afa0232017c02f001100fe302841e805f15f40b0857d008a08c4280864f199618ec6c8826d008e0f0442c8a5c804f0bcc0378009001a15f40138ecd0456060c328803f1fd20082013c3730012009c433800d003a3f0a013c009003a0084006806f064a01c47f44015802a0eea011c6bf03b1002e00f8bd08013002402a802317222e340048b97115e22e4049807917362e5400581a500d200bc0138cf110022c9c59f8419040a153c021808f033e2bc45c981df010d010e16b87511d4d00be6ea8c550b25008e0498009172e2e340218b99004601cc03d802787b6103c450889f0aa23e0c4188e7c8047010c5cc802300f22da2011cb8d00122e5c01385fd00ee2e3c0118b0d167e0b7c2c788b9005e024c70888af16f606945938b9b093628241bd8663030900be03b8b8f004e11bc4e7839513a2326c5c68009172e17f40498b7b1dbe1a24108402780122e5c5c688b900862e640048b9700462c3459f82df00ee2e3c5c6804b16d217d4049809117362dec0138b9316aa1bb45128b9506f61edc3fd8357005e38440ac83f9030e300a025c02700da2e4a013c08d0ef201dc5c78009172e008c5868b3f05be1bb45c68b690bea020c03589d1115e22e40498e111c0e2e6c5ca8b2706c20d8c20a8af115a6012c01340838126069203bc023161a2cfc16f8043173200245cb8b8d144a022c5b485f5115e22e45cd8b951cb61f1c11d863d11162dec0d28c0518b614ac29380771726077c35288f112ba26ac0418ceb12e226a44e88fd50392025c5aa80950eb621847b4836115e1025e3958ddf0936208c10884630fe221c40c081bd01e102560218b9900122e5c38d87250e5a2e5457887c705ae222c1938c048117010c5cc820d1cb5008e0118b93171a00245cb808b11722e642b88b94804700240458023173202545c7402380122e5c049800b0ef22e3404588b917322e541f588c1004636640a581310cba2cfc0ef81a515e205bc09d80b2812b2e340048b971172353c5ca409380e62e340048b97115e024c11b8b9a80473184612802281272e340048b97115e22e45cd8de3172902460048b97115e2e32046c00900f20152043c13b171d01ee4578b9a80f33094039cb8d00122aa2036c0090116351c5cc406980122e5c5c6841519e22a9202ac08b1731011e16081970aa6003a022c40b00e5010e004808a807b00f4598800104c22cd201ecf5f166a03b459340278b1a2822011c3e105da07840cd90c102ca06e4114400580da001200ac015078100160db8009007600146df80230012163c19c801316fa00140d082cb00922c3c09489870a7a3de43b2853d15aa366c65a8b28800b163c00283890022009a01dc87d0079))) (q (q (ReplayFast.packedGroup 4 0x3f8c01e88ab161e2e7c5be802915e5001e004801d001e03b4010800710ca004c0134007801203b4006801d001e00dc7978d690042007c00b8003000e198c0138cbd007a084c4f088ab02e62df4014c40515a9009e00b84c1001200dc00e8d6902fa03b4006800f1e5e008400f80030092177410989e1115605cc5148b7d15aa2e741af8a8109360794499400f806e3cbc00b84c10c0a08fc5f38f65197a3a5c052800e803b002400680e0802f005c00e8b51000b0014012c0190041007602b801c80470004013401d802e00740128040803b005c00e80410052008400b802280531d4c01e801f002e000c024800101da07cc67b805910ca069478a8051116233f456a83b715e5009e0108023800a1a9a00ecfa50081005e00b8b57185a015c6da860f10d20dcc001837d11b600f41c383510006012400f83fd17462e7c579874f00fe351c5d0401981da002200bc009001a03b400f88ab00410056001804910be21e4005400f8c0a15ec2d68fb500560132001c003005e0084004800d036d000e01d802f004200140148027007a005416e8003001e005c5be8b9f17422dac57986a51b6a3cbc5ab80bf15a900560018015000200840098005001e005c013803d003200c42648cb7003e1a9c2ee871b0eca22ac61e8b7d173e03dc5d08ad50172) (ReplayFast.packedGroup 3 0x7c02483fd06fa369c00a8359040e048428f40138012003400f80010042001c1be8da702a1003e004800d003e001c673800102e600240068005002e130400f80010042001c126800f002322ac56a400f90a6213c004800d000a005c00f800b000e09240008021017e226a005c00900020084003837d1b4e339c1288005007a006c0384005800a001c1be801110be3a7c00540078032015c55d8009001a008c00380030092003c7978009001a03b400f8021115600743a68da7196a27845be8ad506a200f405389412329003e0128057000e18146508fe8800f005c004800d01da00dc00f8021003a35a4797800f000e)) (q (ReplayFast.packedGroup 2 0x602b8000800b001c00280648013222c44480051809001e32b8008800b195400440018002014a001c0090102000602b800100322aea000c0070002339c004800d003e00140018172800b00240068005002e130400f80010042001c12680108007002c0098203001e005c004800d000e094400280030492) (ReplayFast.packedGroup 0 0x1800100121f3c6148005184d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h45 h58 h59 h64 h96 h112 h122 h123 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2837,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z905,Z3901,Z905,Z905⟩,Z1550,Z2242⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u64 Z3173 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1060 6),Z3976,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1731,(R Z2430 u112 112)⟩,⟨⟨Z519,Z3437,Z519,Z519⟩,⟨Z1290,Z4047,Z1290,Z1290⟩,Z1892,Z2623⟩,⟨⟨(R u7 Z704 7),Z3713,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1416,Z4126,Z1416,Z1416⟩,(R u121 Z2100 121),Z2726⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2857,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z939,Z3919,Z939,Z939⟩,Z1576,Z2303⟩,⟨⟨(R u65 Z399 65),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1110,Z3996,Z1110,Z1110⟩,Z1772,(R u57 Z2496 57)⟩,⟨⟨Z557,Z3512,Z557,Z557⟩,⟨(R Z1320 u122 122),Z4065,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1940 70),Z2650⟩,⟨⟨(R Z760 u32 32),Z3780,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1451,(R Z4142 u112 112),Z1451,Z1451⟩,Z2147,Z2754⟩⟩,⟨⟨⟨Z187,Z2908,Z187,Z187⟩,⟨Z977,Z3935,Z977,Z977⟩,(R (R u96 Z1638 96) u128 128),Z2341⟩,⟨⟨Z437,Z3320,Z437,Z437⟩,⟨(R u71 Z1156 71),Z4013,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1799,Z2541⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3574,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1354,(R Z4082 u112 112),Z1354,Z1354⟩,(R u71 Z1988 71),Z2666⟩,⟨⟨(R u65 Z832 65),Z3833,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R Z1479 u125 125),Z4158,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R Z2194 u59 59),Z2786⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3076 u58 58) u59 59),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1025 u5 5),Z3958,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1693,(R Z2381 u112 112)⟩,⟨⟨Z477,Z3376,Z477,Z477⟩,⟨(R u57 Z1225 57),Z4030,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1847,Z2583⟩,⟨⟨(R u70 Z664 70),Z3652,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1390,Z4110,Z1390,Z1390⟩,Z2034,Z2688⟩,⟨⟨Z876,Z3874,Z876,Z876⟩,Z1514,Z2225,Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z919,Z3905,Z919,Z919⟩,(R u96 Z1561 96),Z2257⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1077 6),Z3981,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1742,(R u64 Z2438 64)⟩,⟨⟨Z525,Z3445,Z525,Z525⟩,⟨(R Z1294 u58 58),Z4052,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1902 u69 69),Z2630⟩,⟨⟨(R u71 Z720 71),Z3719,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u96 Z1420 96),Z4130,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R u121 Z2107 121),Z2732⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u64 Z2868 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z949,(R Z3923 u112 112),Z949,Z949⟩,(R u96 Z1614 96),Z2309⟩,⟨⟨(R u65 Z408 65),(R u64 Z3266 64),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1122 7),(R Z4000 u112 112),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1777,(R u57 Z2505 57)⟩,⟨⟨Z567,Z3522,Z567,Z567⟩,⟨Z1330,(R Z4069 u112 112),Z1330,Z1330⟩,(R u70 Z1947 70),Z2654⟩,⟨⟨(R u96 Z777 96),Z3786,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨Z1456,(R Z4146 u112 112),Z1456,Z1456⟩,Z2161,Z2760⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u57 Z2923 57),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z986,Z3940,Z986,Z986⟩,(R u1 Z1647 1),Z2346⟩,⟨⟨Z451,Z3324,Z451,Z451⟩,⟨(R Z1187 u32 32),Z4017,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1821,(R Z2562 u58 58)⟩,⟨⟨Z618,Z3579,Z618,Z618⟩,⟨(R Z1371 u123 123),Z4086,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u71 Z1997 71),Z2676⟩,⟨⟨Z840,Z3840,Z840,Z840⟩,⟨Z1487,Z4162,Z1487,Z1487⟩,Z2200,Z2791⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1035,(R Z3962 u45 45),Z1035,Z1035⟩,Z1701,Z2389⟩,⟨⟨Z484,Z3385,Z484,Z484⟩,⟨(R u57 Z1235 57),Z4034,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1851,(R Z2592 u122 122)⟩,⟨⟨(R u70 Z673 70),Z3660,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1403,(R Z4114 u45 45),Z1403,Z1403⟩,Z2049,Z2692⟩,⟨⟨Z886,Z3879,Z886,Z886⟩,(R u96 Z1519 96),Z2229,Z2812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2846,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z925,Z3909,Z925,Z925⟩,(R u96 Z1565 96),Z2264⟩,⟨⟨Z368,(R (R Z3210 u122 122) u128 128),Z368,Z368⟩,⟨(R u70 Z1093 70),Z3986,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1746,(R u64 Z2449 64)⟩,⟨⟨Z534,Z3472,Z534,Z534⟩,⟨Z1301,Z4056,Z1301,Z1301⟩,(R u6 Z1914 6),(R Z2641 u123 123)⟩,⟨⟨(R u71 Z727 71),Z3746,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1430,(R Z4134 u45 45),Z1430,Z1430⟩,Z2121,Z2742⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2889,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z957,Z3927,Z957,Z957⟩,(R u96 Z1621 96),(R Z2323 u125 125)⟩,⟨⟨Z417,(R u64 Z3272 64),Z417,Z417⟩,⟨(R u71 Z1142 71),Z4004,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1784,(R u121 Z2522 121)⟩,⟨⟨Z574,Z3550,Z574,Z574⟩,⟨(R Z1344 u59 59),Z4073,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1952,Z2658⟩,⟨⟨(R u1 Z798 1),Z3792,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1462,Z4150,Z1462,Z1462⟩,(R Z2168 u122 122),Z2770⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z2927 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1000,Z3946,Z1000,Z1000⟩,(R u65 Z1675 65),Z2361⟩,⟨⟨Z460,Z3333,Z460,Z460⟩,⟨(R u96 Z1198 96),Z4022,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1827,(R Z2567 u58 58)⟩,⟨⟨(R Z627 u69 69),Z3596,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1375,Z4102,Z1375,Z1375⟩,(R u71 Z2003 71),Z2680⟩,⟨⟨Z854,Z3859,Z854,Z854⟩,⟨Z1500,Z4166,Z1500,Z1500⟩,Z2214,Z2796⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u57 Z3106 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1043,Z3967,Z1043,Z1043⟩,Z1710,Z2419⟩,⟨⟨Z495,Z3410,Z495,Z495⟩,⟨(R u121 Z1252 121),(R Z4039 u45 45),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R (R Z1877 u5 5) u45 45),Z2601⟩,⟨⟨(R u70 Z679 70),Z3675,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u96 Z1407 96),Z4118,(R u96 Z1407 96),(R u96 Z1407 96)⟩,(R u57 Z2067 57),Z2696⟩,⟨⟨Z895,Z3883,Z895,Z895⟩,Z1525,Z2233,Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2853,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z931,Z3915,Z931,Z931⟩,(R u96 Z1570 96),(R Z2271 u112 112)⟩,⟨⟨(R u1 Z379 1),(R Z3237 u59 59),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z3992,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1752,Z2457⟩,⟨⟨Z551,Z3500,Z551,Z551⟩,⟨Z1312,Z4060,Z1312,Z1312⟩,(R u6 Z1925 6),(R Z2646 u123 123)⟩,⟨⟨Z735,Z3763,Z735,Z735⟩,⟨Z1444,(R Z4138 u45 45),Z1444,Z1444⟩,(R Z2141 u58 58),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2901,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,Z3931,Z973,Z973⟩,(R u96 Z1634 96),(R Z2327 u125 125)⟩,⟨⟨Z428,(R u64 Z3281 64),Z428,Z428⟩,⟨(R u71 Z1150 71),Z4009,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1795,(R u121 Z2529 121)⟩,⟨⟨Z579,Z3568,Z579,Z579⟩,⟨(R Z1348 u59 59),Z4078,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1976 7),Z2662⟩,⟨⟨(R u65 Z824 65),Z3823,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1471,Z4154,Z1471,Z1471⟩,Z2183,Z2782⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u121 Z2943 121),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1004,Z3951,Z1004,Z1004⟩,(R u65 Z1682 65),Z2372⟩,⟨⟨Z469,Z3341,Z469,Z469⟩,⟨Z1212,Z4026,Z1212,Z1212⟩,Z1836,Z2573⟩,⟨⟨(R u6 Z647 6),Z3611,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1383,Z4106,Z1383,Z1383⟩,Z2016,Z2684⟩,⟨⟨Z863,Z3863,Z863,Z863⟩,(R u96 Z1510 96),(R Z2221 u123 123),Z2802⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u57 Z3118 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1053 u69 69),Z3972,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1724,Z2424⟩,⟨⟨Z507,Z3427,Z507,Z507⟩,⟨(R u121 Z1260 121),Z4043,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1884,Z2617⟩,⟨⟨(R u7 Z694 7),Z3707,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u96 Z1412 96),Z4122,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R u57 Z2080 57),Z2700⟩,⟨⟨Z899,Z3897,Z899,Z899⟩,Z1545,Z2238,Z2833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2838,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z907,Z3902,Z907,Z907⟩,Z1552,Z2251⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3178,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1063 6),Z3977,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1733,(R Z2431 u112 112)⟩,⟨⟨Z521,Z3439,Z521,Z521⟩,⟨(R Z1291 u58 58),Z4048,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1895,Z2624⟩,⟨⟨(R u7 Z706 7),Z3715,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1417,Z4127,Z1417,Z1417⟩,(R u121 Z2102 121),Z2727⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2858,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z942,Z3920,Z942,Z942⟩,Z1578,Z2304⟩,⟨⟨(R u65 Z402 65),(R (R Z3262 u123 123) u128 128),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1116 7),(R Z3997 u45 45),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1773,(R u57 Z2497 57)⟩,⟨⟨Z560,Z3514,Z560,Z560⟩,⟨(R Z1321 u122 122),Z4066,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1941 70),Z2651⟩,⟨⟨(R Z763 u32 32),Z3782,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1453,(R Z4143 u112 112),Z1453,Z1453⟩,Z2154,Z2755⟩⟩,⟨⟨⟨Z188,(R Z2909 u128 128),Z188,Z188⟩,⟨Z979,Z3936,Z979,Z979⟩,(R (R u96 Z1639 96) u128 128),Z2342⟩,⟨⟨Z440,Z3321,Z440,Z440⟩,⟨Z1158,Z4014,Z1158,Z1158⟩,Z1800,Z2547⟩,⟨⟨Z610,Z3575,Z610,Z610⟩,⟨Z1360,Z4083,Z1360,Z1360⟩,(R u71 Z1991 71),Z2667⟩,⟨⟨(R u65 Z834 65),Z3835,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R Z1480 u125 125),Z4159,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R Z2195 u59 59),Z2787⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3098,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1027 u5 5),Z3959,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1695,Z2382⟩,⟨⟨Z478,Z3378,Z478,Z478⟩,⟨(R u57 Z1226 57),Z4031,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1848,(R Z2588 u122 122)⟩,⟨⟨(R u70 Z667 70),Z3653,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1391,Z4111,Z1391,Z1391⟩,Z2035,Z2689⟩,⟨⟨Z880,Z3875,Z880,Z880⟩,Z1516,Z2226,Z2807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2843,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z921,Z3906,Z921,Z921⟩,(R u96 Z1562 96),Z2258⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1086 70),Z3982,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1743,(R u64 Z2443 64)⟩,⟨⟨Z526,Z3446,Z526,Z526⟩,⟨(R Z1295 u58 58),Z4053,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1903 u69 69),Z2632⟩,⟨⟨(R u71 Z721 71),Z3721,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1421,Z4131,Z1421,Z1421⟩,(R u121 Z2109 121),Z2736⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2875,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z950,(R Z3924 u112 112),Z950,Z950⟩,(R u96 Z1615 96),Z2313⟩,⟨⟨(R u65 Z409 65),(R u64 Z3267 64),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1127 7),Z4001,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1778,(R u57 Z2506 57)⟩,⟨⟨Z568,Z3524,Z568,Z568⟩,⟨Z1334,Z4070,Z1334,Z1334⟩,(R u70 Z1949 70),Z2655⟩,⟨⟨(R Z787 u112 112),Z3787,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨Z1457,Z4147,Z1457,Z1457⟩,(R Z2164 u122 122),Z2764⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u57 Z2924 57),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z990,Z3941,Z990,Z990⟩,(R u1 Z1650 1),Z2348⟩,⟨⟨Z453,Z3325,Z453,Z453⟩,⟨(R u96 Z1191 96),Z4018,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1823,(R Z2563 u58 58)⟩,⟨⟨Z619,Z3589,Z619,Z619⟩,⟨(R Z1372 u123 123),Z4087,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u71 Z1999 71),Z2677⟩,⟨⟨Z845,Z3841,Z845,Z845⟩,⟨Z1488,Z4163,Z1488,Z1488⟩,Z2201,Z2792⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R Z3102 u122 122) u123 123),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1037,(R Z3963 u112 112),Z1037,Z1037⟩,Z1704,Z2390⟩,⟨⟨Z487,Z3386,Z487,Z487⟩,⟨(R u121 Z1246 121),Z4036,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1852,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z674 70),Z3661,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1404,(R Z4115 u112 112),Z1404,Z1404⟩,(R Z2059 u112 112),Z2693⟩,⟨⟨Z889,Z3880,Z889,Z889⟩,(R u96 Z1520 96),Z2230,Z2813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2847,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,Z3910,Z926,Z926⟩,(R u96 Z1566 96),Z2265⟩,⟨⟨(R u1 Z370 1),Z3211,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1095 70),Z3987,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1748,Z2450⟩,⟨⟨Z537,Z3495,Z537,Z537⟩,⟨Z1303,Z4057,Z1303,Z1303⟩,(R u6 Z1918 6),(R Z2642 u123 123)⟩,⟨⟨(R u71 Z729 71),Z3756,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1434,(R Z4135 u45 45),Z1434,Z1434⟩,Z2126,Z2745⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2892,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z958,Z3928,Z958,Z958⟩,(R u96 Z1624 96),Z2324⟩,⟨⟨Z421,(R u64 Z3275 64),Z421,Z421⟩,⟨(R u71 Z1144 71),Z4006,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1786,(R u121 Z2523 121)⟩,⟨⟨Z575,Z3563,Z575,Z575⟩,⟨(R Z1345 u59 59),Z4074,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1958,Z2659⟩,⟨⟨(R u1 Z800 1),Z3801,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1465,Z4151,Z1465,Z1465⟩,(R Z2169 u122 122),Z2771⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z2928 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1001,Z3948,Z1001,Z1001⟩,(R u65 Z1676 65),Z2362⟩,⟨⟨Z463,Z3335,Z463,Z463⟩,⟨(R u96 Z1200 96),(R Z4023 u45 45),(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1828,Z2568⟩,⟨⟨(R Z628 u69 69),Z3598,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1377,Z4103,Z1377,Z1377⟩,(R u71 Z2004 71),Z2681⟩,⟨⟨Z856,Z3860,Z856,Z856⟩,⟨(R Z1505 u32 32),Z4167,(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R Z2217 u123 123),Z2797⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u57 Z3110 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1045,Z3968,Z1045,Z1045⟩,Z1720,Z2420⟩,⟨⟨Z500,Z3412,Z500,Z500⟩,⟨(R u121 Z1255 121),(R Z4040 u112 112),(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1880,Z2604⟩,⟨⟨Z682,Z3680,Z682,Z682⟩,⟨(R u96 Z1408 96),Z4119,(R u96 Z1408 96),(R u96 Z1408 96)⟩,(R u57 Z2072 57),Z2697⟩,⟨⟨Z896,Z3884,Z896,Z896⟩,Z1526,Z2234,Z2820⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2854,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z933,Z3916,Z933,Z933⟩,Z1571,(R Z2272 u112 112)⟩,⟨⟨(R u1 Z383 1),Z3257,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1102 70),Z3993,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1754,Z2488⟩,⟨⟨Z552,Z3501,Z552,Z552⟩,⟨(R Z1317 u122 122),Z4061,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1926,Z2647⟩,⟨⟨Z739,Z3775,Z739,Z739⟩,⟨Z1445,(R Z4139 u45 45),Z1445,Z1445⟩,(R Z2143 u58 58),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2904,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z974,Z3932,Z974,Z974⟩,(R (R u96 Z1635 96) u128 128),(R Z2328 u125 125)⟩,⟨⟨Z431,Z3317,Z431,Z431⟩,⟨(R u71 Z1152 71),Z4010,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1796,(R u121 Z2531 121)⟩,⟨⟨Z580,Z3569,Z580,Z580⟩,⟨Z1349,Z4079,Z1349,Z1349⟩,(R u7 Z1977 7),Z2663⟩,⟨⟨(R u65 Z826 65),Z3827,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R Z1476 u125 125),Z4155,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2185,Z2783⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u121 Z2944 121),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1013,Z3952,Z1013,Z1013⟩,(R u65 Z1684 65),Z2374⟩,⟨⟨Z472,Z3372,Z472,Z472⟩,⟨Z1216,Z4027,Z1216,Z1216⟩,Z1837,Z2574⟩,⟨⟨(R u6 Z650 6),Z3613,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1384,Z4107,Z1384,Z1384⟩,Z2019,Z2685⟩,⟨⟨Z866,Z3866,Z866,Z866⟩,(R u96 Z1511 96),(R Z2222 u123 123),Z2803⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u57 Z3123 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1054 u69 69),Z3973,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1725,Z2425⟩,⟨⟨Z510,Z3432,Z510,Z510⟩,⟨(R u121 Z1261 121),Z4044,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1886,(R Z2618 u59 59)⟩,⟨⟨(R u7 Z697 7),Z3708,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u96 Z1413 96),(R Z4123 u45 45),(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R u121 Z2093 121),Z2702⟩,⟨⟨Z900,Z3898,Z900,Z900⟩,Z1546,Z2239,Z2834⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2839,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z913,Z3903,Z913,Z913⟩,Z1553,Z2252⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3183 u58 58),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1071 6),Z3978,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1736,(R Z2432 u112 112)⟩,⟨⟨Z522,Z3441,Z522,Z522⟩,⟨(R Z1292 u58 58),Z4049,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1900 u69 69),Z2626⟩,⟨⟨(R u71 Z714 71),Z3716,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u96 Z1418 96),Z4128,(R u96 Z1418 96),(R u96 Z1418 96)⟩,(R u121 Z2104 121),Z2729⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2859,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z945,(R Z3921 u45 45),Z945,Z945⟩,Z1579,Z2306⟩,⟨⟨(R u65 Z403 65),(R (R Z3263 u123 123) u125 125),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1118 7),(R Z3998 u45 45),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1774,(R u57 Z2499 57)⟩,⟨⟨Z563,Z3515,Z563,Z563⟩,⟨Z1322,Z4067,Z1322,Z1322⟩,(R u70 Z1944 70),Z2652⟩,⟨⟨(R u96 Z768 96),Z3783,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨Z1454,(R Z4144 u112 112),Z1454,Z1454⟩,Z2156,Z2758⟩⟩,⟨⟨⟨Z189,(R Z2910 u128 128),Z189,Z189⟩,⟨Z981,Z3937,Z981,Z981⟩,Z1640,Z2343⟩,⟨⟨Z446,Z3322,Z446,Z446⟩,⟨Z1163,Z4015,Z1163,Z1163⟩,Z1803,Z2557⟩,⟨⟨Z612,Z3577,Z612,Z612⟩,⟨Z1362,Z4084,Z1362,Z1362⟩,(R u71 Z1993 71),Z2674⟩,⟨⟨(R u65 Z835 65),Z3837,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1481,Z4160,Z1481,Z1481⟩,Z2197,Z2788⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1032,Z3960,Z1032,Z1032⟩,Z1696,Z2387⟩,⟨⟨Z480,Z3382,Z480,Z480⟩,⟨(R u57 Z1229 57),Z4032,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1849,(R Z2589 u122 122)⟩,⟨⟨(R u70 Z668 70),Z3656,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1395,Z4112,Z1395,Z1395⟩,Z2040,Z2690⟩,⟨⟨Z882,Z3876,Z882,Z882⟩,Z1517,Z2227,Z2808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2844,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z922,Z3907,Z922,Z922⟩,(R u96 Z1563 96),Z2259⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1089 70),Z3983,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1744,Z2444⟩,⟨⟨Z527,Z3469,Z527,Z527⟩,⟨Z1297,(R Z4054 u45 45),Z1297,Z1297⟩,(R u6 Z1909 6),Z2633⟩,⟨⟨(R u71 Z723 71),Z3722,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1425,(R (R Z4132 u45 45) u112 112),Z1425,Z1425⟩,Z2112,Z2738⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2882,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z951,Z3925,Z951,Z951⟩,(R u96 Z1616 96),Z2315⟩,⟨⟨(R u65 Z411 65),(R u64 Z3269 64),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1129 7),Z4002,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1780,(R u121 Z2516 121)⟩,⟨⟨Z569,Z3545,Z569,Z569⟩,⟨Z1336,Z4071,Z1336,Z1336⟩,(R u70 Z1950 70),Z2656⟩,⟨⟨Z792,Z3789,Z792,Z792⟩,⟨Z1459,Z4148,Z1459,Z1459⟩,(R Z2166 u122 122),Z2765⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u57 Z2925 57),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z998,Z3942,Z998,Z998⟩,(R u65 Z1670 65),(R Z2353 u45 45)⟩,⟨⟨Z457,Z3328,Z457,Z457⟩,⟨(R u96 Z1194 96),Z4020,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1824,(R Z2565 u58 58)⟩,⟨⟨Z622,Z3591,Z622,Z622⟩,⟨(R Z1373 u123 123),Z4088,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z2000 71),Z2678⟩,⟨⟨Z847,Z3854,Z847,Z847⟩,⟨Z1491,Z4164,Z1491,Z1491⟩,Z2203,Z2793⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R Z3103 u123 123) u128 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1039,(R Z3964 u112 112),Z1039,Z1039⟩,Z1705,Z2399⟩,⟨⟨Z490,Z3388,Z490,Z490⟩,⟨(R u121 Z1249 121),Z4037,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1855,Z2594⟩,⟨⟨(R u70 Z676 70),Z3666,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1405,Z4116,Z1405,Z1405⟩,(R Z2061 u112 112),Z2694⟩,⟨⟨Z892,Z3881,Z892,Z892⟩,(R u96 Z1522 96),Z2231,Z2817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2849,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,Z3911,Z928,Z928⟩,(R u96 Z1567 96),Z2269⟩,⟨⟨(R u1 Z373 1),(R u64 Z3219 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1097 70),Z3988,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1749,(R u64 Z2451 64)⟩,⟨⟨Z544,Z3496,Z544,Z544⟩,⟨Z1306,Z4058,Z1306,Z1306⟩,(R u6 Z1921 6),(R Z2644 u123 123)⟩,⟨⟨(R u71 Z730 71),Z3759,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1436,(R Z4136 u45 45),Z1436,Z1436⟩,(R Z2138 u58 58),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2897,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z968,Z3929,Z968,Z968⟩,(R u96 Z1625 96),(R Z2325 u125 125)⟩,⟨⟨Z424,(R u64 Z3276 64),Z424,Z424⟩,⟨(R u71 Z1146 71),Z4007,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1789,(R u121 Z2525 121)⟩,⟨⟨Z577,Z3564,Z577,Z577⟩,⟨(R Z1346 u59 59),Z4075,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1962 7),Z2660⟩,⟨⟨(R u1 Z804 1),Z3803,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1466,Z4152,Z1466,Z1466⟩,Z2170,Z2780⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1002,Z3949,Z1002,Z1002⟩,(R u65 Z1679 65),Z2363⟩,⟨⟨Z466,Z3337,Z466,Z466⟩,⟨(R u96 Z1204 96),(R Z4024 u112 112),(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1830,Z2570⟩,⟨⟨(R u6 Z635 6),Z3602,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1378,(R Z4104 u45 45),Z1378,Z1378⟩,Z2005,Z2682⟩,⟨⟨Z858,Z3861,Z858,Z858⟩,(R u96 Z1508 96),(R Z2219 u123 123),Z2800⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u57 Z3112 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1048,Z3970,Z1048,Z1048⟩,Z1721,Z2421⟩,⟨⟨Z503,Z3422,Z503,Z503⟩,⟨(R u121 Z1257 121),Z4041,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1881,(R Z2615 u59 59)⟩,⟨⟨(R u7 Z688 7),Z3689,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1410,Z4120,Z1410,Z1410⟩,(R u57 Z2074 57),Z2698⟩,⟨⟨Z897,Z3895,Z897,Z897⟩,Z1532,Z2235,Z2823⟩⟩⟩,⟨⟨⟨⟨Z35,Z2855,Z35,Z35⟩,⟨Z935,Z3917,Z935,Z935⟩,Z1573,(R Z2274 u112 112)⟩,⟨⟨Z391,(R (R (R Z3258 u123 123) u125 125) u128 128),Z391,Z391⟩,⟨(R u70 Z1103 70),Z3994,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1760,(R u57 Z2490 57)⟩,⟨⟨Z553,Z3508,Z553,Z553⟩,⟨(R Z1318 u122 122),Z4062,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1935 70),Z2648⟩,⟨⟨Z746,Z3776,Z746,Z746⟩,⟨Z1448,(R Z4140 u112 112),Z1448,Z1448⟩,Z2144,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2906 u128 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z975,Z3933,Z975,Z975⟩,(R (R u96 Z1636 96) u128 128),Z2329⟩,⟨⟨Z433,Z3318,Z433,Z433⟩,⟨(R u71 Z1153 71),Z4011,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1797,(R u121 Z2532 121)⟩,⟨⟨Z586,Z3570,Z586,Z586⟩,⟨Z1350,Z4080,Z1350,Z1350⟩,(R u7 Z1978 7),Z2664⟩,⟨⟨(R u65 Z828 65),Z3828,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R Z1477 u125 125),Z4156,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R Z2191 u59 59),Z2784⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1019,Z3956,Z1019,Z1019⟩,(R u65 Z1685 65),(R Z2377 u112 112)⟩,⟨⟨Z473,Z3373,Z473,Z473⟩,⟨(R u57 Z1220 57),Z4028,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1839,Z2579⟩,⟨⟨(R u6 Z651 6),Z3620,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1385,Z4108,Z1385,Z1385⟩,Z2022,Z2686⟩,⟨⟨Z873,Z3868,Z873,Z873⟩,Z1512,Z2223,Z2804⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3158,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1056 u69 69),Z3974,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1727,Z2427⟩,⟨⟨Z513,Z3433,Z513,Z513⟩,⟨Z1263,Z4045,Z1263,Z1263⟩,Z1889,(R Z2619 u59 59)⟩,⟨⟨(R u7 Z701 7),Z3710,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u96 Z1414 96),(R Z4124 u112 112),(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R u121 Z2096 121),Z2721⟩,⟨⟨Z902,Z3899,Z902,Z902⟩,Z1547,Z2240,Z2835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2840,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z916,Z3904,Z916,Z916⟩,(R Z1558 u32 32),Z2253⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3204,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1076 6),Z3980,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1741,(R Z2433 u112 112)⟩,⟨⟨Z524,Z3443,Z524,Z524⟩,⟨(R Z1293 u58 58),Z4051,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1901 u69 69),Z2627⟩,⟨⟨(R u71 Z717 71),Z3718,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u96 Z1419 96),Z4129,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R u121 Z2106 121),Z2730⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u64 Z2861 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z947,(R Z3922 u45 45),Z947,Z947⟩,Z1586,Z2307⟩,⟨⟨(R u65 Z405 65),(R u64 Z3265 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1120 7),(R Z3999 u112 112),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1775,(R u57 Z2503 57)⟩,⟨⟨Z566,Z3519,Z566,Z566⟩,⟨Z1328,(R Z4068 u45 45),Z1328,Z1328⟩,(R u70 Z1946 70),Z2653⟩,⟨⟨(R u96 Z771 96),Z3784,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨Z1455,(R Z4145 u112 112),Z1455,Z1455⟩,Z2158,Z2759⟩⟩,⟨⟨⟨Z190,(R Z2911 u128 128),Z190,Z190⟩,⟨Z984,Z3938,Z984,Z984⟩,(R u1 Z1644 1),Z2345⟩,⟨⟨Z450,Z3323,Z450,Z450⟩,⟨(R Z1184 u32 32),Z4016,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1820,Z2560⟩,⟨⟨Z616,Z3578,Z616,Z616⟩,⟨(R Z1370 u123 123),Z4085,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u71 Z1994 71),Z2675⟩,⟨⟨(R u65 Z837 65),Z3839,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1486,Z4161,Z1486,Z1486⟩,Z2198,Z2790⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1034,(R Z3961 u45 45),Z1034,Z1034⟩,Z1698,Z2388⟩,⟨⟨Z481,Z3384,Z481,Z481⟩,⟨(R u57 Z1232 57),Z4033,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1850,(R Z2591 u122 122)⟩,⟨⟨(R u70 Z670 70),Z3658,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u96 Z1402 96),Z4113,(R u96 Z1402 96),(R u96 Z1402 96)⟩,Z2043,Z2691⟩,⟨⟨Z884,Z3877,Z884,Z884⟩,(R u96 Z1518 96),Z2228,Z2811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2845,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,Z3908,Z924,Z924⟩,(R u96 Z1564 96),Z2263⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1091 70),Z3984,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1745,(R u64 Z2445 64)⟩,⟨⟨Z533,Z3470,Z533,Z533⟩,⟨Z1300,(R Z4055 u112 112),Z1300,Z1300⟩,(R u6 Z1912 6),Z2639⟩,⟨⟨(R u71 Z726 71),Z3724,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1428,(R Z4133 u45 45),Z1428,Z1428⟩,Z2117,Z2739⟩⟩,⟨⟨⟨Z88,Z2886,Z88,Z88⟩,⟨Z954,Z3926,Z954,Z954⟩,(R u96 Z1618 96),Z2317⟩,⟨⟨(R u65 Z412 65),(R u64 Z3270 64),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1139 71),Z4003,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1783,(R u121 Z2519 121)⟩,⟨⟨Z571,Z3546,Z571,Z571⟩,⟨Z1339,Z4072,Z1339,Z1339⟩,(R u70 Z1951 70),Z2657⟩,⟨⟨(R u1 Z795 1),Z3791,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1460,Z4149,Z1460,Z1460⟩,(R Z2167 u122 122),Z2766⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z2926 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z999,Z3944,Z999,Z999⟩,(R u65 Z1673 65),Z2360⟩,⟨⟨Z459,Z3331,Z459,Z459⟩,⟨Z1196,Z4021,Z1196,Z1196⟩,Z1825,(R Z2566 u58 58)⟩,⟨⟨Z625,Z3593,Z625,Z625⟩,⟨(R Z1374 u123 123),Z4089,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u71 Z2002 71),Z2679⟩,⟨⟨Z849,Z3858,Z849,Z849⟩,⟨Z1499,Z4165,Z1499,Z1499⟩,Z2205,Z2794⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R Z3104 u122 122) u128 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1041,Z3966,Z1041,Z1041⟩,Z1707,Z2401⟩,⟨⟨Z493,Z3390,Z493,Z493⟩,⟨(R u121 Z1251 121),Z4038,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R (R Z1874 u5 5) u45 45),Z2598⟩,⟨⟨(R u70 Z677 70),Z3670,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u96 Z1406 96),Z4117,(R u96 Z1406 96),(R u96 Z1406 96)⟩,Z2064,Z2695⟩,⟨⟨Z894,Z3882,Z894,Z894⟩,(R u96 Z1523 96),Z2232,Z2818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2850,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z929,Z3912,Z929,Z929⟩,(R u96 Z1569 96),(R Z2270 u112 112)⟩,⟨⟨(R u1 Z377 1),(R u64 Z3221 64),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1099 70),Z3991,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1751,(R u64 Z2455 64)⟩,⟨⟨Z550,Z3498,Z550,Z550⟩,⟨Z1307,Z4059,Z1307,Z1307⟩,(R u6 Z1923 6),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z732 71),Z3760,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1442,(R Z4137 u45 45),Z1442,Z1442⟩,(R Z2140 u58 58),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2898,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z972,Z3930,Z972,Z972⟩,(R u96 Z1627 96),(R Z2326 u125 125)⟩,⟨⟨Z425,(R u64 Z3278 64),Z425,Z425⟩,⟨(R u71 Z1148 71),Z4008,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1794,(R u121 Z2528 121)⟩,⟨⟨Z578,Z3566,Z578,Z578⟩,⟨(R Z1347 u59 59),Z4076,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1965 7),Z2661⟩,⟨⟨(R u65 Z821 65),Z3806,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1468,Z4153,Z1468,Z1468⟩,Z2179,Z2781⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u121 Z2942 121),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1003,Z3950,Z1003,Z1003⟩,(R u65 Z1681 65),Z2365⟩,⟨⟨Z468,Z3339,Z468,Z468⟩,⟨(R u96 Z1207 96),Z4025,(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z1833,Z2571⟩,⟨⟨(R u6 Z644 6),Z3610,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1379,(R Z4105 u112 112),Z1379,Z1379⟩,Z2011,Z2683⟩,⟨⟨Z860,Z3862,Z860,Z860⟩,(R u96 Z1509 96),(R Z2220 u123 123),Z2801⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u57 Z3116 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1051 u69 69),Z3971,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1722,Z2422⟩,⟨⟨Z506,Z3424,Z506,Z506⟩,⟨(R u121 Z1258 121),Z4042,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1883,(R Z2616 u59 59)⟩,⟨⟨(R u7 Z691 7),Z3696,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1411,Z4121,Z1411,Z1411⟩,(R u57 Z2078 57),Z2699⟩,⟨⟨Z898,Z3896,Z898,Z898⟩,Z1534,Z2236,Z2824⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2856,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z937,Z3918,Z937,Z937⟩,Z1575,(R Z2275 u112 112)⟩,⟨⟨(R u65 Z396 65),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1105,Z3995,Z1105,Z1105⟩,Z1763,(R u57 Z2493 57)⟩,⟨⟨Z556,Z3509,Z556,Z556⟩,⟨(R Z1319 u122 122),Z4063,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1938 70),Z2649⟩,⟨⟨Z752,Z3778,Z752,Z752⟩,⟨Z1450,(R Z4141 u112 112),Z1450,Z1450⟩,Z2145,Z2753⟩⟩,⟨⟨⟨Z161,(R Z2907 u128 128),Z161,Z161⟩,⟨Z976,Z3934,Z976,Z976⟩,(R (R u96 Z1637 96) u128 128),Z2340⟩,⟨⟨Z434,Z3319,Z434,Z434⟩,⟨(R u71 Z1155 71),Z4012,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1798,Z2537⟩,⟨⟨(R Z601 u5 5),Z3572,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1353,(R Z4081 u45 45),Z1353,Z1353⟩,Z1979,Z2665⟩,⟨⟨(R u65 Z830 65),Z3830,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1478 u125 125),Z4157,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2193 u59 59),Z2785⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3052,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1022,Z3957,Z1022,Z1022⟩,Z1687,(R Z2379 u112 112)⟩,⟨⟨Z474,Z3375,Z474,Z474⟩,⟨(R u57 Z1223 57),Z4029,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1846,Z2580⟩,⟨⟨(R u70 Z661 70),Z3645,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1389,Z4109,Z1389,Z1389⟩,Z2028,Z2687⟩,⟨⟨Z875,Z3873,Z875,Z875⟩,Z1513,Z2224,Z2805⟩⟩,⟨⟨⟨Z315,(R u64 Z3172 64),Z315,Z315⟩,⟨Z1057,Z3975,Z1057,Z1057⟩,Z1730,(R Z2429 u112 112)⟩,⟨⟨Z516,Z3436,Z516,Z516⟩,⟨Z1269,Z4046,Z1269,Z1269⟩,Z1890,Z2621⟩,⟨⟨(R u7 Z703 7),Z3712,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1415,Z4125,Z1415,Z1415⟩,(R u121 Z2098 121),Z2722⟩,⟨⟨Z903,Z3900,Z903,Z903⟩,Z1549,Z2241,Z2836⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
