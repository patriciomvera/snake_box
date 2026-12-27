import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2476684 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 132507192107217) (lf 548869) (lf 548869)) (node (lf 100617059360931) (lf 12482723857) (lf 100617059360931) (lf 100617059360931)) (lf 106115691372703) (lf 68725718605853)) (node (node (lf 927837191354318982) (lf 8523849851) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040452267) (lf 125356405981236) (lf 16040452267) (lf 16040452267)) (lf 56630687899719) (lf 15369789635)) (node (node (lf 3246879176145877778440) (lf 3244301) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 4353710855362368126998) (lf 126458199326806) (lf 4353710855362368126998) (lf 4353710855362368126998)) (lf 7315497029) (lf 62129454227529)) (node (node (lf 10671579287) (lf 13422862408) (lf 10671579287) (lf 10671579287)) (lf 102816351084699) (lf 52232775720983) (lf 132507057873069))) (node (node (node (lf 565253) (lf 958515) (lf 565253) (lf 565253)) (node (lf 3837174991453258285064) (lf 15704342545) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 9371806279240076607646) (lf 69825364418639)) (node (node (lf 12013707411) (lf 563013732344234044) (lf 12013707411) (lf 12013707411)) (node (lf 1080969475564880016) (lf 131953610063926) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 8486466157489772093574) (lf 128108474425541)) (node (node (lf 7969822190145161560200) (lf 3277089) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1515577) (lf 136354743648356) (lf 1515577) (lf 1515577)) (lf 7449862223) (lf 132506789388489)) (node (node (lf 10805829785) (lf 16644087928) (lf 10805829785) (lf 10805829785)) (lf 35738221977629) (lf 999917878962077846) (lf 9298240007367613317292))) (node (node (node (lf 684626317392527492) (lf 8389599349) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1053937981860438178) (lf 10201235480) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12953460897) (lf 140202699612319)) (node (node (lf 99516071190675) (lf 17114833145) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282388627) (lf 109964048269376) (lf 12282388627) (lf 12282388627)) (lf 128106595147913) (lf 56631493189671)) (node (node (lf 981886983818403986) (lf 3178833) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 66524279119897) (lf 139654620758136) (lf 66524279119897) (lf 66524279119897)) (lf 14027448525) (lf 131407546245291)) (node (node (lf 15235080355) (lf 12483354682) (lf 15235080355) (lf 15235080355)) (lf 106115557138605) (lf 136903762043081) (lf 110620845065368920025317422))) (node (node (node (lf 1679533) (lf 8523800631) (lf 1679533) (lf 1679533)) (node (lf 12684992677) (lf 14362001448) (lf 12684992677) (lf 12684992677)) (lf 46734412161093) (lf 1777825)) (node (node (lf 100615985504407) (lf 2040049) (lf 100615985504407) (lf 100615985504407)) (node (lf 4279914871868140847124) (lf 128656283091016) (lf 4279914871868140847124) (lf 4279914871868140847124)) (lf 120410282221763) (lf 1071984270166999206)) (node (node (lf 12684861589) (lf 1106053) (lf 12684861589) (lf 12684861589)) (lf 1116998273120780468) (lf 14430134419) (lf 62129722712141)) (node (node (lf 125906229436579) (lf 16107044871) (lf 125906229436579) (lf 125906229436579)) (lf 35738356211759) (lf 121510733373595) (lf 140203773452463)))) (node (node (node (node (lf 1597573) (lf 16175194321) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 13422362641) (lf 819750800901554310) (lf 819750800901554310)) (lf 105015911309487) (lf 14832853197)) (node (node (lf 401425) (lf 8523833451) (lf 401425) (lf 401425)) (node (lf 8781505959783715651750) (lf 136351522422836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118210990497987) (lf 15504007331)) (node (node (lf 101715094462613) (lf 3162383) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107957927) (lf 138552827412566) (lf 101717107957927) (lf 101717107957927)) (lf 14832738507) (lf 57731139051561)) (node (node (lf 14966579351) (lf 14362386518) (lf 14966579351) (lf 14966579351)) (lf 846779546229620890) (lf 4353827965996922093590) (lf 139104127639757))) (node (node (node (lf 1613957) (lf 974899) (lf 1613957) (lf 1613957)) (node (lf 10994520702001000833058) (lf 16643981329) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 292768064666533920) (lf 14967070927)) (node (node (lf 14161207443) (lf 139104060407996) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 105565599039546) (lf 3959857203) (lf 3959857203)) (lf 57729259987013) (lf 130307766132933)) (node (node (lf 102815008792731) (lf 3162407) (lf 102815008792731) (lf 102815008792731)) (node (lf 66524279136309) (lf 131956831289446) (lf 66524279136309) (lf 66524279136309)) (lf 13893198023) (lf 1117024664621465828)) (node (node (lf 12953329821) (lf 17046741118) (lf 12953329821) (lf 12953329821)) (lf 68723570810925) (lf 66526426882133) (lf 69826572574823))) (node (node (node (lf 630801) (lf 8389566565) (lf 630801) (lf 630801)) (node (lf 4094009387) (lf 126454038577176) (lf 4094009387) (lf 4094009387)) (lf 14161584323) (lf 1827037)) (node (node (lf 810731505810817156) (lf 17114800369) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1482805) (lf 125357211287616) (lf 1482805) (lf 1482805)) (lf 128106595131529) (lf 4353927054535982366758)) (node (node (lf 2214830101) (lf 3318163) (lf 2214830101) (lf 2214830101)) (lf 66524279021593) (lf 132505178579145) (lf 131407411962059)) (node (node (lf 1351717) (lf 13422878792) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 14564270233) (lf 132507192090799))) (node (node (node (lf 647185) (lf 2039929) (lf 647185) (lf 647185)) (node (lf 1433647) (lf 15704342568) (lf 1433647) (lf 1433647)) (lf 125907571876035) (lf 6913040483)) (node (node (lf 118208171532435) (lf 1144052860462170304) (lf 118208171532435) (lf 118208171532435)) (node (lf 99517816152213) (lf 139651399532616) (lf 99517816152213) (lf 99517816152213)) (lf 129206509461699) (lf 1908841)) (node (node (lf 1302559) (lf 10200743941) (lf 1302559) (lf 1302559)) (lf 4501284810151336230954) (lf 51132995624981) (lf 68726792478765)) (node (node (lf 1026919682161262724) (lf 16912449543) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 69823350956063) (lf 120410684874907) (lf 9372026984762365821102)))) (node (node (node (node (lf 1335443) (lf 16175145169) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 14362001425) (lf 26940786663461) (lf 26940786663461)) (lf 140200551866527) (lf 139103053766813)) (node (node (lf 1450129) (lf 8255266875) (lf 1450129) (lf 1450129)) (node (lf 62125695672361) (lf 105565330604086) (lf 62125695672361) (lf 62125695672361)) (lf 127008023060679) (lf 1876069)) (node (node (lf 119309428007063) (lf 3293455) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107859607) (lf 128657491050586) (lf 101717107859607) (lf 101717107859607)) (lf 14832738501) (lf 66527500509225)) (node (node (lf 35736342749209) (lf 15301910628) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026797) (lf 119311441649815) (lf 132507057823917))) (node (node (node (lf 581639) (lf 811091) (lf 581639) (lf 581639)) (node (lf 102815948431523) (lf 17046683665) (lf 102815948431523) (lf 102815948431523)) (lf 12953575613) (lf 17114587351)) (node (node (lf 1220629) (lf 572024230804963390) (lf 1220629) (lf 1220629)) (node (lf 3691405347) (lf 119859250413626) (lf 3691405347) (lf 3691405347)) (lf 3837319128084159954952) (lf 1062977070778040516)) (node (node (lf 120409073885339) (lf 3309867) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339772715033) (lf 131957099724906) (lf 31339772715033) (lf 31339772715033)) (lf 16040714439) (lf 1117024664621449416)) (node (node (lf 2617548835) (lf 10201653272) (lf 2617548835) (lf 2617548835)) (lf 106115557187757) (lf 66526426882073) (lf 69826572574767))) (node (node (node (lf 1286289) (lf 7852564533) (lf 1286289) (lf 1286289)) (node (lf 7315365933) (lf 138548666662936) (lf 7315365933) (lf 7315365933)) (lf 15235342531) (lf 1826977)) (node (node (lf 47832447000599) (lf 17114734785) (lf 47832447000599) (lf 47832447000599)) (node (lf 33538661834773) (lf 136352327729216) (lf 33538661834773) (lf 33538661834773)) (lf 8560262138234951729288) (lf 131407277777095)) (node (node (lf 6241361941) (lf 3342701) (lf 6241361941) (lf 6241361941)) (lf 106115288719513) (lf 1728595) (lf 1071986469458690250)) (node (node (lf 29140078370853) (lf 14362402902) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401697964) (lf 1794139) (lf 140203907735759))) (node (node (node (lf 1433745) (lf 4464643554372395663416) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 17046683688) (lf 4228243495) (lf 4228243495)) (lf 8412634141899923931268) (lf 7181492323)) (node (node (lf 7895918115861830975622) (lf 3219847) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103915996881045) (lf 15435874388) (lf 103915996881045) (lf 103915996881045)) (lf 1053955576194228418) (lf 57731273498665)) (node (node (lf 4228112411) (lf 12080021509) (lf 4228112411) (lf 4228112411)) (lf 105016045559979) (lf 4280059004650550607940) (lf 68727060930637)) (node (node (lf 56627600613411) (lf 10200743953) (lf 56627600613411) (lf 56627600613411)) (lf 69823216672815) (lf 999920078253801626) (lf 62129856913457)))) (node (node (node (node (lf 1089541) (lf 974965) (lf 1089541) (lf 1089541)) (node (lf 57727649128487) (lf 15301640209) (lf 57727649128487) (lf 57727649128487)) (lf 9371810785588751548590) (lf 1826911)) (node (node (lf 1812111379) (lf 563017031416119388) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849709) (lf 119858981978166) (lf 132503030849709) (lf 132503030849709)) (lf 127008023109831) (lf 3984965149814424109092)) (node (node (lf 7969714099905612644488) (lf 3195163) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 855785096552530070) (lf 139652607492186) (lf 855785096552530070) (lf 855785096552530070)) (lf 1695823) (lf 136905372803303)) (node (node (lf 88521357631641) (lf 15704563818) (lf 88521357631641) (lf 88521357631641)) (lf 68723570860085) (lf 122609976533143) (lf 9298240007368016167084))) (node (node (node (lf 1630343) (lf 1859795) (lf 1630343) (lf 1630343)) (node (lf 129204361715875) (lf 100065759117336) (lf 129204361715875) (lf 129204361715875)) (lf 12953559225) (lf 122610245099727)) (node (node (lf 46731190542357) (lf 17114718399) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170915) (lf 131953878499386) (lf 12148170915) (lf 12148170915)) (lf 110514274869385) (lf 1062977070777794724)) (node (node (lf 120409073868947) (lf 3350935) (lf 120409073868947) (lf 120409073868947)) (node (lf 35737953542169) (lf 136355548954736) (lf 35737953542169) (lf 35737953542169)) (lf 62127843418185) (lf 4058770143806306730026)) (node (node (lf 12013838499) (lf 12080701492) (lf 12013838499) (lf 12013838499)) (lf 103916399665309) (lf 66526426767385) (lf 69826438324303))) (node (node (node (lf 1417349) (lf 8121147479) (lf 1417349) (lf 1417349)) (node (lf 15906218155) (lf 12482723880) (lf 15906218155) (lf 15906218155)) (lf 1613893) (lf 1810641)) (node (node (lf 84023517438318590189256710) (lf 16980582593) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4279914871868140961828) (lf 117661166649416) (lf 4279914871868140961828) (lf 4279914871868140961828)) (lf 12175256455500821782594) (lf 131407143526567)) (node (node (lf 12684861595) (lf 3252619) (lf 12684861595) (lf 12684861595)) (lf 136902151184565) (lf 5704933395) (lf 1071985919098699946)) (node (node (lf 88253503491431971867082756) (lf 15435874311) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9298023808193998979228) (lf 122610379350219) (lf 131407411994799))) (node (node (node (lf 1695879) (lf 16712016057) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 109963242962996) (lf 12819243183) (lf 12819243183)) (lf 1630279) (lf 7181459491)) (node (node (lf 1253401) (lf 3178761) (lf 1253401) (lf 1253401)) (node (lf 846776247694688404) (lf 16912449620) (lf 846776247694688404) (lf 846776247694688404)) (lf 6241755211) (lf 66527500755017)) (node (node (lf 6375858207) (lf 12482723845) (lf 6375858207) (lf 6375858207)) (lf 103916399583387) (lf 4280059003001081724948) (lf 110016382146554406048989228)) (node (node (lf 56628540203047) (lf 12080021521) (lf 56628540203047) (lf 56628540203047)) (lf 106115691405487) (lf 51133398294605) (lf 508967238280806448))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16175194345) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005338427555) (lf 12483436602) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117047) (lf 68725718556749)) (node (node (lf 1187857) (lf 8389615723) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 126455917625396) (lf 12819226791) (lf 12819226791)) (lf 56630687883331) (lf 15369789603)) (node (node (lf 3246879176145877762056) (lf 3260685) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 4353683833214512447510) (lf 128657222615126) (lf 4353683833214512447510) (lf 4353683833214512447510)) (lf 7315628109) (lf 62129454227497)) (node (node (lf 12819095707) (lf 688133) (lf 12819095707) (lf 12819095707)) (lf 855787295844221098) (lf 65426780905495) (lf 139104127639781))) (node (node (node (lf 1122437) (lf 1007735) (lf 1122437) (lf 1122437)) (node (lf 3837174995301750325256) (lf 15704662122) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 1581121) (lf 69825364418591)) (node (node (lf 14161191059) (lf 16980484317) (lf 14161191059) (lf 14161191059)) (node (lf 1080969475564863632) (lf 136351656640566) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 8486466157489704943750) (lf 128108474425509)) (node (node (lf 1269787) (lf 3178789) (lf 1269787) (lf 1269787)) (node (lf 35737953558581) (lf 138553766936676) (lf 35737953558581) (lf 35737953558581)) (lf 14027448523) (lf 136904835899593)) (node (node (lf 12953329823) (lf 16912449541) (lf 12953329823) (lf 12953329823)) (lf 68723839311925) (lf 999917328870719638) (lf 1957999))) (node (node (node (lf 900799099506311300) (lf 8121131109) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1053944579064430763) (lf 117657945423896) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7121298999747529801888) (lf 140202699579599)) (node (node (lf 99516339626131) (lf 17114833137) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824099) (lf 12885590080) (lf 12550824099) (lf 12550824099)) (lf 119311039013061) (lf 4353927054535982596166)) (node (node (lf 981886983952621714) (lf 3342673) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35737953443865) (lf 139654889193596) (lf 35737953443865) (lf 35737953443865)) (lf 14027448521) (lf 130307900334283)) (node (node (lf 12013887651) (lf 12885426183) (lf 12013887651) (lf 12013887651)) (lf 106115557138589) (lf 119311441666201) (lf 132507192090855))) (node (node (node (lf 918828892453732484) (lf 7986798679) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15906218149) (lf 14630469672) (lf 15906218149) (lf 15906218149)) (lf 55531042054213) (lf 1712289)) (node (node (lf 118208171548823) (lf 16712081601) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716973740197) (lf 131954818023496) (lf 101716973740197) (lf 101716973740197)) (lf 129206375243971) (lf 1044962122311188646)) (node (node (lf 14832345237) (lf 1187845) (lf 14832345237) (lf 14832345237)) (lf 1116998273120780440) (lf 14698569923) (lf 62129722712109)) (node (node (lf 125906229502117) (lf 16107233392) (lf 125906229502117) (lf 125906229502117)) (lf 35738356211743) (lf 122610245066955) (lf 9372026984762366017742)))) (node (node (node (node (lf 1204359) (lf 16175177961) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 13422960712) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 105015911309471) (lf 16980353243)) (node (node (lf 663569) (lf 8523833435) (lf 663569) (lf 663569)) (node (lf 1450033) (lf 138550545711156) (lf 1450033) (lf 1450033)) (lf 127007083520195) (lf 15772442819)) (node (node (lf 119307280507029) (lf 3211535) (lf 119307280507029) (lf 119307280507029)) (node (lf 101717107957911) (lf 139652339056726) (lf 101717107957911) (lf 101717107957911)) (lf 15906480331) (lf 66528037642313)) (node (node (lf 14966841503) (lf 14630469637) (lf 14966841503) (lf 14966841503)) (lf 855786745484361882) (lf 4353854987594686316566) (lf 139104127639725))) (node (node (node (lf 73735) (lf 1007715) (lf 73735) (lf 73735)) (node (lf 10994736874783114616866) (lf 16644186232) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 292768064398032928) (lf 17114587355)) (node (node (lf 12013756563) (lf 2089087) (lf 12013756563) (lf 12013756563)) (node (lf 3557187619) (lf 109963645616186) (lf 3557187619) (lf 3557187619)) (lf 3837319128084159971396) (lf 130307766132901)) (node (node (lf 120407194837147) (lf 3227943) (lf 120407194837147) (lf 120407194837147)) (node (lf 35737953558569) (lf 136354877866086) (lf 35737953558569) (lf 35737953558569)) (lf 14966972619) (lf 1080992019110461640)) (node (node (lf 12953329817) (lf 1187847) (lf 12953329817) (lf 12953329817)) (lf 68723570810909) (lf 48934106603545) (lf 62129856897103))) (node (node (node (lf 630813) (lf 8389566549) (lf 630813) (lf 630813)) (node (lf 3288703013) (lf 128653061865496) (lf 3288703013) (lf 3288703013)) (lf 15235326147) (lf 1827033)) (node (node (lf 810733704834072708) (lf 2089209) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339638579237) (lf 126456722931776) (lf 31339638579237) (lf 31339638579237)) (lf 8560262142083443769540) (lf 4353927053985891008550)) (node (node (lf 4093911069) (lf 3342687) (lf 4093911069) (lf 4093911069)) (lf 106115288719541) (lf 16174948557) (lf 131407411962027)) (node (node (lf 29139809902627) (lf 688135) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971885) (lf 16711884953) (lf 140203907735783))) (node (node (node (lf 647215) (lf 545000433883349080) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 16107044904) (lf 3288719399) (lf 3288719399)) (lf 125907840311491) (lf 7181475939)) (node (node (lf 118209782145171) (lf 3162371) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916265447589) (lf 14362001492) (lf 103916265447589) (lf 103916265447589)) (lf 129207314800843) (lf 62129454243941)) (node (node (lf 2214846487) (lf 10201636888) (lf 2214846487) (lf 2214846487)) (lf 4501284810151336230938) (lf 51133264076869) (lf 68727060930661)) (node (node (lf 1026919682631049348) (lf 16912539772) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 69823216705591) (lf 999920078253867210) (lf 9372026984762097385646)))) (node (node (node (node (lf 1597587) (lf 16175145137) (lf 1597587) (lf 1597587)) (node (lf 31338833174565) (lf 14362484822) (lf 31338833174565) (lf 31338833174565)) (lf 140200551833775) (lf 16980353229)) (node (node (lf 1712273) (lf 8255135803) (lf 1712273) (lf 1712273)) (node (lf 62126769446957) (lf 109963377180726) (lf 62126769446957) (lf 62126769446957)) (lf 118211393151171) (lf 59930162274341)) (node (node (lf 119307280490633) (lf 3326223) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015642841239) (lf 131956025983066) (lf 105015642841239) (lf 105015642841239)) (lf 15906480325) (lf 132506789404901)) (node (node (lf 35736342732825) (lf 15435874309) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311931) (lf 122609976631495) (lf 139104127590605))) (node (node (node (lf 1122439) (lf 811059) (lf 1122439) (lf 1122439)) (node (lf 129204227498147) (lf 17046839422) (lf 129204227498147) (lf 129204227498147)) (lf 12953575609) (lf 14967038111)) (node (node (lf 46730922074131) (lf 572024230268092478) (lf 46730922074131) (lf 46730922074131)) (node (lf 3691405331) (lf 125356808634426) (lf 3691405331) (lf 3691405331)) (lf 114912455614661) (lf 1062977070778040484)) (node (node (lf 102815008776339) (lf 3277117) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279136297) (lf 136355146301546) (lf 66524279136297) (lf 66524279136297)) (lf 16040845519) (lf 1925227)) (node (node (lf 3422871587) (lf 327687) (lf 3422871587) (lf 3422871587)) (lf 106115557187741) (lf 66526426865737) (lf 69826438324327))) (node (node (node (lf 1417361) (lf 7852433461) (lf 1417361) (lf 1417361)) (node (lf 11879686315) (lf 139648178307096) (lf 11879686315) (lf 11879686315)) (lf 14161633475) (lf 14832836817)) (node (node (lf 47832446984211) (lf 2089153) (lf 47832446984211) (lf 47832446984211)) (node (lf 29140480991253) (lf 138551351017536) (lf 29140480991253) (lf 29140480991253)) (lf 8560262142083443769480) (lf 131407277777063)) (node (node (lf 6241624093) (lf 3285391) (lf 6241624093) (lf 6241624093)) (lf 136902151184567) (lf 5839167571) (lf 1071986469458690218)) (node (node (lf 55528357437477) (lf 14630838362) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401697948) (lf 52233044189259) (lf 140203907735727))) (node (node (node (lf 1695889) (lf 545000433077911608) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 100067638165556) (lf 7449600047) (lf 7449600047)) (lf 1026930679425286276) (lf 6913024067)) (node (node (lf 7896026202252887867526) (lf 3227907) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 846777897163571364) (lf 15704342612) (lf 846777897163571364) (lf 846777897163571364)) (lf 1053962173263995074) (lf 66528037642343)) (node (node (lf 6375596059) (lf 12080685108) (lf 6375596059) (lf 6375596059)) (lf 105016045559963) (lf 3394597273064513765396) (lf 68727060930605)) (node (node (lf 56628003282983) (lf 10201735192) (lf 56628003282983) (lf 56628003282983)) (lf 69823216672799) (lf 990912328639266970) (lf 508967238281003088)))) (node (node (node (node (lf 73733) (lf 1007733) (lf 73733) (lf 73733)) (node (lf 2066251531580122365960) (lf 15302008932) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 9371810785588751548574) (lf 69825364451415)) (node (node (lf 3422724115) (lf 563017031416119356) (lf 3422724115) (lf 3422724115)) (node (lf 132504104607919) (lf 125356540198966) (lf 132504104607919) (lf 132504104607919)) (lf 7896134315035445444742) (lf 4280113054993776934948)) (node (node (lf 7969822190145161576596) (lf 3277083) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 828762948696850582) (lf 126459138850916) (lf 828762948696850582) (lf 828762948696850582)) (lf 6376005711) (lf 132506789404873)) (node (node (lf 106113677910173) (lf 16107044869) (lf 106113677910173) (lf 106113677910173)) (lf 68723570860077) (lf 999917878962176198) (lf 8855504637150434525356))) (node (node (node (lf 1122313) (lf 1859763) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 102264782405656) (lf 129205167055019) (lf 129205167055019)) (lf 12953559217) (lf 140202699612375)) (node (node (lf 46732801155093) (lf 17114587327) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170899) (lf 136351925076026) (lf 12148170899) (lf 12148170899)) (lf 128107132035271) (lf 1892455)) (node (node (lf 837756402579759250) (lf 3162443) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524816023605) (lf 138554572243056) (lf 66524816023605) (lf 66524816023605)) (lf 12396576851988690042896) (lf 4501501009324950503466)) (node (node (lf 15235063971) (lf 12214255623) (lf 15235063971) (lf 15235063971)) (lf 139100906021045) (lf 14564384969) (lf 69826438324271))) (node (node (node (lf 1679493) (lf 8121147447) (lf 1679493) (lf 1679493)) (node (lf 11879686309) (lf 12885426216) (lf 11879686309) (lf 11879686309)) (lf 46734143692867) (lf 14832771233)) (node (node (lf 87421443301523) (lf 2072817) (lf 87421443301523) (lf 87421443301523)) (node (lf 4279914871868140961812) (lf 119860189937736) (lf 4279914871868140961812) (lf 4279914871868140961812)) (lf 113813212455107) (lf 127008828350631)) (node (node (lf 14832345243) (lf 3187075) (lf 14832345243) (lf 14832345243)) (lf 136901614280857) (lf 6107619411) (lf 1941613)) (node (node (lf 88255274378863047984037892) (lf 15436144742) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1564735) (lf 122610379350171) (lf 140203773485263))) (node (node (node (lf 1433759) (lf 16711884985) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 12080283700) (lf 16040468655) (lf 16040468655)) (lf 47833655337027) (lf 106993846205060452603936802)) (node (node (lf 48930482233367) (lf 3211529) (lf 48930482233367) (lf 48930482233367)) (node (lf 846777897163456660) (lf 17046683732) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436448837) (lf 66527500754985)) (node (node (lf 10805829787) (lf 12483338298) (lf 10805829787) (lf 10805829787)) (lf 105015911276715) (lf 4280059004650550493204) (lf 132507057873125)) (node (node (lf 88858040197222780681601030) (lf 12080783412) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691405471) (lf 68725718605909) (lf 508967238012370992))))) (node (node (node (node (node (lf 1204357) (lf 132507192074449) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 12885426193) (lf 127005875298467) (lf 127005875298467)) (lf 140200686117039) (lf 68725718556701)) (node (node (lf 139273) (lf 8389615707) (lf 139273) (lf 139273)) (node (lf 16040452263) (lf 128654940913716) (lf 16040452263) (lf 16040452263)) (lf 56630687948871) (lf 15772475619)) (node (node (lf 88520954929301) (lf 3293453) (lf 88520954929301) (lf 88520954929301)) (node (lf 4353710855362368028694) (lf 131955757547606) (lf 4353710855362368028694) (lf 4353710855362368028694)) (lf 14027432139) (lf 66527500738633)) (node (node (lf 14966579355) (lf 1089620) (lf 14966579355) (lf 14966579355)) (lf 855787295844221082) (lf 4353854988144777773126) (lf 130307900350669))) (node (node (node (lf 1220741) (lf 974947) (lf 1220741) (lf 1220741)) (node (lf 3837174995301750308872) (lf 16107044881) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 35738356260921) (lf 12913148743045081579550)) (node (node (lf 10403111059) (lf 16980484285) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 138550679928886) (lf 1466419) (lf 1466419)) (lf 1646665) (lf 130307497681093)) (node (node (lf 10404368998033204142098) (lf 3195173) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339772813353) (lf 139653278580836) (lf 31339772813353) (lf 31339772813353)) (lf 14027448519) (lf 136905372803273)) (node (node (lf 106113677893785) (lf 16912523388) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311917) (lf 1777753) (lf 62129856929895))) (node (node (node (lf 237585) (lf 8121131093) (lf 237585) (lf 237585)) (node (lf 1053944578930204834) (lf 119856968712216) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13356277955) (lf 140202699579551)) (node (node (lf 99516339658901) (lf 2089213) (lf 99516339658901) (lf 99516339658901)) (node (lf 12550824083) (lf 117660629778496) (lf 12550824083) (lf 12550824083)) (lf 128107132035269) (lf 4353927054535982596134)) (node (node (lf 1286173) (lf 3277149) (lf 1286173) (lf 1286173)) (lf 66524816023593) (lf 16174948559) (lf 130307900334251)) (node (node (lf 15235113123) (lf 12886007872) (lf 15235113123) (lf 15235113123)) (lf 139101174472885) (lf 136903762043033) (lf 140203907735787))) (node (node (node (lf 253969) (lf 7986798647) (lf 253969) (lf 253969)) (node (lf 15906349229) (lf 15301640232) (lf 15906349229) (lf 15906349229)) (lf 55531042086981) (lf 999920078052524192)) (node (node (lf 118209782161559) (lf 2040001) (lf 118209782161559) (lf 118209782161559)) (node (lf 103915996995749) (lf 136352864600136) (lf 103915996995749) (lf 103915996995749)) (lf 129207314784459) (lf 1071984270166769830)) (node (node (lf 14832607389) (lf 1089553) (lf 14832607389) (lf 14832607389)) (lf 1116998273120764056) (lf 14698569875) (lf 68726792478821)) (node (node (lf 810742502000967812) (lf 16643981319) (lf 810742502000967812) (lf 810742502000967812)) (lf 69823350956087) (lf 122610245066907) (lf 9372026984762366017710)))) (node (node (node (node (lf 1335431) (lf 132507057856689) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 688145) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 140200551866551) (lf 14832853149)) (node (node (lf 1187977) (lf 8523833403) (lf 1187977) (lf 1187977)) (node (lf 35737416622121) (lf 139650057355316) (lf 35737416622121) (lf 35737416622121)) (lf 118211393167559) (lf 15772442787)) (node (node (lf 101715631349911) (lf 3244303) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015777091751) (lf 125358956118106) (lf 105015777091751) (lf 105015777091751)) (lf 14027432133) (lf 66528037642281)) (node (node (lf 8191210140627843104918) (lf 14630821978) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1548349) (lf 119311441748167) (lf 139104396091621))) (node (node (node (lf 188423) (lf 1007699) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 16912449553) (lf 102816082665643) (lf 102816082665643)) (lf 292766964886405152) (lf 14967070879)) (node (node (lf 14161240211) (lf 572024230805094494) (lf 14161240211) (lf 14161240211)) (node (lf 3557187603) (lf 12482936890) (lf 3557187603) (lf 3557187603)) (lf 3837319124235667931144) (lf 128108474179749)) (node (node (lf 102814874558611) (lf 3309863) (lf 102814874558611) (lf 102814874558611)) (node (lf 35737953558553) (lf 138553901154406) (lf 35737953558553) (lf 35737953558553)) (lf 16040714443) (lf 1117020816129425608)) (node (node (lf 7084274890716363292816) (lf 1187975) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 95507501207548606221221916) (lf 66526426882121) (lf 62129856897071))) (node (node (node (lf 630829) (lf 8389566517) (lf 630829) (lf 630829)) (node (lf 7315267629) (lf 131951596797976) (lf 7315267629) (lf 7315267629)) (lf 13624729795) (lf 1827025)) (node (node (lf 810733705035423876) (lf 17114800321) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 31339638579221) (lf 128655746220096) (lf 31339638579221) (lf 31339638579221)) (lf 7969930299079227113608) (lf 128108608643271)) (node (node (lf 6241394717) (lf 3309923) (lf 6241394717) (lf 6241394717)) (lf 101717107974297) (lf 16174948553) (lf 131407411765419)) (node (node (lf 55528088969251) (lf 1106004) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971869) (lf 136903761928345) (lf 132507192058063))) (node (node (node (lf 9961593105864873607174) (lf 545000433883349048) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4228259887) (lf 16643981352) (lf 4228259887) (lf 4228259887)) (lf 125907840344261) (lf 6778806339)) (node (node (lf 118209782210711) (lf 3187075) (lf 118209782210711) (lf 118209782210711)) (node (lf 103916265447573) (lf 14630469716) (lf 103916265447573) (lf 103916265447573)) (lf 129207314768067) (lf 66527500755045)) (node (node (lf 4228128799) (lf 327685) (lf 4228128799) (lf 4228128799)) (lf 4501275802401721630746) (lf 51133264076821) (lf 62129722662989)) (node (node (lf 1368103) (lf 17046683655) (lf 1368103) (lf 1368103)) (lf 69823216705583) (lf 8191345281055680184474) (lf 9372022478413690945710)))) (node (node (node (node (lf 1597603) (lf 132506789224625) (lf 1597603) (lf 1597603)) (node (lf 31339370061863) (lf 14630469649) (lf 31339370061863) (lf 31339370061863)) (lf 140200551833759) (lf 16980353181)) (node (node (lf 1204243) (lf 2072701) (lf 1204243) (lf 1204243)) (node (lf 62126769446953) (lf 12214501430) (lf 62126769446953) (lf 62126769446953)) (lf 127007486173379) (lf 4280131071041755430980)) (node (node (lf 119309428007061) (lf 3211543) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015642742935) (lf 136354072559706) (lf 105015642742935) (lf 105015642742935)) (lf 15906611405) (lf 136904835916005)) (node (node (lf 10625473221738958618640) (lf 15436128358) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 33539064504365) (lf 122609976631447) (lf 139104127590573))) (node (node (node (lf 1237127) (lf 679987) (lf 1237127) (lf 1237127)) (node (lf 129205167038635) (lf 10200875032) (lf 129205167038635) (lf 129205167038635)) (lf 12953575585) (lf 17114587343)) (node (node (lf 46732801122323) (lf 572022031244836926) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282405043) (lf 126456320278586) (lf 12282405043) (lf 12282405043)) (lf 119310502125765) (lf 1044961022799544484)) (node (node (lf 120407194820755) (lf 3211583) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279136281) (lf 138554169589866) (lf 66524279136281) (lf 66524279136281)) (lf 8781650092566125297862) (lf 4501501009324950700106)) (node (node (lf 11208532131) (lf 1105960) (lf 11208532131) (lf 11208532131)) (lf 139101174472891) (lf 48933972287513) (lf 61030076833871))) (node (node (node (lf 1679505) (lf 8523817079) (lf 1679505) (lf 1679505)) (node (lf 11611234469) (lf 12080021544) (lf 11611234469) (lf 11611234469)) (lf 15235375299) (lf 1810649)) (node (node (lf 47832447049751) (lf 16980582641) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339638464533) (lf 139650862661696) (lf 31339638464533) (lf 31339638464533)) (lf 8560262142083443753096) (lf 128108608413863)) (node (node (lf 10805813403) (lf 3309935) (lf 10805813403) (lf 10805813403)) (lf 136901614297241) (lf 6107603027) (lf 1071986469458493610)) (node (node (lf 55528894308389) (lf 15301640199) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401632412) (lf 52233044189211) (lf 140203773485287))) (node (node (node (lf 1302663) (lf 544999333566283832) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 102266661453876) (lf 11879702699) (lf 11879702699)) (lf 1026932878448541828) (lf 6913024035)) (node (node (lf 7896026205551489900678) (lf 3293443) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 846777897163571348) (lf 16107044948) (lf 846777897163571348) (lf 846777897163571348)) (lf 1053962173398212802) (lf 62129454243913)) (node (node (lf 4228112407) (lf 12214255621) (lf 4228112407) (lf 4228112407)) (lf 103916399648939) (lf 4280059004650550607892) (lf 68726792429645)) (node (node (lf 56628540153895) (lf 327697) (lf 56628540153895) (lf 56628540153895)) (lf 96111964126363120197550110) (lf 999919527894007962) (lf 508967238281003056)))) (node (node (node (node (lf 172037) (lf 958563) (lf 172037) (lf 172037)) (node (lf 3837174995301750325284) (lf 15435874321) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 9371810785588751483038) (lf 69825364451407)) (node (node (lf 10134659219) (lf 563017031415988284) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 126456051843126) (lf 864788446912544912) (lf 864788446912544912)) (lf 8486430125394151096454) (lf 4280131071041755185188)) (node (node (lf 7969822186296669536392) (lf 3178785) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 855785096552431766) (lf 128658162139236) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449747535) (lf 136904835915977)) (node (node (lf 10805829789) (lf 16107217008) (lf 10805829789) (lf 10805829789)) (lf 68723570860061) (lf 999917878962176150) (lf 9298240007368015970476))) (node (node (node (lf 40134926082057) (lf 1728691) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167022243) (lf 105563317338136) (lf 129205167022243) (lf 129205167022243)) (lf 12953559201) (lf 122610245099679)) (node (node (lf 46732801187861) (lf 140203773386943) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550856883) (lf 138550948364346) (lf 12550856883) (lf 12550856883)) (lf 114912455614601) (lf 61029942616103)) (node (node (lf 981871590655615122) (lf 3195211) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 31339638497305) (lf 139654083887216) (lf 31339638497305) (lf 31339638497305)) (lf 12396716465226540220432) (lf 4501501008774590709802)) (node (node (lf 11476983971) (lf 12214919222) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 16711885015) (lf 69826438291535))) (node (node (node (lf 1417373) (lf 8523800679) (lf 1417373) (lf 1417373)) (node (lf 12685025453) (lf 13422362664) (lf 12685025453) (lf 12685025453)) (lf 55530236715075) (lf 1810593)) (node (node (lf 100615582834835) (lf 16980517057) (lf 100615582834835) (lf 100615582834835)) (node (lf 4279896855820162596884) (lf 125357748158536) (lf 4279896855820162596884) (lf 4279896855820162596884)) (lf 120410416455883) (lf 131407143297191)) (node (node (lf 10805813397) (lf 3219847) (lf 10805813397) (lf 10805813397)) (lf 136902151184537) (lf 14698602707) (lf 62129722712165)) (node (node (lf 99517413499043) (lf 15704342535) (lf 99517413499043) (lf 99517413499043)) (lf 35738356244535) (lf 121510733439179) (lf 140203773485231))) (node (node (node (lf 1695903) (lf 136904835801273) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 117659824472116) (lf 11745452199) (lf 11745452199)) (lf 56629748359235) (lf 15504023779)) (node (node (lf 18143619751945) (lf 3178765) (lf 18143619751945) (lf 18143619751945)) (node (lf 1499191) (lf 119861129461846) (lf 1499191) (lf 1499191)) (lf 6241787981) (lf 57731273269289)) (node (node (lf 10805829783) (lf 12885426181) (lf 10805829783) (lf 10805829783)) (lf 105015911276699) (lf 1761367) (lf 139104396091627)) (node (node (lf 88859811084653856798556166) (lf 12214255633) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200686117051) (lf 51133398294557) (lf 508966138500743216))))) (node (node (node (node (node (lf 1335429) (lf 132507192074417) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 12886089792) (lf 127005875364007) (lf 127005875364007)) (lf 140200686117023) (lf 12839352759550854397980)) (node (node (lf 270353) (lf 8389615675) (lf 270353) (lf 270353)) (node (lf 16040583343) (lf 131953475846196) (lf 16040583343) (lf 16040583343)) (lf 113812943986883) (lf 15504007363)) (node (node (lf 84122774184073) (lf 3326221) (lf 84122774184073) (lf 84122774184073)) (node (lf 4353710854812276670486) (lf 136353804124246) (lf 4353710854812276670486) (lf 4353710854812276670486)) (lf 13758980293) (lf 66527500738601)) (node (node (lf 12819095703) (lf 14362001413) (lf 12819095703) (lf 12819095703)) (lf 855787295844155546) (lf 4353854988144777773078) (lf 130307900350637))) (node (node (node (lf 1351813) (lf 974931) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 16107315312) (lf 1400875) (lf 1400875)) (lf 292768064666533936) (lf 14967070935)) (node (node (lf 12013723795) (lf 16980353213) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 139650191573046) (lf 3691421747) (lf 3691421747)) (lf 44535120453701) (lf 130307497681061)) (node (node (lf 87421711769747) (lf 3227941) (lf 87421711769747) (lf 87421711769747)) (node (lf 31339772813337) (lf 128658296356966) (lf 31339772813337) (lf 31339772813337)) (lf 16040730831) (lf 9150666052579048063176)) (node (node (lf 10805813401) (lf 17046683653) (lf 10805813401) (lf 10805813401)) (lf 68723839311901) (lf 48934106603593) (lf 69826572574827))) (node (node (node (lf 368657) (lf 8121131061) (lf 368657) (lf 368657)) (node (lf 1053944579064422562) (lf 125354526933016) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13624713411) (lf 9371950412022486253726)) (node (node (lf 702645114753925252) (lf 17114833089) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 6863008549520194945170) (lf 119859653066816) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 128107668906181) (lf 4353900032388126785574)) (node (node (lf 6241361947) (lf 3211615) (lf 6241361947) (lf 6241361947)) (lf 66524816023577) (lf 14027432137) (lf 130307900137643)) (node (node (lf 8338730055520019054755) (lf 13422362631) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139101174472877) (lf 16711885001) (lf 132507192090831))) (node (node (node (lf 385041) (lf 7986667575) (lf 385041) (lf 385041)) (node (lf 8707709976289488486564) (lf 15435874344) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 112713432342723) (lf 1859683)) (node (node (lf 100615985488019) (lf 1974465) (lf 100615985488019) (lf 100615985488019)) (node (lf 103915996995733) (lf 138551887888456) (lf 103915996995733) (lf 103915996995733)) (lf 120410416439491) (lf 1071983720075411622)) (node (node (lf 8117414157133615939732) (lf 1187973) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1531963) (lf 981902380672499858) (lf 68726792478797)) (node (node (lf 1026915284114751620) (lf 16644104312) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 69823350956079) (lf 122610245001371) (lf 8855513644349823500462)))) (node (node (node (node (lf 1597575) (lf 16175177905) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652230) (lf 1187924) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 140200551866543) (lf 139103053766861)) (node (node (lf 1319057) (lf 8255266907) (lf 1319057) (lf 1319057)) (node (lf 62126769446959) (lf 102266795671606) (lf 62126769446959) (lf 62126769446959)) (lf 127007486189767) (lf 8634112179769926238370)) (node (node (lf 101715094462601) (lf 3260687) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091735) (lf 126458467762266) (lf 105015777091735) (lf 105015777091735)) (lf 15906513101) (lf 62129453998121)) (node (node (lf 1318945) (lf 15301640197) (lf 1318945) (lf 1318945)) (lf 35738222026805) (lf 119311441748119) (lf 132507057823949))) (node (node (node (lf 319495) (lf 1007667) (lf 319495) (lf 319495)) (node (lf 129204361732267) (lf 16912621692) (lf 129204361732267) (lf 129204361732267)) (lf 106115691421881) (lf 14967038159)) (node (node (lf 7748434236364146507923) (lf 572024230805094462) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 117660227125306) (lf 3959873587) (lf 3959873587)) (lf 3837319128084159971336) (lf 130307497435301)) (node (node (lf 120407060603027) (lf 3195179) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524816023607) (lf 139653412798566) (lf 66524816023607) (lf 66524816023607)) (lf 14966972615) (lf 1117024664621465800)) (node (node (lf 1335331) (lf 10200743943) (lf 1335331) (lf 1335331)) (lf 106115557187765) (lf 48934106505241) (lf 69826572574799))) (node (node (node (lf 9887797121271134814212) (lf 7852564565) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7315234853) (lf 136349643374616) (lf 7315234853) (lf 7315234853)) (lf 14161600707) (lf 14966988961)) (node (node (lf 1237015) (lf 2089201) (lf 1237015) (lf 1237015)) (node (lf 33538661834789) (lf 131954281152576) (lf 33538661834789) (lf 33538661834789)) (lf 8560226109437932765320) (lf 128108608643239)) (node (node (lf 4093878293) (lf 3309933) (lf 4093878293) (lf 4093878293)) (lf 136901614297269) (lf 8855378520966094717072) (lf 129207851638955)) (node (node (lf 55528894275619) (lf 14362001415) (lf 55528894275619) (lf 55528894275619)) (lf 7084401006900703232156) (lf 1117012018962432152) (lf 132507192058031))) (node (node (node (lf 1302673) (lf 545000433883217976) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 16912449576) (lf 7449485359) (lf 7449485359)) (lf 918844288368394372) (lf 6778806307)) (node (node (lf 6715326495144419672198) (lf 3195139) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101716973625493) (lf 15301640276) (lf 101716973625493) (lf 101716973625493)) (lf 981897982156300482) (lf 57731273498697)) (node (node (lf 6375612447) (lf 1089576) (lf 6375612447) (lf 6375612447)) (lf 105016045559987) (lf 48933972254741) (lf 62129722662957)) (node (node (lf 30239321546787) (lf 17046757502) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705567) (lf 999920078253867162) (lf 1974385)))) (node (node (node (node (lf 873787397950718084) (lf 8892402629997261095088) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663433) (lf 14630920282) (lf 26940786663433) (lf 26940786663433)) (lf 7084410014100092207262) (lf 1135028616763637916)) (node (node (lf 1543675923) (lf 68726792364093) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783085) (lf 117659958689846) (lf 106114751783085) (lf 106114751783085)) (lf 127008023044291) (lf 4280131071041755430948)) (node (node (lf 6789122479188201341064) (lf 3277079) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 855785096552530086) (lf 138553095848026) (lf 855785096552530086) (lf 855785096552530086)) (lf 8707854109071898132676) (lf 128108608659657)) (node (node (lf 10625612834976808796176) (lf 15704342533) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 33539064504349) (lf 118211661586583) (lf 9298240007368016167116))) (node (node (node (lf 1368199) (lf 4501537042519412064306) (lf 1368199) (lf 1368199)) (node (lf 102816082649251) (lf 98966247473176) (lf 102816082649251) (lf 102816082649251)) (lf 106115557171377) (lf 17114587295)) (node (node (lf 29139004497941) (lf 17114718431) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550840499) (lf 128655343566906) (lf 12550840499) (lf 12550840499)) (lf 128106595147973) (lf 1062975421309026468)) (node (node (lf 120409073901723) (lf 3277119) (lf 120409073901723) (lf 120409073901723)) (node (lf 35737953542185) (lf 139653681234026) (lf 35737953542185) (lf 35737953542185)) (lf 1712209) (lf 4501501009324950700074)) (node (node (lf 11476967587) (lf 12080021511) (lf 11476967587) (lf 11476967587)) (lf 103916399665325) (lf 66526426865689) (lf 61030076833839))) (node (node (node (lf 1286277) (lf 8121147495) (lf 1286277) (lf 1286277)) (node (lf 12684992683) (lf 12214255656) (lf 12684992683) (lf 12684992683)) (lf 8338874188302428700867) (lf 14832836769)) (node (node (lf 84022336846697872777953286) (lf 2072825) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 2213861519564692815892) (lf 13422461000) (lf 2213861519564692815892) (lf 2213861519564692815892)) (lf 1663051) (lf 131407143526599)) (node (node (lf 10537361557) (lf 3342703) (lf 10537361557) (lf 10537361557)) (lf 106115288703129) (lf 5704933443) (lf 1062978719843958954)) (node (node (lf 55528894341157) (lf 15301927012) (lf 55528894341157) (lf 55528894341157)) (lf 9298010295745849426076) (lf 122610379350227) (lf 131407411994831))) (node (node (node (lf 1433735) (lf 16712016089) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 105565196386356) (lf 11879702695) (lf 11879702695)) (lf 1026932878649892996) (lf 7181459523)) (node (node (lf 7896026205551422750854) (lf 3350935) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 828761849185206420) (lf 16643981396) (lf 828761849185206420) (lf 828761849185206420)) (lf 1679437) (lf 62129454243881)) (node (node (lf 6375596055) (lf 12214902838) (lf 6375596055) (lf 6375596055)) (lf 103916399648923) (lf 4280040988602572242964) (lf 68726792429613)) (node (node (lf 56628540137507) (lf 1187880) (lf 56628540137507) (lf 56628540137507)) (lf 106115691405495) (lf 1810525) (lf 4169459615997977296944)))) (node (node (node (node (lf 303109) (lf 958547) (lf 303109) (lf 303109)) (node (lf 3837138962656239321096) (lf 15436226662) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 9371810785588483047582) (lf 69825364451359)) (node (node (lf 10403094675) (lf 4612235521360850026556) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026328720) (lf 128655075131446) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 8486466154191170060422) (lf 130307766132963)) (node (node (lf 7969822190145161576584) (lf 3211553) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 855784546461073558) (lf 131956697071716) (lf 855784546461073558) (lf 855784546461073558)) (lf 6375989319) (lf 136905372803301)) (node (node (lf 106113677910169) (lf 16643981317) (lf 106113677910169) (lf 106113677910169)) (lf 35738221977645) (lf 972895731106496662) (lf 9298226494919463764140))) (node (node (node (lf 79791760533807327459983364) (lf 15168323762) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 837765199746654370) (lf 109961363914776) (lf 837765199746654370) (lf 837765199746654370)) (lf 12953526433) (lf 140202699612367)) (node (node (lf 86321931657363) (lf 140203706269886) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282388643) (lf 139650460008506) (lf 12282388643) (lf 12282388643)) (lf 128107668906183) (lf 61029808365607)) (node (node (lf 981886983952629915) (lf 3342667) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524279119913) (lf 138555109113976) (lf 66524279119913) (lf 66524279119913)) (lf 114912858317001) (lf 131407546245323)) (node (node (lf 12013854883) (lf 12482723847) (lf 12013854883) (lf 12013854883)) (lf 139100906021021) (lf 14564384921) (lf 69826438291503))) (node (node (node (lf 1679517) (lf 8523800663) (lf 1679517) (lf 1679517)) (node (lf 15906250925) (lf 688168) (lf 15906250925) (lf 15906250925)) (lf 55531042021443) (lf 1777873)) (node (node (lf 118207768879251) (lf 2072769) (lf 118207768879251) (lf 118207768879251)) (node (lf 4279914870218672078868) (lf 126457259802696) (lf 4279914870218672078868) (lf 4279914870218672078868)) (lf 129206509478091) (lf 1071984270166999238)) (node (node (lf 12684894365) (lf 1089543) (lf 12684894365) (lf 12684894365)) (lf 864792845495992472) (lf 14430134467) (lf 68727060930667)) (node (node (lf 125905692565667) (lf 15704580202) (lf 125905692565667) (lf 125905692565667)) (lf 69823350956091) (lf 121510733439131) (lf 140203773452495))) (node (node (node (lf 1695919) (lf 136904768684216) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 119858847760436) (lf 12819226795) (lf 12819226795)) (lf 56630151028807) (lf 15772459235)) (node (node (lf 3246879172297385738248) (lf 3195149) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 4353710855362368127014) (lf 125358687682646) (lf 4353710855362368127014) (lf 4353710855362368127014)) (lf 7315529805) (lf 66528037642341)) (node (node (lf 12819112095) (lf 12885991488) (lf 12819112095) (lf 12819112095)) (lf 105015911211163) (lf 52232775721031) (lf 132507057873101)) (node (node (lf 88859811120685952352403462) (lf 12215001142) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691372719) (lf 68725718605901) (lf 16175194349))))))
set_option maxRecDepth 524288 in
private def p2476684 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x344e42c89f71a23210c383886a88f7117423d84ac9a0f0a9415a8d0713fd343e1ee83009a1b1d9444d4d0b85720aec00b4d0980a2259c17982fb0576031a683c3dd175d33ee67d8a269a0b26ac4b18083016602e45c94d0390be218c5198a1f0e3233ea680c5c11416118c5074cff908619ac3ae86ff0d2923be4ae88ee91ff23fc0364cfd88f2162267dc0930122015402987cb11861e7c40b4cf9854e0c0267bc8890f6633d61f28bd2981702ec6054cf390ae21c2678c1ed0d8933be19d82a9071e2e12676c8fd009d33ae40b8a2699d30e3444e4ce787322272672c55319c702ec2ba4ce190e621543858a3319bf233c51348ed868e21ba475c8ed11d53376240858499b70e8c44e4cd981760b6a66bc75f11312ec65d88a0a99ab118c34a4c058aba30124aac06d0f8224444a4895499a70f7c4594cd18eca1a5249dc95b12750f4e223850708e90f461e9805d07a10f2605380ee878f0f241e34ccf8a1e14343584ccd84061b8a665c55d0c2d33263e782030dc1326e24c8c9a998f14442374cc58abe125c66186df0b461f3c3e680ed0101330e00a84970dbe1b8c3e782089983171c2de8ad8997f144423a4cb5996a32fc52e870315b932fe387870114c932be65789b514d6297404086f50fbe299a657ccbf0e1e1bf44f18caf165132fe4e48ae301021bdc3ef8ade996b32d458f4cbd8dd2009c01489810dfa1c2465dc995132232e633e86b4996f0cf401e8102996b2b8c3848a6a8c1f18443074cb3878a0bd2658c48f0dbd32be3ef8080995b0d144394cab868a21b2654c71b0dc1329e4c185a9108a3032652c83d0631328e37c886a994322344584c9f8c5e327624685a099371f3436f4c998eb61ac264bc84710d93256374886c99271e8c4564c918b4a21ca647c20506353236328811e9917216c4364c8990b221b2643c71110e532160f682fe99071c1c4364c8187ca22ba63fc1ed0dc131f6386886c98f71a1436f4c798f52318a63bc5c510fd31d61f282fe98e721846364c7189021b1a637c35b10fd31b61f288b098d7063c08f493780da0fd44878953126d31a62a0851698cf186c632c3df1161318e24086c298c30d0460c4c5f90aa21ba28ec51b0a39317624884d298b70adc1d782f29297216c4374913929623de03688f7122531661548bf297c321345f04c5790761d4a62ac3db1161314e09c85f4985315746144c51888a1272621c85d1885313e1a7887e989b0eec4544c4b82720e2a624c78f00c5311e37d886c988b21544584c438f7a22b2620c85510d930fe42e8c3d8f5222b261dc3a3085130e614a842a986f100c5fc4c358f521a7633486c28d331a6440e869c98270fdc6094c33857a10341c24c31852a0892617c4910dbd30b614180808a3b14744564c2b8c3222b2614c6270b39309e3d488ae984b12442d046cb8f661b2a611c2af05fd308630c88b0983f216c60d4c1d8316107a2bdc8b10a4222ba2b9c573103e15ea60dc84110dd24664ae89189833211c4374c178f5e22b260ac3bb0709304e15e8318982321644374c0f8c3622c2606c021003a302e2a9857698130ad41a78318980f0e4c44e4c058c72300e27585f498031e540314bff892e168a5fec3fd170d2fee30c859c97f30ad41a5831897ef18f42d14bf589da17d21e3c3c700c52fce00f801d05b92fc631d85a297df11fc361492b92b224aa170c85305b90b5e16b882105c12fb623c858497d721144384be98aaa15da5f3c2b5069e0c6a5f2c4910e3a170437188390b3d2f8e423887097c30aa41cc82d897bf213c231869a97bb19a434b4bdb8d6a1acc289879100c52f6635a86b30a2611ba5e8c53117a12f5e11e875897ab21144354bd390aa22ba5e8c28701012f3e344801696f721345bd4bcd846e0e2a5e5c50b0be52f260fa86c4978f20f41bb85ee978b1a2441f4bc38d0620fa5e0c75d0d292efe0fb81f916e32dc40014bbd814e20fa5ddc4110c8a22fa5dcc0b105b92ede1c2818b0bdd2ed609c85ee97670fec1c24bb188c61c0434a4baf81a20c025d6c1f505fd2eae068858697530cbc5b24ba78d0a20fa5d2c4630b4e15c25d1c1e50d6d2e4600181d717212e862b28563002d183e3078062973f0efc5c54b9d8ea61d64132850b00c5242e14181c691ff242c478c04f11e223fa5cdc7a50d8923ae475800297331a2c2768756972f1a2c3468016972b02f45c9c0031723013c475895b11f92e3e37f8696971b16944354b8b8f161e240314b8989d618fc2f54b87856e0ebc1c24b85908e0b625c1c6f310d52e064308b7f87d622ba5bec76b16f70e8c44d4b798922166a5bbc8630d852dd62438b7389ce115a5b8c06d11de25744854b6f921601b25b5c12316d52db6197886c96d702c40574b698896111c3a8487590b621ac43786f3065e2b3a439c875103221ca5b3c0e50b3d2d963798b6390ae21b25b0c8430dfe21b25afc84510dd2d765ae8acb159e1bcc435884515852d765ae8aa1065e21cc437884516a52d765ae832f153a1bcc435884515292d76439886f0de621145784b5b95061bcc5434b5986762a425abcb5115222d561a28a5696a72bc43798af496a30ccc1978a5a969f2a4c2d68a96969b2d2c548833b14e52d2e194832f14ed2d265a38b2116561bac59c4b47968e2c6c3798b1e968f1bb437f8b28968b21ac421884515dd) (ReplayFast.packedGroup 6 0x157432485f70b7a16742cd88cb11ca03ac6ac8a33140e28bc4b389ad1c5227ec1a782b505ee21fc41f8bcf172e114435181bb0d1d38a64408d9e9c4319a43788d849bcb36a450d4c1f942637a46f28c1e9c3f1c444fb4de59a86283c70f8a3310aa3794513855d0c921954473859d140e03947104e259082317a60fc9ff145e350c2ae86491c52389450786550b36124450585b3183d38964ff8e291c3e28cc6f28a271c4a0f947134e299bca289c1978e2791ce281a712ce25019e27fc5178d430aba19242ce85a5183d389670f8a331c4a281c42a89ff065e0c1450f81f513ed38966f288e7144d388e6888a1e9c4323b44f94e1f9bca337a683c013014a341a70ec9f301ca27fa70dc889115d38663a783889c2f1d3c1c54e158f521e9c50f86851445384e055813a9c231e943614dbd8f0636f26f2c6551bc9383e33e8e0a9c1b004c24b80ef0b45382e15a883e9c1319a4701c76b19a937966a1855d0c9237946f48a2f1082380c2ce80e513e6382450f8857141e16dc4354e099c0619246a1855d0b3a03944f9859b1bca124450585b91aa221ca703c86b1c0b16cc5074d0b92ce26b4685883e9c0737a45178de513fe216c420886d1c030ccc4fb4de98c16350a6f2c70b1afa282a6a1c64900a2015450b8655141e185c46d88c511ae237c45388a3144e28cc5158a07111621546f48a131a8622bc03980550f52358450f84ef08a637926ffc295085937f6375885d186935863d18d609bf70f941804df98f4622ba6fbc3db062d37d615b8df38cfe20fa6f8c7150dc137be2dc88729bdb216442f8a2b1bd7232c5194d8387b60f941ef8d829afb024c04686e90de635f42694de98b52379e6e88bd49a870f6c6a14de5892e166a6a1c06f00a20f941ef89ff14060af41c2813d1a8602942ce4de390ba34ca6f0c2b7107d377e38585b317a9377615d883e9bb70f7c4574d3b909e34ea2b3c011002a159a6ecc9f30e161724505490d921a01b26ebc4810b113756385886a9947328c50f4dd38e261ac26e8c70d13ed373e4228a0e9b9b1ecc4564dcb87d622c26e4c8430d2d371e1ed83009b7336e450f4dc5802604e46834dc3899a282a6e0c7c5117d36fe4208cd79106335a6dec83d09da2e641c085f49b771ac436884569b7319f450d4db7910622726dac76b143536ce442889c9b631dac4504ce7910e339a6d7c32f183d301e4438c069b5b16c46084dab807a08826d4c76b1131369e513807300e21d6c3b5875f1436288c38a867f1b4b1fac3a84da3856e0e126d0cc3d143d367e1d18d9d909a22726cdc08f011a03946ccc355023d365e3d28d958ce21b0a6c9c3db05fd364615382d89b1f07d410e4d8d857a0e0a6c5cd57107d362642881d517b9361e22c84cc9b0b075434d474b8e960e2a6c1ca0313fe0af41c24d33911234ca6c0c7150fd535fe3ad86949afb124450f4d7b89221c742e084d29af3170443f4d7781760b726bac2a7106d35ce4278d7183aa0b626b7c295084d35b663989fe9ad7118c34c4d6983aa1a626b3c669106d35960728d6386a2047a6aec8451ab935863d487a7143e288c6afc6850ea135762db88709ab702c42bc48ed908a16dc4764d5980a2259c07280eb018d33764318cdc9aaf0044009868e9aab218c2a98cdc979f26b44b38687179d354e047808d06420d1c08f89f29aa30d244fb4d4f9a22286a6a6c1d505b9352e2d3893a9a93075416b4bab90ce2eaa6a3c1f51a8b0a541114ce58b5633926a1c06f00a23506056813c9a7f01bc4d680a901e133964298ce49a7b0a543fa4d3b88c615c269cc7a3102d34de3b286969a5711ec511866b0d2e1d746958a269a6b154c2b84d338f4e22b2698c565027534be3358d2d8eba1a5a695c47b144619ac34b8a230eca23545174d2988b215da49dc5530ae923f602784d9127623f2693c6ff10e534961578d238aa620da68ec2050dcd342610286e2971f210c5c74d0789e217d2682c68f107d340e2408cfb8f661b0a23dca23039233ec515847b1a06281c68489f703aa27ec68382b705ee0bcc05883bb0b7a28bc50988831a3a27cc1a18d05019e03444ff831907b6103451988af0f4e34864708a269a3b21242d285cd141e34845054d0793ee07544fd8a070b4a280c68e80b10b7a284c68389f30b9a283c505884f1a43154c23185769a0f281c4fb8a031a3a02c42de8a13039201c4037805300a20d0c6828d07019e034417989ff07aa0c64460841c9a3b0724047808d05ee0a9415a89ff06560f7418080cf022e27cc6838d1e9a1333ec43d8a2a9a0b169407f803d0b05340e67d88e514553406157830088f733ec51581c91446347423d8a071a0227ec0ea89f69a03206433583591a06284c2e28d011a120f146688a2e9a07217c4668a3288f7347467d8a2b1a06289c4fb847b0b07171c5054539869e0ad4179447b83a607342d285bd0b96284c50789f308c600f425684b108f6160c29c8d05068603fa681ccfb14561a446818d1f8b7a284a68eccfb14561a4468d8a271a06284c2e08a0b0e1227da68dc70313ed344642188570dda21aa67dc5a51a22281c67d88431a32345c4384d198e0e27da67dc69110aa215c5198a1f1a2e21cc37486ff19f5345e1a289f69a271ecc3624d119a26284c4fb81d50e0e34444fd885510b628cc4ff8c3701ca27cc68ac34910e5)) (q (ReplayFast.packedGroup 6 0x253433d406d922201b2481c90f00d9013e483804e9203240402748f59206013a001c8f5000523ce479800297af1a345eb4ee390ca1b22732c6ef1cc936ee3438dba998b003c6624cc3801e330a5dfc02f177d39f601c8e7c9cff20a473f4d8b8156362a683c5651a0d382637a8e089abb0d046ae4e0d801e38326e2c5651b892df64248b7c816f213405b4e8590c23a1274ac67f1dc53a064338e8099a722346694d0d90923432365c6710d953a1e3758e949cf700e473d4e6d857e3a1a6c4c3511cd9339e4268ce6982b0adc60a4ccd8de23622664c689199114ee3448ccc81b300b406c4197810e065a0cac0870329076600f81d883b7007c0ed41fd805e07f20fdc02f03f507fe01781fe807f022c29d401b803600fa29ec08b0a793c664408b7a9e2f22045e94d798e4635e278ac35918b5366e2e28d9a98a300e46284cc78052331a65fc029197d0f2601a83c8894700e4251449b8072126a24fc039093d128601c84a0893b00e424e4473805211ca021c0330085153e049854e8193009406440c7804a031a065c02501950a7e048829e853b024414e42a181220a82151c091054506b604781ac808300cc0204bd180722f42077c03501dd03c601a80f081eb00d407a40f3806a03ca107c037041d082601b820881ef00d407b446f805211ba066c025019907ae01381ea841b00dc106420b806e082a23ac02908e911c6014847088ef00a423b41e7804e079a0f4c02703d1079601381e49d7b009475e4e458a0e39121e9c02907a53c4e182830103da20d467e86e49e2319fc3c286b29e1f01841ec4f0d96ca2bc2785c4eb0bd53c2637f886a9e0f13ac3ab4f0587b622ba781c4990dcd3c06240861b0ab638da77fc4eb0ea13bf64238b649df70f6c77a4ef989d61a143eb87509def13ac29a4ef5910222ba779c6190cc93bc62dd859a9ddf07b423c86e29ddb1d043594eeb8c3622b2774c61b15d93b9e11682889dcb11a422b4ee38f0a1d4428386b09dc306141c24edf8efe1e040314edd846a0e0a76dc4990a692426484806c9db3137c3a84ed784b2090276ac5110d6d36562408d949da7141c35b40b7816e0eac16d415182a20b6a482c04f12922412768c61b1d9f156c2c24ecd907a0e12765c8831d931d7c44d4eb7854e219c0688eb69d8f11e42cd4ec58ed61fca761c38d1d3d3b06440889a91df23bc0014c5798ae0e0a75fc23b07053af604f815701953aee0df81bd07053ae641d867f0d0609041c14eb7864e0c0a75ac7a915e13ace1c6889a9d6309f41c54eaf90ca07dc33a86c49d5b08f41c14b8583922e12755c4690d613aa6244859a9d4f18ec45f4ea5865221b2751c55d107d3a862d6886a9d3f1dac44d4e9d8c5e166a74dc4e908ad3a662ad8aec9d2f11b43584c4987160e0c0ac8b9c8f331e4462447978f2e01843cc4d8b815a362a74ac66910ba1ea43624e938e0634f2748cb81115e3a3e1ef8a909d1b3a34430886716153a3654b885f154d3a2e42c885b152d3a26597885f16013a1e102831e8837017c02e879a8833106c03d84189d0b0fcc741c623116134263448d089d0303442d785889cff20bc4574d41857a20fc1c183890816350273ec49b0a4a14c440b4e7b88162f4273cc281048139de411886e9ceb184c30a80629ce7017c03083ce9ce3062c20e4e6f85ee0bcc0b080c69cdb100407083189cd7219433888369cd32adc1c98acc97b32f64733c0290d6939963348cd49cc719c43624e6187ba0bfa72fc1c9044139764328bac9cb700f42564e5990ca1b0a616c0371859395e43288369cab1c7c35c4e5385520a9c5474e5190a621445774e4f830e168a726c5ef0be2114c2784e4b8cd219ac5934e4983aa1a5a484c95b1211391e15488369c8b111c2784d199a320b8c5158b971c8721645078e418b522f5268cca1b05c634645154917908621aa06bc06d01ae243c4a989169c7f0aa416c4e3d819e162271dc40d063d38de43185849c5f07d436442e39a86182c1714e2b854e2eba6f2c8831c55370e44088989b4f0a543fe4c358126023423c84811b852e96375869485c728bc507884b172e0b8c2be8093011a26b403985f70caa232c47288e11466281c5138881174a282c6f2872309aa134c23484a2974b0b8c50f8a33144e22044258b970aa6218c6a185f70902169c37a8c35143615c466b88991b3e301c22c8a230eb627ec501867f0d62369c15b85dd107d0b8e5d28e2f0d0a350c049808d12ce01542fb860b145e283c42588cb1466220471b8a0b0b8e134c26a848b05c611d271bcb970c9238bc6a188cb1466182c5178881141e212c5d286850afa01c402989ad00e617dc2528e370f86289c71c8a1b0caa0b8e472887f140e259c4d688991b3e1d6c4fd82e30d6538e64258da89c6f1a1436f849b002a158c27687590bea08fc71ac381107d2e965cb85f70e2a1c7450d8a0b1bd228bc4248a0f0aa62e92719c84f19a938be4708e2e9c630af441f4e2f941e288c6f48a2f144e1d7c44185f71743212c44c42e385c607845d0883e9c5b1e9439a4d1f911a2e0260fc6e90d852e5e6a1860b172e307c68f8a2a9c571d9444c4d0b8e9e17d25cbc6491426307c5158d430aba166c5cb89ff145e17dc47088cb11ca28cc503888110c20f946cf89fb115e289c2ae87a91c2a287c24b8d0a972f284c60f8a2b1a86) (ReplayFast.packedGroup 6 0x1c4c33e878d0d65418e599866b164141860678300a0bf0afc82ec68d107d416e0c285f2a0b30b0415f84ed1359415e10386e6a0ab0cfc63e505384020c5a0a8c2a902a1414638b8c2e994b03946528fcc872f1e0c4544151872e0542827c7830d6d4136527904b8aba3f32824c3ef07da2dba4edc77713b5411e1578fb2a08b1574809504393f6002c007800d12b141062fd8ce68a0719a4378869a82e305c404c414785520e64673889b0a060e5481f814706d502de154839919ce226c2818395016e40fe30388f5128940f6006893ca07700344b350398ed62f7281bc67f0d6d38fe3d98b2a9237039408e41259c7e0e540e58b9281330aa41ca82db11ea026448d812482e705cc1b550358af6242467386030c0a0e5467650338aba17147e650318ee60a4614887f4a05f1884621502d950e1ea4541502b950a1e9c54341038172040a814c67d0d65409e23184aca04b1c6c61750238cde19b4477502188b21ad280fc67f0d65407633e8faf092e2f6280dc1bd047d2fee18088b1019e2fea80cc5531615405e56a83dd154d405615f82c112c1404e072900ea023157480682050b4618e47fa500f8b8612442cf500d840a12647fa500b810a0224112500993fe27cc6cd8a12a00f1ea4565500595923f5c38f87a9159d400e58f87a71639400656687a7159d3ffe0f68d12872b0e540e88e3e9ffb155c33b88369ff71a3411987529ff30aa41cb8ff7817a0b6a7fac00f001600da48cc919122208ac1b6809902493fbe33e877b1fdd3fce33f87870d6d3fc633e8fef8e261aca7f6cd33144d3fae0ea8e3e9fd334cc59c4fe798ca2b0a7f2c52b1c893f8e22c85789fc31f0c36f4fdf8f4e347a7eec7a91a3d3f6e154833d1aed3f663848bde9faf2b2438a8aca9fab039408d4fd39f3a21b250eca1d13b223fa7e8c71115b93f3e19f886c9f9b03942ce4fcb8e2221b2677c1c919dd3f2635a86b104c607927e3ca6d1f6a2ce27e2c3511f87039418c41ff844a088c0d881fe9f8307d46894fbf954e279c56a4fbd88b2072465c4fbb841200540da8bd89f73154c2c24fb7967630f45964fb5852a0cdc2134fb387d60c027d8c53109353ebe33e87150dbd3eb633e86b09f570fbc1f688fe942f1464484492f942e003c005800d125d3ea657d885f15d53e9e592885f15fd3e9615f820a9f4711942b84fa196061f545804f9f9f3e0d1419d8a549f3f296c19f8a769f3b3e74199833f14e53e7652a832914ad3e6e19f886e9f333e5c7474d0d871e34327cbc88d11162ac27abc88d1d1f3a3c7ab4f95845e1d527c9c6430c8a003a7c8cf6f08a2167a7c7c3dd0726109a7c6c23d18913e2e7c58a57069228e27c5c335066628d27c4ca9f0eca2a6a7c3c86b10aa216c5534f85964a3e0e3838a709f030a0414281c69eff080c3734f7d964226f45994f7b847a3b7c3a94f799dbe1d427bbc07f0a561d644f5823e9eeb1c6c36f4f73910e220c55b4f719d1621aa7b7c039006a167a7b6c18901e93dae29784a29ed322144418b109a2719c442e8d129ecf3d5c7478dcb10ba2a727b2c3df07d62a42747c8b11b963a3a7adcf5b1ec72cdc3b28b249ec3372c5508d33153d3d7e59b8b3d1c5a2cba7aec18502753d6e59b8f5316493d667258cd09eaf2aa46398a8e9eab25744a48f538cd61a5279acf3516621d9458f4e67804e399a6e5c8611b953d46013802505ed3d3e3468f4d857220fa7a5c80310161d427a4c88711022afa7a3c18901e13d160c480f69e871a1c36f4f418e061c345904f3f857220fc0dd82f29e7b0bd417d82b903cd3cee04680429e733cdc52b832d14693cde1a1832b14713cd63af876b16393cce52280d115313cc6345868d002d3cbe07583189e5b22144438ab09e571b8437384bf0e613ca602f813a9e4f009c01282fa9e4b00e401b86e69e471d444f587a09e432a8c4b381bd062d3c7e35b89e3836e278a644c70d19113c7651b835514e53c6e0ea8be09ccb2a6c1aa8a469c1b0bdc17a826103cd382638e887e9a1b0aa419b8d70998b0f741958426998713b422b49ef8e4621fa4f5c75104b21d624f3c86513bd278e12a81e493bf0abc1ee832b1759276e0e98bdc93af213c73249d38d0e33124e8c6871985273637988729393212c70449c58abe38324e0c5a71aa926f64418d0c8d97217436549b99082310200bc99d002d26d64c489c4936326144e049ad92fe26f24d2c977137126364d289b492cf26844d84961935226b24aec99912b9256e4c0895a92b325cc4ac495392d6254a4a6c995129925264c88948927b25bc49e493992f624e2497c98d125d02064b380809253259c4944033804600ca021c02300850106011804080370214015801a81032584040400f801e0202006c00d0101002e0058080802f278c00b49c593a2005a4e0c9cd002d26f64e28016937326f400b49b593d6005a4d8c9e7002d26b64f7801692bb277c00b495b9392005a4acc9b9002d254e4d88016929b276c00b494993ae005a49ec9b5002d24e64e08016925f274c00b4929935a005a03bc077002d01d603a8016807300e400b4037806e005a019c033002d01e603c8016806b00d400b404f9272013a036c94900d9000e4a480029207254c48148f592a623d2479c95911e5249e4ac8926924b257449e491192ba24ba487c95d1249241e4ad89288cf7))) (q (q (ReplayFast.packedGroup 6 0x1c2c7508a6080873f1c154804302e204940cb80990b9616f405b8969067a2fca05bc2a9073208ac05b833d135e29045218395028f188c4a240b785520e6411580b707320aa484589af1486188c48c409987320aa404c83372112413404c8337064a181c19e90550c32223467390a91ff2180c30288f1028e05ce3118621218d051e0e588e5158e42f45624099929e051c6738605111a316430183990bf60aa40b9809906d505ce4468172828f31640a3894f91ca42fc50245d58dee1ea486243958c42422c52140b785520e64115888d14822bac30d80b6832f05c409281970732223444d876b07be41343038fd50c320e644468ce7113641242fb85fb0ebe188447283df15923d945668ac7158a19fc2ae883f20b217aa0cbc3df20a905461cc888d19ce226c854877102a2065a0e5c8e51479065e81f861d1f550496512899b13c22bd40928337032d04961cc888d19ce226c3018605072a24144a781251e361de2092c88d05523ff416d80b50249051e1cc888d19ce17540a34171911a072c2e5903511620aa41cc822b02e20cf44d78969215e29020b8c2a9073208ac5f98170a0ab2394561422b93e2422c5064171911a0e6444d87712152339c0a8822b19ce17ec0b8422b911a272c4c1822aa06b0e6415490da8397223445881cb111a0e6444d876b206a41ec4468c3d064221fc4728fd6a06b41ec81a904d91ca281281ac88d0732226c3b88ce7215241ec7ea860702a208aa7eac8e512f9181e47289c282e30e64673888d113642a43af81510ee20fb40b841cb911a22c41ef819791ca2b3a021cfc703963f5482a899f13ca28a402181970c0e0cf452785bf160e2bdc3118621128b223467390a90c0a180c4a24197a0aa065c7fc4607a0aa065c51489e5133e0e6444682a9028e422c48c8a4f0c4616fc5834197945227944cf839905522bdc824862121c9010e7ea9055145618643038321067a0c9484e8a4f154640d430d8b07032e32947e680e5008610041ff85610abe16844b3848d001940d67ea9055064a2a8c19e8a4f0c322c548258b070c46188451489e5133e0e644468ce7113642a43b88af70c0a251647890c68c0f181c4a28ff98732223484849459faa415451489e5133e0e6444682a9028e05cc48cc88d218640d2303cfd520aa181c19e8a4f145227944cf888d19ce42a448c83eb154628a44f2899f0c322bdc7fc862120962c1a303c6071fa9246658a861d1231181e82a839507d62a8c51489e5133e18641cc888d0552339c44d81510ee223d47d589450c3a18843038b15160e422c8264fd596722bd4673833f05520e6416d856d1f35072e7e3888d216e3f542d281cb21c543968458b070b7e293a871cf9b1671438674f8b209fab3f1c7ea888d039722c40e5833f145227944cf8af7215f223445687af2093223467390a91ff318143018faa923317fc3008faa8397223445881cb18fa410457b41cb923242bc0e5491998fa27920e5c88d115a1ebc69983ed07de2f840e5839505520e6416d904918fa2bdc7fc8918a15f31f45144fd5967242bc5828af5067e0e6444682a905b6422c0588a4d03563f546e58aa09fab0d447ea50df867e435638889b89f8f3f1c86a88d714dd437619c8cd8a1b729348458af4a1b312dc2228470a18f223486349139226189272cc6710f66396286acfc721aa235c59d907b15a5435e2268529093543564728fc6a1a307546974fc7911a0aa47e38a6f14da29ac8688a5b1f3e0f7c1c788af0f461e9c3d48a6914ce1a145b08a650f06434e3a9822706d143467e388df14dd433e319862f1fe9433622c90cb816215da864cd3314d1431e5b790492155431604580890ff5430e44683ed215530063c98c00a183402c0ea8a18832f0cf41928a4f1aca2a8a0b5c16b032d35960d585bf1ac933ee3388cfaa15f2bd42d48f9aa0a3013c4a14bc18cd62f027f5c67d20a13f1e7f590af1f8d42f62ae8fcd15213f2e2fc85709f8f3f2c84e8c7d15a20f7c7e34fcba13a2ce47e58ae2a16f427485e90b7217f0f7c85c50bd911a319456750bb89ca153a7f5d0af11d23fac84ec33f066e2b427f5cfeb2176223445787a30f4e1ea463e8ad116662cac686909d164142ee1ef905515a142e61c78d6ea16f31f45684feb96720cfc4368b39067e2b3c1c78feb163e0f7c44686e90df62ca47cd867d21662c1485acdf9185d42ce2d48af4a16302ec2bb4b798b762de27e3cad1071e3f1a857c8df167e415459d50ad8e3221fa855c7b1115d414e15f9052a1530e6c853c773113542968418a76a147170c7e650a183ea308a84fc67503e21b1284ec6850f061c5c8378752a137111c2838470a1333e7c4365097890212aa76ac67f1daa19fc35b86b310061c845b4846ea12b15542b850938cfa1cba848cce70bab0aa42ea836aa11f0e64154908a926317344f74171920a24c41cc82a902e1423635986b70e4611ba845c33d19b108ae60b8faa82e32f840b8822aa113007400f82dea10f1ba443f422b86da072c11550858e2a21fa841c3df1941420638e8c2ea0ff039c18c4e098b9a38226ccc0e50b8a366283ec5c116f131ae0678c6aa0f70f7c7dac38f1f6941e67ae85f2a0ef14a4278505ba0b617aa83ac77b0d6141ce35b907193c61d5a837c9e30d6541b605e893aa0d7199c36250698aca419e160883ea0cb) (ReplayFast.packedGroup 6 0x264435a86e922af2614422886ca2a7194408c51518b7e1672733c009000e00147d989671082216c733514f8012001c002914d002e20ec87ec029004e43f2733c009000e00148a680171f66259c41d8c4116c2399a8a6c009000e00148a688db13194536473897f221a233c4d49153229a002400380051f66259c43789b90dd245444c2854d229d44360048007000a3ecc4b3833b065e44328aac23b0ea5454e0048007000a3ecc4b38855119e26a207dc18f019e009401185a501f604644b54ddb911a376a8a8c009000e00147d989670052008c2d284d5130a453e2d98980a29b002400380051f66259c41d8029004e2104421898d13221e3435b514b908e20da8a4c7c32049399e3748e671321451e0048007000a3ecc4b3883b0dd2399c4c891458e0e25ba8a1cfb312ce450619f896ea27f211c641511f831606141c35101831e10a24a5c32f12953ece88f8973056e3ecc793910100b2015c46a88e307a944060048007000a44040048007000a005c4b7911f12e60ad44bb8fb31e4e0adc4bd913d87ba0e3489bc32b1add3ece7d985bd226d44ee36f86e30f9e082289cc2951f1d44de88f8973056a25dc15b897b06b225fc1ee83211f660a9441e8009000e001446588d7135226344408bfb90c22fea88fc009000e001488f913591ae2632899c66d0cde23aa170c1d505c144c60fa88650d8944be14a821ca23f447c8958990a25b22046d4512b8012001c00288e5119623844bf89a9002e22045be511fa23e1ba441d8009000e016c0028027211a1c5438f875b129a24f400b88e5119625fc4d49129852a449e3d487f492370094011891aa237446c00b5119a232254a88fcfb3223e0c84891c5bd10fd447e41d8e6713223ecc4c28853054a00240038005223e02ec4b585c510fe0d744bf893d1ae30e8c6b8511f930a214c1528009000e001416d83a3220323944d64fb3854a0024003800511ae263488f898510963ecc4ac910112a6449c4c880bb0012001c0029122a24f001c00280091f6625644c2910112a6262446b898d1096154c152883b0052009c35a87230e2a26044a6893d0902422c1cc8939057a3a044bb512590ee1992891cd4d12794406003800500123ecc4ac88d7131a44041ae897f074624f44c2884b223e20ec4708879002e399c4c8876b222144062e58007000a00247d9895911ae26344c2884b1312009401188cb0242047447089a90342217c07b82bd013225ea7d9c8d7004a008c7d9896b0b9644041ad83949f67262415a897710ce0adc4bd911f054a03444658fb31351448614a8cc4a23f235c02c80570642447c4b982b71e4e23941ea511f86420094011911912d6172c09081ab223b25fc19b896ea237129c4a65119867a25ba88bc0bb222b214c16d50f3890219c487951138aa616ac5d5511183aa1c0c824510f911631ca886c9a5056a25ca885c6e10dce1c7424d5109919a26b2883c6ef220b19a45bbc48116ed440e3b58016a203016402b82b706b60f5479350ff88ca117c5c950fd8eb61dac35b8990a1f7001c00283c5076a0b1a87cc32d21ef219c5d750f590820d2460850f38f4a2dda878c7870f0a018a877c1f50ce60c0c06988f2a1db120474050eb889e149425150e9890612145b850e787960f3403146c78dfa1b1a872c38b0706431e13090c6a1c7154c2d590b0a1bf153426950db888a128a868c3a305b1431e0ac83d8a17f333459250bd870a095c1c550b782f61992857cda3071209fc76b509190920e8c19b81d52091423e3818f52a1132144868506f874e064c2165059860225a41f18908a0931a5c822c83305b141062068382a06b19bc15588369723073c5c84df783da37da7f0c6851fc13fe642483a90eee226a253c6690dd621743d484a70d853f561a7831692db00c44b644a791021ea442e88ad0a3e129c01888af1faa05e437586690ed6212486287f31212250434a851f09f600fa4b6c8f112d9129e3d486eb0cd21dac42487f3094e1a527eac2711d0d3f1e429839905b53a861ab8c5a996f190c62cc7df117d2fce0c080ee97371a1c344895c92db147c0bc8b6e92d30c041388302929f19c45cd49458d561ab428b4919801a003c01a4395835604820e5c61d188505ce2dc8ad6816f072c1ef8099072a02dc4738ad0816f02dc1ef809902e6437c4738ac082e702dc1ef81731eca28f4820833f158e26e460d86fb0b522b2c8228ac4872b072c84780b684571f0c37041cb87be2b0c0b9c8e7013105462da8cb6828f187445641258c362bfa05bc09907be236c4738ad2813322347e3804313ea25b44d98a6b016e049452f809914da16f4458857b028e298204cc5a518c2306c51a8f9f01323e72092c88d024a29b445787a30f4e1ea45348a670d0a0e64446889b0eb61dac53287530e2a41ba092ca5f194218644d9896d13ea0e6444682a919ce42a47fc86030c0a298c47881251f3a0d0451a904b02e62982092c2db0ada21ba05bc3df14b623941ef8a5b07d6295c5358a6d016e049430c83eb14ae0f6c53589b312da27d40a88321068228d46528a610c42412452f41978dfe29920a8c1510c320fac52b89b312da27d467390490bf618845318a61209628d40b8c5b718c105464d9896d13ea0542092c5a510de0d0451a80998b92026205bca6b14be26cc4fa896d215d026679d8a5d1aca)) (q (ReplayFast.packedGroup 6 0x451c8a78872a33b07b418f51578012001c002893d228e450c42b9156a337221c44d519984160c7a8cbc5a91361451e7338321067e451a8cac1a30cc9463e20189a8a2b345644a950fd84e243f28c1c1b303620b6287ec26b084d413e33f904e9e27116c5c949778012001c00290fc81f7219c7894081810225dc42d89a110c2460a040c005000e0024040897312ee03ec1578939232e2634410882f1cce009401382f9071a463c00b90fd1135463e8c788e11341463e8ca918ea32f399c012802712670eec17c40fb81f600140048007232a24cc8c78966a1fb1d7c3b590fd12ba19fc4c8493392ee24cc4bf83e5230503ee07d9195810225cc73383211ea1463e0048007000a463c8c9c8451361463e436896f0e0e450c4c84db3909608662fd8db281f703ec8c789a081f725dc18082ff010225cc499897f1cce009401382f9071a10a421380fb043221ca8c8c5550bf615d28c7c08112e624cc4bf8e67004a00240038005004e0be41c6893d084e0a54470899c990b0a9c1918c84a31b12040fa87a91dc546061cf81d105b145d62078382a2cb0e7c16c824b084d418615383231a1d261611d838a91eb147c361408180b2015c164893311ea0f648c689a9000a00240038985136a18c48ba896b230202044bb906110b64592040c93312fe25dc73380590012001c00283db07ba24e41c18081117d46062df8025004606840718118a0c325dc153893312fe0c8c0028007001223d44c6917512d626144da9061074616fc012802323014636499897f000a001c00488f5131a0e8c8ba896b130a26d42df8977054e0c8c012802310c20f9418080cf230123d6499897f12ee23144d48861229a214c0028009000e0c8c46b88db11ea259a8c5c5b310dd462613e8752a30f08ec3ac5185854e0c8c8304ff7850e107a4c2c9851fee460e46589a8a2fb08ec207838a9fef0024003800522ea25ac4c285cb12660b2402c80571fee26341ec917512d625dc499897f07ca0e8c1918025004645f48c0d101023145ee2fd8e289fef235c4c24cbb8746109a4c2c98512ee219c8ba896b126625fc1918009000e00144b385a922f6172465d8be28743214c1d08ff69977260401480270dd21c1437c8cba843308644b7517b859224cc8ba896b0afa0d848bd4081850202043ed8240a2ff1e9c70d517d92ee219c2be82a7126625fc1918e670012001c00280cf01ee0604180818707ba0e1449c517b804a008c002811d024205f407b5179916215ec4895175800a001c004893312fe25dc8ba896710b623b44c251778746213466c5175930a24cc4bf8005000e002446b898d074621344bb82a7064633628b9c0bb05c1446e38e911a926724cc8b8c8e513413ade0fa8eb6a2b7172c8ad4c61909a226a499cc611cce0094013893312e60ebc17c516384121b82886c2090dcd24ce4bb8933135200240038005127a44344c888df22c626323dcc7b9121145be28e803ea2c70ca44dc91438052009c37486fb22c544363838329108e2184436417790c20fcc18081771161429e13e8240997b0ea48534c6192ee24cc4bd914322de31844b589a90012001c0028967131a06ac0038005001245444ac832907d60abc430802500460c04067910d0232169449e8cbd17c531860048007000a26c40028007001226348a88009000e00144b38959135216dc4308c60a2df00140038009228623644c6516b87d60abc87b515b86ba0e528a6c009000e00144d8514392f624cc4bb916b12e645348a189a0a29b25dc499916b12e626a48a6884110c2456c437516d8c0622628adce67004a00240038005004e0bdc1ab915b130945ae4d482af0012001c002884d073245ac472896722da0b6c6738009000e00142b689b0a2db2134430886e872b00940118394a2d700940118321064e0ca44b589a122d3172c1ca516785ee10be21782f891eb23d400b4933926625da8b2c8cb134124ce00380050012459c4ac88c7119a23444c68967002e213442d914d11eb459443643ad91ea24cc1d651679cce009401382f708720be28b2c6e90052009c37f86f31975458e65c8994a2c319042f550898e0642228afc0bb1f8d450e7338025004e450a8aec84110d9456e2db8952a2a721941998c7ca2a3399c0128027078a0be28a7c5b31309453673383210652451e7a88972a2870d6417b50fb875e0e0a7d9c27b053d399e0028009000e399c4d29143130a002400380051f66259c01280230b4a456c2d4896b136a03948a990faa287002400380051f66259c73389a5228e450c4394e678012001c0028fb312ce216c733914ca21b009401181ab0b9204620a7c8451275052e215814b084d053627d84fd1a6905260a78429029a052449d414f82a6053c49d50fb907a4542793c375047d399e17e8e670012001c0028fb312ce0c848868329135a25cc87d8f269ccf002400380051f66259c4c68e6712720adc15e895912ee216c194914c982f188460b4e67a2ba221c8a78009000e00147d989671082226c1cc839312e626b415a89771cce234c4d4515d800e0024002915d228626928aec0070012001488689ad06423ecc4b38841228e0094011885b066a21ac4b585a50729456e0048007000a3ecc4b391598b6e26c28a1c007000a002415a914312b145360048007000a453400b8fb312ce20ec014802716c2) (q (ReplayFast.packedGroup 6 0x1d442988456a3c30fdc8ef8157170d477e1a582f4a3bb0adc15a8a9123b70e4c54751d987760adc1c151d7951e2afc7e08ab6a3ab0c6c02d8318a3a7217470d51d182c6331c8e7c013018d473611e8756a38b0bdc17981612389472e15b82f323930edc1dc8062a38f0ae434182f705e61acc35a81610a264716132806292171a3439f8263121631228e1c2c3058a26928e0c40f0fba22fa8dfc3890bce1d5a136c26d215546f644c889d0ee20e7467651bb86b601028dcc843191146de2d78cdca36b1d7466a51b38d061ada8d8c5650ac626928d7c51502ca018a8acc15502794536822869a93b721244ed514193fe0034005800f134944ae34086831349254637086df0916081401c4779809e25443bc4f4781523d1a88ec9f3001a003c0058952a2330a9c19182fea1e320f418b831b030e03c2875c4d521d61342873c0a30191411640e9044a19f131c663501185ee028c733500d852623fa002c00521cd3fd600290ce9233001448c4c01800a30027c8c00521e13e36002900c9ef700147fa4f79800a40427b7c0051ef53d460028f8c80ef001403b4f27800a3de203ac00500e900d6002803480f3001403c4037800a00da792c0051edd00e600280389dd700147924edf800a3e423ccc0050f3139d60028e74989300146244e6f800a3b7a733c0051cdd0f1e00283c68c1f00143074bdb800a2f6a5d1c0051745018e0028062973b00145ce4b8b800a2e2a5cfc005173d2e4e0b2815b070d2e462408dfc96c71bd487949a191163baa4cac50709dd264612b8f269313056409d497f84aa08fa327c0050c9d25ce06382f892d70ca464549658642310248dc6850faa1b9a327c7a30f523c944a6439583ce0be20e6c6850dcd020631183e9116900a6232845f1721009e2a6871b099d00962c4851f0b0d008e0e981cd1725006605d82e0801303b418c4007a32e259a002c0810012001c0028019004625cc012834f069a45644b340258046399c4b94023803216940118321004a25ac1ca911c804b00944c48009000e00142d589b0804b45044d083210012001c002891b2231008e00c85a5010200a401280230012001c002914d12ca259c2d985b70b52256c4b589b501ca046401389950922168432784cc804f009c4c88009000e00144b28967127a1c1c4288b6292cb009c4c88009000e001446b912a8033009c4c880810012001c0028f5112fe00644b5835512c946b634287d922a90066040897f1ea2009c4c88009000e001400c8973069e2592633c8591126319a00cc0050012001c00c89b0a3530604078518f830204f28c4c61b1a6525be38190908033009c4c8897f1ea202040048007000a00644d6835312cb259c49e895f8e0e21ca00cc0bb004e26447a891891ea202ec4b7895f004e264442880190aed0b8638482e092bf009c4c881d510a220d416e40199ea202ec013899112de0754211897f059203e41b2885108ca117c16e8027132221444b28009000e0064002883512be15d46768605226946261cf81d705ad085e31e859c81fb03f421541018202085c2155145a33a1b12686c8511a19317e01e918e935303b418f497f92fe0024003800518be26a44669144a2e3129c00b4c5f92fe317c8b85151a312082a62fcc5f004e264442491a898bf25fc7a88027132200240038005131a45444ac8851118e26a446c8c5f12cd46261429188a357156c8d542e183aa0b844198bde92bf257c00c82ad055623aa4bfc007000a00244bf9145a28a259a8d5c61b0b0d46a67a88c5ea34f147429e51a58dd221ca8c7c47d095925fe0048007000a44d400380050012399c4ac897f119626a447080171102009c5be8990a25744ac4c6515b87d223fa607c88b181d45167a88027132245144394f518012001c0028f511361246e04085c512353d46003800500120c847338959223a463c4d0915b0642001c00280091cce44644ac4e679cce3d428c7c96f234a009c4c880810012001c0028707068a2f544d68855231d4696040802713220c847338009000e001418c893d0e0e0d245ea896b10b203944da51a38aa616228d0c5eb22af14cc3a8416f8fb618fc45f416d82da05bc4585143862a168a72ac3991135267640188be93330d440728c12930303942df8c2892f716a4608497786a203c2013c9811342235c013405b8506082a02cc2950dee1fd202bc5bd01e1009e0038005001226044d0915712b2020473380590052016c013898d109a015c4d48999002e25ec4bb86e90e2a24f44a6885d0f52010c69e8939135a0d4c1fb831703da082c03f828504fa41ac35b879d1be61d641c585e909dd266602b89a9000a001c004898d130226848ab89590052009c4718e5512fe1d6c78c40579302268402b88c91339015e02b8009000a001c4c089a10fde25ec38a894d0dd224f44c689770052009c8a186b70cfe2664884c7a51a7a44228cfc2850415455e0408e67004a009c1a782f6a28725ec38a80811cce016402d869f0f3a20fc8a1914790f20c5a8a1c009000e016c105807f050a09f445f91430eb125ee02c802900b6009c35c86b50cfe1e7202bc005000e00244c689770102399c02c8057004a009c201840d12fe0f544bd82f9110e2dec4ac51438bc613ba4c0d157132a009c0148cb90e2e26040048007000a24f48a19146a29f0d440d58442a28f) (ReplayFast.packedGroup 6 0x171c4708a27187a287c63988ad13fe1e8c15a8faf107e113c24d4c3f8b0628bc049808f00e201bc0398a13172e338451585bd0cca232c47288e10c32189c5198a07144e24bc2fd8e11143622048bd89fb1c2a1c5461f8a1e9c2b220443f834f1ad9326622c8c989c23160c51788cb14662204700c8e11c72289a670c9f31c0216dc5cb8a130b0628bc049808f19c216ec708866499c3282c4f98e010b6e160c5178ce10b6e306a708c6311c4a28ca703c8870726226a702c83d0ac225ca700cd5113e5146e28d85210fe537a63d38dda8b07235c51588c511b6160a6ecc09100a20ad417a883f0aca031a6e7c3e5175d36e627685ea9b6b21546ea4d53847e1d6266fc7310dbd160e507808f1bd2024c2c186190cca169446f8a07146621545138cdf1bb22f5268dc91d0329160e46f8a07146621546f48a2700e201bc03985831436354c1ef8a031a66288c1cb83bb20860cec68d4d2b8126023c69586649a37215468d8cdf13e5354e51985831436289c42a809100e201bc0398d33116222d4511888d11161e8c3c18a03125e1d443a9860b09da08f41cb892906f215942f7864b1a57189c7218a129a37346c5098e430b4a1724439870b1415346e2df8d1b141635f46e78c409a371c2c702887299bf23b45074b8d8e1637ba2c1c855144e210c37f8b8d0b051e7e11e89288b07237c50386ff1086390c5098c4108f70cbc6a983471c3902462c18a2b0f3e28bc0488a1b141e337c50f8685144611ec505846311b633fc513447b88f6337c50f8055012247d4049808d09aa1b34266447b99be287c3428091143611ec2c18a2b10861e7c51786671a561a5c37f8d1a9a57337c50f868514461e7c517809114361d7468dc8db144d3466382891699bf283c0488a1b0b0628ac42b86ed1a36346466f85831456215c3cf8a2f1bd234ac31888db146638545134d4f85ee02747334d2b8f3e28bc6f48093011e199268cc79f145e37a4049808f0c3234642d286649a33024450d85831a2228aa675c4510939337e0488a1b0b0628ac3768857141e390450947ed88a2128a126c24d084d1a961c684268123160c5158dcf0b0628ac33e8a1f10ae19fc51186670126023404886e90d4221ac2d28d2b0e42133451384791c2102462c18a2b0cfa287c42b867f1446199c0498091011a1fb443585a51a56135426986a508f21b0c3d187a519d51fb633e8a1f0cfe1e7c51785831456024c048807100e61bcc51388c30f1a1fb23cfccdf0d061a04494879f0c92350c02a80730cfe37145018a230bee160c515884119ae301c7138a2699bf1e7c66f8a1f0b0628ac4508d4e99bf19f468c4bcf82720e22450d1e5172d1e7e049808f11421994450883900e201bc03980550b4a1e7c33f868109e217ac4978bcf141e27cc34086831252160c515867d143e215c4208cdf10de023c0468321022e037470089fe99bf160c5158841016246425e7c583145635443cf8583145619f450f88570b4a306a3cfc5a50b0628ac50d879f0d0a388a3cfc8950f3e286c2c18a2b1082199c511847b1a6d1e7e50d85831456024c048808d00aa1ba437f87050dda289c5058a1f0f3e205c36b91f5099d2286325858314562f3c50588a10df21c146dc48a1979e282c4508cdf146534ae50585831c0a28aa66fc583145621544208e06979f337c4508a330c32288c2c18a2b10aa2f3c4738fec979f160c51588551446283c4408a0711da27cc6da8bcf1a5536d651185831456390c509888110aa20e406f900f1a57373450f4cdf8b0628ac4508a331c86284c049808d00aa1a1433f8a1f1436129c3768a2711ce281c8fa84cd0b32354c4dc479f80a60154342867d0f3d228666f8a0f114201c403780730bf618ac49748a18b0628ac4208cd7144619fc6da868b0d1a24a42c18a2b108220ec41c807100de01cc44c88a1110a221c1c6892f140604e470c85f29a3716945ea4bb18b5a33722c1cbb11a36160a5d0c75f1741346e68d8a1b0cfa287c33f805500e61a042788bb10b4a0b8c41c807100de16f45078a130aa6120471b864b119617ac8f68a329a4317ec44c4d1b9a42346c6958f59a3e6287a695cbb10d0a283c4278d2a9bd721746ed4bb19762283a6f1c76b0d2930d64248f588fdb1fb440b4bb19a42378c50d884f0cce30d46f58bb0a3e7235c4658a2f094e28ca6f5c0551bc647d450d91f31bd547d62258474a3e7024c04684d5099a1b3423c8dfd143d46d642787012369385670a8d33115a288c44691f3140530d66f18a1b00aa1dac3ae8a2f1446236446086850d1a1a2c5038a33143e24a423a8e15186a37f28f9c685143e2174346868b125220ec41c807100de01cc45688b511160f6c49781391c2e17ca61ac85d107211e461a8a130b36167c30c80eb13fe47c61f288b49bc7348433f8a230cfa287c1718093011e199446586191bc628ca8f7c1390be547b630d892e977b02a45de4e43a3ca390c5058859141e387c5ea51eb8242047c04e80f6a3cf1d6c40b4e4390b2390c50d884323d61ba48f351eb9c86024c046805509a6135422284749de7024c0478ef29c87390c50f8093011a1c5c26984d5141e11e422c88450aa62164049808f0b0a186433291e98bee15c2721c57d1c861aec049808d00e61ba437c90db1415479e43591e58b52283a86dc4d321b613528f1c78508d6))))) (q (q (q (ReplayFast.packedGroup 6 0x2fce0528bf297371a145cd4e2789a2149426a4e25804a0034005800f1299388e3b58e069c3f0094006800b001e26b270ec3371ae532c66588e149c3302948d44e15804a002c007800d1dd530b60128c2c9c2300347bd4e0386aa24c26a8c3a306723542700c34b08060c5a6f6c3eb1845379e0f68c229bb300440f08e669ba321341d18d91864636426dac3e51b4307d488c4d9b889211ba6c3c2c3107d089601e83430449360e4238f9a9afb0af420683169aef0ad4072834d063535b64298d769ab30ad47338d4f0022475269fc1c90d69345e4438d169a570e4c8904d17909a3952680c841113133861f2911899530af46f94ca390b6320e199886c98bb06fc1044c3f836e079a5f8c23d0ea52fb62ae8bf0975f00440654b9787ba3402519c011036a399a517c2a7060528ae4248e02944f0d1c6f74a238f9632a247dc8fb0035287e33486c4943707ac0e34a1386aa03c2507c2b51fa9282e2ae8e30940f06d40f34a03868a24a24ffc76f19d927ce43086690de22f224b2c81b115d24a64218c82920b1e9c74948a190c237e22c1c44d093911862b0883e812721845d74025804a283a047c84110d5023638780738ebe34f2038c3a3054e0b6a037c7eb0ea50146008813a804b01440128093011e01c403780730aa615545098b97125e16fc313866480a311844828a33004a160c517884b00a2172c2e48a2b14162154046447b916205d42c3408d9c3e21aa028c46100a2281c4828a33004a160c517884b011e0234038806f00e623944738a2b144e390c5cb8d2b125e17ec2ba80b1024237444b2446180a2281c2c18a2f120a28cc012884b0126023c038806f00e6169447288e71456289c72188a10b66284c3328d2b141624bc6be85fb0aaa2594049808f011a048408f80b10b32361c2bc42e390960e9c048c6051139014601280510b92282c2d289051466024451588550b0628bc425847b1945014e425860308c215c2028c9051466024451588550b0628bc2118881004a024c047808d00a601447218a13172e199430c82e318e622c44ff80e5069a04641ec8ebd1b050b8e30c8e431426023c0468121023e35646b64091920a28cc0128583145e0244049808f011a01bc03982e30b96199430c89f306b604840608a1b07b60f941ef89ff1406366c15a83170c8e20fc2f28563071606f44944a1b920a28cc01280f9143621846f690089437023c01285cb0b0628bc4828a3305c6024c33289fb8c3227de44088b093e722044f983551ad927ce047808d00a2048408f809d019526ae1aa887e88f7160c517884b08f6284c2d48d17182111ee4828a3310aa160c51780251096024c04685bf08f6462c4368a0b0dd231724b6c28f2019258e18c8fa50639241601289051bda258c4658a2b119e379c5134905942616fc4824963919628ac2d285a9120b024c0478a13172e18c43324101883e01560de838a804b30fc2a989f30b56160c517809100e201bc02880731bda2fb430285fb0c0624bc67081011456232c47288e11466281c513805513fe107c3cf89fb004a0e341c98a03056e0e141c18139018e0be40db89290107158c41f402587ca0cb40688305084e2eac2c48025115e43f414987a901051e7e19682a71b9d01560808a2b11c2239450388cb14663384037807100e6160c5178bed0bf624bc2fb8c3f1bda212c3cf8a1f120a410c04c8a03057a3c642c18a2f1096232c51988e100e601c403790430132280c4728a070746014402983d9144e0244049808f0eb61dac50d871500aa1d7c359887b1446278c8df8664920b040451588e1144e1e7c50f8583145e232c5198ce100de01c40398bed0bf624bc2fb8c3f1bda212c1a7896300aa3a7c50d40558b0628bc425871510fe171c02a889a8f3f160c51781011456232c51988e5140e2384513806f00e201cc5f685fb125e30fc6f6857d10961aec3d487eb13ee1bdc14a879f069e24143fa4963871a3762482c2b5145e024402980510eb61d7c51187531bb220fc1ea83711a7e0c623cfc9f7144e28cc048807100de01cc82180991a7a280c3ad875f057a288c41f87530aca158c3cf4101987e37b44f985ab0b0628bc4258101068e281c4738a271ba221aa080c583145e30fc4f985ab10963042041c0831356258c67690590562241449688f112da2dbc1828191020207f26a8c0bb05ad2ed62b28bb49a87078417c4ce18b0628bc61f8ded19c227ca5f6cc3f1bda27cc2c18a2f17da33864408e0097db30fc6f689f317da289c47088e71a852fb661f8ded13e6380461f8ded13e616ac2c18a2f109633845058bed0dd221ac51587230e3a3d6450d4bed987e154c4f985ab0b0628bc4258093011a354451582e30b8e3bcc5f684d29aa335446084ce180de01c40398ce1125e30fc6f689f30b56160c517884b094a36d471c8a2b14360b8c6d08055113135863878c31807a0d0c6184055812201543ad875f14461ac4237856309da17ac6b08c2a9b430b8c43b87151de63682670cc3f1bda27cc6708e019466234c4658d439c22281a670c583145e30fc4f985ab19c2239451590f513ed338661f8583145e22146f689f3140e338450d88ed1c0228aa670c583145e27cc61f8a0722f627ec04785d11a86024c2be807300de22ac32386650c3622146f68ce11c2323b45154ce1987e37b42be809100e6) (ReplayFast.packedGroup 6 0x1d644f58e36a5e3158c2b2894ca5df0ef476e52ed90ae216c54e52eba5d628f41978a38a5d70d1c19a8a90a5d322444478ab0a5cf0c8418b8403158a4b8c4658b06a5cb095c12152e3868a2982970c41324994b7e0d0841501c2063296ec70d0fe53ec63708fb10dc54b6e5b28b00a5b308e400652d7837a090c03f8f8125ab1b9c37092d38e2e126a968c2050e5d4b3e1d983b100c54b3638b8cb0a59722a4964c3bf077a018a963c83917ae1d4c5cf82650a161e82962c88b115d4b0e530870715fd4b0641c87df117e14bc3734c598c6a316295fc3a31d914af61fb8316a57729841a28ac4a573120430d8ada92ab21545e9857b12a90936128824ca56f08c41c152b5864221b2959c849109a2a02958c37f24b14abe19082f71f394ab63e387c900154aae955868b0d1a24f2955c7510eae0a043e3903ca55320e45bc52a7a54e299437d8b1aa54f1bb43838a6692172c8c3838a6e804b009448551af804a46ba8ddc0252375471601291c4a39700948e551c7804a471a002c02500093fd60128ff49233009448c4c01804a30027c8c0251f213e360128f8c9ef300947bc4f6f804a3dba7a8c0251ea13c9e0128f26801b0094006400b804a002a007c025001d3e4e0128f928f3300943cc4e7b804a39ea73ac0251ce931260128c489cdf009473749d3804a274a657c025195d0f1e01283c68c1f00943074bdb804a2f6a5e8c02517a1018e0128062973b00945ce4b8b804a2e2a5cfc025173d311e42b8c46a54b1c6c3e6848f0dc94a8e58b8c0f16854a860128e110016003c00680390dc94a7e33486ed0d294a761a385b110e5375e2d68dd6a537211c19d8b649a6f19ac69b529982b204f294bc6810d06259a81dc025001e40ea477c8ef11e20aac80d4dd58b66375294acb3d07ca2b3a6fdc821103237ea949c8191036309a948c84d0131322e197884119154a3e4328d96a39300948e4528d84ca098c17d528b818a0d5c79e52899a4e21cc532870b1fd62972943c02517161d4a942c59b0b46170c077503d804a003c81e5283804a00143c68e96a357009418d86e323561b82940c5a510822e0c56592811602304442c834710d6292438585c915bd4a062d2884117062b2c93fc5a50b7616fc56f8a490e160d1c439527d8ebe381a93dc52d24f315742fa8bed0bd6056c8fe4b8390ae2e0a93bc40f07060a0445f4ee183163b8293ac3e507d62b4c78a8abca4e71bc43348d8590a23612938c83b0dc63d0c937c285041149b60e4821ca4d70b040088be7069e02747065269a4ce15942b1898d11022582933d2671686221458c52679102222c58b52659676220459e5263962a222c5a052618392372292fc7570ea20a0411f525d804a0034005800f1271496e3a887550d1a496613f823e8d8f07d436352578a5211342775255802a13a41205253804a1394031860d025617ba928c0eb063d493e00980f0a49b1f8445f51fd830247f2925c75f1509492638986e0a48f1c5c370524582620e22921c2350ea549063768a82a47f16dc53d523d8f662a1291dc54d0cc9248e3ad8e06920f241c491523990b62db2149c3a50526109a91bc97b14f948d60748074a467061c0574041804a0102918c5f71b8548be2d58588860f0fac157830681b7036c03a522d87b622ca915c861115948a62538a86a44f2174456522584a60a72911c2270e6d48862de859aa43f081c370521d84c20e0a90dc4810f661a7290cc02509da1394098813900c6242c03b52179102315290ac7b313e5484e2fd8dc2a4231864699520f910222b2906ccdd1505482e377869ca413335c542520794ea0abc53952058a1213c2901cab303aa2962900c5f50bd6056c09d51ff95721dac55951fd814a04ea8fdc6ef0dd62b8a8fcc025001624628fbc66923ed2e963348ba4a3ef1b0c37886eb14d547ce11b8382a3db05841ec51e5871606f410551e3975629428e9c1ed143d47366668a6ea37f0094006800f001626328dac4d109a6143423a51ab830e2f428d4c45909a146461428e10a31703b42ce4e11804a38428c0c037006a0c7a8bbc76b199902de16480b6a22321448884f0990923c228b9c33d22e5423e3ae908e813322ac04c4dcd90ba373289fc68b227d373e1968dcea1eb215487a501d8e2a407261ac733186938ae1938e2aa06b1bac81a4cfb90ba33ea797c2c11e5d1f96012815700c51f8e3f1807f0fc9444619b9110808722ac021515f8ed61fd25d0c883174128ae4248de280471c04515401f803e008a014c01f005143a601890e89f8f0aa47e340998592026276ac77b1da937364448dcc9ec322347b0513f89b6478a68cc5b31a31373e42f8dcea1eb21148c550e38552457a824c851209142a642990e2a1170cfc89f501d9fd6407250ec99314393d5e1b38f569d2322347484e77908e39da820c855115931d64308c749c57219c7155039867245da65ec84d197925ae423896a9b6321246d85035909240e280dc337230140364289034a013221c8544fed8b6243d27d2c85321153dde2998f769dbf20e476f49db8de2276a6f2c8491bc93e6e33591b49eff1ecc8e9414f8b52053a607c85f181d3dee42591909eb3217c8d5497b908a25ea0e5c88b03953bce3448f7e9b9722346e54e558d1a4732721c2bd208138de13e901a8b0714a42c14991838626424bfc1b712fd)) (q (ReplayFast.packedGroup 6 0xc7c322803b10ae233c45f92891492299c5948af126831c3499fc5b710e54b864938900a5131914076841500f639b436e8f930b46158403a527f8f32205a64ec859193a23145844c9d90b23274970522389da497a64ec859186e298491186371939488e42c885716021e8c3e58fa1160a1c340394cafa4460e0a64ecc37082a22fa61bc03b10b2327461b928907b610346578a43158a2abc1a38a61118a2c241c98427052a233c5824cafa512104c2068c9d186e00ec318927f26764cf47c985a10b4616ec2b08953135a4cf42d085a5068e32ba99ec4970932002c01c4caf9f26168c41c85611dd61f2c6578872a6770814344800d0fbe3c0a93fc857159649fc55a5339918a2cb299bc15f03594cd61c98db2a4ff215c57888c5165a0e4c93f855d1b662c3a93fc6310b3a215c93f9333919e2ca2998c00f001600344da532fa542385436688390b454a2615a8c9d06320c8418f803b2512081c62c8e10a65b49f4582528990ae29245338af10b6e233c9445325840e3e342d15289965249de3868872a2031c345334c9d919e32723e9c7d30fa2246264ec03b10ae44045248c9d165249dc2d285bb15be1c2c94453218eb6407a513c70b144d49de42b910116523274318803b01d60ad4434932524ee12342a1859b0abe01e4990830f1bb21ca4995c04109a54c8642b8631091a2bc42cd855d161e20644629321165a2c9c994c5fb19ad49de42b91011652327431882b523f2104c4628b2d11a62b2c45f87dd164e1d7c93b5327a3f2104c8c888bea4ef2064411889b1c0e0e3493b8ab4a64b215c8808adf10ae2ca4533803b10ae292438593238b723452990c7db117d4a2668a8a66a2033274075930d25124c5c37384990b32440298ed31d263f058c063531d818e4c6602f815d26314c6e1ea805f02be059498cc54f0cc94c5e344868700694a269868c9d01d600ec15a8311040e081448c8f8d006a4a2498ace0d1cce031c982c05d03cd4a26321855f0b3616947a186e90e26234c9828a5b146a29ac1a39288a60b16944698d15195a28f2973c6e1040e32c264ec03b10b2327407880a910ae2c0440c8823118a2c249738e0f119e2bfc6d48b04a5cf18ac57e85fb15d539f612d829e993b00ec078809d0022216442b8b011cfa3274970c8d3158939f69738ad925c239f424791f8a5cf1c445304c9d807603c40098c9d260a14a4973849aa60b216442b8b010076290c1a380f1013a004473e8def15b139f698682b51cfa19f445f830f1c1939f698692e1056a1b9c96683111c19327642c885716024c3464e8ad91cfa4b9c29a9100a5cf216442b8b01091e440697091f89cfb216464e8ad910ae2c04970854323f1327642c803b144e290a09fc29d1cf900ee15a8859069a04fc9828c9d00760384072930d261e24648808079040a1a2437086e70dd2123c56c92e715d64c4e2d98872a623078417b51018076038498282b5069a04fc64e930f12321254880530f840e104c18b5101993a04fc01d80e122024c363ef87e123f1440664e868700760384982813f0dce0c54103910112314c2e17b82f51c1a251448351018c6a22fa26dc5fb113900ee64e9305027e0d3415a8859186e0c6c18c81ed040e081420a8037185a1a1c24a87df1f26136c5308ac526060d1436f86e91eea1724582811d052a00ec11144db827e32741a682b506364c1410280370632105461684950fbe136c22986350a6a198c2a1865f1a533cec08f44db827e0d3415a831b06321054616863510b204fc64e834d056a0c6c1039305040a00dc18c8415185a12547c980c5016230dc5628a61068a1a1c3ef86df2202169426d8f75259a2c146938afe89b7169442c8aeb10d2136c41388191a51440609f8c9d056a0d3418d81ed040e0c6420a9305040a00dc61684951f26216461b8ac522022bac06280b10d0e1f7c36f8869104e20649848ad90b66136c694cd2908ad136e22384db00c6233c39881e3238a1ada984d2cd0a8614d41e984cca203216453083450d0e1f7c24a86df0dd200ec79d8f751a8a2c127c9cf930abe168a64ed305027e0d3415a885710b22c047e18d7701ca0f6c2098403082a389432193090abe00dc0da8a6705ee0bcc1c691011e76044c64e510190ae2b2c1a28859160216fc880811ea613215c42c8b01027e0d3415a8fc3082a104c7128643260f16fc7e65305869a0ad400880dd23aa0d3415a80dd06360c6409f8415185a104c06080110fbe4c1441c8e0d259a4c0e79d9302a60b03041a68011056a383c7065303823a198408b413fa6060d3415a885710aa21645858b2f1f8635dc0728207040a4c1401b85610182404c0578f3b0306045c7bc841d034a04fa982c85510ae2cbc42c8b0b01ca125c9825303869a0ad442b885510b24c0c5858b2f1f8635dc0728207040a102c7c6930712c24c162af9304a60f35dc1a682b51f86102c1038f8d01ca1584982c5bf0b3d4c0e1a682b5081a35f418c8fc301c22c041038e110fbe18d4980c40d117d494e3169252a5ff0aec15c8960a5fb09dc14f4beb8e222faa3dcc7bb0f714bee1a88c12a5f3031417a52f78b920ad46bb80e51f86362464f8c2ca5eb204c4058266920f0f0c1e08062842317bc2f5813109ca018a0fec3a321fa109c42682d922ca08440fe890703b51afe44083e510c21afc45752f39072) (q (ReplayFast.packedGroup 6 0xc7c5b585991de54c4e160800b040e49427c9c6311f2600449a993130826105499e5313a6a60b0445f86dd24a13e4e98988bf249a321c7368cef0b463e4c41e932f806e0c7a989c413082a22e499d933d265e01e43439313062a1b9a997c919265d4cce42b81932666215c0c9933911a62b2a9a2c2bf00e94ce601d885715064d1459683a314ce1c3499c833f1052206416d88730ada2bc29a2c8c503254ce642b8193267200ec42b8a830326208c4698d9f15954d062098415001d4c4e00784931f2546962dd859e9d3b208c3af8b7a9a2b02ec5548fc715a533be24b8038990f03b49864b6b86d60c7c928930d13534c5c9a080348db716dc2d98a3e86d710544d4419390aa29c442a88591616215c5978193268a081441e836b16d6124418d83210db62bec9898ae896d7215442b8b2f10b22c2c0c99345040a20f41b5831f10721b9c69685a116d616fc5294b6b90d203e442c885516160dac42b8b2f03264d14102883d063e00ec18d843306c90dae42a8857165e21645858193268a08142cb88390dc61ba457d80e514a616dc68a8a708327215442b8b2f10b22c2c643836b01da064c1038f8d1d3a38420c9c36b10aa215c597885916160394529819315d2124467785b715f5064e1b5885510ae2cbc42c8b0b01ca294c01d8a8d03262b5443485b916d633bc24b901506ca0c5a677c85510b22c2c42b8b2f00762a340c98ad506d603ac98b833b269d2dae075931706760c4c18791a523550dae42c88551616321c2ce8857165e167c24b901526960c7c0c5849900762a340c98ad506762dac1b5896096d71a24006840904fe2afc67781c686d70f6c41488191046002c2048abf071e0b6c5b5836aa697215442b8b2f10b22c2c643859d040e08147fa4def893239ec204840b265d321e01d8855151a064c56a8a710b4a0cec42a8c8710aa21642dd8b0a9a5b289c9a84c87990e2ba2648d1910dc5064e42a8857165e21645858d2d1bde064c103820519224d2c64d8e1101da4d567fa85a2a697215442b8b2f14e234b46f7885916161ba438d8ae9269616942dc859f01ca294a9a5c03b10aa4d545464c91807621545468857165e064c538833f040a34b46f7885916161a1c33e89611f0a03ac64841939a5a37bc01d8855151a215c59788591616064c41d82bf0dc61b9c37487cd0f9e29c499f833f01da3246648859e832737bc42a8857165e2164585935b26ba064c99f83ff0f9e4d2c9a3831e8327215442b8b2f1bde2164585819306a2294c19087cd254a4d5c372535d8d121b9c3e687cf00194d6e0768401063d37be42a803b151a215c59788591616125c248901515d229c419f871126b6064c1a88deea6b7215442b8b2f10b22c2c2488ae90e2200ec546833f092e40541038f8d1b1237be6f78a52a6af2ba43748deea6ab0cfc4395341892e1b9a696c855167a215c5978859161600ec57d8a8d1a5a294c538834126814d2e160820707fe49429a4c3f7070934b68098c379e7635920c9c31b062e03b41ff9349093247e20b5c16b01fd00ee42b885510b200ec61b8a5316162cbc0c9849126b5064e42a8c3710b22c2c696819310ae2cbc15a934b26ae25849aa9250a6af30dc42a803b14a64d5c9adcae914e24c8e3889322a6af064c9ab818910aa215c61b8b2f0d0e2164585934b14e20ad4317800f040e0c5c37386e306961e8c64e93430e2e2b5459e8b37164a4d663ae8e92a6af215442b8c37165e21645858d2d2696064c15a831f26ab081c7fa534b90aa30dc42c8b0b0326062c9a5862f18594d2e42a8c37032634b49a88857165e2164585803b14a60ad437386e510721a1c33e86e912c203ac2cf831b06424d2c59e871b1bde2ba29a8c18b0a660a1c99fc00b001e2582696c85510ae30dc5978689040a064c42c8b0b056a21a453886db1a5a2ba499f84990b320c7c0c5800d04fe071c0e481e1164a20945ef8afaa67f1a2410282b51a121b9c2998a271cda06248fc8c9d1f0207843984d2d90aa30dc42c8b0b10ae2cbc36d8689040a064c15a88251032124468486e70e2e1c6c2998b25167a289c736818923f24d0c7c08b37039234b2513c53303160a1c00646db8dd21c44684849115d1064e42a803b186e294c36d88591616215c5978a2709324d3456a834709222ba42dc8c8714e1040e0c98102944f1b6c42a8857186e2cbc42c8b0b0076294c9a9933f15aa0d1c51389610d0e157c2d1859b062a16949a7d1a50dc5289e42a803b186e294c99f8ad5068e215c5978859161634243748a27192216829a5c8690fde4d3a513c85510ae30dc5978689040a1b9c3d18d090076294c99f8ad50db62164585818726924d0c59e8b37144e2c943ae8e9314e1289e38b8a2715d14cfe61b8855056a21645858857165e1b6c1a5840126962cf49a8870d0076294c1a4933f15f54d4e07585610b454d4661b885514e14d3e2dd8730a69b100461682b506960ffc8fc831aa6974d242d1831b0ac2157c1028960a69303ac18a8c9d268f4c5c37346db90aa215c61b8b2f10b22c2c01d8a53056a1b6c9a380eb262e20fc0758a710692157c57d89610b6e469468453479cda168c9a2c5610abe258236dc2b5092e4d1418f8e6d0db611844b05345856a03ac2cb9317107d4d0e3ec87d723f132763e687cf23f130de15a8c37082a327407683190642) (ReplayFast.packedGroup 6 0x131c25b859aa7ab071c0308242a7a704ec02f815508de4f4626384c50cc94f3e01d886316554f2661c807d07a6004400a847500be04ec9e453cd886222a29e5c63f0be14f2631485f0a78f2cdc5a18c3516494f1693993ab278e392c95993c4a78f2c7457f8b1b15ba120467d53c58d3630d454281d514d14eae5a192b31eb54e9e9d393ab16154f0e43593c19082210c59153bf9102222459a4d37909234da845cb4114e22c948458a8ca77b2ccc7bf8b2aa77722bc9dc89171c7f38fc59953b9963a1ecc58d539f8e4a1c7c2394c398c5230e29c5cf9f10e54e0e4208f86987330e49c18721273e200c9c553b79f3e25ea9dacb2b17aa2bc29c1c629002a30e41e9880327054ece57393b3167549ce5918b2d14de49cc54553a194e22c94597937fa2ee2a3261cd37f18721c8c31493a0a36f46dc58553b396122cd45b18b2ca763355459753af9652344c59851b795d22cbc8db8a52a75b083c0e34c39a6fe30e400a847507a611cc28684b70e3a18a49d253ab90ba3a22725ce4b163a19c458d53a996862cd46898b2ca71b22044418b36a6ff18a49c68c392742131c25b84c50e2e4dfc9d253a790c63a229d2ce5527471f8c29a53a1a73e1ab43418c3905860054237938b0a0e39542f887e306fe1b4c0e3539f8d060b0c751537f8cca10d49bf539d96462a2c537939b8076422a9cccb3d14d62c7c5828b39150e217c845538d8c5230e400a847308ea131c286938d0cca10d447453978c5217aa9cac6891b0d4e4e5778af315ea33fc57b5377960e2bfc5828cff160530e6161807f002a103431f938d18724ddc34187230d5a1c5410781c708de0dfc28385f0a6ef005431f938d187211d41e984730a1a4e0c263871d26ed4e46424884b15dd4e3e9c7886710ca2c029c7ca9710c62a729c6d38509ba4b2a9c2c5f106e622a261cd3850d5a1a0c31f83fd081a0b0c03f83db0dd222e441f85510aba4e2c26384b7098a1c5c23686650a6a083c0c784eb038e0dc4118806302ba0be461c938d15a62cfc57c8b2d14de0cec4228c46a71b4e1c426938d15462cac59982a7110639aa9c6c84d213130e65398a7715122a1c52a833318714e2e35686830586005423785070a1a17c429a837f093e4e2636a81c6a70f00ec5518867160d4e1631f801511720f4c9c1c47508e6143425b8534a7031e948af537f89ba00549bec4750e464b2c474537b877e018a9bcc62d02fe19929bbc287144e19940bf88b9001a1f8c2758e548987130c9bac50d08dd193e32787a90f4e2e6c4a6537386420ca418d9140a6e304c40b08388977f2efc17f5171a2e225229b7c5150ea14db603184e51e4d49168e49244a6d7061c0c0838aa6d30a0c20f53678302029407b430790c20c1a9b2cb2d0bf62c3a1ebc05f00c20f5a9b0cf3b02414d7e01d86ed143d4d6e2d48627161536e62b18db8a6a300ec99fc7a50ce21bcc3615309907219f4976c59f0b3a14bc67547b783e61edc36250918c6618bc745c00d267d37263b58dc892670adc499485b909e1a52083c84319e500ee01d885b020d32b63e387c923f1215669a85710aaa2bf2202c063120e4be2083c4051d1621545538cad020e2a527dac7d5117d32b632186452281041e42a8aa71d164bb42028107093245048488411080e2a3c5488cad0aba2a644629335154932b62028e8b25da041c24c914110aa2a9c84884071f6a2a846568491152616cc385859d0b7e4d6a969c83f05720aec01c509190aa2a9c4698fb51542424455292ed1d16041c2488a930e1621545538a91117e1e8c3ea8a9f0ebe34f452b509190aa23145534cad90aa2a9c9a884051d164bb408384992282038c07484970b22165c792818109222a4c2d98fb51542209c40c882310d232b471c8a9b0aea28e405880bb14e60ae40f0931105f210e41b14d2790760bda656c5f70bf617bc54c4b8d8cfa443248ccf9d10e5041e42a8aa711a63ed45508e8b020e16ec2df8b8c820f4bb49b092d31f6a2a845488855154e3a2c202859b0b4220f42af855d006a2a64656935f15361bfc69380e312324c3498488c50dce041c0878aa5036a0bdc52b876b212229ca693cfb5154228e497585b71a4d4d7e9768fb5154221545538e8b0e2e4d7c54f88c5154a4d8e2fd8ba0995b3ed45508a930e162a442d98caca6c300ec745885510b62a9c3188fb5154215842d1859b01be16ec5c6ca3925d62e34549535f8d0a1f546174cad995a295a9aec2bb057233ba9add2eb10e5101642d803b080a215455392ed0fc23a2c31888be880b215442d803b154e0f6c202840f15222a3c52b935110b600ec7da8aa107264d3a9abc6e70dca19f43985351918a2a929a7c3451add4cce2df80eea6270a0c10452cd8c8a4b32969c6890d0e2692966c6431c213ed601d885510b6233c55341938eb62dea01dc193119e00ea724c67d2599216606e836490af209440c8e488077215c42c931314c22c140c99333007629f44118fa11f6a18d49988207118a234c5848ac516f61d6c3af876b16062bfc342891b0ea21b8422692d29f6b22fc98088d307b62abc7da8ac49f43105431b88be90af21649898a61160a1c340c988570f463e8446288d3161201cc562534b81c20d9299cc185057a0e2c770825704814c4e0c98f9326652dae32286432626081c5b5883b057e33bc3734b6b840e)))) (q (q (ReplayFast.packedGroup 6 0x5aa39d46728320af4a398563289d51ce239871d0d1e38c42b292f1131a45c44b0511b87a62ed42f5856308e626344b0911b129151c650d842f28c650641e9872508e6158c22585f328df0df441f4cff99fe259aa0cd46707a64fd41ed9418a8d7003c005903b19ff25744a48cff002d50669c884590dd251ac30c8629001640ec01d9418a8db0d1481e546b87a61ba45da85eb0ac61574a2f89b112ce4cc4a34d4211c81519e9c883d327ea11643749461001e002c8df895d12921d947aa546583ea253aa31c42f07a6286ca2485f302720df4a278076a8bb21b49fd4b5996b22a8c1918ad096b32d2c5ac545595860cbc54a53479c8216cc56c442f87a64fd450d8459085e5174a318421083a4d1c794945f0bd6186431c88dd11b222441ed945499670ad4659546387a64fd4a308f29117617c2a2ec3d327ea50b4374945d084210749a38f2928be4e5a9a3c3d30be620f42b18565006a00dc9a3545d87a6518422c8f2928b9518631f85eb28bf158c2b28078a8bb4f2c2f985f1001e002c61691bf107222f44ae89490dce30d2794c00f00163ca423a545b8c52003a011cb2515f62cdc5748b43167a19ac0115459a3f24d1e219831a885f0f4c50d94490be610bc03d9435268e1c746c59453931222a29a3c07b07a6286ca2485f3085e17ac45d8891286a1864141828707b6116446d93472802514a9a3c4591122131ca16934728a9515e427884516412246448888d11122ada448cabf11222cdaa2ad42128a722c4a28cb25166e2cf467f8b40a84300eca288b40a80300ec595885d168110be03d83d3143651242f994350bd618641ed84590dd24e44a00862b28420ffc21793fd8e3a4ff29f7cb2326172cd459d8a6f21122a2a217c3ff0c32189c7468729289a0a0c143942d085e1b9a845c09f27dd10bea1983d307b620ec34391f500ee018404f81e7211610bc985508b9162422a9a3c59f014a4d1aa10c3d3289217cc2f5862b00f650d430c83db08b21ba4474871d2842189c9d3944d1161514642f8b06a89f112c41f544d9ee62af44488b34a8970abca07c5531cd5500603d94350e361c9447383db11764fec01d9401281d51262b1856500ed511e57d944595d22cbc4e08b0aa8870e34a20cf35113550fe2538b38a87b2be47208b08a8772b84a1cc5b315e550de01d9098a86b11cc23b80131e5150ce262850d08ed50c67208af2a85f017c03083d4a85b12dc2228472a8572b241d18a80a8534ffc5538865165d509e0ee82669e7f21e479f4eb7965229ac5508a4d1d6e2c12a12d425108221345445425967e211c5455423852a2b22a10cb25168621247ad541f90a21a6aa0bc627093541e679a9417164530e601d88611545286e61c801520f2286c34186ad281650740068137031617c472284e5047a11bc3a987170e421faaa0ec2c30506506e11b81c6a817103c208800c943741e41618c39002a0f6c22c86e908ea0f4c23980611caa12dca05818b144e00346168237081e10247798a1b0c324e449fed419277e4ff2a0cd3bf11623d6aa0bcb350eba2cea50dcc4d2822286aa0acaa32226293aa09d2eb10d9504641c88a906e617caa07c6191162503601d93791649502e72a82c307b61ba49c285f10bd64e4409b837f107200346168287081e071c77981c91eb6392c34d93f796363dfc58e53f39652423c5934f5b9eb62d0a9dfd38d277d4eee5308a0315894de65388a0315a941e600a801126f220e4350847507a6017c83c85eaa6f330e49fb84c5098e4eec35687170e461c849f98e4527f24de400654099e92223455e53f9850e09fc3a953f387b64fcc9fc86190316289c0068c2d0ea209fc0e3883d05720afc2f98159115218aca008627274e4f94a0288b12805501e0218a88a80729c45a08a8d067e500aa02c84110962bdaa01ca71165e311c5a053f98be204ac0068c2d04fe071c41e85eaa77730e49fb84b7002a116423a83d327ea017c9f980110dd2003409d82870be21d4430c93f90be6157477993a727761c94472841911ae50041ed83ff11624e065388b43164a2cbc59b8ad5167a0a549c053bba776236c39453bb83920f6c37493bb28033d249dfd3bf16854ff69fe93ff90ba218454e53fd9052209c5978b371cd62a9a9ddce4b27224eea9add35b15f54fee9de8b40a7771a6c9d38aef15fe2c949dd85a927794fe6008813b0c5617c29c8d3911646213c57c53f7802a11cc23786830d5a017c28393f3a7e64fd60c581830be14fce008800d185a04ec13f85f3107a071a9f8c415082600329f7c15702754f6e01d886aa7930afc41f4c71a74e2c2c5978c7115d130e661c807f00fa005437493c90d061ab49ed84dd0a5213ac291852b211a11bc26387170e424fbc20e84350cc94fbe9f188c511a630466088af315ea2bc452f8af927d62b0a608d3cf18224fb45ea85a914c22c245808b0327d62b129f6cb2b14da2b445998b3f27d70a543d293e98ebe1fd2608cb39167629ac5678b05108216a41a28c1082bb047408f815d01954f3e01d93cf160d4f9e57a855316094f9659f8b3b15f229bc5528b2d108a454a7b8c8411ee14f8e2ae859aa7b730e431493daa7c30f1c45453df920e0d2c17953dd955e154c55653d5857e005423792d127a94f6e03e801500224f669e985f08bdb0054008855d0bda04ec02f846f27af) (ReplayFast.packedGroup 6 0x149c54f0b8aca3c2c0055485830601d42b285eea8d326c44c68967136a212c2d4886aa70b52bc9c2846ea87f17ac2f794af0276131c26293cd82aa1992218c42f143610c292dc8bb08393ca65908b41167e50fc595443187a64fd42188f2928be17ac7bb853323ea018492d4f2987a63ca400785f308ea20e49c2c06124bd10c61438f9524b510be50d842f0d5a525c2189485279a22a41de83bf06de0ed4031850708da11ac8f79385006e00d430c88bb083e0c6c43c9468984330844b053cd943610bc3568431290a525c35086e9279a1c7c38a8723295e47bca4e94db29ba158c0078629290d5376a1489a512ba005c49e94651299536e15e83f7107e158c97889ad131a25844ae8017127a53663d98072a93b47bc20694612282003c712903d12ba005ca07c86528c94f3650d842f0d5a10c4a4294970d420f6c37493cd277e503c1fb94ad293a1864a2c945b29af22c44b0549da95a52745da94870ac653564b394d39362534672089b4a93b4efc2ae94870c3218e44588e8aa90f2ed4a4185eaa81f1ba435093cd292e503c20f548580fe09fc13c94491c8a47bc2f9807706e604c4235949ca8b3002c29591eea81f1a8420486e9279a503c30c949728b251a439088e8a8d31a8450594af23de259c03c94170e2652faa2cc2bd010547be2b291eea82f26c44da895b298e2532a07cbb5290617ac2b1855d12ce26c4a3489b4a79b18ac206840f292e2ed4a439483270e5184007903b1f6f4cc472089b083fb460c0fe44319f6e4f342185067a95a2d04a3e886c98332ba45388a8d16160cfc2d68c189a072ccc5728b2b160e19c46814431a0ce3edc21786ad0d42286ca2c94170e3e1c54a14944d290a10c4a6686272896503a218d497084201fc722944906b210c4a6054a9a7ce154ca5454cf966a2a945968fc114dd5216a4b842128925212a07cabf166e2bec5468b2f16162a9c154940ea99b533457c885315155336426884b14f5512ea66944b14f953367298099156e4f745478e6b1569512e53a8a73150a29eca258a82a997168c2cd85c517e55286a5694a0a9932afc5a18a8d297b526c68b5417a0ce51647db9417284a239ca5686e929433f4ca035417943610bc8339459297a525c210807f05060a1ca0b9067292e5164210807f1c8a286ca248fb7085e1ab41ed86e90862530419086272941531e2a98bb0a9434feca509492a9830bec84585f2a82f1a8438b86e7088a505aa5ed497084251243509484a3af475c52c54ad807630e45a054599f6e23947db83ff20ce525c21786a114360f6c37494ad0c4e5084a5e942528b253049fd886b298b18a4007800b2987465c99854c18c5252fe3f48e14a80f2aec5a0940714d951662178fb7295a286c313861907fe1c84389820b28b215442b1856525e226d44b38bb112b55166a5783ff292e516416085f30276017ca2d846ea8b30ffc3149458a97b18a49a654bb8076023aa56d0671f6e525c21786ad143652ec41e85630aba1594a56942112ce26c401b803512b20c6c0b8835112a552ee21786a114365212a5cd34715ae16b457554b78b5a16a456b54aba9562beaa5acabd16860264545502ba0562a32a59c4c7296312dc9f154af8a0e111c23754718b3a51c49f154ada7be0d2c2839477211617c2a44cabd16862cfc5378a8b0076010a833c42f1436525c350948920cd528e48382f8a913158c2b294830c564f62833c62b29093edea4b842f0d42286ca448419083a01fca248e451f6e22a42f9815920ce04eaa4ec26700c54ec69a38ac29f6f527430c9489085e0f6ca51871f0e2a1c8c3138fb6a4fb2abc9488a7c9f6f4e9c448927d1f6e2d0a93ed3a7112249f49d888b129572ba42d38b0aa4fb2bcc5568ac315f62bd4578929324f94ec69d388b1276152a63af8b02a7632ba49d88b0aa947527430c948911220f6ca5194a9284222c4a4854a98c4e5272a53c03b10d9528ea44949d1436525c20e8283050e01fc20c8891085e1ab435083db0dd2189ca3594210dce528c1a69477018201dc23493fb1fce5296422884115f13f9e30c886b26b64d1c7f38aaca9471a84a4b841d050e0a0c03f946b0dce508420c861911221ab41ed86e9293e0c84a508abd15a631945a154a1a84245749fd549f856a353c18d549da92e522420e807f1c8a286ca2485eaa9372cdc3af8b3ca91318aca445499a1da28eaa4bc07d1c8a4fd2a4ad3a7284a524443693bca9272be44bd8b08a9232bec56a8b0b151a2d0419d897aa91f2d0c42e8b2ca91b2b347bf8acaa913286ca44948d0ac61594a248075082d52362f785eb03063914a45c07f082d522621786ad0d42286c20a9485107a158c2b28037006600d4a41831b0be2422c09d805f02b20554237908d05f2131c08c8364a90f1574a42c83f0bde17ac05594839c8a111c03c548199de167aa3bc2b505ed4ace9599476a407480c53a523da47a2a0aa3fcb2116662b94583921b165551f65538329151951ee1a58e0ca8f30cf478d54779646214454554738076306aa38c0eb092600e2a35c4b728c5519e68b8a86a8c7111424d54199576345c54453fd966a446e3d98b2c885f446c46b842f07a6446ca318a1b08b24ff49c293f50c5251aa9fec8db2237518c21783d327ea286c1ed9467283251c488d947328b618649c884590dd24ff423954758016)) (q (ReplayFast.packedGroup 6 0xfec006554780c64724a94838904625372aa2d3f9046a550e3a987572a8313ac3f5553b8c1650046f094cd2a1e3f4c5ae550fa8020fdca0194e1a4fa2cfaa01d4cd2131465e0c391f896bb50045998a6d16562ce4a328aa288432a7c3af8aa086f710bc65f8cc70e421c5c26284b70d5a1a8400385110dd2103c1fe82a108422d743068063046a0dec3ab85dd1be52d76206938f081e0ff4208862b0c16500c2b285dd11724f9429a927d28164cc48cb8b5ca80710349c783fd1bc253349f28fd324fb2ccc5368b2b16724fac5684c118f4a34f21bdc37b06de099a210c63b2961001e217851129c21a843568c1127f210848468006884300542188f770316003a003c0071822538435093f9085e144421085dd198e1d443ab87170e421faca2f82332a6d108621790cf000e3044a7086a127f21ba466384b70e2e1c84a0084070c16543c21081870b4254f4a6694032a5e501ca448e4124f9543e9f18e0b299a53f6a979407291253de7208c03a4fa2c2a203c5d90ea214cc3f540079822538435086ad085e14442038431211a001a203c5d9117a1d42003cc1129c21a8421785110bee1164374953b086218343058063198e433c2648717279e001c2b285dd0eae08cca344007a79e018c9fc83db2a1e53340038c03030e05fc2038361023e53f4a7b4c03a7f2300a003d3f9082a5504783883f29e20b040039330aa1f382ca9e950e98073c1c41f82c71c26300c00544318ac610c2aa0c415107e53c415f82c1266240eca8689b0aa7f0ccc623553d907e3d3c15d8074aa773044217855d296210c600984ed086152c666390cf296154e65388a8d1f4a294a608cc110c9210baa9bc60d00c554d6a12886aaa672be42a98b08aa630ae415d8f24a92f01dca4b4c11885e30440098563088e10c2a97caad15f6026453d552d95ea2bec9498af0aa432bcca908afaa4134824543552b985a1b9aa74d4cd29125084a038c1929d249f404c8a7b2a4629e2a94c2f905e60d340635167a2ce241c063952786ae0bcaa92caf71a6a2c1aa74caad155653a42d38aaeaa47169c5ea55219efe2bc2a8fd40110d954760b1816505f153d603e94f4a51f2abc0688a3a9ac712049474c11a9c21ab4350842f0a221ba466390cf211a132425b84c50e2e1c84608860b1ac5545657b9515280d5416423884514f553a65ea8aac9ac7500444885111ac610649f294052a0a4f8c219951d120e0bcc05094e8aa0b4f94a028419280222449f195052a3b512ca015505a2ce5414a74c2b929b9358e28894e902c623a49ef80cb019a02740d58d62a7bf0ad49ef5519838e01daa74c7e3280223a41ff840129d220f42ee9518a9d30ffca74551b8b6e16a45215519a2ce14d492e91bf20864a447455517856a0be2608c60b182154564298a88aa230d34179550d908a34d2608c511211a4f8c9e785f707b61834608951111a64f3ca26950d27ca545455d839315a154569f29405279e2d5ca7b5511a89a17dc20994e9107a159406580c7069a0bcc1c6950da7c2501444e4c118a224f8c3068063289a17dc60893e52a1a50142a8883d2a2250149e79513a55e21b2a88cabb16662cac55182af1cd55436a7393e5280a5434a87c8d3082d5436a26827f04f227ea608d3e31821542e5698b2d1676542694d8a8aaa0f0d34a3b4c1188063042a74d4e929e220faa82c2bb22cd540e299800e9e0f08cc006868d1e0d51ee15a947aaa03061c0c18075058202baa7fc399072629daa7ecf9f1e722b42a7dcb2d167e311c53754f99566301c56454f790da2aec5368b2b21422a8aa7ac07f084153ce55e8aa515a62cb44f38a6e9b17362c09d54f1857e0b0403c54efa7822c844248b3ea9db2c84a75cb33186a2cfaa74d4e71c8a002c21854e780fa060c72285f4a9cb2c8459f8a2b1671538e5778bd516415386217864929c14fce53393f31635538621783d3197e158c0098431886217d2a68caf3293b25ec58153e195f22c247208b3e9b0341e444c49fb99d2099a218c15b030604ea217c42f08624f8435089fb14370e5c1de83bf06e2018c283875693f710bc9f086a127f210c450d83db29c253440c594591b021c5c3918469280227ec4b04d81a9a2062c218842f27c21a849fc94e114360f6ca57949d0a6634b400791bf1102360492d54d1a9c210bc9f086a127f21ab42188a1b0dd236e45da938b290a26c403c803500721394a57908d098e1c5c81d85a128025342a70d3e10d4210c421794e1117a52743a985e306f637caa70c43108220ff4206842f27c21a849fc86ad143636e45da938b136201e401b8039131a26b44d284e51236212c8468e25207624f4a6fc32f188d536e8e482f893f727ec4c65411a7422cf29f0c431085e286c1ed83d327ea47bc9c593e1293a22f46968533001e536ca08875706e222a2a6dc7a308e601e44c694c51e2e40eaa62c7250e3a1faaa4ec7510eaa20e41bf85f2a7c30a1c5b48076a71717ac2f8883906fe1d5a92dc00b207600ec6104d818e3e3602218c42f08621a849fc8a1b0dd24e2c0c58f77001e4e142368723293a46fc9f0925aa93b062c005903b0076003c92e861907b6221ca6b9497801640ec01d800f136218eca628bd4a71710bc21886a127f2286c3748db9270a131c25b846d0e46521478589b1006a259c2d0803b136a51a42d4839727c2) (q (ReplayFast.packedGroup 6 0x71c03092d6ab6f1904003899cab6b002c097959d00c556ce3159594ab630e8c55455afa07646fc70f8c8b228156b604791be91df23bc5b754df931a259c49e894d135a269442094de86c30d8408b55ab9526337454e525d86f61ab435080070c5656ac41e8565117e234cad293d30be252bc29687172322387c81e800d23f24974712831f13ce46c2ad5c62b282b0dec35085eb0bde52bc26384c50cca0554a0a55a990da5382ad3c83d04020c7aad2c83d1f025122ad0d405294a2cfaa4bd4af270a568c00654238c7e525aa0ace13107d10be55d8a6d16562b444f38aa286f732fc1bd856508ea11cca1983d300be131cac1842ea5c34b840ec4727a8462992217c37b08ea018402f83d30aca20e465f842f0ea21d5cab2925e885f1c9c1bd83d3197e159423a805f027617c423984c9098e50b4454842f000e1ba4315865111be18a473987290aba508430c8565107a20e485b94bf232251247c08f4505d647aca0a5567855e2a8a85bce151de63baa1bdccbf06f6416c84d84c7098a18b485b85eeaac7214416d437b86f610bcab38728a82b558c583941515ed558eab19412aadf027401a5563a8ae324e4218aee86f71c9c65f80072ac618a472285f329ce11d41bd847508e6017c03084c70992384c09d91fd002222a4ab788df0ca20f3c08c83631c191c9e64987271072159465f847508e650cc1e9805f00c2131c3a8875724be5636ab295838c5a55eaab2c13b25b214cc2f84727885e560c65f94ef0dd2559431394212b421c9c79484c7099211d41e9805f0be6539c8fe886b10da4d6c190811d2a362bbcac68af8ab471d441408756ab43559c6494b4b969621b28b8c00b237e389400691711d15378e3348de2a53f002c8df8e25001a252400b876b253d567e03d87eaab3b1f741178752ab3704d403a534585824d12accc76b1a2d565e7da86851df2190445b891b0ea609f470a55678d0a3be465f847507a601843ab905b25b2497a649c42f08b2559c65f847508e650cc1e9942d00be131c2b2855d10725134394957b0c3218ac3168629284252fca248ef319265142acac8bf2ada17aaab5d56b2ab9564e54d84a7154156462538aceab1f4e4c456558d95ea129c5785567885e001cac19566ab170ae45e2556d8a5a3912ab3c731096e131c39484590dd232fc23a83d300be01842f585f329ce416c30c8f5d23fa384c008859f2ade079ca1095672ada4abcab555899f3a55aaac3c6290019561617b82f9087250baac1ccbf07a618ac2f5442f91b610ba668caa907ca2a3a217ccd1085e20e41e98f4aab030cfc4dc557f95762a8c6e58b40885f239c21755758d1a4b643a9442f997e10baab9c68d04661d5a7b3c12b026a3d9c0315207830204d418f81bd00e9216618f831710b200d2217ccd1255a1c6c46792070dd253bc2178f4928020f4c2f586191d1e55ca903ccd1000e481aa73c5eb2ae217ca956d09b0e5a1f0c6af520788ea0f4c02f80610bd617cc0c28f5d1c2647f495687551c6e0c7a7b3cffb00e9394e84582f89b17394c9034cd1800e11643748d8b2aea20f42ae8565197e11d4239943307a6131c264871b11b633427a2c83d063e0c5c1a68f4699a3392c02f94ef2af61864abf8f451ece2c845998cd1167d3d9eab394211122539cab583211ece047aabfd5670c5a18a4abe957f2aba259c81d8351040203c418f557f86425084ab5557d86320c5c01a820123f155ee2f890b7027555e61ab811eaaef0fac54a5575997e558c239847507a617cc02f8f5d0e36355c055883eaae72c945a08b2f14e22a9c9ad8843066633caab8c185211555be41f86cf063d3d9e0d58f66aadb2aec6e58aa2aad753bc43655578c7218f42cf8f2f23f2414c79254e7a80253bcaab94e696972d2c5ac8a72aad32af41f58aa4aacf53bc7ad5565997e558e1e985eaaac32acc1ef8ac8aabf2af41ef8ad2aabb2aec56883df27f554ee55b83df1599539e55d8aa307d64fea6c5c00716d318ac4ce442f967e29bc552833329f50dee02f8d8a86df53e444e8de51cd1001e2178511000e54ec2b1844708962da4a73837b0d5a0dbaaaccb2915c62c1455093e721da2932aa9c8af27274e4c3d487a7164d4e4e59487b316610dee003953b16d2158ca73844b088e0dec217851108b211dc392871d0dd2158c9c995370bee38c4aa993912ab1556e3148534aab33d6c9df90791132533aaa9ce3111b20ef420f950308e220faa9dc42f0a220deca9d86a10d5a42326b1cb2f15d22cf45538b0b1ac62cdaa9dccbf085d11c615b953a86fb1c7c392847086df1834031883f06fa0dbc2fa945b2a0709fc13c8266a8df2bdc5998b3917422cfa9c9c5632aa651ba9bbc75f159d2da622584470ac61d5c9fc8b6906fe17d40c5950297834e4ca2b937729c639045998bc116710dee003837b085e112c22386490ac651baaabcf8b10d953965908b330cd65392aaacaef15fe39045905553881e18fc0075551846a1d5aa37d46f0be9553e57d8b0b2a365432aa6c535001d552e4358966a9cf062ca735549907e0b141618f24aa8f1a8441f553b858607a2a87c63f0fb63bdaa6dc63b27c5500e15b94da86f710bc00385110dd232fc66386a10d5a12dc26287170e420deca00860d0c16018caa287e32a7620f42b285df0bba175c29a95472a1e2d74a6e9403283a) (ReplayFast.packedGroup 6 0x1c842f694c118e25004ad085ed1fa653065998a6d16564f4e7e08aa298e337fc091837b01ea1c8438994012b424f54473846f295e513435686e9285e3f9ca6085f10aca4f4a2f6cb37165e29c455381f50ce231c21ebc37b01ea1c4c39093d5000e0f5c31385ecab9f3f0c6ac45ed88de017ca57855d0bda17c48fe8e130b460c7c24e807f04155736aae8b40ab8f0c5c084831eab532d045388a8d067e325aac2caab07be2b0299ecae9161616b4a4a43d786f603d4390846f295e37fc38993d502461ab422c86e907ae239c99e5415957629b49fd80b715114cf621b95a128021ba484c955c983322c499e953a886f500460c8b4087af56841eb80b1211617c421b88e7282955a670891f906395056ad09401289a3f9caae533d8f66571221bcafb295640642bb43d7856a561207ad3d5024637fc1bd800707ae505407a86ad11d21cbc237806100be52bcad0855d0dd2189c2f8908b23fa4f4c70985a300221b54368933d048a0a24a5082f7086e0be2a60d2b529815056a0a8abb16662d0459c8fdf1545544e19082faa82b03d4a5695692a2618647b0cf61282a2adaa89c6e90d5a52b407a846f00be52bcad085f12116384ca895569968629c4a558aa70666306aaabc84116762cb4ab49292aa4f2aec5998b41167237a456840f581ea4f262ae862727ad03d637487172b4240545ae846d295a513435688e92896241c9e480f701ea029ca9353c98e2e5134ad093e5295a4054a2584c9098e4f240d59578a7931ba4add9382a02b2cf45a08b2f1ef329c48a98aa687af4f540918dff06f6001c1eb90150e5e157435080071ef203ac9e480349ef3571c7bc94bf29e20c7a80ac55d0d5a1ba426384b70e2e11b49eb95572b42500419095a927be4052ad4d4012b4256a2a8cc56524b90f5e0918dff06f6001c35086ad27aa54641eb55cb9572026454355c9956e02645425357814a00d2925d24b150d0f5e474846f0a1a017ca57872f07ae47f42f8862928d652fc10393572b4a17ca80ac86d280d0f5e03095a12842571c5fc94bf053e0f5ca4490150c52453c18c85cf087e1992ae3ce6d040e01dc160831eaa3337fc1bd86ad0dd211b447493df292153f61008e10a9235684a1094fca7ab048c6ff837b0d5a1a8437493d50e421c4ca485017a02e2afaa4ad40116822734435549180fa3914ae0849d17ee01ec23780610a1a090ca48820f2a32071c41e905a97ef15745fb549191ce4d1403d80610486017cae0942f0c5a17c409a817b00ea54a433281c7019652442e781ed26060c84a4a953b1a26571655a83df15954f560918dff06f6001c9ea55c183125702ae1cabf16862b54a4d8e06ab8306042f853d5a7aa01f472286ad2b8211bc28688e90dd24654ae1905aa033406457d55c38b4a52b4ad0944d107a15742e795c316662cfc59c940706ae0bcc1c68ec8ab8756847c355c1898e13148ca88e8a7ab4d1403d86ad0d4223a4ae0846f27aa017c03a8d890aca04d407380af17f20332ae0c4c7098a4652a8cc075026a50fe31685f0a82b34cc55c49cd968221045a1412386f6048c39086a106db52bc7a541239bfe0dec35080070dd2048c1b689cd0e2e3be4a57846f270a525c3a895730a1a3ecc474905b0aba56848ca81a30b9e110c1ab94a0a7b34f4455d49cd9bfe0dec35089cd2ac94f4668f8aa2a34313ac8d052d7845e308614b8266939b4b5c1bd95a1098a131c6ff836d0d421ba48ca89cd282a20fc61082bb29413086ad094a1295a4bfc15c9409127226941f58c20939b4b5c26284c7232a0dec1b68dff0d5a1a8441e8565139a481c275862927b127362b2855d136225344b38017127a26d48d885a906662732903d2d927a10db66ff837b0d420db4ab2836d06f61a8400391579df252bc9c294970eae0afc7369207031217c2803c4eb22ad3c2e546833b15a911068038ace86db048c6ff837b0d5a1c5c23695a1280223a49ef9489280e11b435693df2a5e1ba41b6862729ed0db626284c7232a11b425b86ad000e4f8c33281a90882018c133822f04663c2c03c8977287d048e6ff837b0d421ba4a8c92d72b821c5c77c838d2b4252bc23794970eae14343169195044e17c42d281231f0e2aec59f8aa3110e0abc1b655c19bfe0dec35095c12acb52bc23793850ea21d5cad1805f0022559403e87eaab834b5c6ff951906f61ba423695a1120e5282adfc1591c2556f641f82b9057654f403b95aeaa330dec350800725ae546438b95bd120e0ad41a58507062e1b4c3a85519aa321cbaadec3d708dd54666ff940125ae0dec26384b708da5684483952f280e5224a8c95b78c4e4f8aa8cc46d120e1ba4a7b5015a02a0afc1608939252225629cbc4eb272d4f463a991912a321faa4bbc83d2afa25dc92e51958c5a465296bc8e91bff23146ff4bab96022eac524525d907a0c7c70895a7006d458645f956d0be137fe1bd86ad0d42001c374925d00f61904adb92d71f6a458441e855d0aca22fcad0807511a61cbc26384c508da199415093d1031e06740be81a1038e018c107826706320e341908dff2b7756e45838af70b56293aadcd51b15d616c45204dffa79e21ac5368b391bfe2b429e8c74d046617c40958062a2c3497432085ef22c205ec9e894aea5af190403d807d0d5a1a8472285eb107a15742b288bf00ea1f9c38b86d308de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21e4abe94ddac3207b40e394dcac331ba4b0a9393277e4e9cb0c961b1c364a547649274ac372a744a78aa0ac332b845938b03153e585e2408ee2ac2b2d0c5978b3d14e22b54acecb37293630425a7c6ad01ea001c6f191ef189a2d3c7f8871708de017c4b9959d2c21584e2ae8e0aa8d7157435686a128d65832b08c6ad1fe223a2a0dd41b0019583685b95a5297d582ead1960cab3b1ba49c254178c8200329c2d1ef0c5631642f88fb5117e493409b87a3001a40f48df8e1f12ba01cc00b4b4f81ea0adc0038de3189a582c8f786ad0e4211bc02f88cf0a1a1a848ab8f4b169e1864314862d270a003411b838b0bca20fa9c2d41712cd2d3e8ab849f280247bc4b995a10dd217ac2f88665026e06b4401955b2b3a0414a8c81232c1e21ac9c28b4eab3b5004ad0950702465674b07caa315a20f949fd560da07a387c655903a92e70adc1d78ea112e5582e07a8c4d000e378c8f796030e5d582672a80792c09581e9c993bf115958163a895a30fd5580ead086ad056e11b48e494030706368c09887e52a5208c4b00c967127a253400b91531349378e15b850707a6472435683831b46500c09c87e5046a08c4a4140f581ea235c6f155efab8203c2049c2af012557ae03b807900ea45c24f9cb2d16462cec5378aa50f5227caaf4c4a7156556361038316aaf755bc8ea537fa6fe29c26f1c0f511ca55ec07a944b08e61c7439284c708ea018402f83d3286632fc9c895e9000e116437495eb2bde50a46c58de32b1a54bca0495ff22ae199c6918c02abdf1ba4af593812bde533aac6cda50ea2497c3ab85652b1957ae43c837b063257048fe85f10be618a42b2957caaf703d4a2584730e3a1c94263847500c2017c1e99433197e57a400388e5285e55ecaf581bb03cd55ee65f83d308ea018402f942f054657ac0f381b7036a00443ab95832af61f8c314828922e1378e9c88b2516862cbc6f18b3ca897512c46b80f4abff2af45968b3b1fba2a92afed291150e2a0c7ee8a72abf712040fa95f98f521b22afbca8f2beb1ea464055f394aa2f2453955f1a99e2d0aaf7d4291f7e53649488a8314aa29dc4f38a72a9b3296455a8abf15722aa4a6c8ab681270cc40495565959a2a7c59389e714d13696ad191a11b493efe55f8b2f1f7e29c2a25c0f50e461c5438f86ad0d4257a4003908d198e55942868723295e331c35686a111ca017c1bd942f2bd620fca66837b0e3e1c543f1944d0e461ba42ae8565093e556ca2588772af6560caf6544ba74e512c2f655edaafa49741aa8f46abd70dec1e382f90aca539aaf4c8cb01e9579e3a4883eabcb212470355e394d62b3c4ef8aa0abc30ad41a79477107e06ec7064eb79d6e2a1a9e8c29522bd0f1e17c82f306b6031a1bdc83d0be6416c70940f581ea182c07a837b078e1c5c66343c781ea0dec1e38721198d3e1e4ef8aa2878f0f1c07a85110bee0dec7c38b2b16822ce43d48b3f1576500435695a1280e301c56893df27a1577e41e95309f0f0f1c07a837b1f0e331aaeecf4911393e1e86785110bee1ab422c86e9099212dcadb8f86aa1b3d2444e94ff157e29d47148aa89f0f5684a00943d29ee56f4ad7890727be54347c395b901820d5c17982b9035601d48f5550d920e528c17d82b905760d5c4da89b12b765432aedcaad1c822abaadec86d068a3f9aad7cac31c822b12a7bd4f72a5d5676435886d1fce56e419983452a0e2a42a58d4ff2b6229d21e3c0f506f61ab435080070dd218ac66394b1096e131439083c711a62cfc55d95a10bee549e6038ad0a7cb03848fc43c78a22183403183c70bee4f3ca1e95a10c1a234c9f2944d292f227444c8e690ebe2ae46038acea7cb4f3cad0959d2a1e0a84133823321324f94a4b85652a7a002aa4bc0752b5d4f9615a8e0b0aca54a26ffca59156a2ae48a98a8e878f1444306806304ae0e349e795a10c5617dc46983d1078e51346ff883d117e56943f3945f038e07b44368fe7068a2b34567894f15953f9e5308e4114bd37fe705889d27c90f1ea8787570bba382cade436d8aba2aba07ac37b292e37fc1b680f511520f1c46f8713071a1ba4a57846f22ae017c28694212a4e455ca108fe715562ab46ef8ab89fcf455caeb8fe7108a2b0c57a8a5f2bb30f7c9a74fe7a2ae2244aec8fe70bd55766448856522ae3f9c43585a52af5575e57d94ab17a957566ed8ad0aa2b211c53a8a77247a376aa4bcdff06f603d445483c728ab236c397538596da4ec28abc55d0c4e17aa1b6c37b1bfe03d445483c70d42001c1b68713270a29b459c88df11520e3456882951576455c6628aa2a70b0db41bd8dff01ea22a41e386a1000e1ba446f9384a24329548908a72a70b00ec77c94af08de4e148ab949700be1434008862d2af616945ea945510e50db61bd8dff06da03d29eac7a91bb52d2ea008b4a9cb32234841844111590db645483c70d420db439743c78dd21c5c2368721280200141e3951519e7541484c4c7181320f5e6ed8a7682472d045978a7115d22a9c58589cd066616b467940f587ae0dec07a87130e424f540918dff0d5a1ba463895a1295e11bc02f8e58aba72cbcae8ca71255f54fc5534e598aba500431385f1211647f47098c290b46169423c95d1255e2ccc5958e5915454abe9578870aba32d0459792af19e531c6374812306f603d43898dff07ae) (ReplayFast.packedGroup 6 0x236c21f43b5800e03d426183b5087e11d4030887d03d615749e7805f285a0f4ca1993f70aca15743748967136225244da85a9122d10fe1da84c30e510ed6261847500c250b41e9943308e6159441e80f510fa001c374871b03d610fc45483b511fa246472a896712b200dc42c896b23612466a1f856510722d3cb06862922c123f623a806110fa11cc0f5871b285a0f4c2b280f5000e565c5e689591292005c49e908912b910fe261847500c221f423981eb0e36131ca1683d3286615942ae80f5000e1ba447e94212bda15742b2883d10724e645a794fd2c1a10fc5368b2115124224599443f8aba20f437486292ab6199436988e9087e06ac18b95bb12312d3e03b807900ea52fa47ec4c308e61c6c1e980f5000e1ba4a6a44c38aca21f45a784c726e61c4ca0b94250986259c4d8895b002e00ec6ea44c3a6e6505c38980f5169e131ca57943f08de13dc26185a50d5a159441e887d000e1ba42e88e55179a51ac9df85190c5245841c182272c06267c5148a6d15ee2cfc5a0946f16722ccc30287a70ebe40c439b88fd0e75580e2ae94212a6951a659d87a71685515694a8aa0a6e703d45a784c7295e1574a1f85a50aca20f443e86e9279e5154a12946912ce256401b803500ee01e49b9546981ea21f43568b4f098e130ca57855d28aa127c237806100be51a2a91cacb07ca2a729c4cadf158233dc5494b4f8aca15743748b4f0e2e548c43e8b4f282e509438b846f0a1a52bc38986ad0aca157407a800708b21ba472a8bcd284250fcb08946b0c5219940d595bb10d62bdc5838a891816293a47ec67711f945868b0883d107217c429a83792711458641e88390da614cc0e383790be12f3641e883922c22f3475d92c12835505e2b287170aba1ba4a0b952392ce26c44ad89b50076548aa0bc0f511521c5c237850d295e1c4c3568565107a20e40038e55179a50fca3586290be20de40e386d50da6556a5e6c83d1072505c1c581c70bca1b4c45f4b4f8d5a15942ae883d10fa03d437493cf169e52bc5e69425287e580c4b389b112b200dc4ad803500ee01e44da85a726e74dcc438560381ea52bc237850d00c2017c2ae849f10fa51a6003872f27ef4fdc47383d8a7ef50fc41e88391d76506c401955aa6fb220c56592bf16512f36a2a8b4f81ea11b4965855d279e159437494690e4211b441e887d01ea001c37493f7169e18a431685e5179a00325a7c4c5107a03d4003866526fa10f40d48b4eaaab08c403153f78aba4f3ca12862b117e234c9fb8e55292b525459f8af9165a2cec584954b8b522e0aa4ad09924f94fde41e956d0bd24e1611e838a9e8b2a6c56483e527ed378e15b954696d32b243b28acc969f4adc031487d81ea001c43e8511197e331c8e487170e461c846d181390c16580a43ec00701ea378c3748c4d23de2d3c263847308de1ab402f897310fa1c54389938511d121f65a784c708e61ab407a80071bc647bc15b8b6910fa172c7334b69800e03d46f1915723de2d3c263847308de017c35689730d42169462686e92b424f3c3978f4516d2552c15b91570b9e5554626864b2929555617c811505e552568ab85cf287e169415b85f106f2071ca4a807f041e541c1a6810b06315256a4a93cf2b4249d4435960e9e8b3134ad0943f23de25cc72a80792c152d3e07a80071bc6313422c86e9169e11d42399433285a4e440308f450e4a1c74aaa5161826e19048b05555a3de313415b88cb22ae50fcaf593a71caa392c3f1955b22e208dc1c183af2c2a0a8c9c993f319e20a22a7ec68900fa01ec09b87e907164a7e0de86e69e8b2d3c2398f450e3611d4030805f01ea31340038de323de0adc374929f29aa53f41d783832aaa01dc1205555856e0ebc1c191ef036e25caa7ec71b11d153564699384a53f03d40038de3287e455ca1691ef189a1ba477c95971caa46b4998942112ce26c42d493c299572c845328cab159149d60068201283548564b3807700f201d494f4f45969e11d402f80f5189a001c6f191ef056e11643749157287e5554467962329aa3d1441c868f12e617ac0e09275281a18a490a957d063e0d34af754d59c964e440e4869b24e946065998acd140629a27a2c6e901ea001c6f191ef169e11d48ab95552866588c02f942d11ce233ca1f9157279e47bc15b86e924ea50347a285eb0c525354006941b040248527a2c6e9119e50348f7915724ea0adc90a95291e8a460290ad3cf29fa58947208b0114c22c0c90a8a96ac4b2bc452f8af3242a2a52a7ecad1277a0f94551540da81a2d027a2d157056e53f42f280551e8953f6a1f85f106f2200c0e3955b29f9588e9e795ed9caa5352aaacb4f0e5150fe09b943ea9bb2bc42d48b00a4eb4f3caaa4b4f81ea001c6f191ef056e1a843568b4f0e3e1c54391908d00be01842869275078d505e1bc823722c24f2ca0b5275871a3c548f78c4d056e232c8ab96092bda38c42f9837929ba586493a9620a9bb1ba4a6e55eda2ae127c46587e32ab63c548f782b72bda5864b10962324eb586c1f2927510962b0ab11cc09069e5704abe5621ac32587e9c993bf274e22bab0dca9510962a92b0ccb4310962beaaf6d157093e232c3f1955b071a3c548f782b72c3618b42f295ed071658640f6941b2c3b5124120561b8dd23c541c688cb22ae127c3f1955b23de0adc2f8813706f2)) (q (ReplayFast.packedGroup 6 0x32aa48cc80711ae24624c8d4292b1d246607a863f076a22dc7f285f306ee04c4403887d1232551c23a8061119a0f6248cc0f5076a201c31f88b71fca17cc1bb887d071a26445e2861908b21ba448c9547277e4f1c9c988ad291e21745938c35163532ae71893ac93233f948f7895d12b22634441884d1322232471a944093233f9465589908c7f22dc40383b501ea21f400388a90c7e521ca7e82c3256d18fe22c8fe523de416c6e0863f1dfa0b0c8f9800c9dfb1ba44ae8959131a213446480170ebe3d5471ac95d002e1d7c3748715129a442449e4dc19fca416c6e089910586561a4c8cfe523de1164374895d12b2263400b884d0ebe3d548f789610dd21a8438a89909b833f9482d84590dd21c7c392871919560b0c1c18237001a18e49e24cab8e321c7c8f786e90d1e25744b08991929a24f47188fc1134922de40383b501ea001c45b8cab176a17ac2f7821120622f1c09b837904c22644af388be9323141c1be84eb01ea26443469161240d2646283837d09d601dc4c887530d4238d2655c80711ae246445b88071196001c07a95b3076a32ac6e091ef2b2e38d634295ea9b8332ac00380f52b66201c1da852b1c2e426c38e9423107d32ae00380f52b66201c1da86a10e2a4684a118df292334e7c40348b7900e0ed407a80071d5a22dc4548919176a17ac108807700f208d462b88cb13231faca6287152135246640388cb116e001c07a8ead100e0ed448c899123de17ccaf586851c6a1d5a4c8c5e721360e1438e82c52bd5246645b8807076a1a8438a8723295e369245bc00701ea3ab445488070e3e03d4392909b23de252449e8719129a116443e92b31c422562403ccab12320ed407a887d000e1ba440389912b664aac45b8dc11c2e47bc4b38959129a005c9fb8efc9b831164acb8507259256cca128cff1b82485245bc91913224aac00380f51956201cad9887d08b222dc70b88a923de509490a48b792324aac6558807076a4684a759605116e1d42a75ccab12322644955800701ea201cad9887d08b2179c4548385284a0b1490a52aba556001c07a8cab100e56cc4c883b510fa1ba4a7555b39caa179c9c254eba9d620ec70b91ef12ce256401b8035063e25ac4d24e179076179c70b54eb87a6565a955ccab01ea001c9558ead85863ab2955c919100e32ac1da80f510fa001c37488a9255533feacb85e7270a4684a11838b046a08ec031816119fe53aca2c4cffa80250944b38cff12b1508e162837500df01dc03744c3a84a5004261960499ff4fdc43649918d5a1a844038cab12320ed407a887d000e1ba44c8839719fe4aac161823d1d76071a955d4250c56500495584c38bce130c1c252aba84a47bc82d92ab12ce3f3c4ac4cff995626441cb83b50d4246843568807123203d443e80070dd233fa4c8c6a1100e32ac48c83b501ea21f400386e928462644a0095970a0e179c9c292c91be65094261c2c5057a130aacbc5f306f21d5a4c8c3b50d42468407a87c50c8237043a9957500ee26446f954238d5a1a844038cab12320ed443e80f5000e1ba4397846d2592468467fd4232c0a179c67f938585864e12a75c189015d508e3208dc128460b0cad94dc18c820b1409c917d28b1201eacb887d195640c4a1280f5076a084411a85ef026e17ac2758919000e1ba43948dc1280253ac1c18c5708e2201c13354eb976a2f1c1d8826129d61a34ad9cf511f020032acbc0f519560ed410882350d421d4c356887d206250945da8919000e565c1c1826705860af44039600ab2f32ac07a83b5178e37caa75d09912cd32aead988db1955510e53387b314d132aeacb944310fa56cc48c86e928024acc22c88e7195653acaf6d2b3213156ce48c94430e51561e1c182372b0d565e1da80072b65510e1da80f50d42361ca2154fd8bd617bc283813100c5538654f83e51599535684c94e0a8d72ccc59c8ecb167d510e1da80f510fa001c37494871fca47bc4b38959108e529c9fbc035006e0c84194831d134933fea1293f6923303d400389191df246b467f82c3047a0034a16c13707154ab638d92ac99ff246467f8685076a03d443e86e9282e259c4ac8961127a211c19f8c40a0630ed407a903104214fde9fb9417858a20fa9fbc96712b224f46c2c03b1f9d33fe77c80072b2e1f5425b8ea7093524661da891901ea33fc38d909b0dd221f48f7939508b225644a4895d127a19ac6c253a5a8860e0a9ccc52f0a661b9a67fc919076a03d443e845908ea0f4c03091ef20b617ac0f58cff0c524dce16191618d12506c879c203001940c61de88a89bab08c40e349198e2e03d41da86a10e2652bc8f785eb0c5620fc47ec2c3169d130e7e98966876b0ed446b8dd50aca130c1da843f08e61c94af5847500c221f40f5805f285a0f4ca1980f5000e50fc47e89189bab232c1da44c3876a10fc2b2855d107a20e407a80070dd21c8ca5784c31caa1d4401b895b006a4bc44da893d0f460c7c24088631c5e46c2261c3b511ae130a48bcb2f15d22c2c55390ed14a5130e41c83b50d5a4234286806100be157421f8723093e52bc38f80f510fa001c37484c31196245a5e6c2a71cd5245e3f18916923320f441c83851d7617949d2941a922f20f441c943f2ab6506c75d88fd91ca0f62261c5650aba256c97889b5002e43cc4ae443f8e2a1c7423943b5876a) (ReplayFast.packedGroup 6 0x38c42fa815b026e018caa893d30c16194a32dd019122d194e0ad801301961f8c79d86e924424d9c6f192cf1842003c29a85370ca6196c08c921b2ab20a2c9d987fb0ffa4e4ca4d53d3a3920adc1e34de3a99a17dc9d993bf1bc5433e122860b28023bf41228511000e1ba49e98063026205945c98385107a0b0c16285f5290613b4275823b219e3c949bbc07526ed4f4e4fd86a11dfa091400392f5096e131423494230fc64f4c29a85dd0bc24f229e9c007048a1a844fd92f508d2508c9df887d00ba5684a0086ad1dfa14442fb86e91b8a52cc9f08de318424ddc09b837d00e94dde81d8fb7801a3eda97ac9fb0e5d378e44e889924123b9c1d1937693f73bf4003871f133a1ab477e82450a221c84a57846f0ac611142fa815b026e018c6f189fb077a2044401940d25e927ee12285110e4252bc77e846f0ac617d40ad86a100c65544ad085f70dd227ec50588e72be250049e98acb165e38a454153d39fa62d0453693d31665513e52f81f515293b9e59b8a851c522b3240ac5630bea04dc40a944f1dce003a4fdd5a10d421c84a5782450a223bf423785630bea056c031955128021ab437493e111ce27ec3d1945328a22cac7208af0a8a72c1c7cf886d160d5146a288d9515ca390456b5451a8622cca4fdd3bf2b4209142888efd0ac617d40ad8063026e11142fb8815289e003c11689faa89f1514aad4815902a0a64aa651f3a8060adc12a91f2a847554411a85e109d60df485e9423070d50d63b28ac8a81b08b4aa653f7807200d42d053c98bea0df485e82c529054f1e38a871d08ed4eb6a1493aca78b2bd454388532b954eb65978a71166e519455353ab9676212458f53a994d62cec58f8ab9150e51e4526539fa59e0e1a95bca5f15e62bbc8448a7aa557218c6ca4e519ca229ec4278a80a43721e422152158e3e1c9423b510985024422409c27d10252e367078b8ca40f0ad4a944f6195be16cc5784efd8c920912649d45719262bda729c86d2a492626aa78b4086fb0b0c118838a848b0df40098563088e112c4c482450bd5262645485f320b620fc1bb8988848b09144658efd1ca60df4223844b076a09147f484470ac6116490392150e3a189ca2686190dd23d849e3521580f650d42f9520788d2189c30c8715288e51347b0509b8a661fa27f4c6290c5a003a77ec37d088e112c1da82451ca6239477e4f5da74e563ca234efd8ac6232c3138619089611643748efd1eb93df6746911a9ec34e9cac74f5da77e18647188e8d107e0adc88d93aa9dfb4efc22584690e2a38c49d3911b288d370613d8dc098434b3c61080629ca723841224c1b98322b642da8a429833169c2d58a3e88e326247294245848a0df422385630bd510de7be8b3e848b0df42238563002611c412285f320b6514a184caf70aa62c1a14dc33315290916315837d088e158c2f9847108960ed4a73905b000e091414d88e900263d7402e89890c32005422c86e90e62079c9e4942128a252447b0834b05f50a6e003837d08e2111c22583b5048a158c2f980131eba017482d898929ce005422c86e911ce0a6c38d9401278e079caae956b2a2633ca14dc00706fa11c42b1844708960ed42f980131eba091402f8476848b111c2b186190dd211a4122872f22ae508414d95d716810a6ea1094911c1e3d82122c4690d5a005400984470ac617cc7ae805d048a055482d898929ce1ba43898629001e0a6c8ab9401289a186418484372a2e17b2184cc1911590a6e389829b0886200c144820d0612551a238c47106fa112c22385630be63bf445444718c5611c2409c27704cd11c61be844708960ed42b185f30262416c4098c1b08e2426c3748c1b0c52003c225800700c608b4a068fe9056e47ce8e4838288e3112c2b18efd0262306c314800f000e11c4031909b88ce1cc2238c22d184211c41c14fe98ac638c47f44c1b8896158c00386e908d638c40318c1b056e472484d8382983752b47f48b4116864d6ca3e8c1a9fd352b430c91f31fd22cca8f9d4ad2b423f4a8b0c3b11841446e45888071a66515261acaf51c822c12610c22d1841204e1be844708960ed42b1905b0be6204c22385630be60ddca27481390261c4c40181310896111400a80070dd230d415b838322360184120910984fa1b9a818caa307ca2b427aacac918e62a6a61ac44b0ac638c461a8a89167e2ccc5908a6d1aab075469b4c35a95a5622409c813100604c430c800708b21ba47aa837706f240c4a7691092392119c3148627001e3554144916103da30d49d451098dd211649e391f3259e119c88451f3a9da5004af650318ac6551a7aac00708b21ba48188f5529de3d6c81884590dd253b415b83832062500430c86e92236119c3138d5522c247cc9a393c2a3e72bac56b921b15e1458658d8add15fe531c577511ba136018a884d401277e1864313947f1aaa22b488493b89aab35545705109986a446a6aacaf3164e2c0ca1d8d549eab40c400a872d03d2119c7aa509b845a516a818c6ad08d63d563148063001e08b497a4efd86ee20fa6e0c2770dcd24661049398916f57b4a764807959a31cc54f463f9c822bea1dac56320b64684ad1800e86fb201c1da80f510fa001c22c88b70c7e0e3448c85eb0bde521ca7e8bc70a0e39141bc8bc5077a09841be807f1b824acc93995951c6b4efca204dc18d42))) (q (q (ReplayFast.packedGroup 6 0xd5c2024f658cfe45545d894011e3e2e643169425001a002c8218fcf12790d86091867f22aa2ec439080071eca4ab41b082b70d6e07849d8499d830e48521b0c67f1762455495686b7026e19fc0e489e317321d5c9bb84e503ca018c161938526e24dac20583fb02fe0d844ce537784c2077c1c482c512cd4ab6005903a9ecb048c33f8721000e1ba47b286b703c6078415b867f22aa2ec4a0092ad276247d49bb53b19be6158c2b28074a6ef19fc8aa8bb12b594ab62ae921da382084290ac163015d2fae2d98bea9ecb5094091872128021ba47b290d8a3eb0034007800b266216b44ad51c3857a470a7b2c67f0e42001c7b285a51e3e15745d88b99093a166a8aac7c922a93afe9fc8ebea3831824a9b4f658dd254d2681d21d03c92ec627587c70ea1048e39081230c32340c5a0862720322cbc5748bb11615340e39094010dd23d9468194012b4252e443550d990d63f9c4369347067e29ea7b2c62702453d2e4358873108229bc1a48a509c974d4c7254efd89ce01e276ac4e7001d394ea8e95289c971a842d14c478bea14248e48bc19b460e2413f82408247239c091499d95ee29b45448aa3149e0c941538d6c8247048c5da95a10e42500400386e91782267415b8c4718a74a5c41f86b70ac607844b34c4790d656f49d8499dab4250043748c47133a2c1a623c6e92b4242625fbc6a1107d2f06091855d0bde04dc39091570b062ed42d1859b0d4216fc50580ee971b2cb45378b3f15a626261a28c4686fb09841ec412391ce1ba400387210c1218340318989171a5684a0091c9056e078c8e582f90d6e0c8434086832ade0df409183db28b9048e15b94011b460c7c09c81232c1e26d44d885a916bd2e36ad0940128a62676a00899d21322cac2408ae493131c84304860d00c615744c491c9056e078c41f82f90d021a0cab785a30b06314c01c49898dd256844c48479133927162ae85f5027208c41168039092604ea4ced401213209145a049898aba486a43ec261070d1a863408683006909165958cfb1665001e1228511048e4f1c00340f586b23832003c2450c16001c1238efd01ea3ed445f956d0fbe1b444ce924d048a1a8443e92790dd21164a72803b29de22de4698de290fb04ec65f46a1800e091c77e80f51f6a22fcab687df0da2267492682450bee1ba4350927928de234c01d8ed48d431c5c663813b8ac6003c09b85f481eb091430582471dfa091428885f7000e1a8486c88b701ea004c2b184470bea056c8fe813b00c605ec5fb89c517324ab412b8253284253bc22c86e927c22e34474844306ae56ec4c4887d225a538a4e2c51121b2158c22385f502b647f4009813b17ee05eca1094ef08b21ba423b84c709921c6ca728bc111d24f84a7b95792b7522de35094ef048a144486c82471dfa17dc22c86e907a647d423b8475098e1c6c2b1859b28424f8430680632aa23d6c83c8dc28d43091c38987170d5a1a8477e82450a2217dc00384590dd25684a57846f002600542b184450bea056c03188b723fa04ec03e807b02f62fdca1093e1138a2e6412b82532382110c1908b8d06ae56ec7294b8da84253dca0349c58fd22e34a7448b780c6158c2fa80132b4238c4aa88137295a204ca378de312e63f4a409c59b0b7e2712123c2450c16091a329caf11c822c02123c6531196204c1228511048e194c90a939108ea158c00a801323ea0f4c77e85f7000e116437485f50c1a47f409d807d00f65814105889110f223947ad831d06de533a409c2450a22091c3299215272211d42b1943323ea0f4c86c8efd000e116437485f50c1a488409b8063274e55443f18535001e08b43f190791c963d6c9c993f30d8a07b4144828b0d2a1fd458f4653848e194c46787288ca70914288824708ea158c77e860d07a617d40098477098e47d486c84590ca604ec2cd807d10263d2cb0248138e521ba49c88f5b2802239c76a955c8ca750041228511048e183403183d3272247d42fb84590dd2554440986531e5241e4a1e8dc31eb5194e47382450a22091c8fa83d308ea3bf430680632aa2500400a90d9000e116437488b723920adc1c1825506fa194a40acad107462a22409c2450a22091c8fa83d308ea3bf4306806321b2001c5058729002a0834329c8031029091e122860b0ca6232c123437d9026082a123c2450a223bf4356837d2896158c22384450ca64854910801500261a842fb86e90bea056c8fe813b00c601f403d96050416091c47288910542099c1e88be71f7e533ca4b962110963d945564653848a182c32953679eca405a67bcab7157e2ad45548cf7151d0d8679d8360a43719542cd465386fa512c22284471dfa09142fb865324f24f3c46995a10dd2486a97aca6116022c0c54b81f51cc53b56ad08de28ca70df4a2584690e5e0df4a2584470ac63bf412284450d5a1ba476a8652a4374f848e0cde3219f549c55d46538bea194c47394012b4257346f1d5bd2b5d194e0ad91fd0b450df632988cb06f927ee41e85df21790df61be860b048921f659c8bd515e912de01d8b2b10ca2a8a1bec65313f61a8477e82450a22001c37492f5098e12dc262846929b621f49e78de32a1e470430680632aa217841be90bd058a4dda6f1c8d3279e5684a4a4c218caa536a329c9fb0d5a1a8477e82450a22001c8678723211a52bc0098563088a) (ReplayFast.packedGroup 6 0x4c485394251696459c84c8b2b16722d04536912915a1459e9679006a14f04c415b91c92a3a0e2464187470c32429a5a5c123100a3e443c38785284a04c43ad940116962d0459f8a892462459c9678c830c32429c3a384eb273e447c1fc92aca2cf2d0478c8ad0969704c4a0086e916964b3c8e08c830c32429c3a384eb09da4e7c1c4911f07b60fe416191bf24b6220474550a7a3de17cc41e856307120e1411e83db24d2535a641c2110be220f43a3838898b72a2c1948aa4979b25cc9328881165a2a9456987a923e125ce45888ad28aa1ea4a914805900a40c409186ab11d22f343ce805f0a1614548f78972979b0ebc15b806100ba09645ba84c322cd25de9c98bd2900b40c409186a90d3e1ba48539423100a0af450583f716ea1e74285851512ee2cac5a08b3323de0fdc15e86e91ffe2f324bbc1230d52508c85386e90d3e40c440282bd07ee2dd43ce85150a16143c50594250fc64efca0089770c32563c62d4977a3de0fdc15e85f10bd604dc2b189770a6a517c25f8bcd0bae3aea5e6c31f062e0d44af74b75876209641c14805a84a1f8c9df9401202a20149c98b750f3a142c28a8bcd23ea17aa5e6d4250aa23f4c5958b3315122f345514b75a84a01841d8825f04b2130c1c1939f107a0b0c09b8b75041a320c14492aca84740c439753498bee335a853d031214d316e62d8a8ca4230f6caa94b4ba84a2d2a853d42528021ba4a6a50319016048a803c2bd26913bf68188b4099ff04c41ec4cf39dfa51825e7c1e32381048e0038123179e19fc35b836119e6503467f860f072e0efc03184e523de582267fc67f04c25514a11839699e719fc40189e30ea52f3e853868319e61a044b0813910762d0480381230c1631344548bb511be54141de86290c5a40545e78cfea14f33cc5a08123000e1adc1b08a8d108e500462d4cf3a00e048ca0090a719e62ce459992970c1648445da4cf382461ba4a00860b189a33ca853d0a716662cac09180070d6e401c3f186e90e5e29b41b089e30c1622a446f83bf077a0a8c03181e51f82151c0da8aa30a2e13744ce94338816102400653b18aca20fa853c123000e1adc1b094010dd233ce46f8cf2a06f182c454500791b6048a67fc38b214e21625e7c4091d152676161838b051204dc00644c3858a2f3a1b0cc4d03c6183a091c0070dd2048c1b0867f276240dc67f940d12c20b142b28139133a401cb0284e509864fe40c58e8aa81b158c93e5037a06e401cb0284e50bce13b44b382c527e6130e26191c907094fce9fc818b25594ec633f82c31caa08f464a84e509d61d4c0ef80630fd604c49fc9384a06f40dc2b1856512cd40de93e899d12cd33fe1b0867f2802001c3748cff056e1adc0f094331be533fe1b0867f02461ba481b90072c0a13b426183db27f2062c00691bf1102496a261d0072c0a13b42f385e30bb213949c28cff098540dea1283610cfe048ca0086e910da40dc2b185652c1213ac2f493b127e540dea12812328021ba443683610cfe001c93e899d206e4fcc0ef921ca7e7256419f893ca76308f49c2875327f21faa4cec2c502723f3c5da85f52a8a4fe427284eb00c62674005527d89da115c3a885312c09325672a823d038e13ac3a982850fd50d861b089cd192a50045a086e926b621aa64ac36128022d044e68c5b151a1ba464a88390d021a0c3518961188e21b40308321239532561b0940102462d044e68c5b151a001c37486b703c60784a06872e98b71ba4436833f14e10d869df812328020d8493e91f5056e4e4c9d886a30d061a0441c94a5192a0c8462d91cb00c2311c03c807500ee51b44d6527d82464efca0091f506c2001c35b81e103c60adc9df812327e62ce459f8b330ebe49f42b28c52a4fb2cfc623896724fa5684a25c5f711314fce9c993bf28023c149f9540da81a50ce2b1855d0aca534aa06cc47281a52944354c47856e04e46238bb4a81b16948e085ef0bd604c403184e10a0a00e401984cca7e7078415b93f30ac61594978893d002e00d401b95a1063e454c8d853f3a94a1cbc0f082b71f9e2dd40f191c10bde17ac098813700c6138449e894d00ee005c1209153070626941759568a7c3122422b53b1a52e3c147e75377930228f29b8d1c10bd54db62b1927d8bde17ac09884e100c521f659a8d9716750d86a128123277e50044028361107621f47e791f58c32563a43ec87d252d3f3e09c8bb5217a470243ec6830d0220ec3508017129a00dc49e831f22a644aa1b0c123100a001c1b081370d6e278c43e82c3071520169c993bf28023c121b0cbb10dd2001c091872f100a079416189e307060e2c0ac837d00c607940da89e30e5e1f8c1b0800d08760a227b2ca6f1f9e2a2a1b0c00706c120164f1942527264efc3f1940100c2096c13081df19062cfc93e8805273e0e0c09c883d057a259c5ba820d0512003a641cf0507060af47e94b7596ea01e25d8c0070d6d2d760f6894e900b0fdc5ae45d7887a19921b0c53f09ba470428b4123824619fc8aa8bb1000e0d8440292ad026e062c9c28c83056e368c85e85d69907062c35b887d93c621f40f2480586c2048c33f8721000e1ba47b282b70d6e078c0f08c831dc2175e1dc91c926da139440285170bae20fa641c67f22aa2ec4a0091bf001e002c420893d190647d44354c838cfe282c6419140a42b)) (q (ReplayFast.packedGroup 6 0x2dc64994010dd2280c43683330692239c561927d1c824eea9bbc1f30f7e287a93ed377152145be11a8062a2b71dfc27290378c12145a435c86b10da39042d285b706662bfc523904b153502461d58090987f095461f501585c6456a766c0cf0b413a9623287750d2939366ed8ab2986b05ec0aa81ac8db70f6c5e9460f81d6122401c41738db605cc52043eda69a0c6210acaab0b662ab2091c345068e28d205bc0b711be0fb45a08b2f016e091c56a8215167a30d433f878302461adc219860e986b0fb410a8b3d0dd239349d683ed1682500457d8845186939361f68ad5042a2cf45a08cf7965e183e94d8a8c886733dc30743ed816e500410a83ed08662cac59c87a911be575455d4433848e02dc21987830cfe1adc1f686e911be3932307c1e30c1e0e5a726c783206e201467bc2610f0619fc0f0800509ca497a402d505286d10ce05b88df08660fb455d821527265004aea4433886602dc4028cf7056a0d2c1e282f30d5637fe0f1860f115133de1f68215280220142199393186a2114644caad1bb62b0a61ac6e910da0c849c18de2900b0fb405b86e911be5004a8a9098886708549c983ed08664f6234fcaa114ae4d3c5484433842a4e4c1f680b711be10ca308cab91a3e2a82219d4011d2233da1f6c0b70dd2048c3c1869f18021e4c35581310c220efc1f682b71266472c60a90af018a0c841ed8433283a18fc20f96132b7621cc9de463f80fa18b472643ed816e048c60083bf0c2204c410a87830d3e5004374863f057a282c1c283db27f60fb444494308c7f500431f88df2c1d18fe31f881b07d918fe1f68889150a3a9454f43ed92ee563c30c83db1d9a17ba10ac8db016f30d41f68805016e27345a094010dd20854ad4867f2c262c2c374863e842b29c45a18b3d165e1ba459b949b29921e9469e8ad506964e0c58587a51cc64fa410a8c88986b0fb405b89cd20292d2e302860319d9101633f84ed24fa36e42fa815b1f210fb62028b4b0cfe0fb405b8b3f2802201455d929115120ad45958b390f5250244578ddb07b62b441a59415255e0c5a5a5c0b707da2cfc202880528125004ad08abb25222a24536872f16722ccc3af8b2b0f521ba469e8ad106964e0c58384a516722ccc3af8b2b0f5228a44f2958f218640bc31188f715ee250c3f9916d22dd10161f68b2b016e2ce43d4880527b10fb6a528dff1696101415a8805281202dc12394010dd221ac4368321270656e4a1e83ed0cfe5054a118c3503c607849fc925924be4d46aa08752986b19fca069423255e078418e865381ba00d21f6c65312ee563c61a83ef07da21ac2e894310ebe146ca30857f26a1518650889cf122550c6a188b02a8470ad435b82f70d021a0cabd4dff900a2af4420840516965004374886d06424e0caed4405816e2014aab8b4b100a502405b94010dd2508c2028dfea82b1aac3c291c4880b1ba44368f8b064221ac20294610666516c3d48a66880b091c2d286e90ba2347c5e988ad1d2226ec4fe8a9507da0fbc7209415152e146420286ab0f0a3e444839465818a0bea202c55d0cfe503435b96052a62078c2728404a8c32a84a2ec7a91539516e535953f1651514e33986c2a8471744a678dff10d64e4cac789771a3e0fb41f789bb13fa2a842108a950a3650562d48912a55f454495782012a854ec62d184bf0b392d2e40280b716954bfe2ae93e30b3a160c853c5eb0bea18348fe4f65930228ea5a5d42528021ba4ae590a7169602645418a55292226045c2d1f516c92d2eae58ab514b229d419f8b64816f20141238b4b0cfe1dec05b8b850d6e078c0f0925f09da4bfc9d88960970b2d0c5a0877b048e29c45468abf07320aa433f86b7067e2e1205bcb4b0ef619fc4028247016e1adc0f181e124be13b47b2941512cd3d9612380b716961dec33f86b703c620140f095a128021ba47b296131fce078433f81e30ef6497c27284ed056a547c19083450692508c2b294518cfe382aa11c9ad080a254a7b2d25f09da50043748f6521b24cf4850893d282b15946ee50a187d60ccc850533da5e237744a650d9a36237744d24f65957a48c44dc40b7900a50245a5877b048e50947b280b689f723dc4a184fa816f2a2455d8a6d0cfe500405b88af0f463c7c3a94f658e421ba4a1294011eca4362957c1bd22a13d96a128f6514de2a2c19f94fa9ecb3d94a008981255e295451a8341192d4abe4dc91f5867e0d2451b4f65a84a429a27dc4ad095e13ec29e4b4b9eca1c84a0086e916962d044e691f5267a1ba495a9382a3eb2cbc53889cd255e2d025a5cf65100a1c84a0086e916962cb459a8ae7299e1ecc8fa93831b2a2c228fac34b2abe3dfa5a5cf65100a1c84a0086e9169650545958b3315ca2aec3d991f516562ccc3d9938306965752a0ac7210dd221044dc886b064252e49c1c2b50aba382c34086830d4655ec693525b8aba392c7054b4ba9824e0c4dc925b06662d2a92dca930b662a52918ca5906662a3a123c6a9048d3d9637488050e423d928facd95160d3d96a0095a9284a50048fa8f65167d47d6a129401282a5094a0090a723ea29e452a89b910d60d242d68a37130229f28fad425214e50044dc886b067e0d0452e8a350b5a260453050a7a8023f4a818c0bb067a03fa5a5ca5d0b66297a402d4010dd2048c3ad86ab206220143c28f910f0e) (q (ReplayFast.packedGroup 6 0x17ac2728e070eb63d9aab6d5a1015655b459f44bf81564f3433f94eb016e1cbc21784bf2a1155b62fb90ce9ecf3d9cab692ac848b2aec1228b3eab6b20e42ee936fa6de3c8aa84cfa12a1222faad9d3cf2b5f348c58340ab816e231405555ad8f2a077c35b55979572296469e8aa8ab2b578c5945587959a0cbc54f55139586537e4bd8ac4a91701f4a45546f872e17bc9a2c26102b2018a84cc6e9294d03a69d8909901d247e25a2c03b16894266a37803527613bc6556897b155d378e1a680f0916f50bc27840abab4200ec05b86e90156157445b40ab816e234c05b94eb279a02ac39795a1213200ec3748de30b763bc49d88229014a2fda7e9c5310a5a115c03c4fb780fa01ec3f340ab816e02ac3ee93cd0cfe53ac39784bf2b42091c37495871f6e3f4c2b1856500ea4ad435b81e121314ad67c8873f0c1a565284cc03b0dd2234c84c4fd38cfe00ec41f95970f0e3fcc12a81e317324d147e94fb78076003c0058fb6815702dc9e6867f2b42091c01d86e9117e234ca89955d0c1a50dc055883d256a5052055cdb9107e17bc0558f4f056a537a25fc7db09d655a48e084beab5319546144eff8fb63bfaacbd1c124a617aaacac12b0be156260d38664a4f71ba49ed4d078a6249ea052c0a51a0e17d428485eeab0f19fc2ae946f276220fc8fc818101d200d42fa81b90e7e1adaabdc255173155e624694da8d4720ec35182f2aa1f19fca87556daaea56d403b556b83c201d2716c6711c5955a627589eaaabb3e44a89555789d63c8aaa7d44b0bd5553601d95ae96db00ec8a08b6d1c3d550e5ce825707a955060bf8187023d54de01d95daaa6b54a4a7c55318bde19948fe81a717e554a644c889d23fe1dac1c98acea207002c006910312914dbe272936ea79b53ac39444bf8a8601f429a93cb1a6212fc9e6543d807650f2a93ce07159d3bc62ae848d1de1549602f85151a613e1e59584b71f0d547e2088cad00e9545e28485f4aa2b0ccc54b408f80761ba404755138cfe4fe4a87c75312fe1adaa84c413255953f657c85a9161153ee006800f129153de20788ef00ed466ea7f919aa9db08d4a7454eb919e02da1dac68b09da0ed2685c8390272342c26154e98ea620ec1c54cc38ac6330aa72c0df00694ac645d92b10be9538e11a94d717322582014c66917ba00a434a54d7846a130aa6ac13900f153163d494c4a9a7534c94d95aea9a729ec7208a7ca9932e2c45454c795960cec54154c59bb62aea251c4dd09c2128aa60c23d038d52e6a848ad29d532cec56993d5157908a67549530816f08a405b8728a9672bd42538af8a92b2c142538b088453239c114549183ce06ec0db886a9bab0b0c6ea4229816e08a45928b4128024de2a41c2c3071151fe13f83849a6317ac69885f0a8f307245ef53fb8022031a922cd57282d48ce6ed8ac89c8f22347235223871e0cec21350a5a14a29d284fc2bd07ee40ee9679430a01b0ad418b4fcf8f46376a50fc7bf143e09c44574f51950a0e6455b439b8eee0e6c7604eb180f213c26fbc0150d16488a666c68b09da27aa602cab5180e2b2a5cac4e51ca924461628fcf2466002a435c85909ca1d5a42cc2b7248a018a396c8390bba5542122ce0715a108a640588db10d6500459f885904522cac59987b3241d08a605b8b21167e2ccc3b28a6d16561cb4374822915a209146668a88848b2cac5998fc115460d2c15a8d131bee3dfa114cb3316561ecca008ddb157602dc30c86e906ce08a41228b0684532cac5908b330f662cfc4ed88810cd228a44f294010c42188c9fd83e716de24445ca909f04512e563b28736848b16ec9f184790489277e09c82c51f9e30141c5863d0476002a477c68d05863d4242cc00713be500405b872d10d62cac47788e7016e21ac5368b211512075459f94ef16561cb4a0086e915a2205484e8d0d13b640ec55d82bd172a1574a378a0b0d1a485c4b3885902723ac41054b9595ee2cfc3348a2913ca267c58385531d4a2204334914d201a20dc16b845f055a2e529f9ce551d5a4e2e27292ce995b0b147e748efa9de29b459088e715ee2a240ea8b3f0cd228a44f2899f0dd22b4440a909d207632b458386210c46154c75281d5110219a48a6883705ae4ddc22f82ad017a23ba80ac3e7202940ee5688d91154512163de84850d85277e43580b729de2c84595872d2802239c5368ad113be40ec8418aba995b189c656515b88161024956503b8a9a456c8e4946d207618b431492ad27e608ec346868b0986259a4efc9df0a92456a4efcb3f15ee18644ed8a29133e40ec55d938b0c0a180c47883df0c32220451489e50af622bc3df8b6f0c46277c5838cad15454e2e55d83932bb940ee8e4946d056e51e45da8db92716259c275868d047a45541c48137207551e68e082351732130c1c489670bc23952a13c233284d51be34584ed27c151b615b91c928614dee0438089085540f6005903ca4fb50c4977937a90db0014454486b816e324ca00886d15de2994374886b1c82189c57f486d816e324ca00927d0dd221b44738a5a90db108c4368b51068e295c51a89812b7950c61c28383026245ba8adc77f000e456a9dec777074a3b02656c5bb185203b4656880b27794f661a582b5091a12249a68f2f2af9330e3458cc2a77b15749f1859d091a1224075957527ed4e0e1d3889ca4fb) (ReplayFast.packedGroup 6 0x4752055c0e911ae02aa482c75d120910169c98dda81d302ac46580e9080a2a0caeb80e9165a2cbc55a80ab17022c6c39194991d124a425c0c0e9165a2ad4aeb959916511016aeb80e9165a2cbc59480ab0dd2101459393930ebe299c69e88e515951016aeb80e9165e2ad40559045153a0abc1f58f4d048e1c8c2028a6716022e049b08a49066243da7a6c0e915e202acaeb8ab5165a212c5968b2916361dac7a6504581d22cb4578884b01d22cb4aeb8b2901563cfc58d876b156a3d364728e07159503a605588cb01d128e6192833d147131e65628073160531c68fc800b02b9318ea4794b481d303a40558f4d0e465262074d3a701d2575ca6694b501d253349d380ab1e9a1c8caeb86e918c623947df93ad18061ea4638929114b22a3c5558c6b83ea585a631d5d701d202ac7a6824711ca1c8ca6693a70dd254bc9d68c0318e231e46358abf29b229645558aa90f5219fc19b83a318c634f43ad86b703924112635c553274e1c8c79d8399252248cc5748a7129562b542e5835509020cdc14a842d18d6162263cc83305522afc63c8aaa98e329d46388a8ca4670e649489538a34f345c5464f4dac4a3d3284bcd0d15a541469d39051139248cc59250519e924e9c5828b3d1336289457a8b1f15c6169c33484630d2a543484b877709fe181482891a69e9b575c0748dd99bb221747a6948e9bb34acc9d694b52bd24c746ec4c718f5231c29d6d3c516794dfeb118b24a63b129c98dd29115014bd659d87a9168547de58f87a91649475e03e959ea20b2cec5918ae716862c243d49104a1b314543d04f4d967a37669bf8b249b2b2bec5858ce514a52f263418f4c9703091c7c891f6919b4e4c3d28b368c23279c55245ed801a51d2074d6250bda15745c080ab2bae1ba40748611275a2cf2308d4292726239491084790c22365cab28ab681d302ac2f680e90e46575c1a782b5206623346ec81e323aa03ac81982b5069e157447285bd28e24c6c98e82f48bdb2e0405580e90e46575c9d98b81015603a439182472bae1ba42e88d950bda4fb49d391d727262f2497a8b6311ca55925e4cb310ce22f226cacd95167a2c2c5748b63166d3f5606791d49b2b0ad49d3944d2726365457088af07b63ffc7ea4d95a89a4e9c6ca9393069e43649eb8aaf115a22bc861851b07de51829ebc48127ae365c55b53d78902376c9eb80cf16c62bcc2d391a315e54f5e5ae88e51599436615a875b0ebe508c5798b0303c252a424085a71ecf38f48ea4d95a7262c145988d9515c52d765ae8be6970302ac0748723048e575c3748f3f285210145c08b3b16122b9c5378b432bf62a92202c67f0aba4bfc202953d107e171496983c90b452e0605595d701d23cfc391824723ee3e449b0865b01561c8c79f9429048e47dc7c893612ab21ea43c391c11b723d2433f8f6715562e045494f678e464d8486c8aaf27ba3d9a86cc7a90e464d846ed8b81152243641ac93b1857237629b0c35b0b9603140d39360a3ef19fc35b940d03c6078492f84eb23ee51246ee8076a3ef1faca874f3f8cfe091c1a782b51c1650542b285630d6e4abc0f088b7806a2f9a074c0e91646575c59d960b116e2d0c3d4948f0aba02ac39585c10b3611e48fb48cd869e55da074d60b116e02acaeb95e901d22c7c592885d0f52589a45bc55d0156575c39585c12762166c11490a7091a122441f88cd10f24e0434688b71e7d4e06ab78e0c81eb118c57440e9ac16575c05586e901d22394ad49381094e2cc459e8a6b1f822a82074c72b0aba02ac2e0859b0912123411493b127ae576c7a7883f214e03a4106956f0e921d3c07a841905120a8c12d825d05f1582e055960b1612232c43195d7168602ac4728ea8ac17575c055960b2c4a4e9caf4960f164a4ee4b13cddb11ca2b22b12c8cb0155588e9c88afb15d2118c7ad560fabae57a49d3960b01561ba4ad488e52c1e4e02ad4c0ab2bae1ba447295a92701582e05596231196582a919c7a924662acab05d5d7163e2c943d48ab301561ba453288e5159234f44f3875b1536582c41c95da9393129c57d89c915d1580655082af2c01588e05588cb0156575c47296232bd357a455f5623a74e549cb08cfbf2c1f129caf15527a722576c47288392c161d6ca9384a72c1b381c56a560b856a4abc5f38fd5030e4fe420e56039a7a2b4a5e4ca6b17922a82a7dc00b29f557a6af48ab8ab53129cad48b30ac03223441b409387d6024aaf8c60d019516be2d385af148151e6a3c82f2abdb06d401b55e7856a4d34abe55db869e3d3c15a95e1107e4754345956eabaf238405555cd88f233eaad4c2b51a263dfc0f683db1fa955de8198d58aadb004c07754ebaaee2ab2a4cc5bd25fd4fb652e8ae11f822a4a9e6cae10f662ba29dcd3b916494d2e57987b315f534c603e805f0c1213746984f67a9322a3a629c325151112fe8ab90a72b5102aea7580ab097e314c05b86e91672234c9f64c53918a02da25fc0b7118a4f3433f824729d602ac05b86e91ece20f42b1856512ce12fc3d187db0fba4ab44698a6d16722b442178d3d082a1d6c35b8c53036a0c5c9a5831e897f02dc46984be9ecf3d9c46980b69ecf4f3412380ab016e3d9c3ed87dd255a55b46dc85ef0bd604d409584e512ce018c0ef8ff29ecf02ac5688b3f279a19fc55d80b72b4255b46dc8b890bde))))) (q (q (q (ReplayFast.packedGroup 6 0x4c9a50dc783143546e61a291b89ccf157473340e9802203a2409c55f102523f616288fca68f00ec9a34b6b88262daa99cc18b26714a0e3909282a5170f0c9454025858600929bbc85d26ed503e37b940e97d700ec5f548cd8fde2332928c2c124a147861dc91e0977f218c18080d501a62efa80ac881202932ae5e28caaa1df219c877402990a200a2a8cd3ff2bf946f644391bca29700ec8a54b5d90ba2d7288dc8ab2235244609c8910a9ef50fcac154df90be30f29bec84d26f9525e01d95bc9ee73dcca4b436f9ee60dbaa6cc32b1a89457601d915c982f217c60b40e9858203a2a5ec34b2bcd3d2e01d8f4a9027125c4094e53856a394a47ec83b11f94afe44192be97830adc5e054138076504a7f3c03b1fcd4eee01d93baa6f300ec9bc4c978076325a9a3d34717a95226a129488a2e3003c8b84b6b8fc22daa963c23d258d4ce603d9338a633058c98c52198e8e4862945c05d2515009611e8024a29b21448a6479f90ce1e7a62fc6fd18bd42be15b90ae80870b240214b5f80762d7a6efc03b1bbd437642990dca207003c88152b58c5a4ad21cdc8490735121642f8484a77b21249de53778de24dda752c8491d4902464268090a3e701848f95485831652129e1c03b278552a62b19518a4eb0afc93a541b8586506a3dbc6710f6d4bde1a692f69b931bfc6e446c790ca1b1aa2cc84b242549c600a9270a4f318ec93c4dd78076375a8f8c86123e13c2601d8f089a3300ec68c408190be020263ec03b18f9357601d8d5c845320f411454098fba53da466c6bb1199392e41c8e4aa5bf51645da4431886236e2923c63725bd05c601d81709a3b1a2468e46ed8cfa491a083c6ed020d390601d8e40a08f218482351e1856a4782494c03b1251280e01d8a029f1b081c7c64d838076360a7b7c68d1edd23b601d88ec97c700ec5f14871807621c2437c03b10dd2f5601d8bd496c300ec5b0536786ce4d9a988c6832b592d661648b58a4ab20e4ad24cb3869632ca848c6312121456615c93109e8f01fc92a437786ee56fa696c8ab281122f645e8d2c82f705ec8ac45958b2a3d1a4cac447132946be13291aea933021c044842ca03f1e0c80f546195962e0c56753dd97062a1a8e3c4591a69418615495ae9d53537c5684bf78cfe1e0c3588baba0c21aca053c8d7014d272641c856317b11e6e5d58a9c8c1f142c3cd44058b821674307859a86171bdc7e040a781562724202855d244216f446588e508f221fc47080a7069e0c2c33f9499045220fa185cfbf28524e4c7488ab515722a3c52c81f50dee3b8a053c405139202ac2de887f0aba1674053830b058f03ac5fb40a7880a15742de859d139202ac47088e511964884754867f293220fc05382c703721ad435984b30f0e4704a984ea9a852471c5968ea91685471e8e393dd155229d455c8ab70ebe3c629eed39328523a428e3ca8d297a2afa878c6f70d9143b687686fd0dea29aa876cae30dee2972810caad15e22bac57d8a41152a513c06883069d9307848e34dd98a221ac2202c8e5080a3762605cae721da2a92202c0ab080a302c1a782b51356399c43f90f10caa17ba605c8cb11c24e9c7a48c0b156a2aa455f95f71571302e46588e12952232c47093a71f7e302c54e8b291a56299a605cddb0f52578a202c9c90156533447088cb1e924f744d59461080a28ec5568aa914ea0ce41d18ec90cfe02ec2d58c0b20420b5a764cab91d922ada202c8cb274e23842028a7725222b52202d4cd11964e9c05589c927ba26aca3088e1080a5364a9e8a82a9b319fc4d5929119332bec64c8a529357172c4d54405a74e533420295c2a7bb238446593a71e9253346c59539156a4f745548abf14ea2a3c1f294d8aa734e9ca9c8ad508823a42a9cd3a72a722a0c9488b2eaa734e9ca9c953d950e4f545465539a74e543e9488fbea9b320dc35f9118a9532a4456a84411a3d51865758aaf158a29f4a308a42a84719fc3bd90718d621acca579070a22f0c9c88b50eda1da2942a06c38f284532668548c991a2d4fb60e48d90a7af07845ec5061a95e4146ad1897f0ead41161ad8930a04307248104deba91622fa4e4c9c91bd6232c2ae922108f22c8c59688e11bfb2d0c6fe8b3a9bd723944e48dd996122cb443188cb1686238475449c991ca232c4708dd913922c6c5648b2523ee37aa4e4c8e1272252a44e4855d0b7a167406788e1272202ac465940d28524114253876b2c19411659e8acf15424114526906118de2a1a822c32d208d272647289c915fe2c6c4318ab311c2221c4658b2523ee558445749c991c227246eccab5119657a24e4c8e1272252a49eb88e1272202ac4e491fb11963764828887f0caa172c82249c98cd24f5c4709391271e232c4e493ed2c022cf2a54cb291c462b2aa38c887106d4f5e44388e127224f5c59493b3159551861c99423855243729ebc5c711c202ac9eb88cb281b376443f53eda7ce129c80c4dd9869e37629ebd38f11c2232cb084019867a006287cc3dd21f14f161918327147943e615790f89e372bbc53d8f1b14bd4ece1c98e9ea68b2b14672cce514794c76a598aeea08b399c8225233855e373a878c0c705ea0bdca179344a08b17bc06395e09ccf0ad42b2856321e257b473340c7813e055c0634f4d855240e2744d59515712e0657f8a7d14c2422458140e981d6) (ReplayFast.packedGroup 6 0x17c1ec560fa0f2583c58f50bf965e29c485f8a8ca4532a0c5468a8b24522a02b2cc05f00ba1e82b2bc2850eb14d2e9a58af091ff265c4ee8a2111fd263e4c789d5143223fab2ac5150f39594e01c80350b45589607283552c4a3f0a308c611157959462348fc89b0f1a0c6c3547fa8fe0e226dacb2d15162b4c5378db51549582e2ce859b01be12243508d871e4957a60fa8c74a997115422894caabc357a43aa50338aba0adc41f9033069e03a46ac81bb2c461a04af08c3f018e582ab27c6810d0626c2a67cb2d14de2b9c37e94cea2e70a9c8b9564d95f229445458b2314de0064573564781da47e2a65c55d299617d282ec2c320b9201e4039523116158e62ae859b0b3a58e42469646a0730a9c81c48079b9a201a63bc35b18ed592e5f38c2d181159268768b2914ce1c3c56f564797e648162fa92050bdd4ade95b8af4ac8b2cbc56a96451649112e268844b236932be3ad88a5195d591659e8a71166e23349ac564386460cac52a56419152145c9644cf9864633e2b1fca9b153e1d7455055fdabfa548cafe8dcd29c158f61f28e1aac770b14161895d2386005c49e896106162532b1cc55d0b3616742268bf30be958de204840b22e158d613081eaac6708f49578e550ea6564427582870fd558c613181eaac5f15742cd85830bd558b6a148895179958ae13283d8ac5309945e5562784c23afa819c2bd206603941aa8fc30c7250cc8ea5625985a0c6ab11c035006e0c6a6d2c67f1b4a585c2f9561189d6517c2f94407ac22101ab0bc1311f21101e33f878509ca101ca2f960492630d7449856118f0a2e52b07cb1b1592299458e8c118dee3042b06ca71119a3a4aaded5bd165d582e1788388ac032b0c5778af515f62bcc4828a5eabfb4e4c45a55fb827220e468595e90be9502e20580e7181119068be800d2816190272cce5915e157de4f98b42abd313948e44bcb8f4243645e548b7a0d2020c01b88b6abcf1e3c74b512b8d061a04895801712ba24f4a07894ca67b017c99e55e38d661ad428993d3267b01743ce51b18aca158c00b895d236224f4a07933c9edb19fc15b81e12981311e15b8c4702723db45e082ed015d575e02e81e317b556fe8f78960ab7b2cf459b8aa7281e29c2ad7c35b2b59101e33f878509ca568cb028da5080e44fc2fa81392c1156b615b91c923960bd40f180c500c556a633f82b703c208f464a87872b4b1e1442c43618cfe1e0c1b0959f8d6e001c359559587ce3dfa71dce11001e47e48a091c31c754ac63ac945f2561564e85e8240ab230af418b5583954a380c573545390c6120ca2955778e3e41d2ab2c1310715391e15383231c8e35d2a8fca5f066e2a54a2782a718e92efe15383e506462efa6abcd5720d150262088640a2fb5024162813922f9190609b938500f61904a8f953d89da04eaa04c7dd04765024345953989da1d628f2c2bd23ca0c7aa4ac8b1115a0f6c3d188ee9aeb22046ba40838d16020a98ecac51c522c228f5c4ed047a01d2852d49515fd3cfeac98aa49cb34c7457d4d258b9647aa427c8e5014e18ac9d38619109e54e455a4c6591ae2ad455e88e12bd1213e053862b274e1864852884f11ae508c6928acb18ca2cba692cd25014e18ac9d3861911c23962692c0a70c5634943388b3711c23efc1a78f3e9a4b029c315961915f62c2c9d386191a4a0d3c9d994469e7f3cfca2889ab1ccd4ece2e389ee9a4b508c6928aa6909f4ecc565884f11ae2cb2427caf11636213c703876b11c22ca29d9d0a511ae029c31593b32847221c4468b42a767029c31593a70c3223849d98e59284554ee3fd876d007d549eac88ac8a847029c3158b43164a2cf437595272c294ece9c894232766372c55284a715354ece56a8b4327662c92941c8e126394296053862b274e029c3158a8d0c3242926ffc78d0d664a0c6ff50eba1d620fa83ac67f20e9543e17981e3242951c652d940f1521508e9d38b3d111a25ca64cd0a515191846569861114dd0b7e16f86190ce64f3c5958abb0c562d044468c9911ce30f459c4c998ce60b7c3158abb279e18645a0908315a119ce16f86190c564e9c339882b19322ad4a388abe9933239446b882b0c564e9c30c8c99165e57144584c998c3218ac9d3882b059219a43388c9928463964a9e8b0b13822ba2a11d50f2aca1c7ca11953b11615596ab088b0aa1f2c9459b871f2845326633486190c564e9c33388e11cb24e9c5858b43164a1c8c64c8e032a1d55667038acc9c8f1afc63a467385be18ac3398af11602154c9d38853156a391c597467385be18ac9d386190ce654e655f88d71a5a51c647095388ce7235c16f862b0c32239416494cd274e54f43398b0b21062b12339c55305524e9ca388672aa7b2b0c8418afaaa7330f455c50618016003c83054c58016003c006895aa0c300344d8501b8f4a2bca339cad321062d0a16fc0a7279e0b7c4738af710a60b24469940685bf0b7c0538ad116564f3c46d8673118a2d02339d4c516710b7e0538b2b20c219a433a8673167e2aec568838f05522bdc42989e51452267c16f8c070c0618140ed49278c0a15d216fc0a715762bdc1548853203629b20edc85319da24044758927016a0b6c16f833703b541860538af710a64f3c55d8b3f110e4182a98c76f03ae2f72655c2c3195543be33a90eea37b40248de532781da)) (q (ReplayFast.packedGroup 6 0x37cc82e8da5058a13b422a49598ac615942f285e308aa2f5c7fb9384916f01bc3168629057a38c483480830bca22da4a6d0bb0d62142c03146bf86ba06ac2e5811a8cb742945804657854e445a291ca49149a129c523406f91ca01ba23bcdb9176a19fcb0496170be1091e123955288ab53349d38959136226344d2895b002e25344da89ad12c21bd43d484810aa635d435f8ee280df195c46b93a700de196c22a8ed308ee4efc8fd84a1893e554a23bd3910cb611dc41c883d0ac61594af5823d09423fdc20f8759258e17a4a3f44a18aca158c41c938511de3ab42f487a3071a58243ad8ec11815127ea91945507ca257223bc65b20ba11dc1628bb5107e17dc6d88d0a88ef57ac34584ed1b72182423b8f2319863f4c250445591ae01bc9c8865b0cae4e9c29193bf0fc647ec22a85630aca57ac9088565142617a42ef849e94270af41c58237037a47945099590893f158c24f8565057a17c4098932f2ab6150403182312749115629188d700de47ec9df93a7242238c4291806f248a235c9df82bd0cb61154af581c503820e2c18f8fa52b21115683c939108aa553a291c2bd11ae01bc32d93a7010606b441c85652bd608f429183db2c6e13ac3ac87a31dea302e5978b0b15d2441c59249c9aa4e2b2a4aec4a71591148e2b295eb10724e1475681310bd25824b15834f1cce1cac4d541ad857a020c82e95eb027232b42fa84eb2c6d01be32b81ad238227244ae841f00de20e4a2481df283901be0d6860900de195c4e4895d083e01fc6e285f711ae361c291495d80de27241ed81ad2382182415e8c0b1072158c2b285df12ba08c40ef8389235e4232605c9c907b6235c03793bf274e361c71886670d02302c09c85f509ae554c5a1949b1ebd27260d691c10bee01bc46b8cad13f6361c396852398161a0441f82b72b7a5334a67961f048f515466b94e0835b235c03793bf274e06b412383db0a465924aa98d628a47235c5da83db12ba158c24f883d10721f8c9df93a72866148c09885e92ab61504237806321761ba4aa996148a472ed446b85f1295e148c26e89c900ba08c40ef8389211a4f4cb1549c980c61e7435886b7224a06dc0af838892bb158c978895d1efe2582123c1ad0ac6127c41e8bb500de1f8c32b88d71cfe302ca4381310bd2091c1c18231046e018c00685412ab5091e2b18839071a091c1ec837d2c560184846424783c259244e4824723661d6cb0a94cf2b8253a45788b292b6a2c9aae0cac3159e2b34adac84b1d9553a6a679649277e53a41f29621113553a6550912914ad521e2f890bd071652bc11b81b7001a46cc26e879c9cff158c24f883d176a39fc09885e91d7a4cbcaad854100c611bc11881df070609948d9532f907a55f492e8fa586aa386275ec56328be56d273fc83d176a17c485e838b2c3a08dc0db81bd001a47944e495910a4603c40869124835b2ed40378d87035a38c43408c0a835b01bc6c394870bde04c42f58bb50cae03dc605868109ce13849b6883f0a9e42ec15b91251d7a3cec0d685cb10f20472605c95d12b6005c4a689b512c212044a9c6f519f51cb66c382bd1c621a04350932e80df19fc037860d23823e443969551046a55146c384eb0bc213b4a748cad00ee1faa037c67f176a36e40378953026217a47c8960892a701bc41e84071b7211bc5da867f0cae235c2f884eb0a9e22dc4a98ff7083e4fe4a24947f1f22057c33285cb181505b60b6842892a719fc9c2946d217a0e2c3a38ba2916f20f4ae083db2866102445b8017136226344d689612c46193c8218355074639fc81e8fa512a557069c295b5806a4972037cdb9176a19fc9cb85ef0422361c6f983810f0e01ba9bfd1af071142ee35a82630d61195e46b8137274e195c9c8865b21763cd49df91fb272651046e1838d0bee17bc41e8f05070947ee597937f23f62c92a42d39319014fd609b965f287d42ee32b807d00f61fac46b94ed2a7a42ec88295b50c1218348e0905d046a57ac261891123920332882d4ed026e2ed49fa85ef290a47ac41e92c7071142ee46b953d29da195c32d807d00f61fac2e58f3f0bee56d48e0905d046a57ac2618db1871a36c279fc17f00fa4fd485d86648cb72cb459191fb0cb536c69c88db09da72a9c79f8a9c9b63227444092651b622c9232dd1051659195e46b95ef274e5704769965d277e195c1ed95530cb5195e09b8cad01e6063432b943f0bde18fca5784e1107a142c03a838b036e46cab2ec8d72bde570403e807b0fd604dca768c0b00ea1594b2dc2c51be5302e32d867f058608f482e95a90ea60e242a894cd0eb60e347608b0918162cb2a9ed4ed026e32b49c28074a9db01ec03e953c9da7235caf795c1274e53b49df865b27263c1446b95ef026e32b489580f3031a0674b2d883d0ac60e2c85e80752382018c0db943f0a163b4ab2dc65d0bdd53b603e807b0fd604dc203965b033a05fc7c894ed00c5570603e85cb0342596c79d95c12a82061c1ad81192632032c5da86091b8957062e581a1026e32b40c6912b2cba20f485e91c12b82597e33285050c7d59762e58f3b0bde17d441f8d870c1a52bc15b80cb1f9221e4090565b80fa01ec3f581370cfe101c2a786650c1a47047c882352a8a53a2af7c13700f60af420591e5071642f4656838501c247049b695ef00ea47ac0de863f141e) (q (ReplayFast.packedGroup 6 0x101ca36410588ee01bc2e393a711ae0d3c90889ef0e5a0f6cb1b8543020a41e49df9553165e2cf456a960d16492f365a18b2316762b4c537890516690416314834f056e576c04184eb10721594733945f2c1208f47d282f307120bd40da85df17ce0414332472d80de171c1a7887f13de235c15b831706323d7c8e483b70c12151c5038d4f05ee037408291250c5245c4abe8c9508ce13843cb9036893f4fe4aa2841f238218b41084477a74e127c1ed84770e5a2f3446b884f094650425e6c49f08ee1cb472883db274e235c7698e59109e504432d88810aa62f346418cab1dea40b45bd844099571d6c9fc86671c561dac6ba8a8699071864a08841f00fa04dc3f591050bee470411a8dc311021d6c3a9883b19d20e22396c477093e0f6c9d388d7299a213c64188810e5a554a641cb2f15aa2a9c5468da114e11cb633f872d050e09fc9fc87590eb63e4427681311426130a396c4070cfe107c03e862d026e1fac396875b0f0e47046418a13871a3b02427cdb51685130ea3f84c3058601da396c62d2a8a470470b4477893e0f6c9d3840b0812235c23b91710c521cb425196448e5b102c2049171057a0f6c04181ad09d61cb441c856528be0c34b04823d2c62071a23bc06f109e235c2e38041093e102420583db274e1c8c23b93bf1426554c5978b3d15aa29c4a4d88cd00b1284e5968b4316762cd48df8a6f0a861bdcae684d288ef0af433f808320d2284c3ad8787238211dc6558e8a88ef18a42758476995738940068e1f207a005c3278058942719fc359960913c64d42427c06f093e102420583db274e380c4d5835511ae1ba48b886290e5a41e42518b2f167a2b5453888cd1a79128e83c93931dea128a396c1ad09d620e4a2f8bd72c661e8c3ad84a31dea42fa251cb2d16464734545449f909e1cb425193a711ae3b4cafb9411093e22045e686192aa608ec4408cad14263ab41c195eb107613b46fc8758942732b411d8cab238246bc4fd8b99142532ae6568db9178e01dc8fd868d1f0223ba4aec49f1de9213e39684a300de4e9c46b8ed3041e57dca08849f1102554c8db91710c5232b442782c31d5a08f434691fb038d213e2a18629110257ac2438df91ded1cb62518e5100de4e9c396807b12ba010446b8c952c8a4e4c4278d5701e1213e64a907900f601fc2e382bd29520c7c71881ed0fda112c374884e992b01ec03f82bd0476020c1c58139265e284e82e807692bb0af44d5835511ae1ba418b831920a607b406e95eb2892020c71890792c2a4e4c427d06b15962ca469e8a668e5b171c15e872d11ae48448b886290a8632b407891e5063e04c461a820b1d7606d40de83d90cca07044fd8caa8e5b0af41aa88d7062e0c64908820b1d76037450981c1071a04c4b1592af20f2583c9df889b2615128e03785c70e46235c88b8041094601fc03d92f121b619643268bb5109e4e92251d11711ae01bc3918c950e5a083c251895d0c5232b47e9472d91ae48443968cad0c52002a396c8d72422171c39680f123ca52a461a85df0bca150c33252118c5a57ba64ad11711ae19fc20391b7242238c415e85651d7a50c450991fb02623e4464a53d38d021a0c03b537d95064df459353c98d021a0c03c463fa67a58aa251c7230b8e18b409b8cad01e6063432e86630c7e50fc23684a3099548468db895d0c5248428dbc62d2a79445e46b806f0e46171c9d38e03222e46dc03f92f1274a004c162813928fe42f41c583d900be42968e084f121494e9689593c9058608dc1c1838b23f604c4b1586b2a5e301fc33f823b25e20a149d293c918970b1462553a5a74a3ab29e4cfc908d201da978c23b0cfe312416292f0a74b0b0c8fd941aa5e308ec33f88ef0eb23f242238076a36f380c10787230b8e235c88b91b70c5232b47e9921189d611dc30688b723813f4e89592f1274a3f4c234846d0d5e484403c4fd38d6a3f244f18fd2a74b1ac4359846913c658ec1c152f1a5e21ad4358933d06f94bc6234846d2c7601e48fd86b3242337543ce51fb93c655941be51b7801e00347458e25237e002c8a08e1f110257d400b51178c5a04dca9e81a1195a4fd489591c113f64f2485d406f91c201ba883c0c7187e0e22852c23706f258742f94fd385860e0a7d2d1c906e646bc28585f09ebf0adc6d18383026204e461f83c69ebb0c7c70c838a9cff098c9e94e2b95fe2a042a98d749c2f04dc5da943f0c7e17bc8f588390ea536c67c494e107ca50d26d2d11d207a53eca6290610032410a6b1c29d04a609741c14d25a3824db24accb0b154e25645464d0b802a3f22605cbb5046e08b49b6807692bb387c9988e8b228244743cf9042909f32b439680f1295101be434806f0ce719cc427406f91ca01ba4adc35d0356349222ac1a902cd01be22a864900dd22de33f82351f221d5a22ac8b708aa01bc30c93a711ae39645e69444916f01bc30c93a7116e511c46b9606916f0af422a806f0c52020c46b9637116e385c34691ef2bd525667158a5288ab235c037862d0c324e9c4ac895b08aa4efcac79019236d11562038455056e56a4a368df32892107a4adc06f11ae256c9df86191eb9256e33f88b692b301bc30c93a712b23cec4ad95fd288d256e2e5862d0c520d54328811f01ba1a848fc8e310812414ca24495980de18b446b867f080e56bc45b845592b2) (ReplayFast.packedGroup 6 0x19cc38e849b13be256c9b9807b026e1fa494f838892b70b0c0da81b712b61b9a4efc38d00de19cc46b80cb0e2a267683c9391277e226c5e6467386ee0b0c065806f0ce626749b9807b026e1fa41c481bd0dc1267616181b5036e1b844adce2b070519ce4ac806f0aba0ddc00a80cb188e126c2e3887f0022235c4ad93910ce647241dc82eb237618242a3937329ee391426a4673a0f20e3419082c3277e58d49b9807b0fd219cc1ed889b1415256e2e380150022235c03784a10c7e1acc35881df06fa12cc8e0815f0cc925668198376870334dc6554377819601bc73388d7019601bc1bb87150f2e37846e281e9169e0e04692806122c20ec4a5f813722ce256a1c0c8d700de032c6e28b4f06ee1c546f081e90f2e41e49c893bf12b220fc15e8bcd12b604dc1c094bf28964db42f58267089a37024adcdc5169e1c546f081e911ae1e5c2fa85ef089a47044ce822d2a060e1a4acc8d700de032c38a9391277e0e3441f8bc70bee25621bbc0cb11ae01bc7288c471b8a00e46da8445089a17dc8e0813b0bea256c85d88d70f2e01bc370827b238208b47288de106ee07a4133437780f60ddc41f495b845a3784a6693bf04ee3f243cb81e904ce45841c68959913a2f3235fcae30f4e2b82123d0031649032e03780cb00220054123871d272a157424d86bf001a1f6485b46bf80de032c12393950aba1c7438a88d712b650cc11e82c3002204dc1c492c70f461b4c4ac81c71f4a0edca48424780de235c065895b047a0b0c35f855d1c6a102c1fd813707120e344ef87a3048e36947d28b9523913696746806f1c6a0f6c00889590b8e21fc1908a0b20d63bd45464a0b967629bc6b78ad292b305fc0c383db1e7625642e58f3f2be204624acce8d2c9a3bd44ac424780de256c71a817f0aba00540088247256a171c72a86b30d6217740da866509661b8a4efc23d0586256c71a8137071205fc2ae801517ae1b7c37092c70bba126c0da8cb90b8e2636259866492b754f450546bfa066032e46b806f13be1ba438a871d0196158c2b2855d24d23bac00b898d12c226d43d1885f1e0a158c2b28075127a2524a24855d107a3cec75e93d1135a40ec4ad80611b4a079c78a40cb80de277c38e87150dd2235c053921d1bc2017485f91170196441488887d926861afc6d25117976a535c00591af2359444688287a30fb246fc70f800f207a440c69e8016a20b3bac2768f2293bf235c0378e51014e48748828e35195a277c6e3878709da003c3ec8f22a20b01bc72890bfa9da505c03a506b9dea2cf456a8a71164a1dac8884dc5827237145da4f0f80be3c3a5c0cb8116093f4e2758fd2a0670b0c5e2806e9fa71f5c5eb4f4f88c619ac42d4ef78a5a14a468e4e7f84620e226e2d5171b89399e2b18565169d39462b185651b8d38d62518c2d17a21b82488d47f122138ae14387e89c2f222439a4dc7806e00e43714db58bd617bc09b84a3089a00e25b9c49516e5368614087e89aaf003c006965299ff538477a4cab9ad62b82108cafb15d2084454649df995a54f48d6800f001a00e44ef4c478dc61b7c14287e8941723bc3ec800c93bf324485b49c5891649c24cec7e92219257657a8afb0e5b1e9c57946a1a1122b32339c6e1040606f4a1692a089471b8c8c886de89431c5433e95e303c22d3a24fc48b08d2330a123c67d0936091c5ec44778a5a14a436f44078dc214c437143c788da4b22123d5ed0dc501be465806e84232c94538801914a506b69e68ade814f0184304821080df23940378627014e15742de859d2442235c47081ad056e20fc2288247091a40cca1483c71da657dc20393bf094256f2203c2b7107e3d3cafd95ea878f20fc6f980a52255091e31380a7056e157491085bd2c5e160c304860d238217d48e48139078e077401c41ad80de189c05388d7299a15742de859d2442091c9148407091a12240d687e3248a00e4161883f038a07049b591f908ee0f6c2049429094656f223bc2c3133a0e0c1c5825d19fd06b6067855d20ba06b4af594291da6277c06f93c5054e371a203c06f0c4e029c46b94cd048e157491084790b7a58bc2fb8477277e41e444c948f16864ff4203447780de189c053855d2442160c2fa81390b7a58bc8e089c511ae5334123847920ba06b4af594291da6532c3ac87a3080e11dc5978ae924162c9223bd42912b9101e5738b2d24162c8a123c55d0c4e48842de8d87048e582c24484052c72596c01c42478aba189c46b92210b7a1674b1785830bee18348e088b70bea4efc09c86a1141650a464182472b7901be434867311ca01ba082c881184d01be47093a708ee041403783db080e235c9df95532b79101e46b8407093e1cb48e487a100ba535c73f472d8c121394a1f91ef1fee107c5eb827f2bd61a2c3ac449f880e0adc24f868d0d1657ac09c95fb0c5218b48b88ff704fe5784a3f44078cfe101c24f87872382216411d8747287e107a24fd3f92a8a127c435841f238215948f5943e80df041423b82b700de3d7c1c683bb239257dc9c88e350c1257dc27291ef0e5a1d6c7608b3d15aa2c945388e930f4623bc04189608e5b13948f78b95076a57aa037c10508ee01bc3968c46992b19c439b4c478e460adc82293b3192a00442b28139217a311a64ac8d7056e44ac41f91b103c2578a641d3bf16862b4ca428aa48e5b)))) (q (q (ReplayFast.packedGroup 6 0x2d12a5fc187117d203e40782750ea546ce8d985f4a9530904721549b882222faa48d2a7294d521e2098201057e0c7aa42c70714d5511e537876b14d55116591869d16594cbe5ac8b4d1511481638b867d217546ce294844d24093ede7db932ea2eb07848d94c0b981645d2a1fc411026e42f2a1ad1b727b51cd64418734a8572a2c4b58aa4a82f1ba47a553cd96762a1c1cc8ab88e771c5c8fd47398e721cea9e3c44d1ed54f1659a866b16454e962458456a72b39cc45447298e524dc602084cea6db210c9a9c6ff27b54d46343868900ed4cbe0c188bea617502495652f183c63fca975cb2d17062cea628cceb18a21ac2905d20b15394b1e5658b2d1c0e2ad295fc34d06314abe37986f915c54a7eb248f4aa4d71a0c0ef86b2a48b300403188a904c21aca908cb492785482e5658daf16593ac619d886e8c7718ec03f84991bd64d4c758473990561ce28fdc67d08ee3914358933d129947be975886ea3d71c2c56e51e59f3e21ba8e6c701164146de59d86ff164546c6343868900e945c659d960314dd43e656990f9154945862f58bb522c12676343899ca2c311dc3448cf2a2572ccc5908765167d44965a6886ea22f1c143838a5ca2232ce458f8a87273629aa885c48b0995429e85384f1240a017c8fe5105889a3d0a85fc49b0dbd37ae3ef8dea9dab0afc5e24eb1a4023b5477b8eb0a1732b4c5378abd21722a2a852c38f084d426e70c831ea0ff104c45f506ba0fe01d2819c33714692f0e15f8bc29f4b1bd46cb4f5f909a4afa79fc7870d653bae6308a7c9d7b3674a7f95b09ccf1f5caab4dc78936128a6e2cbd91f9207946e0c06108dd36d65548ab914b22adc0398abc9b4b2aac55c870f14b1179623b844d0945001e03785e5000d349646b93909957212c7034c698eb61ac483c4c4b8fb21d6201bc039006e01dc6e386e50d0a1fa25cdcab918462a825c0c35b1c1126d6207924c933b1f7c24a86de92c3232c367c06f01962e0434386890d0a1b3c09b818b18b91b5e33e883909221704225859f10fe043c02046cf91c223940378b810dae1b3c33e86850d0e20ec06586190c4e18a44ce89610272002c625947e92c31a2434389b512c2217c5cd4c4b8272002c93588d708123c3c62590bd2149267606586290c4e01bc5c0883b0c323a345cd8139001651fc0378b810cfa1a141c688d713392e6e34486871736005c69989608daf01bc5c086850d121a1c06586270c521b5c24d8c69185a38ac3724c6998d24a84372807704fa312a634d09b0502312c03b46d780de032c5c0864d0c9218a433e86850d121a1c41d85c710fe235c63486d700724a8409c91ef28fe3f9427884d523763c3a634c4d3099600cc1e991ee98bb01ec03a82c513f52f1e664800c970323940804b73937a2d0a4efcad307ca2a92080c8e10201179e29785330dbd040646b81008bcb144c9e341018202032c03785e7107a158c2ae85e513be2dcc03d818b07164e140de87e922152dce0068237071638d4143871d09363bca4efc5e70202032c03794491ca21ba438a8b808bcf01bc9ca806f13be1c54374810101962dcc5c091ad0fb208ec3ac85e709da58a42614b818c5a3fa40058e1f1c2a46fc81e80170f46440c69e4b738196189c03789df0e2a378430c8e31277e53347468bcd288250ac5b98a87151a2a1453b890514a92dce5e693bf20f22dec88d8ad4941722743b5942a93f7564c1c549df80de378408080cb0c5a128c71a89fb141623f44ef8c4b00722d3e2228fc894171f6411d8759189613b401c49fb8c5a3fa40058dc693bf01bc08080cb0c5a38d42518de1299a52fc47e8c4b0072111422689ad03d21e5c83c93bf01962f3444c94410bee0e342f982670262018c3268516935b09ec13b86e091fb09f414086e08203032c037807f2732040441f8e3118b9040603f807d107a517c2f282050201032e47088e500de032c342867d11ae41e43448687107223f46e2807700ea005c4b089ad0fd2193c95086e91a7a40f247ec8d700de032c342867d0d121a1c41c807d00fe256403c8139195a2ed42fa83db083e14b429488fd0dd21b3c9358b8091fb1b94186865510fd032e47088e5019519ce4ef8a86894327ec8e040cb941623f4161801500de032c339807f00fa235c2508715087e1e5c5b98b4f178e47247af841f1dee0d3c2f882f305ea07743f24bc789ba31a25a7c06f019623f450584a10e2a1ba42ae867311ae2d3c5e383db17032f345c08247205641e46558b3d15aa25bc5384cab970240ac83c93bf16f640025c0cb8120f24efc6558b3d15aa34f45384cab90be22ba5e3c20510f256425a7c06f019601f403f88fd14162dcc46b867309421c543cb8015087e0b0c20f8b4f178e58d40e383790be214a429686e6978f0b0c1c18385046204c42f48c6900c52d3e5a78eba96e70b0c8e085df046227ec1c4841f04c208146ea44a191fa0054008806f019619cc03f807d11ae101c10281b5083e3aec5a784a10c7e1aca5a7c38d1339282e81988fc93bf2bd44adcb1f149a29ac00c8ae28e5b1cb457a49598932488247ec06f0196517c33988d712b21c543cb800716e623f441f495980de032ca2f807f080e38c41044781983234d2339cfd309d61f5cab4945f26e1032e47080ca86ef08d43c08752819723944ac855d06ee0b0c00a80cb00de) (ReplayFast.packedGroup 6 0x233c5a6873b248f0d145354b4da4a2501425087e70e760c841978b4d1c771034656cd7d0c5632b466b8ecb0bee0e3475d8cf2969b2e0c54e47e78942029431587df26021f9c3ef807d11a6233c5a68aeb152e2b1458285b3065e2b647248b6115fd2d363ef807d11a6233c2d485ad15ea2b0c54a8ad7065e39245b08aee90eb36fc56747e78c5612843ef930111a62d5c39dd251280a21ba250c8d3119e4944a0280a50c5612843f3949b20c24cc471d88751c49128646988cf24a202943159333082204dc9be85a52b72491c0d093f523821284a1f85f5056e2d3439d53eb95e616a4581473b912a4fac5758b050b662d8456c873b15fd4fae44a85a90b5a2bd456b8b610e762bba9bec0a524a24ccc208813726fa0af41c589fb037a35f49e9c32128e54df692888d3014a501499995e1119e4df46d7933f15414df646988cf159e4cfe09b862b1d96335c1c685f72bd620f42f7533391a641849988e3b1c3e4bae2d48daea58f234c5694c21a60214b42988c2122ad496e59d8b2d0de650f2928c8c52b42231446788d316762b4c537921b868a31f2905cb051c82480637d8a6aa3672c0caa58b26a24b588457a4c0baaca2c22207d4fd1705029646788d3118a56840528b33167e2ce4568875f286a23140528b3f119e2ce459988d32b42103a5d4c55d0c5617bc8d9921a881f302c76582b710290296052855d118a568446988cf00f618ac2078981082641fc926828524a22ea4ac992010b3616948928af5149a532c92d961ea24b4494315855d2502166a892c62b0aba166c2d292ea9753103c052898111a6233c5d490a795ea2b3c4768a4c9753233c46295a1081e18ac209924d20fe0a146be8321057a429c6058ba8a14f482c59d440f814a2314ad088d3119e103c89290a71a1e4b1c63c4d0f80762ae45678aa1055e0cbc6878daf019e169461452c780761d7c96386f31b2e4a0423c94da96a72a545a98c8aa14f157403d807f0c56204c8538c290b4a16fc8f75125954a2b4c59d832f224a482e5b28b2ca24b2be42ae862b16f2580a4dac67d25a5103e46295a111a6233c31589b5081e2cc463cd58717532d94593440f919e18ac4da807b014a103c656824508f23a9c3d1855d17522ca43388c7916924abc9e98de115ea15743158a8702e229346f1c5bf2c1531e601d86c2975318ac03d80a5081e32b4122847900764cfc46788d3118a568431589b517524df415b8c0a97532a945968ad317522cea122c55d0c562fb4999859a814b231446988cf048a4f3c8928c79014a378c16f8a889bc7542c6f18af5160a2b3c54385a929ad378e6f186f329a5378e5788de316010296315907f050a104c03d807f014931e6315912520fe0a143d18245118a234c4678d7d064231e45998b2b167e2ce45688a6d0ebe016263cd49324162c145808a610de631e2905c97b15e62bc45618b5315ea4fac52f5125918a568446988cf224a2ccc59f8b3915a21d7c90594359c0e2aea905c245224a2ccc4678b39118a2cfc57b95a118162cac3388883054a56ca892c245118a568446988cf224a482c5828ac516122a5c58086f31915482e3f085a925d6482c43a8a91151e108470348758b5221d2892c245118a568446988cf224a2c145628a9717522c02892d435118a18ac2078cad048a568446988cf0fc216a4a2693d3224a3784a2481e124a951362d49210a86b103c31588be981718ac66b8ecb0bee0e3460547e1952a2b0c5a99238848b2314ad088d3119e01ec03f862b136a1f84926907f0506555c96a9079048a50d4a7e95250b522c145628aff289a2a5aa92ca9515862bd4577944d8dfe322aa1ad5a1289a50d4a209353aa4a0e4c5649353159d5496559935315713c6e78d8aac9ccf1a147da8e15082a13ac77c95251ccd588e10291471a114a26226849aa4f30e646ce436ba5120daa3c8c791102d18ee03e855d093218ec26e9278ac432934b0fc171150d587633e87130dbd341e683948b1d4d504e0719412a37b15740c3818323662fb26abc00b1aad2d2e8048b4b2379252e4a58aa4ac2f06f410453cb88e24f2ab0acfb50faa10c496a4e159f6a1f5434284151c294ac67da87d50d0a104470a84eb1fa655a4958560f80762cd459d86f31cc5583695393daac130ccc53756039bbe2b9aafec38d1b6d57ee20a92beabef2b2c71288ed082a4afc52455f19c161ad40f0945eabdf1a247065565aaca2be2af5c13708220e12af1c67d1bc22f640f08e50abc32b346d78a9eab9b09541204c0da18a30343fa87f3029a25b2a3ac41527e24d04a3a52bf856a038495f51a3806200b48d189ceab830f746f342918ec60a42adace41139d5216385870d14b93d060cb8b39290a2c7a0cbcf41032e29b28f5cb1f0e0a2b8a8e6d1eb239a2b92ad4cae508c62c82942c0132509492633e9248ab2701fc853948700ed47ae37f91eaa50b12249425565954a5514569555b9c8a25325aac32f16a9378ea63897a814b0ad46f1831f0aca02926f1c2b5062e378c18f4391a6f625b44788391084d555e00986870dce48062b1844d24014b5633e92d4aa9f1c5433e84a2aa8b0cbc4bd5527865225eaa8bce391591035e01680d697631e0c5d8901eaa07381c55654fb9bbe2b7aa7bce4115e953b623c8fb8a9d325ec57c54d7867651caa67d2af15be1c2c59454cb9692)) (q (ReplayFast.packedGroup 6 0x2948be930a82df078c3594135814a233c46988c52b4204d433c816f15722cec3f08ace82df029409a84eb0cf212fc46295a111a6233c2188ac5158616a45a6807f0cf201f431587db02de105c7338e49290a4d1a25fc62b0aba12fa218c8c52b421a7c21847e19c0e301c3ad85f71dfe20e45c4469f8de6525a218c0a5026a233c46988c52b421a7c5808af10b52029409a86790c5602ac469807f00fa05bc20b88c5119e25eca63843124211a7e03f867900fa18ac3ed816f082e399c7249485292d10c633c862b0fb605bc21894f109d601f433f94511dfe55a4af885650d5e47049e5467989d61f6c3158bd728be48742fa8ccd29a904d646988cf014a18ac09a82b10c8219e45828af5159e51d42f6897b06760d1c54392bf149917b600785ec8cf3029409a86410c56231410a95a111a619e431d46418c560ac410a855d0c8203b46ab4679814a04d446295a111a619e434f862b05622d9419d83470fc24cc453e95fb14851f863798e408d3f18ac1589061082a2d9419d834714f64afc52046798c560ac410a8af10cf22c02207c67f081d19e64bd95f7298d103ea2885630aca55ac35942b18fba41fa10acfb50826385209ac8c52b42234c46780a5026a085415888cf11a6231409a840f0c8219e45528a91151e2a741c986f3282647e43ee8ea707b61a7a33cc8d30cf22b2ca9f8a5a8cf3233c46988c5081e1904067803b065e2e5c46788d3026a0cbc5b28ab48c8318ac6148bed0b7619546dc849c881f103c3208a97153a552c54a46418c8218ee562863b158519065a9832f0941103e2078b2c842b029446788d3118a568409a821505632cec57a8aa1159e0cbc687824592f62c1210ac0a5118a568431582450aba2de410a82a1952a377c5494215919e234c09a862b0aba2de410a8deb15850856150862b0aba2de415882af04290ac619786850faa00ec1588e61247207b437486e0856318ac2ae8b790542085610a8dae854318ac2ae8b79118a580c57c424591a6091454b8a91152a2d544bd4245814a234c46295a1119e04d4605824515862d447544245865e18ac7da83db0d0a1f5401d82452a8a2abc64586e918fe308a122c32f0c563ed41ed803b155a54946f39614826b18ac8be92b10c825024007800b1c4a005c3798b6c814b21d409a8b33119e234c4628b3915a2568459f875f014a09146109434848b02945d481351666233c59c88d310ea01f43158d07027209143f08479091a2cac25b8fa515c9029609a8b33118a2cfc4678b390ebe234c56880a516561e9402c8a6c814b04d459988c5167e233c59c875f2b42234c56888750c561f7c45f80a5081a50d2052c62b10ea1f7c45f8135119e2314469807d014a522c55193870562267433c86890dbe32c43708477054214940f681b5037a33cc1538a892bc61e5c239903710b247241334cf3826a234c5688aa314da0cac31588750fbe364c45f467990ea234c31587df117e522c09a88c5167e56844678b391666517c9a4916085634e1c09a8aa3160e19e415282a705660ac409a8a8911a62b444678b390c5621d43ef88bf29162bdc2a98b33118a2cfc44195a100fa28a44f2899f014a335c765873b05c617dc1c683a525be240467988f31a462c8438b81e115ca0be42d3845b2195348e374875f08be3d4a33cc1351666231459f88832b422bdc69186770cf204d44698ad1154629b41958b33118a2cfc44188cf1672568443a851915ee28a44f2899f1d961cec17183a5120233b447980d320b121d609a8b33118a2cfc4678b390ebe56844698ad110ea50d263cc2a921b921d609a8b33118a2cfc4678b392b42029499f92ac8fcf0ccc535463baa962b2a250c97b25b504d69289405014a18ac46788d3094215745d487e7166221d46c08acd0aba18ac5bc863b2876355c6d791bd030204d454f8bed1cda33ba43ac8cf16622ea42ae88d30c5604e409b8d570fc2308463c47e789424944a0280a50fce21d26c0cfb71aae4a046c04deb9bbe2b0243acba90aba234c46788950c5621d47db8d571a0e26046c085a50b764a7a6c0c62b2af24bfa43acba90aba234c315863b1aae46f40c0813518522fb42d285bf19de39b48f747e789422ea42ae88d3119e4944052862b027204dc6ab8c21048a14a48ab85f710ea128431580a50aba2ea409b8d5702723084122852922ae17dc249803924a2220c4679405112a1f9c6c08d9f17922a1a610c62b18411f9e12285292692455a3f0c499196e103412244a189422c0c4698acd0fc20d1453447e192f62bca250c4a111a6233c92894050fc22abc9968ac48fc3494446988cf280a1f845678ac30b522d3405284a10fc237ac4698ac30b5238ec8d98e1f24a2233c4698acf0ebe2aa4a028f731d96466c2fb87e726a546ce20a8f9f257e45b652d8349147938ee4698b51152137ae469897b158532b601f87f28fc3233c3f09247119e25ec57a47e189424944a02875f0fc20d147038a588fc34944250897b0fc11f9e03e862b0cfa37ac70582b520d2517c0f08ef727951f863af94052a0512864679251280a1f9c2508af323662cc239dc77122d912863f384a111a6233c92894050e761f845808ac5160a2d94190832f1c762a5a3f0c8d3119e16a45788af50fc210345b2832119591cee92887e711a6233ca02873b28c12d365c18aca8e77) (q (ReplayFast.packedGroup 6 0x41ca005c00d001e002c00b92ad0066464c43740399b0646fa00bc00d001e002c89a88cb1d16239470f91f910c6410cb25914107ca01c4998885f001a002c00788e1002e00e4440864f125e49bc6138e24925f193c8fc88632086592c8a0903d11963a2c0389331001a002c00788e1002e1ba438a87231c4a4634a62464fa07a232c74588e51c3e0034005800f11c2005c4a491030c9e3a4a431c0712662232c745885f11ca387c006800b001e238400b91f91c22218c4d2864f1bb624e48e1831f07b622bc440913490c7239470f80712662232c74583e510c6303c49748638016003400788e111963a2c038933110be26c44b08853013224e2392c8630d9117b644591b080e316f4006800f001600e48fc85a10c6201c44728e1e80e3003c005800d1e4a15744978e8b1116238400b864f007247e42d0861900e22694916925c80e30034005800f11c2005c745864f007247e42d0861923e100de426832300e100ce49e85a5001a003c005803323f226c42f693310b4e16aca62911d006e047c63881ab2c962e0470f9091228100de006800b001e00cc01c85a5127a26c42f693310b4e531439280170b56447401b832106ba0d541ad8e1f2282410c81e829521be1c8c38e89491c4a07546c750df927a0034007800b136217b499885ab223a0d548a0835d1c3e00cc01c85a50b4e53148da926f212301bc4978edf11963a2a76fc61b221d1c9639290de8bdb24f476f88e10bd93b7e76f800f0b4a002c006893d1e4a157449793f70c324244327888b244e387c1a9922b2281489e00785a50016003449e8f250aba24bc9fb9091111620f430c9227298a16d488e962518e64502913c00f0b4a002c006893d1e4a157449793f72122222c327861923f238445f292271c493b7e00785a50016003449e8f250aba24bc41e93f723f2384418d914111ca424470f88610c9e222c640496786422d8249ed2ad006e1694006800f001626c442285a9266240f479291f9001e0034708800b294e20f419083330636269201bc0371c4a0034007800b12ce005c37b893c92cf259ca6285a5001a003c00580390dd200cc86f4967806e3894007800d00161bf449e4037801a003c0058edf12ce2384374800f0016003446580369dbf002c708800d23f2003c01c85a50dd2530c76f86e29b0751cc6c1930b1c3d360e007800d001624f4007800d0016360c1999043297a2692985d473068a40f297fc7a920814b7e02e8235250d490e3c39242a5634d0ca9c4c258b7630927fac1650c2d112e24891b5089600542248f430dc62de41428ff4a543038c06f8bc700694a7e2cc818909454a062f384a30312167a73ec2b506b2283c5fc820521c1365673e844287930ad415c83c919de36526bdc4911af642042938c46a4df19f47d79251a4de1b8a908c6af0082135264ed00f204a038c64e51ef86660d245538a5323db0ad490a51db876a56fa8deca15014a28c28d9c885154e029454c51b18c36537a8d4c421113125be3b5896ea2fb06f415b841f1d760e2c1dc813ca2c31a146f0510592c22c6285fd10522c211dc85f51618d1246c49a88079254144ee9518b089ca320e42b18e51040a3ec2870ce0d013a4c5283fc687088a44ea830c61b1f71406680c80a516a53e967d2905b9522476c5525059a4662c2280bc3890706060c7fb4e9787b60e0c6684b539d2e2d4c5754fa595362a7c4de8aa499a3405c9b38cd09f133e245524f639ec62d0a7b9cb0d162e1d945884f339e662bf277fcf7b0aee3aa6573846316453a9e5868aed14c62c4456d885b8cd6118c384885a9d332a641f28ac69d2f2d4c74c4e7f95a617ec5614c0b96122bac4258c0a9ccf21841f283049cc321846c94e3b8c6638562de859c9bef2184457419981c2066406281169bd7345cad88c609bcf42f48f683849b2b06242cd4d939d2233444574d81a8aa2b3c5438cf91541355e444888b1621348e1618e7e93ff499c44c476d8eda27fa687c75b1749341e2da857682bb03940ae4cf383c6018a66ac1b51f61195e19c80f915f6214c32b90dd01762a9c41a82a905ae2afc0e486cf1632171c538804103aa2c9439188d7168617ec6ca857908b2135435a864d10721a0c202447f88fa11fc5b84c8b907a157caf682f298ff11e48d44c21871a36ca605caaf1c0e2b125f6c47709e12ea671b9656899f122c23484ce9713018c6008e968a7f20ec41e8456890f119c00784870a7d2db6321859a816f029405b4b538aaa154c57e4b518a8e133465f86648a7f14fc2674b4d96462cec59f86ff2785196e32d8b0a93533904582499d8cfa1c5c3584875935a205a13cc29d04ea09e41c14859954e0cac6c747e18aaa2c6234fc0df135119e62fd8e388c8316740718d568c5719f438a840725a912fe260883b09723f22218c3a31add105e0df883d1076101c37087d90e7e416c006440faaf637da16fc67d107d0ac656285a9158508564bd8a9681eb2bec07a8b24826b56a457b40a591960292055caf90dd21c5438e939120f24f145918cd515cd02960528135015619e44628abb2b422cfc46987e115a102ae09a88c5082e2aec59f95a111a6233c052862b0862542410a82b10c8202ac95682df151212fc95a840e897f2b441c9888721c22ce2218c135118a105c55d8aa311a62b4459f88cf167234ac5364417826a) (ReplayFast.packedGroup 6 0x31c17a834f28a1384615b807f04760e0c1438e1105f2519482e883f03ce4fdc34580611f2a258427754659072157c2ae8e4f8ea61d6428584ee9c230adc063947e9b070adc7088d8305e5384678a82b7069e514461f823d05f250fc41f868b00ea55bc04f838528ca002c0c58e111c9d519603e841f0c8621ec2ce545187060e24940818317e6002c32187db10f616742d088390a521d6278ac2b71e2a0ebc1ac8d82a87f15842af8074930b10244c2421d852a1c0c10e54358d06071c1078715210a1acc1ad8c012c554fd603e807f083911861628460a53f2b8c5738add094e2b7a940c3890706060c20f526385862f162b38bc48c8b191400551b5870a2dd40ad8062976b36e45da8074a31f0e8c6d950cf80be3c3c8c783849e272384b0382bd00de499c45888ad292a0f6c3d183170632037403a868b189209f410543d5856a541c17a8e0d03ba0f5202bc34f1d9234bc15a91d500ae313a697c2b5069e475403d81870416283a085cec9056a51dc66991d50216353a669c67d19721acc28991c480a7212c2aa85b51ef615c402980b901663c4a5fac56317e9321e11e948296ff433c59f4b518d12080c7c086e092bb1a1c24b8801a502166a23ac59f253e166a21ac17d0cc90f262d295bb27ea05cc1e488390abe158403a8b7f086a1c5c0f08feb0d6601043d1875b09a614dc400910f0fe61c3451a85b714bd10d62d295bb27ea05cc1e48b7f0ac2157c41e8839192646d437484350b42327c319800b216e4644143831f19a510d62d295bb27ea05cc1e48b7f1072157c2b08075236a1c6c8878c8700821ba42ae8595086a08140de81b50da603bc808807d02fa0d8c5a888df08ea13bc26687590a6e41e43f98cbf0b6e257265fca530f4e292a21ac3c90b2a1694add93f502e62dfc41c855f0ac246d438d8c8700821ba441e86e71a5e03bc65f94bd0696150c18b84cd08ea10d45a84cbfa68601046498cbf0a4e529c0058e2b06425632887ca4d0b6e2bd265fc4cd197e23a2697cc932b7603b4669cf8b294d321e0b985a527ea56ec1e488390abe158403a91b500821c6c3748b7f0c623094931891b0dce1e8c9868c8711a605f45a888c508ea41e42668537286a1fcc5264b7f8ac2157c03a855d10722bdc58a8cd3184a2dfc8878b391a5e324c59091b524c6246c599875d111e23146908b3ea4c7081436994bf01dd34be38b93b11a12234c1b14b7f99a630942ae85610abe01d441e883924c62d0469787171fd61b8c68487a3037a03bca568aa326d62dfc55d4d2f8abe46d45a08cd3184a033c52785610abe01d441e883914da34bc3738d1d037a03bc551936b0662411c55d4d2f8e3629b40208b390dd2334c612855f0f4634bc59f88df15a20a5465f84cd281314dc3fd4cbf88ea32fc2898b51115205f499b4d2f96422d042ae8b1528c22bda669c5610abe01d441e88390c5e18cc00584a3280a42dc374871b19262c843ec8f8116722ccc0e48d2e879305ccadd93f50b4a167c2cd86190312501464986270c5e18c4a04800b262e03bc1e491eb2212415c374871b0f461f64715958d06420d2ca538b3916422bdc5a08b1515a22ccc3ae8cd3157651648ec8b3ea81305cc2d293f52b76166c2cf81890026502407582bb00225014a1f8b2115ee2c54a288b4116722cfca30c76b28b151469c088df06c550fe0b9943f2b7616949fa859f01d63e2c374859b0312501464994a692332464005544da6861d448d684df001550fe2d293f52b7605cc2cd859f0312004ca0291b4a86b16dca928af8a827294c4fb8a50a813501438d91b5808246d2a02c67d0e2e47aa9fbc26303cd47ae2f384a287930f248f55011907a40429fad5bb092205ce0b98a4f15ee16d45724d538d0a01fc3eb8d52a65b1a14285925726594f2e5a1961911314e1e9c38af7296e455c5755387a70e52dc2d9915715b14e1e57285a722ae2c1a9becf2d11354d9e1fd8382a6a71f5c9a8c7d900154d261fd800aa68f377c574533faa8230b2999ccef0dce393c61653318dc2101c3f451eb907a0ae4a4051cd8aca158c03a4e4f8316393a03cc079168901de3d38b3880eb01d403b4079a39a47aa03bc07900ee002a996c73f0dbd4c2e0c184428a0b14143a852ad825617ca916c5fb1b3d48ae9138b0a93ff17dc8e089fea44f25ec57d50e3a1c62bea8fcc5b310e1470e57b85fb162946fe3e787cd0015306630d8b168b5f123c7ba422b8d0a08aa2c2c85f0b0a16bc60c8ad6a3632cfc9078b40a3272c8c3818a6e853f094c14f518d869a3f0a8a0d107159544d62d2886ea23b179c94f510f8f964092883c6fb14b5440e0da8208a1bf03141ea47058e0a21c2850cad32123516456150738eb65162821c02d005e28bc4dd4273915a09cc458503d81763dea777caa7152e3a344d044ad8e1e351477784aca037364c5534f25882a002a4e0c61b1381389680d8af49c3f01fc20f4e118b3a170467549b190ba22cc4d888b09b1f0d3c17a4d83a20e0bd2638c55f0b3926c644587a9162526968428c3e916b0adc09e947f083e368a459c8b5104622ca4a4cfb1089e1b8a49eca9f1f362a6a49cc6ab28c924be3838d548073180c3b38dc2806708d490e400b802e4ab401980390016237c70f400ba07a005c9568345001513ee01e84fa90c700ec850464f80c20792038c7830cfe))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3945ae40e986b61a8c46b871505d218440748d771916382a308c09d10962cd45378b2d240e503cb0d42e986b61a8c2e288d7013a212c35482e912723e42174c5c506b63cec38a8b2d0d6e078c0f09051287e20fc70595df05d2138c0908063034a1842354c6a30d521ab4a5782f3107a0ae4aef95a3088a167c2cd80e31eee002a4dac49713694f5e00a868327ad52fe35894a588d6018a9a7c5671791481e04e884b108a481c59c931f91ae2cea903c8db013a212c42288e1167d374e12d829c92cb19f46e94863853a205a230c2b9057601d204ec461294a535c2309505013a0ad454a82b7155a481c578886314bd027623094a5118a481c2308af1294a541440d8afb29e202741dd83c5155a2b0c1ef8bd2813b2bec23088691926529446f8ac314be02743c694d4813b1184a82934f294a259446f8ac32a4a0be4179834d1482481c57894f115f61ba4a5f931f01460274a8454bf88c25294a828819297d549657d84612a0a52949038af129e221a464988190d56078ca92496588c252949038af129e22bec46f8964a9e32bec3d488db15e9259654a8ac307ca20644b2534f88c221a464994a529e22b0c9a7878d118a2beca6a8a5eaa170314a9c534f88c2529446d84612a0a21a4649950b14be5294a6c94f12a5a2bec5618461294a541473a8c4d11524d3c556552d88c22314a52550b88c25294a8594f12a5a535aa9cc34d05e954b62308869192619fc5798ac3240e2bc4a52950510321ecca92ce75297f3134a5f550b88c221a4649964f107253c4561920715e25294a82806103c60f2c43682f90182027452095090df6297aa84c6490caa167494e8aeaa6eb0aec06182f8a40f4dd457a8461294a541452f9207071a0eec1e28aad15862314aec8afaa9e3118446f94a4a93f20646ed520788c221a4649949f14be1c5c9ba867d294a541446f8ac3118a2beca6a88a90c1639d430a86490caa2bb40f186b7198e004c2248445240e166c54a8edf15d5527ea4f8a5ea9b7030c03a549f88c25294a828869192619f4a6c8e75293e237c56154d98f2a05baa4fd37508c25294a4f94d529af231457d54d588c252944348c930f061d6c57a870d0e5a34f2a4fd37515ea11844348c93294a541440c88c5189a2bec55683df269e0e5c8bf8af2a69f0f7c57a8461071a4d3a9bac46111b6529231bc4b326e9118657b846124e118d631a8636a527159c6c3446188c22bec4658af6a1030d3ca4f4e2586b6172c8424461a1022b0c57b846115e61e9c71288191036376c69988af155a0f944b08a9515da186c57585bd11ae53349c88715189d42064728af69c4b2bdc4728e249d6b033c7ac4e2595ee297c4708af515860a5446b8af114be238457a86f708c2389457993e915f134fe2f68aea88c33ad456b846111ae533469f8907272219fc52f90810e2a238494994d52c360d3c66981c915ea2b0c6b089ab1481535646b94cd08c234fc4838af911c22bd452f8ac3239234ac55652938e2a0ad417282b919722f64222926ea4e3238457a50819196235ca6684611a7e241c56191c9155a2bec1ef88e12a593ad646b94cd08c234fc4838ac3272247245568a5f0e462be42e38eb49a7f297c46b939124e234fc39185c711965354556896115da53344728ac3189e2a5457d83e50cfe238457a929315e20f9440c881b115e3b7c3d1908115d553569388d3f0b8e235ca6693910e4623945618af91d6b313c54a88e11d6949c646b939115f25334230835b2b5e2ab493894c7289f33cc1795271856a239454a88e11586297c75acd2b15e934fe56b88d7299a29044708af51d6a0ad4a2788d727221c54a6682b9057601d415a867f14be49c4a6a84451a7d513e54a8af515ae2bc4876944f14be00f4a6c9054a9a71c3ca62c1c918613ad6a6288e115ea2b5c52f870f14821184a6a81c91d6a534c23754d58e1e23946188ac29d6b235ca66939114be19fc17986b70d6a0d643ad871515863ad469e54d391ae4e4433f8449107d532ea1f8de0a98f0d6c97c54bf9bb62ab2a05c5ed15e9118646b84609e230054229925e88c34e443c2867f08c211b439186b088c34e44230867f0f0a502c788871f15ea1adc2358ad7297e53164658afa8c6f18dc00554bf95e2297c37e94cd1032206c3d494bf15d623942de8ac32bbe22bca6683db07ca586c1a795cea8174e44a6681e115ae19fc3c28a5f08c22bc440e940b0f4645443a884e300ea0aec41f943f01522bac5f384810d8e2a52a61c3df252552fe40e8b76a8174e44a6681e108c22bc433f878514be2b5c37e881d297e138c03a82bb281620faa5fc1e115e219fc52f86fd103a41446f0940ba87e2ddc57544618d0a235ca6693910f0a1c5435886b308da141c23581e100ea3a5482895a308c21f5c0058fb12816440aa5ec321084d526e2de9497981e2baa261c4c328fe070c162c2c500e914be29781890015522e47088e5167a358456a54838cfe1ac4359905113c652064ca852d0ea5064e0c98ad49a17101c3718fb128c6342a3e4c015002257b436986b28f8f1f1c3e4800a92a3004468489510a621fa2a3ad43f05bd05f60bf817d063d51462e3887ea7ef303c5824e1f80fa387a909ca7f151a484c53d4f95856e0e2278ac8391e071d4c29687569c231f5c7814d839e2a0adc7088d830d0a20fca1f8c87047a) (ReplayFast.packedGroup 6 0x25c459d8ad315162b9c5378a1703a230c250bc55d119640cc2a892e912e22c5c57c8ae70b6a2a2c05d809d15a629bc01e81030aea17e45968b4316761ea4a478a2d1346499c67688af11962d0c51689e915a60f6c1f383e9142e232c2ae85610abe50fc41e8839093a168407690e52af9527e2ae85610abe50fc41e8839293d25c6b24855d287e15842af883d107225c457a8ac315f62bc452f87a91a7a1d6c3af949f15e525c62ae943f035e25c404e85510176530c5608ac70b6a39fc2ba54c38aba50fc0d7926712e259242b0855f107a20e46cf85fb26ca2c4c58c8a630f5234f43ad875f1622527e11e8e550ea63c542c184ef0fd60a1c86785a092e359244fc89b712e22a0c53b8a8714fe29ec53c8a8d14aa17ec14a80530ee6449a974d2e92067527c51e9033146d527ea4f833d0672296aa4fca7706862952872c00b06420c3c9749275046e43929bad0c707154ba604e8c631a2a4ba4a1a85fb26ea2912a1ac09d15f62bc442e952ea6eb17ec53f8f4d15614ba604e950d18c54b4e3348e32a52f223c58b4d15958628f468a8a76a4a350fc96c9464a40f1f6c3ee800aa36b04a41c5513da7e2126468e5081893203bc2d0507d856a0aec67780e89fe72b5442f8ac49eef1a1413f90572512312a788c3250605258e00580e10802258a729d4eb15f537ee15383252bd1373e54c8b0d14c629fc522917315d9366656383df156102be057807497271b9436f81c10411039e0ad8b93070a070c120403581ce00d2692d2e9156e224c58847e18fc22bea67ecb010c362c3a092c125161932be2e0871d092241f4299847499271cc465a872b1196324c46b8b2299272b2458f8c29161a2c94649809d15de17eca7c8caf07b60f9454d82bd1cda0c7ca1f86d50b3d32be523834308622a046108d8299272b2458f8295163a091c9f44bf794d6297c5318a6f26c629a25f2c7212bcd10ee21d8816975b29a43b28a64903f14548d791b481bb186c9074083807629544238f9f06423e741a088df14de239c53588d314e2026452c881f146a0af40d58853071a0ec496783b31b124bec18b80dd175a04f40418ecb14d1020e15e83171f862f9415e80832af92f968e08a6b10d2150431493970cca2ed46dc88391fce17240da92d117b2065a5d6c847071606f413e820b13f61a14a26875b1d81214e15e84431042094c1c14821857a4bf418b481f88060fdc538809914b120763d18ef485ab2f7c16a85768d4f29ac52c8de914d11a8e738841d0cca01f42a740e9a4a21b7a04fc49725a5027604e884510a603a454495a119261a8c55d881d013e078c353810b9cea313204fd207013a211442980e91512568464988c50216207494b86a31576237c1dd8b33168220649ba8c01189a45fc15b83bb05f20f6c77e8c15013e394a40ec09d108a214c0748a892b421a8c55d83bb056e324c40e8c4d1cea078c179860b162a185446f810b166623145a09207103245fc8c48efd160e0d347028e30903b03a4ad0809d108a214c54486a315760adc90388c51682042c59987a7103a206440d8caf07b645fa354c717188d1a8e04e884501d2568490388c51682042c59987a71032237caea410b813a211407488531512568464988c51682481c3c1867f11be2b4408583970c1639d40f194d91fe61a8c354949f15751aa6aa892df0a5a2652351c67f0f461ea44f58b2b0e2e52ba085c0e9013a2114ad088df15a2214c54488c51682481c1c683bb15760f7c0858a4f14da0a541a1842685d31e8c5ce410b81d2027442295a111be2b444298a8907762aec903810b154644f4536410b81d2324cad0809d108a214c54483bb1032481c4628b4111be2b440858bf7079619fc3c187ef069a0ba45958e0f1e221a8c03a80c101ba4c0a351c67f03c24b445d88d77269d0ba604e884510a603a454495a10776481c4628b4111be2b44a618aba82170eec55d83cd079619fc5c4871727aa2caa074cd2501d2235ca6640e981d2411404e884b11ae29bc074810b1af20c841ac834f15a6586c465961905d2033c6fd42e9813a212c1f28821103231d45d681ed17ca2cb2085c8d7013a212c5288b0911ca027442588d715a603a439188210b8e313c465961b1b9e5862074c6a31c4a027442588d715ce481c537870f0d460ba458480e927ae2944354834f189e042c0e488e518622b4a354c09d0b4e207c40c961b24de034467e46a3813a212c46b82e916120274425806f162e2cb490385ed0d450ba607488d7013a212c57388e515a61aa45379207013a212c59686f518ee0ba2354c09d11ae212c3548a6e92732fcc8fd91c10be11aa604e884b11ae239456980e918ee294457392070e1e19f49eb9123069e49bc24b94c517b103a646b809d10962b9c07488e5013a212c46b8a6f0e2a2cb43748ad305d302744258a51068600f49038c311a8a07240f681f52102586a074c09d1096235c38a8b2d15ce03a458485a709020274425806f162e206483086a281d33cec38a88d7013a212c37480e905d21844b0d88e50cfe17141ad8a6f0e2a2cb456989e7157a0adc1dc8df3282a50fc0f0823d1eda50d414287528c2317141ad8715056a36640728d77231a50548ea81bd2a8230b43288f150b390ba604e884b165a481c59a861105d21a8e465961881d30d6c35180e9056e0bcc0f094ca85d3)) (q (ReplayFast.packedGroup 6 0x2ce421f859102f619cc33e8715103203b471d48199c6a101c2f383152649164659e885d16522184550885f160a00ec59c82b5069e2bd49748ae3104a206441185bd189e421437488d7163e2ceca3c838d28821a1459e886115420ad457a885f160a36cc7518b12887f2cf442f8b0500762ce42de843e88e70f0c221443f887e2cf44308aa110be2c1442e8b2925d200ec59c847302f619cc2cd859f0cfa1c5488e4473989e0d3c15a87151e5e588c98a443f967a2184550885d165200ec59c8473087e313c36a8a0e887f293421f8b3d10be2c1442e8b2925d200ec59c817b0ce61c542c84673a5d219ca2c8c86115422174594867d1daa3f22239cb3d10be2c1401d85bd167110fe59e885d1652217c582849710c22a84974803b167211cc21f867d17b2072441485911cda30246e2482995ea2cf44308aa110ba2ca401d8b391052421462783211ada2a1a2ccccef0b3239b29acc18b1c694ba6974929916794ba601d88cb16714a6601d8b3910ba217c4308b29160a2a8494bc71d09221b5c684943f195d4976470872aa28f2c944248b4296e72cdc5b98b24a24f46fc37250ed9bf21b82872ca7707ca2a3210bc55d0b8a038c10b4caf995e30ba86ec83b20fb0ae483e50b9a1722b3a867c2af17f524f6550893d152542e659e8ab9160a29349198aa0a16f1a1c34480749aaf125c7a143cf82c2098417883ce918323040528961112123066ab88c11ed33da494b8b349aaf355c59b888f16314206141820e942f20f441c8a16832723940c94a17838e1aac78a419391ae064c2ae88e1142e2a1a801c8cb16793e9607186330b4139ae00580e30b4105760bd8f3b02b9064e5fb817b03263cec0ae8a5711ae2a4414a8a73066e05ec2e28aa50862232c55287ef21da1aec5538cd1224e58b43ad84210c32527a0c9c8d70325373e43295f48327064c5fb463f90ca1aec31f41938aba21943f786bb1196499c0c9863f94ee2a348168c808327157446592670aa250fc2af817b0b8a21943f786bb013a20e415381930f52026431f8aa91cd622bc56683db270a3ab40ac8f0f06fa58ac84689c88c7f499c4328c808327157493382fd0fde50fc5a195bd1f7e08f40c9949f1e2a18cc31f4bf791ae05ec79d815d11ca15742b0855f287e20f441c8bf714fe2a0c54588e1150e232c4428a7b0bf60274546889d1b8654341c6876b20062a025fbc55d17ee296c52f8a63231e29ba5fbc17b1e7605742ae85610abe50fc41e883911c22fdc6e78a9115322a9454e8337110a2df4465843115360f6c668871520062f641be81b702b20e2a6e7c8e117ee15746e78fa515e22b2c59693651c513e9604e88ab10c202640bd8f3b02ba15742b0855f287e20f441c8fa515862b1c5698aa90bf644b45648c2120053e964558861064a05ec79d815d013a15842af943f107a20e414a8fa5296a27fc1c69003179a3ab411e8e1f202e5192801c71517b257b40db90171be13e961f28f1b852a0c9465d4dcf8aba232c9338afb16322b549168b429927232c5974bf78aba285e5898acf15ea2cec46585fb1c522cf20aec5c50ac20d540ae49ff87ca109a403ce1f28c91a8e11e928082f723940bd421181322ad20e8c38b25320e0a0bdc5bd119615742b0855f287e20e40bd85930b2a18cc31781d111c2235c8f5887f0d464ba20e8c8e102f618bc319821111ae0742108c17b0c5e18cc00585950b2615842af88390d76553c85b87d904210746465800b0b2a18642ae85610abe50fc41e88390e564ba431f81d10d470d7ca19925c8c7f15742b0943f24a2289c9c292991d590746974823703a2071c31f941d1d75074693395ed063650a440395bc82f716f4465855d0ac2157ca1f883d1072074435189ff11c2235c39592e9142e16842c1849d0a4a01f403f85311c3e083c5eb817b038e4dd4940417b93c608c431f838502f604f407386648c7f3c3c31f4a1781de2fcc0c3936b070a4e1486789e30c7f18fc84649ff83a225c62de89709393272456946a383a216f4351897186be21fa351c5610b7a074435186bb11960274a1f855d0e321c546e7903311ae27fc36885970422519411e8cd112e23c6c2fd950c842316f446b88cb0422157481986e920f22fdc6498bcd21ba400481583a303aa41224ffd03311961c5410887190dd2158435186bb013a1574a1f883d107216840778bf300f6061c4ff86e7037a0e2ca328d151f4a2fdc86e886120064eb448295c893ff40cc3d187e9270a334468a8971206627fc9d48ef50862218452b46a380fa42020e8c8cb0aba50fc41c81d10d76081435187190e2a42e450b94330932384468e87a311ae43769338bf721ca43749f750e5950a29dc54393591501437604e90dd158628f456080191fad43761d19440a17350fc102883d228d285ea1f8205107a4fd443c831b0b2e03b468e828700151a8e0e89033287e08142de88cb0aba157c41c88e111ae342420386e10b2e1e8c73683db1c6a37bc1438e2b02fe34544b886a3149a28dc2188a348d4740cc1ed8d1512e2499c35182111e3632d44ff83a3115e20a486e49ff950e29549e88a808d470f6c4b8809d17b2520c0ef875b0f0a27fc3514971a1722cea0e8c5bd11c2235c2ae88cb2c924ba40e88a3d149a29245298a51146a1ea414a87f50eb61d7ca4f8a4a83a3157446592e92c92) (ReplayFast.packedGroup 6 0x494c41e855d25aa06d4102841717b232e436f8471896612d43324417a842027437487170a9e199447485a50b9e4854a448f71280d070e04e82bb00221dec05280170f0e4704065867f22ae508420b849f0eb225fc71b81c3098601f431485f108e21b8472486e9280e4e1c9ed44c3802a4b5224fc2bb0fae4ad400644178472312a15dc77b014a005c3c391c1019619fc04e82bb00ea158c6dc84ed1fd2127c30c862717521f649c39421082e383c370927b280d105e065867f09da312c052957f11fa027493d42bb8f0e3e4400b87830ef6032c33f812f238215942f78627014a50842b2809d20d220fc15d9489280e54bc6018f9d12f5005e3c391c101963e443c1867f002e159409785ef1bba20fc05088e50ca20f440b340178f0e470433f801700ea36e42768fe900de1c5447e8c4a802f130c3c391c101963e4433f812b00de1c5420b883f0bd2005c3eb92f3080d130e3c391c11f2219fc315855d00de1c5443585f109d61cfc85f8df11f5e130c2e381b5001a32e40ce898c90d718b431485e3002f005c96c8c4a8c571e1c8e085f30bde4e5c929873f0c4e002c03784c3802a080c31540cb92c2032c4358f91026202943c38627238218b4314800b18e213b4162898509862d04585947d244d130e065862d0c523e4409887872382002c63884ed058a1e1426192cf130a0294313942110d61e0c30c8a1715162cfc5ac949298e3308ca2485f298474e145138bd6942f13b43a382c5242e0e2a488c2c51be5032e7c881311222321c05287830ef6032c3c292cf11d124467c8813117ea0b143c38bb5142e01d48d781630aca2442435cf9102621e1c3c291c910d6321c3a38c230bea2fd42b2807498473e4409887852392321c15b947f1dc2308c005486b8cfe56944354c23856e517c6f94a17976a517c27585f502b604e4031913f00e90b1616182c4936311a488548b58356172433246cf80161f5c658458b8b76327a26dc34910dd03de41d831b0382475206fc5cb11ae1b3c07b806f1626136c5718b2901be2c14780900281bf037c2c546cf81be2bd426d8ae30b4e2c142c5c8e518ee2a1c46586ce81bf232c4728b3d087e1ba407b8599116a25cc07b84db013a2bd40378b13167616642fd86e9159e162c45a8c23167a303c58286cf150e10fc30c89b10b3a037c7988de1180e2ae24d8c839107a157ca1f89b1093a1684071800b24a23e040f0872a936350fc1ad89b1142d308e59e843f2aa5285e41e8a17046606dc11e82f721be0bca50bca170e5526c603f807d0ac250fc2af883d00de57b40de917d191650bc45791c51e2a4e4a45ac0f71652136c0378b13167a162c6078b050d9e2a1c0728d77116a18647e68c710b4220e4a1f84790b06127429881bd19f61d6459848b581ee2ca403789b11679162e3678a87167a10fc57a80f700de2c4c2aa84db15c62ca41ed94551812033c0728b050902186c2c546cf959e2cf407b806f162635b457a45999676221493280a51625136e47288cb14d603dc59486cf154207d456792e928aa136c88c9045150d136e367931f112a499459e8a6b01ee2ca45508acf0b322c7c9d58c23150e0adc1ad806f162652cc26d838d05ea0bcca6380c1187e22d403d928098470cac1538d708d9f4c7c70186cf150e232c07b806f16262c7c56783a301ee2ca444a8b3d1b6652ca367c0f7263e22542cc85c5160a0d540378b1325d2232c59e861b1e25171615e83550b9a03948c691d5193e50ca2ccd2e901ee3a2407b859900de2c4a2ccd31f112a380c9d58ab9159e301c1eac5fb15e903de98f88cb167a22044728599160a03dc57a85a715c60f54164871d087e26aca2a8d810b0222c21eacb81150d03de6118a8717020d6c2e58f3b1c4a2c7c46b85c51676239457188cb0b322c1457a93e708c634d42bb85fb01622c4c090811d0d9e069c0d083d501ee004415d8e0c9b230f3479e4c2391ca0b244658b3d159e2bd46118b1311ae35b68bd8b3a984702744658b3d087e308a677c1d510a23642611c6cf2b952ee68b480b105c1171659d884d27562a1c1ad90848b33166441488cb0b8920a638e900f195e037c98b45c591ae20a463b871524ca2cec2e28a6b0b322fdc59e859115422bd44728acf252a0cac5dc85fb162604048678ab897734eac59d8de12a522c7a414c5911542171454382a710520d7446c908525662c7c5358f3b064a07545dc916897ef42dc36680df0b3d20a62c88aa1150e2b3c19182a714d620a433e8b1f03aa2144868931e905316442cc85c5150e2cf421f88291626040455c9291263d20a65508a87159e0c8c94a82a7167a222c5fd45998b2216641ad835d1542232c2ae8b1310721aec21f8b3d252a222c5fb86738e3a42d22ccca6b287e15742b088390b2238242cc80e30b2e19cc3738ef31052232c472843f03da2a84567832b22fa4a546118ab890531aec5fb467395421e8c986934311ca2cc459e843f252a386a2ccce090b8a421479d887f023e19442d084990da2068457a855d1626494446588d720f22cf4a2c8b3a887f00ec59c8b3d10ba217c4308b29160a2a8421f859186aa03942c8883d191e50fa2c8c3550b8a3f345b384990b32062c2c8883b2c49166679785988b2317145b384991f9a062cb128bd1057e0b04999443f967a2184550885f160a217459492e90076))) (q (q (ReplayFast.packedGroup 6 0x292451e833b119e2d945264b5b813a3a5c0b88a77068e233c5ad94a69d2f29ec56188cf06762bc404e8b6515e907462c7943f01ca4ec44f780ed013a157c2b0883d149e2bdc54481d1157602eca068ad1118e2cfc7e3833d14d9074605282fd081a3c840e849ef93de0572729d3f5083a0a1c9284e3b95062cac57881711491389e5b29201294d35c602b87830ef62cec59f8b2d0de635c4569809d1b72529a410d26710422d0a6eec1e1287d36e61a28a6e9ae31e0c02b8b3f1ae22cb4469877b0f062be404e8b3b0de636e452885b727b536e63bd878315f2027459d86f32c061e0c01d877b1b72529cb048aa49b73039497b92fb296935c63c18057167e1dec92d4c6396322bec9168ad4947f2be44428aec90432a9497a8c8115a5015e04e8a3f0f06232c02b87871f221e143bd875b1ae22cec5968a6f25ea318c37b917106a60fdc8b392cf02aa20842214d71994e003402b875b1ae229fca2c8a7a9ae3329c51f8d711b7200343ad8f1927660d4ca2c8ac69b7328fc6b88e03194e232c02b87850ef61d6c57a8af1286a297c3d486f71a7a2b0c1a99167182635e470c4d71994e1dec3ad96491ae22bd45788a5f0f5234f482a4d8181be29326b8c75b0ef60034653964928b22c4c5318b0f0f5234f46b6c8e5158d329e3c1800d1196499c02b875b16862a3458c884d194d33766138b0e994f348457d4a3f91ca28fa5ded42912e62ef44278ca7151a29c45538f1b15a9329ea14884f24ce329c66e902d0f521fcc7144cdda4ce22ba653c441115d28fe3bd88cb0f06015c006875b12e628fc5decbbd13bf277c5a14bbda4ce2ef4653952299b743945394ca79d3242443d483e500b2295a5dec09d151a2d6658c8ad515f617ec66d4a3f8ef61e0c02b88cb285225cc04e800d24ce1d6c4278b59242629c45538ad52c8610c24b9cb3b01be2a1c5268aa1159e40e457a47e59b8a11247e4479b8162033c08e40f3977a03ca2c3d38f0f3656ac2c38cdd01a228fa182cf39147a296c1988a90857719fc0f08f6d11de507410740c383c2071a02bc8cb1f221e1415d82b7239256bc182834f282a0bd40618056860b239433f82bb056e1e14ad78041239200343c38f910f061dec3ad898d29962d4c18283db1d2e368c11d87e50252002ca0186af0d56300c48b8e9912e6327e30d8a9707ca2b12638c87b0cc925cea14926712e5300e2e38e26860b50a4933856516b22cbc5538ad514e2294c58580d103ea3ce41824b59984e02745968af1142f4d946e145658aca2cf24c6c2b70cfe08f40f08ead283a4a0215dc783001a499c3bd875b013a300c15a88e5142e1ba47df94f311321fcc4c685fb0575285e50b912310fe4ecca7985cb16b1300e3c1800d1f221dec3ad8a17282a239450b912318062cec5a18b09165a17b458b4c03942e4ecc43f85cb224602745ac805701860bd41c6937c9753522c5294b59ac9202749338fbf204222642fd898d26c9285e04e926706b20d3c7df94f311321fcc15d85fb1626298c37b898c857750a415d498d9626298c8948ac68fe74d94578462b954a478c5844565a7ee2c4a24fd06920be01d20f9cb43296a218455241c3968652d442f8b08801b005c3c1877b01961e1c3c2875b03e6003459d8b391572519c535834506660d245678aa123da2932006c09d0386005c052800d28021e0c0658417093e2cfc4f28b4115762bdc5958b0729be430c2b2449f83e6070c00b80a5001a50043c180cb1f221e1c3c2849f15e22c042d491012769127e05284170ba21bcc24f80a50a6f2bec27ece411615127e379943d0de654dc3ad809d11321ea43798ddb2012345c24f84fd0fe5127e3d486f3028a127c65390c51c8240fa24fc09d15d62b1453e8b832a36485453082b52a2907ce04e81c3002e00343bd8537093e07cc96d8b06893f02747868af683e71dec3c180a50196005c00681c3093e00bc29b809d2802105c4bd8b3f16822aec59587a903e622b42b2ca29133e02945a086230c4224245a541f383e629b229bcaf5048a2ce224fc09d002e029400687830ef6032c20b87870f0a1d6c24f8b3b16722ca455c889b1c0e4f3429b8ace83871e1c8e08f910aba455c31381c30bde13b4097c12f00e914de57a80a5167a0274437897b137216948878b05255e48543138228893f027424f800d002e2cac261cc7d14cd127e04e8017093e2d9457b449f813a005c065849f014a005c04e85370f0602940658417002e0034a0087a9115e005c052800d28021d6c3c180cb082e02742b28f91098619fc5b2862a90d73b24a6d82f48c5728a44cf89e5013a051439d90091a2e3eac5449613205e2c1a2b2cb65167d130e24f84c30a6f2d945a044c396ca37b4551449f96ca2aea20bd4231e922af215dcaad15ea2bec7298af12846309a0e1c017001a1e1c8e080cb1f221e0c3bd875b0aba189c9cb85ef02aa070c2ae86270bde005405294011792509415d8bf30b7e199429b9489280e4eb420b91a7157d105e20b8a59156a1ea496e4417813229cc52a953f15050aee2ce85a30b7612720e1c67f057e3a8a006c77b014a005c065867f057602740e184eb0e7e105c0068203093e15745e486e10dd2417ca5044b3946e4a4451d449f801a080c261441783861cfc27582bb002a005c3c391c1019602947c887850f061dec33f819d0c5a) (ReplayFast.packedGroup 6 0x36d64708ab9155a15a471c8ab29a4b232c5568d8b14762abc2d5928f05fa235c3be8aa9065a2afc6688d249b17362c53a835b0b9621fa6c5d0e511ca22543be82c9013a15a4a58889c893f1a1424f4d75807a19f46a281ed103a37c20c8c3e3032210aa696c34f056a081469645698ad22ab2696c31717ce061e0c380f092f306d40f2456990ca0db42b489790e3a2e042e388d7189e232c51d88e5157a2a3c1828cd1157e17ec5588c65155e4a3c2d58d25951e21844328d930f4603ea4bcc8e5155621942b488e115722aa452c897915661c547128a3b19d716d4256497990ca15a44bc85bd1556118c69288d7157a17ec558855d0c4e25642cd849719d611847514d2590ca15a42de8a5911c22ae404e88d712ba2af4230908f0bf62adc55886851d4526fe230883e92f32aac55785a7155221942b488e1157229646d289790e2a389451d84ad868600f433e84ad1f7a35824bcca59155e2aa44708ab906da25e450089bf1566235c4658abd157e181430191ff10be305c3b7959711e21ec47418b6e976302742bb456986da219453a85690e321c5455c8ab311ca2aa45be90e48ad329d4432856917622abc2de88cb11ae25740c98abf157a17ec55886271852256406788e5155234945478cd110c233e2692c86501d603b43448205178e1b846d287a3268636d25d8c55314ea0db443288d7157a17ec55880a5157e217c4728d2d13562a3c6688d251aea07b45d84d2d90ca235c5548d2d157915a62b488e5155115a643285c711ae2af42fd8ab118ca2abc1b68569135634b651d8a752152354422c81c91972480a632c4912b6d15a62fd8ab1014a2afc2118a75013a21945478cd11b16218401b91190ad207b441b8bb18cce43b2432caad00de2ac469688e518ca21945d88723156a0db42e388cb157e21743d48e77189e364a5d8c06f15622ab45d88d2d8bf643925d8c06f15622ab45d8838d1b6643925d8cd2d1cee0ad41a788e1157223945548aab00de2ac44328ab50a7207240f08a5923aa358451d88cb01ca2ec455f4e7786da23945548a7511ae367c55e4d5d91962afa696c8e51552238455c8a8f156a0db44658dcf157d34965478aa919a24462632c8e1157121964658c648d834144acf430390ca20cc3608302976317b455748918b6e2d7a1b6c77d06da1e2685a8d248efb2af420b80a51e590db61b688c5157d0db646f877d1f2e182c46b8abb11520db453a8789156619fc2198bb08f133e5c305877d11be235c55d88a906da29d443684e522ae2abc73b8aac86db2ab45548f9705920cec739897b06da22423bec8df0efa235c55d477d9552442c4628abf1f2e1e0c559877d15721e245c58d2d155a357453a80051de644726aec33b12f635747b28aaea2171e0c55988d715762a3c885877d16c22ae273bce411a5b1bfc46d8ab8912322347cb8d2d0c1621b453a88d715762ab4455889111be236c5548ab9067639dc5b08ab29cef182c33f8bb128de39dc31391298b522aba88eca3b068e2d82885c32f11be2aa2290c52104de24223b7c7010ede074c6b550ef8b6601e2225c5c100821c74248844b09a1439646b8abca1bf1c1c9ed50d18c66038c61250cf85c600e467690150f722f4a85fc6ff1c813a0e1f48e82a16f1ec41f388aea16b029444850918d0e1a24ab74ceb8d9a33aa83fc1e308da4852834c189268540fe01a8127015d408659c809d2386335a723c8651c8d19ce4308672a01322acb164d75909a35d27e3c09d2425398617e8e60971b50945c64fb7906643ba618d6491861161e2be858693ff213416c4323864627fa7d5c0a523b52d2e4258b4a9ee30294a714f3d813a54ba79cd43f26a901e6434807888630cdc2184f31802a41fa797c1851f6d3c8623093809e370294b024f138b662f52786c85f231100e642580389ca31574728473b90961cea407c27b101d3c062af928498bb04cc62e46eb8dd654c26decdbd0589030e15c80c29de70ad4a85495d8abe25726afc85f134104060528100880b50fc2024985814a4d6a160c2bd1309050615a918c825b1f546af40c9857e032203ac12d00e9049e0938074826704cc03a40eb81d601d205fc0bf00e903060608074827304e403a40a1814201d2056c0ad00e9028e051807481930b0403a40a9815201d204ac09500e9004e00980c8827b004c09e40118022050276ac0110279050e008814281df004407740f1802203c2618ca6714922b7c5948c31159538ee59d8e3b14dd074631881d08b2b29741a1912e83a307442ca82b5264e0c622cac415185907460e8859501d64f247054e97967629bc5698e3b98622b9a645ca630bf6297a5c2ca5114de4c8c573480b9cfe2b1a2cac56100fa4ec415a81d1264a47522b0c2b503a246340728d77082a104c96693251792082a0e8c839107a1584a1f855f03a20c6c18c94872bda100c20693f1259a16548088c8b1d921f4c465880b25a2230ca1747d3891a170c2d04595a87e20f40e8831b06324fc42ca85610abe57b4a1f8839119e1f4a5adc09d10dd27be7c88f1490172f6423792d110161ada3e9c58b25a22f622cacd7902b907460e8858f287e03949d889ef01da15840728595013a2d6c45f930d0fa62e1471d8a83247e4f7271dc09d170a0d047138e3a970b292451a8b8514992d6ea1f809d0806104c99d8b5b146e)) (q (ReplayFast.packedGroup 6 0xe1c0ab8a3a96e722042de954910261864639491995362a445be8a72842f232c2de81930fe6213c3958bf70b222ef4019888101be246454d8a910ed62e82019c8cb0b7a064c3f9884f0e562fdc2c88bbd01be2b545928a8d07462df45b992672a92189c614821700664ac248cc8cb0b7a064c3f9884f0e562fdc2c88bbd01be220448c90791bf61a8478c8f1114a91a8652d86a114ed24662c885bd2a92417424b859b0c32189c3198919235a1d6c63990a1158d2ef65a18ad3154a552424b859b0c32189c9338c72909f1fcc0c985bd1196239446b887f13562ef44278b4313e639945e6484f919616f40c987f311ca235c43f89ab01be2ef44278dfb1a6e2b5454693a1074639945b94d37996a129c69b8a77150629547328f11920a2a1269bc84f1e32272452d8e6503aa34dc5664dfb964a2a045648f191645213e83c8e65285248a4769884f0ed650445648a651bf62c6a732c95d0d0a55225ded2b301be03e42b481f323361dac5928e6515022d6643080988fe71fcc2de80df13562d6433e895d032637145ec81b9107d2d6646b88e5119601bc5de875b1f4e19fc83847f38b7a3cec0c980df11ae239443c8c8d019e039446587152852213c348819300de2ef49338fa71be60a943f98f1115191fce465806f24ce02743f98b589e2329dc5418dcf14e51fce465806f24ce1fcc5488a99245a2a523f9c8cb00de499ca1487f31fae296c0fa8f108fe7367c6458dfb0fe53e9ea148c832b7a492c210875f14d22c9c6fd8acc991b32342ce463f950618fc5394f978ebe3042682c0ad1a093e2614391969ecb298489c8b049ec728d487b8a609c4721247114f458eca345a79aca651a562b2278ec83f1c1a40440519305239d3c5e667854e9b8f2cb46e38b289d7b17ec6034dc7912a027459387f319ad28e651c8a37066229ca5a7cd0b1cee01fc03d82031b8e2d3caa74e779f76342a029c5fb00a536c65408a870ed64acc8cd88e51b622a245438a810ed622ac9148a7b28b229fc6328ddf14f136c65408a55256616942de90df151135d69598c430ad222ac0e18d750ed623948cd4daf96961a542bb80b3226535d64558fa72635310e455843f2b952eb64558a771fe602625d0c0f906b62dec78e4b698152028c08e4ab78c66462a0b6c3e902d91d9644a8765156d191632186448ecb21043b28895155e52425b3caaf294d041e2d881068ecb22543b28ab79d7a44aa3b2c8950eca3d147b147659cee2da444a8b671f120cbc4208f350eb636c43b2923917421ba455b854d1e2e1e8c40b828b02952e8673b8b69112a2d9c7c4832f17591d9673b8b6716d222547c48daf1cee2d9c6d88f170f462da444a8f89110231cc30c803b0af63d9479a8c430eca3a0c5d08f971aea2ada621ce7716ce36c478b87a316d222547c4888118e6186479a87bb28722adc6218f97a5524092621cc43174116b62d688709ecb1dd43b38b1c9da3217c7684f45919e3cd25d6d0d51759369668e80eb062a1a1c3734b679e6a2eb45b38895119e3d8c55788e11b491b9668e8d5701d61b926d2d0d522551b9637282071e712d9e55b8f3511c2225489588951b4a2e84557897b16cd369679a871b092234247a280ed1b493d1679a871b09223424a1f91a4994b18f431c800a919323242e590ad1e6923264348f451eca172c1aa806f119222547b193b9241e3bd430c812507b632927b2cb1b112a21747b188c991923cd27a2c89522563cd47a288c91ec53d1644a912b1e6a238c7a24ebd91c23cd273bc8e71e6936968df8d5701d535d62d98b669abb18cc0054d25892e126495047658eca2c743bb88fe8ecb1da43b2898e988716a45b3447b8c4611ea5d0cb030eca2bfa5b3caf30eca2bba55bcae10eca2b72557caaf11ce41e2559c3ff0802002a1f6c2b507d92ac69a68140955f41e45578a6f15a60d14470912a955f2eb45588aaf15912ac65d68765159a2abe1a28a8fa256238483c4a3b9476060476a4a3ba6ae060409e4a2b952a516454c48f598861ef447a49ffa3560c5a432c5bf16cd20963de8bee8b0b187c1f488b08ad3235c6ae88ab157a16146928a8f10ca1c7404e85690b8e313c472950c8b0b349454788e115722ab44328aab104a164451d85b514b2161438a88e5095a2aa22c2caab11c22ae45598701155a118c2c28a2b21c920961b68aad1a4a2a3c4708ab90ad2219447288d715522af471c8ab30e2a26ac51d8aaf155a2aac2d3856910ca238455c8e3915661c5473b45859aba20cc3338d25151e21946ba8ab30e2a36944d588251562161455788d70b7a23944ae8abd189e40cca588bd914ea07244ff48259b4a35d455988650e2a199c6928a8f1ca236d455b458590ca35d455987151b4a349454789ab10622094415861b115a1e8c7d784790b092ade55b8aad11c22ae42b488d717422af26dac00d093e103c3594da59aea2acc6928a8f10ca1c5441585690b8e235c62788e5157a3af453a4d759056238455c8aad0ad2235c71c8abc9a4b43946ba836d11c221946928715013a15a4a9a4d759a4a2ab443287151566238455c856911b22af43be8e389a4b239417e886511ae2af43be8d2511962afc66888611b6a35d46c5c81d1fd535d646b8d8b15522af43be88e11b6a232c4328abf10c20bf46688a3b065a2ae45558a591b4a35d273bc4ad14b1) (q (ReplayFast.packedGroup 6 0x8c81590011e9a0e8c55c89611b662332011c8ab052610fc06f939300461e8c4608a130d7e19f46f881ed11ca4004a2a8a2112c215948918feb203a4f5c1759103287e23f4141838711622fcc30c8e1494433604550832d1156515421f8b9a8d7f0a4c6c08a1315421afc58280d10e5a16ac51089611eb22332510c0df1156239485c46bf9156091c396829301be4e4c22586bf08c62cc4335889520f2027465a869494270a4c509889520f22cc445582470cd6008c627872d0b8e1afc65a8e329427008c04e88950526037c9c987a31f5e19f4510844518d21ac499e91cf142620c2510c2931156008c1a788e522464f9c5828c4f0b8e4e4c3d18faf08f2169421f849b144238f46044a2191560f6c9fa8961181e2332149c023144221fc3d388d7166a0a4c5108c6f14d20d741aa900129c210c2637c8ab004631bc8154a218b960a4e3d38a6900464e4c3d38c7911ca40044558cbf144227743d787b10d7623041a1829305fa313c2e385bd0d7e2c0c387803d191a0a54036892d03fd0a4e3d388e520022a7c3d887af11ae2cd44558cbf013a1cb4a708343052a0644837829311fe1dc43018dc298f31cb43d388ab197e235c59a902b1b2e17ec58889610ad23d4463c88e52001365e45587a711ae2cd44728ee6982311e47684bf781d6167a466cb130f4e2c42011c8d7119a1c545fb80231b2e1e9c6088ae3119a2fdc0528715048e41e4374866b1c661cb26cbc8cd0e2a2fdc052824720f22cd442489610ad22394aac4d8f8b6a118c2a988491b5d2fde466871517ee2cd44658b11166e2cc458e88490e5a356e2fd912c97ef2fdc465946897ef232c466871520f23044374824717ee1e9c57188491ea6118c57a4bf7919a1c546088ae917ee091a69bc14719d9324e2fd8afa991b217c74148cd991a4e4c64988cb119932369c9900298231c749c990030e3a4e4c60888cb166d304638e93930f4a324a5fbcb3d1f362bea039c8e500e5008e0528b3d119a2cbc38e88d700452ef697a8b2c968f2d1c5dbd3c1294d2e865508a9f27fe365c54e4b738b7a157c910859f0c6655b25aec7151f592d665f0856894e71ac41e18f90800f1a14751846120fa13b424b80070a7d14ae539947f0bde17cc295800a94e704dc5db49ef8e220d2443849a5894a43ba4b7c3e70f7622ba0a3c58512121ee40a34919a70a23bc7e9813726a120a638e8c2f107220a2464c8fd244a205a418c2b51b1d1fce030879317451c9e80785c301c650142cd42a582021fcc544410186be29cc53b96431062232448c8a7d02f6232c5468cdb0e4e25bc53f88e120561a140808ea3054a2a34b2185bd17f525be53b835f106229ccb21891911962a344b788e1150d25be4458a7d14f616f48428a8111ae19e45454919946e29cc53b80d110ce232c5468cdb181e29fc4b08b970ad1232638e94509063232c4708a8d205a1c9a409d25d10fd1fce51b8a7711da29ea393c7271156336c53988610fe622bc080c6851116223453f81010ad11fce53988ab19b629544308a830fe62a2c46a8a870c7e1bdc41595f28fe729cc4408df68e4f22ac66d8a7310c22304457463f915618fa351c3a3013a3b2c1d18af30c2336cc58842bb912a371c7148c8b057617ec5898f9716210aee57a8f9715e503d66cf8a8c80e7085c59e4033806631dc2de88d711ca037c46580f50d2238949b08f3b0fe601cc2b482bb28523efca798d930f5240145338d2b15390aee1ad80e5181235dc9fa933e80e7389463b86e911ae037c46582bb01ca302430883db00e62d0c5968b5d166901ce35193932aa621745338acb00e62c9a351cad514e2567459742bba8520aec3288c8285770adc33f8df3287e078411e82bb1f0227bc3f54651a85256f4210c6511522295c54e8a9f08423042328d5532a460f94a3894e081eb02740198c770dd2235c47288cb0ca21c9c4098bcd0d4603d47ad48138b2231dc2de88cb10621f643eb86d11f4a002a351c7270b2200cc2de88d7119619444b09267056e027447280df10261dac46496010d0a20c47608de10fb20e34351943e91931dac46589611192322c40585fb120a2c4441887a31d2523263b5884f813a370a418c685100f3784a1f823d100e23ba409c961056e02741ad88cb15de2c342fd88991b661d6c464838d235a0bcc4d292808ca31944393c0330e5631da328c5690b7a00cc46b8c7711ca037c46582170ca220e45fb4217842e2d0a328c03318ee3cec2c885bd11ae15a404e86e906b6239406f865115922b0452d8a9115a62b0c3b5846310261a5482388310e4d204e5618463013a35ac34a821310620c1c393c0cf185204744058d5a8ca3164479d88d70ad2037c32887271536388c55247278656204c53246518b2215a446b80df0b7a232c328872716463e3c54d46518ca20a54409ce2314dd194666884270726416c5e682af18ea411c0f680cf1c22323408f86510342168436892508067235c47280328fe7232c350c06f24cd085e56a8e23164900ce42787f30e56164495980df119600cc2b4841703e6246410b8ad5164a2a344b78a70842f4acc5ac8db08067232c42787f30e5616440c985bd17ee3cec37480df177a00cc4408217191a038c48c8b731592296c53b876b03aa0c9435090492a924d0c1c6905d092e204c88686e70c4e194488493690242) (ReplayFast.packedGroup 6 0x1acc35881e303c212e402081f30ea614c429385c709a512e603789952c0907ce2b4806f24ce01cc71b9259141e50a4a798cd1097207cc74444b9952211046fb41f3a4ce02741c981f31916301a0f9d429052a3314a2e901a837f411446b86510cfe1c8c48b81bf0a86179c23b848f0fae14d20dfc9171c06235c41486510cfe037c39181bf1be22884746809d00e612e42b481f301322eb4a7f9120897319fc4b09293132a461c10441bf922e1c8c70188d70ca220a40df848b0cfe173404e87a30fb2002c0d0893112c212e448849319d1a3a0c03944b98ace028c7e480db097204620dfc67f24de1b8c7d7954f037e1f2495a8bc49053194433f87231052124486887d71921245e46b865110ef19fc391805700de20ce35986b113c611b42348e148fdb2bd45798fa91a651f8633f901f0f06278c35894810ead1b1e33f901f0f064144358899508da11a403f897f1c291a868e6883e8caf0b04205800a89a30b1441f440f856a271423043e3980e15a210bd551174503462b4841724f101ce03988e1167901ce0688ae914e201cc59288d711ca2b5410b85a50b7a172c43b901914a612b41f1421791ca2b543f78c7900e62c9433f80d115d229c43878217002a103c268875b194e1e1438a846f144234f43d18df089a3103c10b801511ca1fbc63c8073164a235c33f80d109a22584161823d1caa1d4c70a94af0a5a3c3c5ae8ebf0fd513463f78c7900e62c9433f80d109a21c545d58b5c89a3103c46b8afb1686239456a8a8d074601bc32b440f842e23943f78c7900e62c9446b867f01a21a840f082b90d6621e4179867f0d6e005484694af1caa50ba10bc7ef18f201cc592867f09a21a8410b89612b3e473420789be842f2c643f78c7900e62c9446b84d111ca2b545a1867f01a2027457d87e10d8e1c5443c821707c650fc6f087259d7a15a21f1cad507c6245a10bcb2f11ca1fbc0688ae90066085c58594ab274e0ad42408f668d8f1a8447287ef18f201cc592867f01a22ba45388c4f0d6607245d480331c4a085a350c8e515aa1fbc63c8073164a03445748a71194e1c547128a5319d62bea268ca7111ca2b5414a87ef18f201cc592867f01a22ba438784d10eb6329c38a8dc51f921fd422286798f463d0a268c8e515aa29c45468337052a1fbc63c8073164a235c5a1867f09a219e435086c719264412363c7ef18f201cc592867f11ae29c44728ad5052a2a3419b84d10cf21a845a189311b3d1a865a188e515aa2a341d184170d42567c58c8c931b3d1a8635684271356334233cc7ef01a201cc59284d100662c2c63c88d71686239456a8a8d14e20cdc33f8ae90e1e2d745d186b7165e4e9c1308255039212045ac805d165e29c47b887531a821e8c7178aa689a3294c46b8b4311ca2b5454683a309a22bec4b086579b662c62268c8d71686239456a8a8d14e20cdc871856887c7294c5388ae915f62d0c0379267163217ec6cf8a8d069e534c6ac421795d22c2c5978481154e29c43878a31134e27b456a86c710660cac0fa8fb71cba0f8c1f0890d0f561c92039c073181103d61a782b51a5a3c72039c7ef0d22225407a80730ad103d607a8afb12c219e458c40f5912a195a068c0d111ae1a840688b2f01ea238446b88e5042e2a345388b251686451c56a8b3d18f238f415b876b0de219a42e390350d2a072422c889b071a0bcc43c835b2376300c2688d830fda43aa71ec76b1c0e15a2631c1831da921665ce8c86842f29c459e8b2522ee2d0a07ac72301a22cbc2e38a7111ae23944708b4315aa2cf463c82950dee19fc65386b300de2bec0e49267163217ec42c8723189e03d2068c0d1042d195e4988f48842f238459e8b2511ae2d0c3b588e5042e15a44b08b1924ce2d0c57d85fb2795034653888e1167a239456a829518f21a142e3871d11ae2d0c84283210cae2a346278aa701a21e147c7856923920adc4c68d970e8223f48b140d195f62a9c8228a530e3a1acc0f0926f08f212445858e8d20320344917465791ca2b5446b8b430746318c701865714a5318e2e388d71686239456a9085064229c44708b3d052a2a9c6318f8f0ad1318e46b8b4311ca25846314dd183aa3742631d26718c538563a987570a5a13ba6fdcf810fd5371e37181bd01d1365e1c1901725020a0c3704cff8706102c204800a92632584933465198f2371c67f8e151b8e33fc63c86bf1c06173439189310ca22a64548806f12c219f48428d970ad23a346ed465198f2218406f8dc7013a33fc35f8e030b9a1c8c4608651170219f48428d971bf638f44b08e838ad2376c5d64e3d8ebe2b1c7af8fc68ca323043284e15813a1294ac18b1710c201bc4b08b812969371e4728dc718f137ee54f94e11bed371e35f8e03152a2bcc56188612c7933fe04e8c7901be33fc9948c7919fe1afc70184a52b06218447289df1c3533fe35f8e03166a2a7c472886119fd36be54c8e991bed365e2488d7b188e043c2f387d299bb0f946fb4cbf9d32337263ccafb18122cdc59e875f112a027446088990bf62c644b088e52b851afe46082930d7e232c59b8c6f112a1d7c472809d15f64f2cae185fb220931be14988cb1813235c5a14b9b96122bac71c8afe94431ad40da8fc8942716f484248cd907250fc36f86e1093243ca35fd00305270a4c98f802391ca1cb41498d811156))))) (q (q (q (ReplayFast.packedGroup 6 0x29448b89c5131a182c5a149c5814a01cc05b498d922e01bc052898d0d061a043ce8b4128e616940528afb12f616dc5858a5329ca30a24c6c98d014a245c597806f014a2cf444a879d168227345b2498d814a263454695d723812636052891700de2d040528917165e2a9c53886fb12d5245e052891716821e744608afb151a05c45298a7117d62ba42e48c65126325ec5854917814a01ca460c67d0bee02948e0860b03c62d0c04e959f10ef1d6c00693bf1131213e8d6800a8f3b02943ce8a8d00e629c419f8b408f3b0c843ce8bcf1a4e0bec8d7959e8f3b02943ce883380e62d023cecbcf02c60c842fb80a50f3a0bcc41d959f001a30043cc8b37168620a66df8b3c8f3b21a405291af2b3e19f43408683016e030435c8a530a220d1c4838ad48d472a9c1998a708ca304dc5d9462b907a350ca1f461187f2568c272903a8bbb1ac485d879c8b8b1c5c05b44b9a39a05940b092ad09da02ba218c0e5063e39b410384310015112eac693e5063110c62df943f156d0aeea8c95fe81f7239406e82bb0e3a2e0425c844b01f60a4e1778961217103ee15d80dd1702112c02088e50e3a12e420785c700e610c43d182930d0a1b8407d89610d42106441f80f304064bcc36783d30bd2178c26a8663031903ee03984310f460aec06e8b810896239438e84b9037e03ec4ef8b09181e2c5a07dc5c5013a03ec57f946115f903ee18280fb0c3634843b58f5481f73a6454c8a451e6616ac07d45c595862bac57685c19dbe2a52218c2bb01ba2e0422588e50e3a12e474681bf00e610c42b2c565115910c60398e8d037e10164b08d92857723940df80dd013a01cc0378e59080a10c42e088ad10ba0aeca4745c19cb202745de87a9057510c672c8073139201bc0df809d01be2c4c59d85fb180e15a415b84310f460a4c2e08d83077240241a78d592bb630fc41c8b9c8b8339640378b131b0201cc32d82ef0b560d3caed8f590ace3f52218c073087e22b2202c0dd1cb201cc47289c900de06fc04e840513c2266c5128a6b163e2c4c59d8b290de2276c334861f0c3a17ec752937712124e0c67644058c32037472c807300de171c04e84310452170420282bb85762c6a202c0dd1cb201cc47289c900de06fc42e87a9094e2c342fd840519023b4a202c9c9013a301c2b4834f080a17145198efb141d17062e3822901ba01cc4728b2d13e60d3c20285c10ad217140208d59146630fc0dd8a0f28662f342a1848d1bc2360c2668f150a2647222e0c34f16460d9c6fe8bcd08f2166c2d080e501da28cc7298a0e8863196c0928cfd0c36129c58b42bb894e1dac50b41f3956639f20dfd26712c2105a06ec8e5002f1c8c0df801701ba35e41af81f30cfe21dc148ccaf09223424a1f41f391ae037400b81bf0b820104391809d00e62304149862b00de07cc15d89a313d228b45378b1716762be45698a51166a523c596855501761bdc14884310f6e17f42fc8d36886315e463f887c857710c415d8ace886310c42ee93630d462b0a2eec6a3158d10c63518acc83e72a2c53d8a7f2496516206ec1bf002e235c04e807303e60a4c21889610bba184406e8a8714fa29fc7868a848c232c5c59d8b091e1a2cd206ec6510c22037458946118c22202c6728ac28c2318445798f0d15d918461d18f5f0c2119465758ac5231e2bf22eec85f25323fcc5848a7d1d3a2c0a218c073052615a40e18c43175a376c42f8a7d1ebe2c0a0f9c651002e06fc46b87230cfe07cc0378961001a36d41e8959f133a439c8e689e303be4144236875300c617a42ee87d902ce067436741f3802e235c04e807303e615a40e18c43175a0f7c2188f3d01323af453f443190be29f42188a6083e7235c933867f0ca206fc00b872300e638c415e856703e63f243ad80571f221164234807501520b04367840b07160e143a0838d02be3ebc0c684790c3220a442f8eeb161120a64198829146e29f42d58fb8905302744144833813a226c57c482991362c248548a508ca3005c0df835f276507ce33f8832802f06fc020872300e612e400b829303e601bc4b0862b0ad23a3474841f380e6005c14988c10e46235c25c81bf008207cc315942919061084a2a88ae8c571c8c33e8d7a83e71c8c25c8e8d00e6005c14988c103e615964578c9f1d310bbea2a856483e7005c0398723097223047be40178e46235c25c81f3081e19fc0398651082e0bbc0f086b316a21d6c7c880170d9e54740ce862b1f5e1e8c7308a2b154918ae391867f03c21ad400a85692766124431b8e8d18e218647ab42ef8e46235c25c865119a215a40df80410b8e20a40f993b3081e19fc03986a124de122c248848f24ae18ac17782f9122e078c031812700161f6447e87530eb6302c4278b17154a3b7c569484f813a213c703880a85df19fc17794db1f221aca48bc0411052103c48b462b96a63a3433f807305d63fd435a86b30c6e3e440af8c710c3227dc315941315f216ac58449178cfe0be40f1905100c6484432c866302cd194639181bf0082171c41488d7097207cc33f807312c237848e4898d24de532c24580ad0ca120a62a3846d09a919467469267081e4724a3f838504120f6c6fc86ec8b9b3ba457544b98b8e313a0f9c67f00ae1c8c35986b103c6078425c846d00c611a470f81f3239201d46d141f3837e235c33f80570e46) (ReplayFast.packedGroup 6 0xc6a12cc6850da6081410380c1001613a43a841a388f21c5c504871514521ba40cd8085011612ba0cdc5b3141902de41f943f089e126c29489eb1aa5029e05381a3076a096444a8073168229c44738b3d0e1a1844546819b016e0dfc22a87510ea6139427587451ff619448f78b468e8b241c8e688bc88ab0ed42308073112a2cf45a08667107219fc3469397164a1d14745845529ce536c2728063120e4b5c3a1c1c91b9111567068321168d0dfe0cd8b2f00e62d0412c8a7111ce2cf43868611151a068c053884123ae0dfc3f59191130a115433f868d0e92454ca73947b154d11560cd88e704b2029c0d18073168229c459e870d0c222a348eb837f0fd609ec14083b508c23c6c27289070e86099c7c084548e8701cc5a0825914e2239c59e870d0c222a340cd80a70346475c1bf8f1b09ca241c3f5827b05020a1c8c880b7076a259c3a18b2502de11523a1c1c90336239c0398b41167a1d0c5974967920e01cc5a080c3284e2c9403181a912ce11ca4c2c28100e62d0441c91cd24aa030c0e48b250e8719a46e4437f876a118427593970c5217c441c8d3121164144a51419b814e068c53888e7167a3be40cd87d9001618b41bf85ef0302060c0398b41167a1c343088a8d10822fe46518aa686ff01cc5a0870d06fd066e0538073168229c44738b3d0e1a184454681a303361d0a45ec7451d1608bc22a4745ab3618b42f7419b8d0a1d4427287531df20ed4230883f239a178c7fd92d9036e06f4031819b2b3e3cac3739319097646523a1c073168229c44738b3d0e1a18445468685014e1d4427289070ea6068c1da84610ca22c9461f896705e519463a884e5120e1d4c1da86b302de06dc22ac06329b604bc22a419b80c6241c095819b02cd05be33f816e8c2321046c244fd856a477a0d1c8e703450d0634291488347053c592807316822cf45b08f090b4a2bec4c285a90681029e0538073168221043ad944b03450d062db8b0b14a6412c35141a391ce00345928b3d0682068c27e85f309da1d0c4df44fd80e60fec5a041a380e62d040068b25167a1bfc44a81a30f4213948ab8536834709641a08073168200345928b3d12ce097c1e0928d2116068c98543fb8dfe0dfe2ae8536868301cc5a0800d164a2cf437f8841151a529c833834114a6260429b4259814e01cc5a082590eb60034592837f107a0af415b82c528fa13b41fd85f70be604c47378b6116790fee0398d0116810dfe12c837f10721a2c34687430e8a04e49bf85f286ff09643ad80a700e62d04420837f04760fe4759838286ff096427e91cd06fe207c81d8bb509ca17cc7f4813886ff13f48e682590eb6029c44a83fb1d1613ac308875906e20dfc29585f72795184627583fb239a09640398b4110821ffc45e85f5243a2dc409c44fd84b2003459280731682210411e84fd17ae184474587c71fa62cf459786690ca20fdc7bc465184b2003459280a700e62d0440f838322ae0ebc5468a2b1b9118461fd942c89fb1cfc275934911dd096612c82c30d1a4fcc72a861107f613ac7454259966e47343a791c1058a04e450b938b0a55029e44a8f49271a499c4f980a70e9e0b143288e55142e2cdc8e040a7912a3d249c689f324ce2a1457d882b00e62d04420800d1cde2c9459e86ff014e09642ae84fc84b301cc5a0800d164a39bc59e86ff04b23ab41fb83f9154e3a2c7e98b5884b308f4346875b235e2e749cb919124c2506a053c07316822254933938d001a2c947a489f31cde2cf437f926904b24b3c05389852785096644a926900e62d04933938d001a2c947a489f31cde2cf437f8a85108209645ba82bd056e419a5bacb71243a3fa411d83f907052dc659e8073168201846668b75213e0fe45538e8b0fae2d66597915314e12d4e11a838884b30b1409c838904b22f2a4f9d2670c1a04c41d98c8724d227ca59bc3b11ee12a1631683fb2a791d3e34584ed076a55448e0465189ca1d3c96780630c2219447838f708e9f1a2c346813910761d3c27292cf071128e64768a5294572bec0398b4110822c2c80c803b106e0b2c4bd4a179caa3eaa4f9c5f30a5613b416249ef8b7631924e6c5b913dd0c262df8308822f045c08d85c91e75271607580ae931b2bd43b58aee922f2bbc2fd8b0c918327944cf8b708bcf179c9ac4327859228e452b8327146921de4658a309053018402e86168f3b50fc809405b856a35dc02d8fc2829f029403980a50c1627345a185f710ee02945388b410c162d0c2fb814f082e20a446080a50c162d0c3ce88e71389230605289f3151920a6052860b16822d0c3ce88c1165e195e37d915c829f02948e08b41131a182c48b879d0bee195c59b814f10522cbc37d8a2a8bb30d34063414f922e0af40528afb0c1247045a0898d0bee10242058e8b0bb22a340f183b705e6500c35c834d061e02c48e8858b029e2c2a2ecc60b014a2d045a1879d0bb2285c37d8b2e8caf0af430691c1116e08d42f084eb0cae0e2a515cb43142f45745a045d9814a47044c6860b1686245c3ce85f70bb22cdc9df882907ee27ce6cf8ad4905319f415e80a516822d0c85e813710523a2c90f91bf138b2cf4386915c905319f40528407040a04e424a86df0f9a20a22ecc60d23823be48d688b700161764205953c931b0294305879d138a1c543898b41139a2cf463e8a70922f)) (q (ReplayFast.packedGroup 6 0xd141a489f913fa28144f881e303c2362490a91bf199e1e3c36f843b0d620bd422280c08337066c021808f0866238433e87170dc63dd43d191bf0f9e06d43e58a312206011c034804900ce011403288ff11121e345088a292082186c3508a148f1b03b479c4433839210cc3c68a288867289438b867d0e1a022404286e303da087a0cdc48f033628943c6843314511e3646580dc8867023c0e4870d01120214805821f06420ccc1a281ed13fa281455983168337066c0d1c8e11451066e33e8491142211e438b8a0d033628b40d189f9067e25ea0d1c5a9007637fc4618a1520c228c20cdc491142219f40478be509161e344fc81e303c2018ca6d897b06420d1417a83c31409023e02380690092019c0228065008623fc04789f9034628a42198a2d125e066c50c478d808e01a40248067008a019402188ff125e286419f884718fa28943c68beb1411066e0d18a29011e27e419f884718fa28943898cb903361c445048a0d0f1b05c44bd89f1142212c686891bf1fd5066e22c867d034628a404789f9067e211c2198a2d18fa28940448085044607b40cd8a09144626e4518419b810a022c0cd84b08867023c4fc81a3145210cc512833f008e01a40248067008a0194832898f03aa1c1c8054433908e10ca3a2c8d714591b46826861187460cdca4c408f811e28a40d1c043034613a64708a248347011c034804900ce011403288ff0fde1afc044808b0ff243143ad875d0dd240a450c408f808e0124032806700d20114047898f09d228b442081a321bd023e2748a2d0346023c9e98cd289d308fc0d18b5a885b210c86f423f86420d1417983c51409068e0d18333068a0d244fe8a0513e2086e17b819b14224bdc50441a390d2011c034804900ce011403281a30336282410d8a2d047e24a44c7423f8cfa0f2438b80c529b22e2210dc19b14120bdc50885a50086210410d8a0d18ca434450a85fb047e3fac8df8c7d144908fe420804700d20124033804500ca23fc441810a843721a41e441a390d202240d186e90e1a1c1c3888a251432282433e83c919a61acc5f28357069a1e34a018a0513fa28b47c78a008347457451682f9071a0f14a4c8a0482171d9444c4043808628b40d1810b043608fc4728a2910824f6c51484e90b4a28a43428a0d079216a45088491185e43448f593430b4108fe10d86c70436068c021810b145a1a1438687070e22289450c8a090ef6103c5f2834102de48545088fed13e1086e0218a2d140a086c5148841068a31f451294a70e2228241a08a1112f6283210dca050346086c190834310fe172c4f8421b8216232c5188a050346010c516949926f60e341c983db07ca28044fe88311356031c6d1410b808628b4044806900ce019402480450116011c10d8a250216263c3b587030ff9042e0858043145a27e442681a30d0a08fc1c686b30eb6003450a8885113508fe11f821b144a042c0d186850112022c21686b30f461d6c3fc442d8216068c34286b3001a4cb43ac423f93f2010c51681a30d0a022404386110dc208fc21646118216068c3428eec847f1a140d188fd021606f4104823f046a401c30887d70e82464435c813302525292308c6850dbe18447c880750252125400546118d721d4422285070272495a11fc1bd1e7e08fa10dc10b13f201a40338065009201140238fef131e068c10d81ed0455086e0ea8089010a086c19b833f140a238c51441eb8e0e5602085c68500d2019c0328049008a011c4f18611131e07a40f581b504c61b440858a248da3010c51681a30d0a0224045876b0e061d143704611808628b44fc8089010e1844216ca0507460cdc21642598ef60962308c9e313f2068c368861120ea2892308c9f913c61b440218a2d03461a14044808b0c2228a45ae8a210eb61b843d187f88da31abc0218a2d04b2289430886c791ca28a2308c84d08670cfc63e42598d0a042e3e187528087096450c868503461e0c02194d902160d8680f83610f061ac482886c7295d0d861b084328087068c12c8a1911ae28a401d86850f061ac480f89f90fc2278c42385d11df21d4c3ab91bd0f861f64283804300162804305862d1b7a286c93e425984b2184446f8a048c231844512834516c1184646a8a2910861c1c46e8a05068a529a1bfc9f9067e43020d1c8730346096646b8a28834721cc308832103461a141a2834906660cfc50289f113fa27e41e28cb325160ad41798b8b1b1230fc12c837f0da24a1a439ca2d0c22011c024806500ce01a402281a3131e21cc514834506920ccc50289f113fa212445e876b12cf239c51248bd91a628c444086e9113228342fd8a15130239045084873808e0124032806700d201140d1898f0dd20224045871910e62892308c047009201940338069008a068c4c786e90112022c3088a290e32289446b8a2d10e71dac3fe47458f461fda328c0ed26851846023804900ca019c03480450346263c42186e910e22d84512871b09d3066c50444558d0a125c373859b20d2167a17bc5a91419068e38b871514521ba40d189f9067e2f8c504819b1451068e38a8a290e2e282437481a303360bda0d1c71514520d240d189f085ef21cc51441a383461c545148321068a0ccc50289fd056a50546c4837f0da60814103825900160bdc17a81e3075e241c11f84df0ea90dfe34286e72686) (q (ReplayFast.packedGroup 6 0xae4d989cb005627942ea89d9005a1ba438887070e1a271c4ea89e1006215944bd84b1139d159601589e50aca270c4e588ed135d159601686e90056279438889c70e0e275438689e10062272c04e8565135e1b1e2db886e8acb17544ec802d0dd200ac4f28711138e1c1c4ea870d13c200bc4db80310cfa00ec8218565057e594406446078f921b8a2b2cd89052346fc973402f8cfa103c01740318baa276433e802b13ca0ccc1a4833f068a26ec4d789b713860ad4017cbe52bae4852016c9cb00562794ada802b13ca17544ec802d06660d2419f8345137626bc4db89c301ca2ac46bb807f0932081479c402d813a00aca5389e48057181c01889bb005a271c01588cb11ae27b401789b702bb238407d402f939e219c0178ce0806317544ec802d138e1c7446585c711ae27b462789e9136e238406e8f1913c21dac4ea402d8056273c4e588cb13da217c2b2402b805a27542ea89d9005600c446588e111ae23942de89ed13c227a44e189b30e06057438e8033138e272c4d785b5204d0576440802d13aa00bc0158b7d136e31dc6278f371a8900b62ea89d90cfa1c54363802d05220d3c1a989c702ba26cc4e1887b11c2235c55b895d100227844f488191f1a032438786e1063e1e8c9a18d3d0ebe2772016c9bb0d8e0c8401689b7119627b44309042805b1b44363835913860c84017802d1ccd1b1e2ea8a1313b1175636389e50e8a1f8446985d513d91f863f087448ff31ad435c883b0d061a043cc94db05f11d163a289e90d8e279446288db13da17544f047f78d02382a3a2c9c30d8e27943fb86c713ca21043a247f7868a26ca2eac03b0ba91f8647389e08e8b529c37d89b28e4f2e7411e95428d8f1b444d986c711c22782363c85d005e00c436346d1919627b2363c7a921e1184646580728bab00bc01886f32bf115962be85a7234514e638b867d092230bc37184cb197206d4293943f08e913a654a85a9152d12bea498b3e88674fd420e82871eed10967968893162d1016a5b8ad90b662baa1bfc6e90d622d2217bc23d046a04cc09484e300c508fe03d807d19fe4a0210fc3e52a2e277a10dd2571e4507ce60c8b088113022455241e98346202c5be89168347282c6e1408f880a1592045c6b5088a2f62044ce391535021642486031f4501a604e8b6480cf50fc032c4910e4d012641c943f036a1aca023c8391291011603a8062808727d40428a290116284417b8085145202241a28a0500ca019c0238069008a01240218a1d0df6237ca5d8a2c811702145148089069227c419989fd067e27e4047832100ca019c0238069008a01240218a1d0df635dc02d81b5047e28b442093db010a28a4044834913e20d14502833313fa0cfc10d89f88113022c0328067008e01a40228049008628740428a290df6022446d89b91459066e15e92bc8113022c0328067008e01a402280490086022450e408b833628b40458a25118628c20cdc085145221040458a2514620194033804700d201140248043143a1beca53834511a228120a8c2b51c01022e518808b11a62812045c0851452022c516884100ca019c0238069008a01240218a1d068a2d92045c8c5146102164658a31010a28b4021806500ce011c03480450092287446a80898baa2892042c085144a0194033804700d201140248043143a1bdc044808b119628c43d487fa810f02ec0a840858fc2010c30889f9010e28340378a151b660cac4fe834313e20c84021838d084a0e4c29c8a01010a10345188c0f1422016c0da8d76810f18444fc804329324dec1c6839307b6280404289fd07ca21da042c2b70a72283c0da820b00fe09f467f4043810e28a43a28085140a010c0f44087810a010c4fc8847010e28943869436810f010c4fc8085140a066c46d8a2d07465262042c967008627e44728a29108e066c63e4043810a0ad44fe82b71402011c034804900ce0114032804311fe068c51688d7145200ec0438a05118e23745188a2507d645fa043c085056e280415a89fd0336022404383dd0855068e02380690092019c0228065008623fc044808b0346238451286bf0ebe1fe20d1ca291082068c0cd94a6834702143748711081e28220cdc085033627e415a89fd0656281404786c6833702140478a29066e281446c86d11459023e19f833313f20ad44fe4085808e0124032806700d201140cd898f010a28a4383837f033602145148047009201940338069008a263c3838843294e0ccc1a2834913fa28144f8821b27b50216023804900ca019c03480450336263c04781c9010a068c80541e98c2227e2042c04700d20124033804500ca010c47f819b131e022404580850dd21c6451286bf0eba1fda042c047009201940338069008a066c4c7808503471c0c27440858642066c04781c90112021410f81ed03461a2434381e91c1a3c840608be713e20cc44fe41a3864221fc2d2819b010a022c371840708f212bc5048e0913e20cf4198834313f227f40f98a048337010c0cd8a09086628a40d18a250d7e1c3c86241a38866068a3f0c8e3140910ce0cd8a090e2210cc3c6c09d294d10ce2198a3106420ccc1a2834913fa28144f8930f0806362462c800a8867066c5048711008e01a40248067008a019402188ff086628943d390c48867066c5048711011e07248058713011e19f4190833f0666) (ReplayFast.packedGroup 6 0xac021847e80a700ac021805291b300ac02190fe89f700ac02184fa91ab010c970439180560e42463c02b1819230e0218b4a81af010c06b41db8056010c0ed48bd80862efa449c02b008625b2014c043005600a21d6c0430759221e021802b1225220e0158043202921ee021802b12a91ee601580430f71007e0158043003d21de02190e890e700ac81140038056000a435c02b11e521a601588ea90cf00ac0218b6e908f00ac021890c9087010c0158908905300ac02188f6903300ac021890280db00ac021806c809f010c027480d80862402405c04311e11f860218cec85770aec2b447c98f8e3c9a253ca6714ca129c535477d8dfa2dda3a2cddb14b51cd698e8a7c8e07445c7e88a648d6b17249b844c9901a0a220c3c31b030e0c5a260d567157509ee7788aba84bf38449a84229a39e55ba082c8d30063097c2e186b5092243441ab809d020a08a448385470062175c2889099099500c6248809d0c5e5014260859f04f620ec018427b813a426423a422984be1ad424890d1013a041411484c104f64264207427b8d6a097c2e184910b3e0d5c13d44c1907242648f5427b85ea424441f4229892243442e18c6506ae239c0d582290b363094954827b287e0bcc94581dd1daa30fc50383890dce13247d9934309811ad612f809d020a1cd435a8703294d09ee2e1822904f51c0e48381ab0b860d5c37492a71d92171423486812176175432682288d6b06ac12f85c306ae1d1437492a70d6a1c0a3a2c1050f191cd612f81ab013a04141ab8547294e4a9c23687038b861ba49538ec9099612242e24425884a1df2368c6fb1651119e23084668d6b3b2423485c48bbb28ec2cf45d5a5f2018a2e2c0c129ca046a2b2c5c3193a12444e8859f0d1253922a4d4e50b39132603f94f51b2906ee0dd80c10d02079a260ce2b0885119e06082f4853f09d414f443b8de648021ead0b316090f061ea8b1284bf239c12f437b94c21c3458242e7a8c22bfa12fc105032f02740cb8a6118fa2c120cbc09d12f6529c52f870d15e9044e44091b2820b0b9c089833311ce2a84386810511a62a5412f8a99032e06ac2e4837b120e237c632827b1da50dee2a386090cc9097e12f811306662a544738aa111be2a944698aa7110221042fd861b152e0dec6d48a9a86f70b9c0898333020a237c55288d3154e22044208ce904f717240d5835705e60bd40f181e101824854a1f868108ce12242a384570a12199212fc11306662a544738aa10e1a04142e488df154a234c55388410076097c1bd827b15310dee089833311ce2a842e488df154a234c553888118ca4bfc54e427b9542220413d42e782260ccc4738aa10e1a04142e488df154a234c5538881108200ec30c8a9504be189c54c827b8bf6356c54d827b120e483c23687a90a722a7213dc35705e60bd40f181e1242a50fc060846d0d02122422b84e32351097e0cb8a94820b239c08241979c822a5a082c1ab056e48c421d8887013a044c199819706ae00ec550810504be103c38b8a9b0ed6234c553827b0f463b0c173828b1df6110a173c7f5154109ee550840f0e2e2a6c3b5846109160ae441e883b06ae1b9c104827d262609dc3a98443153e241c33587a70e6a119c26b93a484bf2a7455085c9110e2a5401d88d3154e1ea45ea84e9185608a2082c5c903562254230883d10760d5c082890707820b9417384670a16097c09088d308ae3b4c26086b4820b1d6c44a8461056e21a4469810504be3b4c2648a9904f64704270805f06f513264438a95013a348212fc461107a20ec20787170f42119c28593a4820b0d5c0d588d30b92225423082b9056e20f441d825f08860f6ca7a9313020a11a42228ed30dce103c7c484c9023d04165538aa1112a00ec2a48105153915262459205274a1b9c39f87968877044c19988df1549065e37486fb081e2a72089c11314ae065c53185c90a920adc52c8dcb0c32186c1148a60832f118415b886911be239c5378a6b032e09ec02f860909c20dea0cbc86914ca065c21d427b88d209ea21dca5f014a29c42e484a714ce31947208a6084f720ec2e286b1001a1772089c35714be044c2d285a914c206ac46f8a6f0876239c53588d314e209ec632862714ce1994253854714ca241ca87427b822616940d5843b11ce237c537809d06ae298c645888504f619942a389070aca543c532456594de511c44c427b94c6297c46f8a6f184200ec0898a5f11be29bc0d588e714d616a453088d314e2298c30c86330c5e002c2b28357088609ec13a90c90076159452b907318ae372c52c4565910a315221dc43b0a93234c538443b86ae044c2d28a5f0b5229844738a6b11be29bc21d8c650c1247045338907094e29940f182f28877044c52f88df14de22041ab85a914c2239c53585f7013a298c4148c2119ae2264534944714ca19fc17982f5242a07842888509287e4f8406043c58c5e3572089c113168a299437f88e714d5044e1e2835705e60bd40f081e3018248543408be514d6297c04e8bd517061ba45338ccf099e044c4d843c58876241c1e28a6f075e2964443838d10d211b404e889b113a1d6c2fb8c8b133a17140d585470b9240dc33284cb0c4e4f1a21dc3c514de241c1c68a5f0aca29a45ea8a650dd21bfc9538a6b0f8615243bf843a8acb26f45324031a12257ba016c46110d5)))) (q (q (ReplayFast.packedGroup 6 0x1a94596806f0c22155405c82b314de00f42818c5f02063f2c00f40b983862be47548ae70b6a27c4465806f0c2215545918b2d0dde19a41968b43013a268c4e58d3b017217e463a89d903ee093a4f8caf90176272a352caa514a22394569832d1196277c5738af91686070c75481bf013a2c8c4d189f11516238459d8bcd14de464c14a8a1b0c22288c55e86a5181e2c22352c6a51b05288e2da803d065a040c4308a25145216145114a298c3a372a512c7b11bed288e2aa886710861db471988730166341a50dca5111962d0c55281c311c22f345698961000e41642b449f1954a294457c81c3164645cc53749cb91962be404e806f17d21842490c4eb0015206640c892090fb00fc0278942904330ac7e641c390fa19f438a88cb16862084584885f13e223844e58a1b12c2070c7288db5166a287635f8e1a8387070c5288a1b12c215a44108b0911ca43e20e1ca1b12c2238404e887d1042232c71281c29437272c4108b0911964a8a4e5c8e511c22cec4f88ae710422c2457c85a710fa1c5456988cb13be26ac53784ad14a121f659688211612232c5a1806f0c2223842f68b3a9043238457c8b3b13e22b9c0198a510b6a208438a88e515a612b45374821919601bc4f88ae716762cb437a948f0066294443e88e515a620841a78d59039238ea43ec9f1006629445738a6f007a2be42da8a8b067a02ec4e589f115f216f40198a5115ce16d4465806f0c2215540bd8a8b0176286c984859f08f227c45738b3b165a1bd4465948f006621f402b86b7139f23940e489ce943711645d849ef93de01ba4f8c8e5119627c250cc4792889285e13e9616942b06d41054a13881a23ba508cd0d164528365ab8196941701ec20889fa94131a042af8de0888f1a0422386b085730ae46a149978f1e3762360c00d0d8104ee34284d109da265c625813a940f056451d48d5816a02f446a449389263a6a502d02d1abd055608c8155015d27a6329831a93171bfca53490395da02744248b1517aa529c72085b306662b6c57e92f71531212646586108e4f1a3439346118c2215a447288d7158e2c5c1c988488c2323844818a7f11ae2c5c4fe8611161a2c4c5be8d6c9213064c5fd49039212184458688d7162e27f40398a63131623945638a0506420d6c1a78a991d32218457689e91b062bf44708b13191a35bc1d283a70af642dc4818e3893d301cc502834f11ca3a641908ac714c60e346b789e885d30ee417487f4940b18444728a01071a235c424c611161a2c5c42489fd11c23a7c5894a01856e0bd41798c3f1f2a08fc06381571daa04f4060490991ae18447b98a0114fe281456389091d4d28163088b0d11ae3dcc53188e116261afc7494a01962227a43088b0d2112298a4fec8d724cd27e63d7886693eb38a403949f387e242aa4f0c44d13c125b69d894ca8c2335b4308896d13d3238458949b78d0619f44db496d94c627a44f98b0f0dee25b24f4c4230fde27a43d186bf0f5219fc58787151c4a1b844d58a7f03da2a6474c89ed90c244624b6c42311ae22ac3f789e924ce27cc58789ed10ba380c1aa8adb00662bf424086c903da25b41ed95911b3125b646b88ab13e62c3c933896c93e727a446b88ab24ce108c38a89ab1b5d27a65228a63084622ac4f489f115b600f44708b13161e1ea446b926710ba22bc1ed8ddb0ad20d0c4f686f7162e35846a281c903da564443c8f971a7a4c8458849f191c2005a4f6cb0f10ba32fa4f4ca6311c22c4c52288ab0e2a2bb406e8ceb15b527964f18d02922302a448849e18926581229fc53f058924ae15b90fa83f7211c49581fa93bb19f466a86b293b30cc472e49d59c6e1d54369919e93a329dc6b08a78939f3a5c52849cb819e03fa4dfc9bf0fb624fa0c3c2bf030d271e06480eb23a9270e49f88b9117614d24dfd1d7083926f63ae8ac89377502428b49b78d02194c07b49b380fe1f4443146cd8eb6144c83c409f8d9a027a4d7c40d213630ca4d3c685132f1f5c3ac499395fe2b145308905160524964928866931f081402349858f46357a3c8c0c9062202ba12dc05d0f22096c5ed498199e64f7a49fc4131e491ae635b90930d71174e64d91bf243e002a289c68d0ead13e628986af27bd0006379800104d722243d4885d0a3622b2000c85d1a661bcc135898102f220a449f8867108222243d48e2d192a3b0444c8153049213e42e9880b000213624c0c8890f5225b642e88ae84d71ea43fa826b1a2501de35f8076926f0af449b800a92cf269c4c987b3132d060e0c1815906e601424aad1c928fd2526340883e926f102c4fd44b9826e01ec85e838513f612e41ec492f96822c949af8b2e80ef01dc5994917a39a04e42f949138ed21d9c3f0490d9f3a29b46298aa284ff002c616827f018521360f08ea084972134723422383ea00f4198822104463abc12580529213238c07d48d590d21f82127c46317be1a5412788d49207180c480c8430fc123fe06f964911fe1ea448088f787ca23da480cac514b631ac56048f791ee2bf44458dce91ef23dc3d481f51dc64ae48f848ff91e62c0247bcc0f14c523cea918c0f161d23065358a6114c617b45334043808623023bcc0430ef100ae015804322f123c6021802b1b1d051e0158043028d1486021802b0a4123ae0158043126d23760158043219d1db6021876c88ff) (ReplayFast.packedGroup 6 0x23e4658e8d01a2204c9eb889511c206fc039808f0f461afc6f88209050609f4624856919a2303c5628f65152d068e41c92ec832702c477f4125824a3d52080c1a101c2047a068c8e10202034440988cb00e6225412881a312c215a46ba85bd0326189c6d893e3092e127c7a241a39092068c0688813112a232c0df8073056623940f442b38bf62a0471c8a8683d3212c44a81e912b509460d180d11026232c039884b112a01bc4248523253e48a42aa80bb0b6a3bfa0d1c81311c200cc06f88e501a2232c0398895034635d2080c8e511c203440808895119625cc0df807304a225842b482b310c24a42159ca9b0ed637aa128c895119606fc039884b03d104060688a81112a232c47089730ed6212c7e38961233615a2068c813056616f4470803301a20404472835f2109040640982b3032616f44658073112a06fc080884901a2238401982bb0966264430c859d019e488423c861d0c3e5924a1485fb0aaa212c3b78ba10bf6212c6d98dc3241209441938091054e25a443388431016244c3b88b3089672384465867f00ae13444f08b7287af186c2c342b391c2040425980d10202204c15983d6896721242fd8895119601cc472873487af0f5c06f8eb687af212446580730bda232c03988e511e503460808849119601cc06887150e3e12cc1eb8a0514f90f5e46580d10e2a12cc38f8101109201cc1eb8d8111ca463c3a243d781f223941eb44b381a21c7c08088491026232c03988950326239401990330966463c68a82bd1be61e02259c81301a21c7c47281930e2a040442485fb119601cc53b8a83205a217440c8ddb0cfe38c42b440d1820221242fd88131196212c47284b30326238406888190cfe38c4a86481990964822068c8e111ca232c03980d1252215a415e8df3231e1e063c08ace81a323844728895119617ec0df8073087e03446ce82bd1be60e8c3c0cacd0ebe5162259c8e5135612ca3a2cac50bda2b2a259c101109217ec2aa8813119601cc42583d714f229f451b85b50c361e046e184590eb62d7490643d7909217ec8c793448203204c465807300de258438a867d0ad220644728101135612cc68582051442371422c84451f5e1e8c1eb8ddb147a42a456244b380de1c5408089ab1026239440c89610ad219f41ae88cb00e6212c2de862727c623840458c430d7e4a4425981c913a21d12080c81300de239440c89610ad2232c03982b311c200cc9488100856719f4159481980de1c5440988cb10323a3447288e1006625c240cc8e511c201bc38a889510260d748fd884b12c2232c0398c431ca226ac2b4867d103216f4614862727c625748918959011603ac78b81df238217c461a8c709033217c7f98a7d20f62982409c8cb1026238406e481391c2239440c89ef1092225446580fb102652c46d94819912a232c07d88131aea01ca409c8e5119601cc44a88e101f6258442485fb037e20645438813159d068e465807312c221242fd8895037e212c0d14819909617ec0d14813919627d2106c20d041e420414288ee82bb232c0ae479b8cfe532c11e8f6d0ea60a14107476f804200742bc46d7818e321a360cb6b0c891a9689e8499287e19ce6d285a28c231a1471845f98b0627521aec06f0cfa0d7227dc35b140111fe8a88a0e86bb258400686c1295e2d72192c47f09f50ace38a8b4e83870f6c75a83188157235c00fc8e115f2232c055801f13de18442aa81bf013a070c5918b4301f62a2c1598aa510c20a9c1928d6716590c96552801f119606fc5a1871d0dae19cc47289de856702ac00f929705fa007c46580fb1516070c5918b3b232629bc05589ef0c2212940df809d1686523c5968bbd0132086e33488f526ee22b4457861f11d6210c7498295128254ea055c0ab12c2232c5a18b0910be007c04e80fb296907ce7438b2c815723944658b4303e62c2456988cb0c222d0c42f801f037e070c63990831abe22c45528abd0f462ef463783db057a525438e868501f602ac90f848b043632c4787824f82660e12055c7a318f631ba00fc8cb037e2be404e81c316462d0c4d18ae71d5202ac308801f14de238459d88e500662b4c58481f310be169c60b876f1a6a17e42fe880b017316141398866803f2be446580ab0c2215540e18ea915ce027452885b5003e42c4545401f8386238465a89cf003e070c4658ae7015618441a78af914a216d42aa8ea9013a432ca3b40ab83862c8c53780ab12c215a454588e5212d02ae03788e11676070c57c8ea9013a2c8c53780ab000e423c59a40ab80de007c1a782b503862be47548ae7013a2c24a9985a7015634b48658e0c8157232c79d801f069e0ad403788e112c2070c2e588e5179a1a143508205062e5504219401f8156172c00f40ab94de232c5a18aa5037e02ac16482a7064a02e44b0824f15a6277c639890903e5093e552801f01560c941ae8f3b15ce2be40e18bb9164502e605585690172239456940b983862842055c0b9003e2a94545835b11c221fc1278b17015600cca9940ab92c215a446588e106b63cec5a1886103862be47548ae7013a02ac0038b090b4e2394569832b0565140e40c8194856715dc3cd8b96849f174400f88cb11c2239401989df227502e657c81c3003e3aa493981c306b6204a00fcaa503862be47548ae7013a2c8c4658a510b6a239456989df065a)) (q (ReplayFast.packedGroup 6 0x1d52068c3e91efd015e4658073000e2b0c0378af100ae034406e951e81bf0f944f640dd800e2b0c52f88cb00e6217457682c901be1ba438f872307823cf479d87a91f2e34f406e82bd15e61d6c2e5803306aa37cc33f929316d21124229821681bf001c5768ac3135649c406ec00714be232c039885d05921fbc7cb80dd1e7a2bcc15e85ed1be605ec57540d1800e232c577806f15da015c2ff860100e62bc456189831102297c9bb89db0fc2022642e85850396210a02bc8cb00e6001c7148ac2804711dc944400790260344470800700ae172c1ad887f00460224342872a8113034402b835b000e20ec3b2808900de02ce3448687018257ba044c8cb011201ca02bc0070046015c34280df109225842b480b311ca0492059c813000e015c06f884912c215a4342802301661d94333884b11ca1a542318e071581037e011800700ae1a143b288cb28b201ca059c8e10046204c65a4057804623844098cb50046015c037884901a20d3c2fd88cb00e623844098895253e001c41d8667037e212c6d9810b071a1a3434582f528f255bc58d8be710ba47dc678405780de21242fd802311c203444098895119606fc039884b1b66042c02b838d06b254d465a8d8303d1015e465807311c2008c4098895253e148c2da806f1092155406880071076212c6d9838d03260bd2011c0070cfa01bc4248c21000e1a04341867d01a2008c1a780f72ade20c2011c0070cfa2394059400791ca2384068881300ae008c2de803301be212403789611852189c2ae85690b3632d4003849708c204943b280cf11c2034440988cb00e60e040e48d4f06420d3c823893c824b1d944258e071591037e2fd80d110262384011803300ae225446581bf109636cc0859535071a360a011c05711c2232c0398023160a2b1457f81f10ed60226a2c88488047015c47088131096070c06f8b1f15c6306c231802307822152011c8e103862b3c02b88cb00e6217c04480d1102601bc4b08569024a0f7c01141c381a202241a782b500ae238440988cb00e6070c1ed8319019e087c424806f12c207c4ab081252b0a32d4566876b1e9d087e46580731026212c10f85a71ab62b7210fc8cb1eb201ca0f8c08900ae0344409884b00de25842b481250eca381a0e1c8cb00e6217c607884912c2015c409806f0112034401181259e760d3c465808f01ea172c080402391c2225446581bf00e6008c457408f856a10cc3508205141d022602b80d11026225446581bf00e63a3404780890b960d6c43f86e9024a25842b48cd10386087c54d89751526295c3b581f0843f225446581bf12c215a466881c31d1a204c0398f350ed6388c560897d14b607c62318e39182e430c302860313ee1a6431181d31201070e5628a9714c20e4c89b4097812e0c02092c8490bf6232c44a81bf00e638e40924089811e232c7468057112a06fc03981c3109217ec5cd80890c36087c45841c392c215a4047805703862a6c7118a908387023c0e18a3d00ae2b244098ac10e021dac562897d12c223c42b441c392c215a415788cb19a2023c69583051ec5023e46588e101be0a4a02bc8e101a2204c46580570166389438a93d724de11e40478a4d15c62b3c550945503864f9c7408b04838723840688e251026232c21f871527ae49bc04581e3112a06fc039884b0b7a50fc0e183c1115e1afc73283e2811f0344409805701661c549eb808f20fa50fc41f41c38b7a1c541ae8c290c4e24e2047c81300ae02cc38a80d127ae49bc04581c91c4a023c562822115b1023e46580571d1a204c4708073011e21244b0835d0ad2008c748408f9196015c74680d10166389438a830500e61744047861b056e3e62059c81311c2232c039806f2c92212411180df006623fc54e85ed152d015e409889501a2238446581bf00e6212c0598e2501be00cc03793a7109217ec3a281c30c36301c2b48c0f2b1e52541ed805708fd070e40980d10166389447080df0066232c03993a71096204c03788490e8a17ec58087a9180e15a4530829511c259240688895037e01649f488af0eb62c0c1ed8e31141e159c8a840b381a20d3c15a88e101661c548428cd3224607240f888490386089458241c3919601cc42f81c2844b2b1466082219486358453041f1869e4ec415a86a0838703441a790850b4a0ad444a88cb037e01cc30d81c3116102ce068834f27620ad444a881311c2232c0df807300de59246ac91d51092072406782b314d629345718acf087e266c5948343007a16d407f82250442072c2c280b3051a07c419242b380de21242fd80d1069e225440988e11ab2078c9d888cb037e01cc42582b3159611043a2885d0b7a21fca1f86ab115e22b466b83db0c322b34507859b1c6217e2159c0d1069e225440988e11ab20724b2493b1056a232c0df8073186221743d488af1bb60f6c2b48a0f03da082c142827d0566344c6248a4a856703441a78d590392204c47096490b2a03441a793b1056650fc71842b381a20d3c6ac81c900de238446580731ac22302111c06f1092204c47088cb00e60acc52d8a3d15822a44565897d0882088a159c8cb00e6204c47080d100de21240f49429056629ac5508b2903ea3a2412893ae8567232ca14806f1092225406888e1037e01cc42584210e4a094602b879a83d3155460d82ef0e8a0f5c58088f7152d) (q (ReplayFast.packedGroup 6 0x2b0c1c988cb00e60f7c44a801f02ba00cc5208343041100ce4708032803f02ac0038a5f1586005c2b48895119601cc7d48aeb04460c841958343044a29042e588e115ea03ec6f48f3b15e6040400f806f15e217b4017401f8156001c4658fa9002e15a4561807307be1a14047801e844702ac0038a5f002e15a45618393119601cc1ef820991c235bc57a417b84020f1202bc1b72b99005e11188cb00e6238400b401f8b9a27da00bc01f044a239456183e510c2005c50e8af2802f239410488e10156001c4658ac3002e007c1128961005e0944104805711c21c5433f8381006625747328bd91bba05ea1c0c01f044a258401788cb00e60f940558007292d0946465807307ca02ac003949a80af082400f8225119601cc055800712c227f402b82510b9a23946398ac280af02ac0038a7b11ca015a104c0ab000e2bbc465807312c227f446b801f044a297c2688af111c22bd44728ac307ca2df41958d6f14f60e348b080fb14020e0443c88c1095a082402344d18156001c465807311ae4a0a256c685047646b49968c4a8703258427d8d8286bb285c989838686ab14cc293866486a70b143a584d0869f08d41c1838710760b14aa88b99089a1772174d2071fed0a364fd8a3b00ba0564a5441bf82ca0f6207ac1bd0bca3aea046c68d06b9007e146801f000e238c07a808d06a629ea046c0f505d2258404681bf11620af41a78d2f1062493c48890e086a7007c211805681eb0ba4465828d11c6258404681bf116200bc15e8ba70d0a2384211801f000e221457a80f5069e29ec1c08b7d002e2bba07ac01f110a001c57a83531482297c43f85a50b8e2b5c1c084ad01e90d4e38e871501ea0e02174c8cb00e60a3400f88e30846258404681bf1162001c7d48aeb0b9a00bc442809d057a0d541748ba70d0a38241a98af5070226ac38a8aef1d8628021c0c00714f62df457787150fc90d4e85687190b4a3f8423c8ece85d30d54465828d003e238c4b0808d037e22c40038aeb005e221415e91d501c2194c345883f08a6112417487c706ee55dc3a881e70eb61dfc5bd91c514f50ba600f800715e2502c03941bf91960234146801f000e258415e81bf15860d4c1fb899911920e040bd8e31174e21220dfc8cb011a0a3400f8007057a23840df834f02ba00cc1748e590cfe25b2174c28d003e16f447082bd000e02340df815d00662bd452f834f210e0a545d3868508c642148088aef187e1dac17441bf884629ec0df8591252e05ec5d3408d91960a3400f800714be01cc3f688e3084623840468017252e3962046c00715ae2bcc57a872d0119238e146801f000e4152464c353003e001c94b8d7911c639623f6c961051a007c03980070b9a001c03988e10fd9230e03e807b126d23064b092629163159c82f4855889e1b54054831e9093417434589c6908b15a455d452d9d7e1d5c3a992810a5a33fa418c2b5063628cc8ea47918d1a2fc208ad325063d026e072809b287e39b46f78d1c8137039415e8fcd0b46125c6f78fc3063e39b408a879102663e3204bc09b012d20661a682b5000a3bcca274813840a3834a1f8bff01811e6e341867d0ca60d348ea4643828224fc07286430fa51e06156886a84e309c44754395875e0adc1ca476f813a4f6a3a2c34b20191caea1f823d1e291c9611e91d88e47056476a471f830a282a333c9e90d0e4d0424a86e687c70814a3a402f90922c541f18ac7005e2bb4422921b14c5118e15a868522c250fc102823d1c2233fa220c65518990f5e11a8e7487834d742cd402f96261104231802f10922c544dc83d708c600bc1e08a9916262bb44248b150cce2c3c0e1871e8ccf21243338b148783212458a8aed108a0f8c563832f10de212458a8aed108a0f8c56385a90b6e16cc57e8a4507822b6a38fd0f515b51c068ce935e8d7f08ec33f8c488d43193440b46678df6298a2fcc2bd19fe1796503838a87af0f8c1eb8ac68b2b0e8c0fec9ed054e07f22c3c351057a112a282c28705ef062c299800a808b08ec11a82f70016137c7a3804489b7143c28244b387f24d221f1c3e311ce2c4a24fc775101511fe058811688af34746d28f3887c7115c4248b15005e21041f14463962e236c589445791be2c5a1c0cbf923c228ec5c3402f95da212458a847f148a115c1c0849f08c62c34531802f120512c686188431185127e4248b150b5216cc2db8afd15b610d4522447f8692298a231c849162a210486f8a628703212458a8381158d00be5318849005e2c5222bca7f10922c5419f8a62805f1ba438687110df62c4c56d802f161d0f5e4248b1515fa298c1a283d68883233c58c443f81a621da21ad2f702091086503838287c731f453143d792f62bb21e0c3c114c6212458a94a7140631f437d8b0d162612c458743c190922c541c0c34514c50d7e58680a516490d7616194c086b750fc2d1435992f629ea193d1bf24910c9618a91aa85df1c5c33e8491287e03b407584690bca115a15dc7570ea6475c29691908567509440a946a855f1f0c40b4293831210d2146c8950155089654a8223800e02aa110c2b5174d087e04e889a8247048c8b6421794c6029453841c38b76070a0f8c67d04b21f0c46441e983560d341d783f711ce214a0e1c4910e3634244ae943f17ed06fe02b80aa83271f743224125908a16dc26d40dd9242) (ReplayFast.packedGroup 6 0x8ec31a4073801a499c469800d005e2214039877b0b3202cc0038b3f0e1a29ba059c007001a00bc4428b3f15a636e4047c81b294d01ce003800d005e221459f842524ce2c8c03982bd081a4c04055823b0c6231243428b2d29fa3442039c007001a00bc442808f154a2cfc8db92671036234c03940ab8c6a22fa053c6351f69023e00688cf24cd0236414895680e748e4569400f800e00340178885167e10945eb87910a16003c64391c9273a003400a8425047a1a347278bd724ce23bc1fe800f190e00bc44287910a1647245458ad30a520f6c5098aa5104635c4642891a801f001c006802f110a10949338a13154a2cfc47783fd15a60cbc3c8881b001e1dec2cc8c7d14dd003e006926718c6233cb2c400d814a105c007813700e60b1409c823d0d1a00343ac8c490f22486427584b32866107a006c0a5082e003c0398139047a02342f0800d0a2502360528417001e04dc3e38599011e174403982c50272220405580b3011a029c346882b272e002c3a18f80815704dc098814f0155023e00780a5082e01cc09c82c5026e04c404780dd0157032c72a85e901550376007808f014a105c09b87c70b32029c03981390d1a0b1409885d1105602cc04680ab0eb61cfc2f58a270a6624646fd81c9171d02ae3468b952342018c00596271f010236052808d014f001c4198881167d02362ae85d10166029420b800f026e1f1c2cc86ff011a2204a1e408d8ba202cc0528417001e04dc3e383fb0b310036003800d014a105c00781370f8e1e8c0398139011e46bc86c88811d5a098c05382e9011a07b4102892e80e701cc05280ab1066174420b800f01f602cc5a181310bb60ed47378599014e189c56a8b0b2372085a055c881001e023c00a80aa81672c8c440835e80e7029420b800f09da03ec2b185eb011e22044198b25014e4de2007c00f014a105c16280730712321c11a91cd238214aa039c13b014a105c06e81f3014a105c09d8073110220cc54680b30f2205940068113164a3e0c4b540b3814a105c09d807301ba3c3c05982c502ba2ed4b0881610582002c0c5818909710586b088bb5239a02944408a8d15aa0b1441181130446018c0b080af019e0624005823b07160f6c67c4223814a22045468833046a09943a9867f04490576039888104a202ce0528073110220cc09d841702ba51f4785816507624704059415d814a04ec20b83af03e501ce052815d0276105c03981f3876e47241dc84e50e4e07ca0aec13b014a105c06ec3b1259e13945eb81f280e704ec0528417058a05741608165239a01cc05781611bce58ac1b8840b01b901ce00380a5082e04ec0b282c1167e194c01a80eb14a2002c58496110b6201ca0b2cbd7270a13aca19415d95a62a2c1c6813b014a105c162881b13be2a940ae82c30e4e05949f680a5082e4e14346941d183a088c2f742c3814a105c1628823239a4614057415d800e05846f3962b06e21d4c3428b8c8277001c0528417058a20bc40d87a302ba139427587490e9a1cfc1c5838927f212cc7c48505071a4724005840b265e088c2f78165037e0df409d80af0162094444082db151509460528833029e2a34112cb251f06325a09dc0070446029420b8dd503da0894440814f027624ba112c00703da4cbc4178b4315a631d45524223800e4cbc052855d095e2204089883315f62c2c9758ad482bb029420b815d0bea17c48e6823d0a2646bc643415d814a105c162815d184607ce8e0891682bb08d485e8389050e09943ab883905ee17d2007c0a5082e13b42b18bf50be6470466685330d1608d4aa88265070e447c143800e811f029420b81310bc2023c09c868b01f60574793936e82bb001c0528417011e04e407d868b0bc204dc5a1881b167e1f1c8db815d001e0a1cad18515235e50c4a368c41057a316a0aec007014a105c047813901f62cfc09b87c7236e2c8c34585e1026220ac40d85311986116428880631afe5542047c5e1014a105c09b813116860b0c11e868d17ae144c3e38515235e003459d806328622c8c1318dd503da30b47e981f280e70574052841700e604e42f08bd680e71834052841700e608f4346885880e747340398007011e2b4c052841710362cfc00582c11295082632c881682bb029420b868b09da057409881370f92001c052841702ba03ec5a6415d97ea029420b815d199a47020aed1c11fd21d3c11a8265050e0e1a07dc1370262158c276868b019622dcad18063227e002a055c007014a105c09c8131167e0ed4737800d236e4f0c0528417027213b40038b3f22ae53f2047c0a5082e023c05580b3a39a58442f984b309ca13b4162903a81572be48e680a5082e02ac0598073096502ce00380a5082e0b148e68b3f170e0e2c81d8a8b047614240b885f514a2329432980fb161102ae05284170d1613b45fa80b3031212cc0ae800e811f02ac04780b10bee20b440d857515f1023e8e680a5082e023c05580a5082e1a2c2768bf5016612cc7f4815d8476568c28a939e81f7549c55240b38c522fd2055c007239a029420b881b167e17cc27284ed058a14ac96791c915a63ac4545408f858a02ba039c4eb0c5217d2003c8e5000d01be052802e806701740628d90803f20ec0594017831e10aa003c0ab000e005c2b48ac314be007c53d88cb00e641ec938401f8156001c52f80170ad2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x103408681110716056418c8321063e003c0528f2f012a04f410580ad00fe0a14aa384f5260210e4324864d0a2e47240834133800e0294add94730227001c089410d800e233c15e840d00aa0c64190800f0222043421c819716662ce45368ad11f2e2caa086c2bd081a015418c8e6d0cfa04343594113a0422cca088c2bd081a0e2c18f80a502260254088807f196e082a089c2bd1e5e0dac5dd4111857a103418f91910c624c02086c2eb13c9015620682bd014a01542f2838280ab233c15e80a5081a0154059828104fa04341c2838d1afa4c043188007064202740cb946a821b0154052809d057a1034059827d1afa0c841409301001e233c31888d31c320d34083c197000e2ccc59c88151d9503c634084490d6d02ce4fd824100ba28ea02ac40d057a0294047823700a9023e9b5809480ab029402a808f01da4d3a047c2bd014a103407a8d7d00aa0d345e4863511a64c0446781b704621a0c00580f10b1e023c99b91c906aa1444b2a86b6811f30cc06382b880ab18d4469930104620af4052840d01ea35f402a80e1021a0444047800a80ab001c46982bd014a103407a83651af9003e20682bd014a003c02a93010166025411b86348167001c15e840d01660c7c0f68b3f00762cd4083820714de2cb437d88cf129e2cea083c05501cf18d498040b3881a0af4052828d00aa0294206807f0bf209f46be83212602001c59f863129250156007840d057a015405980e713f60a041c540e7814a28ec02e81591cf2390a059c0070f462cfc20682bd063e07b48c887d10fbe583c5964055801e103415e80a5012a06f402a831e812b0e0c391838a80ab003c9868b2d0502002c3e88054811f0d540df80e71daa30ca02ac2bd014a103407a8d7d000e2cfc59d832100d1003e20682bd014a01f403d800f031206042fc80e101da4c0449b8057038a03d46be8055000e2cec1908b3f161229442d8927714dd01563ff88030d65003e20682bd063e003c9809339030a0152007c007057a103418f81ed167e00ec59a87a3001e31747368a6f165a1bec731400f857a003c3e5836b167629bc0038b3f0e1a01ce003943d167d003e15e8015081a0c7c03d820a801b00347b480a5277d0036003882b104600340179267084a221459f800f0f46481c3ea87c508222cb42cc86f301660af48a28007001a00bc4429267084a003c90387d50822023c0398b23012a02cc59f82bd165a20b4067818101da0e1458481071bae11a45734107801a00bc4429267084a003c90387d50822023c0398b231ae21adc006802f110a499c212800f240e1f54208808f00e62c8c6b880950166032c00a826103c9032e15e80150822282470592bf08921adc8a88d7d05d626ba059c007001a00bc4429267001e1f543e28599165a2cfc40d8aa522a629ba04ac00d005e2214933800f0faa10949038411011e01cc59187dd058a02cc9c283850196041c5528095032650fc0c68df5015e10f46f34107858a466204ac007001a00bc4428b09084a499c0079207082202cc9c280950faa2cb459f87c50b321bcc0b487a3134620ac41186c50d863abc0fc8876819700342129267001e481c20880b3270a023c06d9235006a03ca059c00d084a0b14933800f240e06040998007001a499c00787db084a00bc44287d5240e10440478073164635c472a8995165a2cfc3e285990de61adc0da81e1063e50aa047c8390d1a1a2c099835280e70034017888524ce003c3ea8b2d084a481c208808f0e8202cc1c1936b02262a94065807281f70b14127408f81f6023a065c00701962cfa07dc0070d220034017888524ce003c3ea8b2d167e1f142cc86f30f46208c50c40b3800e0034017888524ce003c3ea8b2d167e1f142cc8425056e2a2c94d92c6811f00349338425001e481c208808f058a02cc756824e8167001c04780b3001a1094162802f110a499c00787d5165a481c2088b3f0276044c55280cb865e0ca456983af151502ce003800d084a0b14017888524ce003c3ea8b2d167e481c9b58181047a032c06d923514a2041c584408f801a1094059875701f6053c1bc80cb000e0034017888524ce003c3ea8b2d167e1f142cc86f3011d032e003800d005e2214933800f0faa2cb459f87c50b321bcc21287a310460c840658aa523a635f2065c00701962cfa0a7c007001a00bc4429267001e1f545968425240e104459f83850302044c552813b065e4b1a09dc00d00e5044e00387a30e022cfa07dc0b3001a109415b853f0d220034933800f0faa00bc442845924e502ce003800d005e2214933800f167e109490384110e9a02cc1c18e43056e2a94545832900e502ce00384e3001e0034017888524ce1f545968b3f0f8a166421292cf239252e2007c0b3001a499c318800e808b1d4c0228750801f001c007800d005e221459f9267119e46dca1e40cb865e0ca45698bfd151502ce00680b3117e499a059c007001a1094933802f110a4c045528b3f07fa2b4c197800f164601ce003802f110a2cfc9338b61119e1662007c00700e6003c006802f110a2cfc2129267103619fc3a987510476032c56980b326022a9419780fb287e2eec0058529226a2db207dc007001a109406580b3005e22145848ad3167e499c9808aa5065e25ec51f40dd817e02ba065c00d11a6499a059c00d084a499c039867f0ea6) (ReplayFast.packedGroup 6 0x176e1e486df0dd2587404e85db27b61c9a047c413127e126489e808f0dcd145645c88bb127e100c41c867d02660dac24c867286d71d945288ad3151e2c24282929c82670d3400f41258a521c7415a836b024a19f4099436b8d8232dc45f924d06d6002a092c71d0a52233c0924133951e1d949c8850516cd049609282070c6a049410290791c1e0ad445f87df0da61b748c88c69257e11240208035015a0c640c683210cc2198c26981330bb5049615a8317069a14545378a51037e049457c4515856a0c5c19087650a2a065c393c1f90ebe0702294c75b0e3a0ad434287d50ea614a490f841320ae08e442a8ba68e472c24a7481be8a531d6c34287d50ea604b415a8fa10c6a029c00593010a523bdc92c897f0dce095c18682f28e3b1c744678a868e3f1d94af2471d829e29544698f9f013a31f238cc4911a121e7238ac8430ed91c0633887b517dd1bae46788c5299a053c4698a8715063e7c5b246d99c8229ea195cb5503e60cac1114327985a0c9a00fc67d003d1b3e344820513fd13fe3fa84ff0ff50a0e6bb828302811b160d3860d0cc9032e33f80ca83e31c4c0f845f587ee17d216dc55505b515968098564808b1e440224325861e0c92000c75f000106661a681988b331a042cc464780ba22da2e8c5d10c8d185e2e886168023174400845f38ba23b520a1c5d1028504f62e8813c8acf17442b344f38ba213ca277c5d109dd00be2f9802e8bd717ac01745ef8bde00ba35cd59b005d04e609c802e825f04bc01744e789ce00ba2f0c5e1005d04ae095802e826304c40174137826e00ba2f4c5e9005d178e2f1802e8bbf177c01744e189c200ba31ec63d005d18b6316802e8c5318a401746278c4e00ba306c60d005d182e305802e8c13182401744eb89d600ba31cc639005d137626e802e89db13b401744e589ca00ba35ad1cd005d15762ae802e8d0f22540068b7c80ab225402a4683912a00346cf46598d0e005424b80e883e31dec0f840b9911602e21f8c3f1144918de00a89dc828f22240a345f990ba23d223dc85f08f517d61a888528be31a244a842db85b63bfa1afc35f223502264458088887f035421f45e5850e26fa2eec35112c5176e5c281be8b9f1a14a2645cd86be364a2e5d3890325171e1af8e8e81bb50fc06e432586260c9200ec01d11a9157e064903e80b70d3402d44558abe115211fd367047d16f635a84ca8b0b2174412432d911616120c8c32d032116c634286ce8043008446c45afa776059215fd379106502ce15f80b28b3311843cd45879566161a249c68b092509fe341827e86c319fc1b0459190c237b212fc68504bd163e15e8cfe87db0d2c1f645758e2e26c22b4c7cd0b5d158e3428e10899f1c5c267453f8d0a312a295c8510dd514563e5924886f70dec0b244e989d207ca0b7c78702dd030e34180c28a27443c0e042b18562082a285d43b03f1141648581be89f73e1441944f5888a18da041c083044513467208ac2898317c401744b98bea00ba25bc6810d0603aa06ed4e501b9001e0038e3e895f001c99744ad800e243221ec0071e8110e600386b8886f001c2604043800e010a184c007061109ee003827a86ff001c1bf442f800e418a212c00716fd108600391b082e7001c0b943c9800e0f2220fc007283104d60038134882f001cad44411800e1ca21fdc00722210ed6003915a870f001c7c34381800e56ca1bec007096d0dc60038b8c86cb001c77e4363800e20521afc00718710d4e00394ac865f001ca004329800e3ca217bc00728410b6e00394568587001cadd42c1800e4602159c007280d0a3600393ce84fb001c66f4265800e4272128c0071e55093e00383628483001c1b24225800e23a2111c00714d9085e003899e8417001c56841f9800e2cca0f9c007154507060038b38837f001c59f4193800e2b920b2c007160d058600385ce82bb001c57b414f800e2a2209dc007149d044e003872e8223001c5954107800e2c8207ac0070e61039e0038b48816703b464740a596ae524204ac007085d008e01186de811f1914a1f9143117d0156006889c801f003c20682bd014a015403d808f063e521c13e820707060e2c68281590279023e00388cf011e2cfc0528112811f001c02a800f014a01fc20685f9119e09f46be832129de3d04a534055857a10340738385071a003c08382bd014a103402a80b301ea35f4190808f038a20fc00780950222002a04ad2c10129039e15e80a5081a015405980f51afa0c8404781c5107e06dc0c08a3b2836017c0ab92c12806039c003800f29de1f44a488b3f11a60aca088c0ed0acd04368db8bb6820f001c21b40b393f602cc2104055857a103418f8055107e070410586d901cd015600382bd081a0c64190831f001e01541058ebb071a10dc04ac00729de524202ac2bd081a0c6419080a51cda27eca1f80ad00aa09041c18159027a1c7c98087cb032e001c0898b3e80ab103473682bd0632003c052802f00ba04f438f93010f960254003907929de003402a93ee812b01741a691cf23e5015669092b6801f103415e8055063e003c75d8e43186609f476b8057041619f441f86b7089202b2007c2bd081a015418f800f037a09f41bc89fa801f027404a875b071a003c006889a812b01540868107013a0252083c2bd081a0c7c36982070155025602a88cf057a)) (q (ReplayFast.packedGroup 6 0x1c04e8425151e037c30487b50bb20edc2bc85df0dd20f722ecc1bf1066082c10b814f08423bd41f383e9110e210c2d3906d1225132e0fc88cf1066001c19781bf11ce2a3c11685450bee082c06f875b0e4202740ae8425057a176430487b50af2053c2108ef507b60fa4444851900fe082c10b875b12de358c4438843102e154c4898531017a3f8c26545798bee078c1db85df0ff2500c0b284590162154c2bc45d98bee0274212872100fe1764411829d102e14c426984cb008211b441dc34d2b59208e0df8833041638a40a740d18afa06fc419820b08423bd406883e7110d12a62aa8671111220dc02985710366344c25486ca8c2f357c0b2422d8c9208b20a3c1f9111e0274473820b028e06fa116c22d119e20ca2ecc06100ba185a116c22d0a22236c0df800d02ca02742fb88e70416037c17e81f9028e18243da8e291b6e301c0a7838d23ba21140f183b528060bcc2ec90bc828f217c10b861b1b6e0e9c4898273028d08b6116851191b62a3a24ec1730ae108b646d822c889f1684227849c845b037c0ae88e7041607e400681bf045a1ed4288800b0ba609a44678833065e001c411482d81860902411c217115a204e30e861f1086208a288c75b01be239c11687b5037e02742fb820b00f603b4409882d0c2e14440df81f9084a0af41da831f1b6e0e3475c8a150d6d20b62fb882c9027037c07688e7037e02742fb820b102620b60ce815b031a0ed4603884490271c4c33e822d0f6a265c30b422d8bee018402e8ccb045a195455b422d837e02740fc800b084a0af41da822d2bfa0e0a2e9c67d0e26174a3f2c96528c658723dac6090c1a018a3bec4d30a62436a394c2230efa064a38ec0c727f62f0206fc0df11be204c0df44afa95e25321eed2ab02c90e2609b862d03b70e1441e85ee81bf1fdc0f98389095e1ed4037836503f220cc1a9815d013a1a4406f81bf11b61c7206fc14f054e082c44482170ed21d9c1b180df006e3ff48c180bd03b50e263da806f06ca20cc1a983dd0eb61eec54781bf0e4e0e24304860d00c6078c7f880071de90e261c4875b07ba1ed43dd81bf0e4e2a3c0378365106647243f2872900de0d941a9883303f2141c235882d027207847f880071c3520b615b806f071600bc26088390d6a30740f0941c8fcb4724037883306f21ca4283802f098220e435a862d0c5207840de941a8e531ca40fc43898eb60f743da87bb037e1c9c54782b700de1f944168383047e0e2470f827f026204e403184e10a9611ac28b482d8fca1d6c1ee87b50f7606fc3938a8f056e20b47f88965036e198c418c131294a04e2416c7b500de0d940fc882b8a0a20ca3f2c75b07ba1ed43dd81bf0e4e01bc547836503f220cc0f187e48f77182c62647b583f21eec0df87b510560704462883306a60d948bf482b8f76236c0df425384a60a6494047b58f6a1eee39388e70f752096029819290370eac05e91149027239c39347bb90260d4c419815d03f2223c10b820b10361eec411c2e312251eee3dd814690370d4c36088329027233c393412b825613023ffc44d20ed0f761ee88e707ba1c9c3dac8df037d0f7642281f303f2082c1ee87ff0f6a12bc0a781f3108a082c1ee809d03f2204c5478691119e20560df820b03e620cc7bf85949027211410587b5029e0e3c0f9809d0446204c4f3811127da4192409c223108a082c1c781f319de041a3dac7b50fef2a3c46d80a28f6b21143ad87b510263fc43fb8222902707cc422820b07ba1ffc0fc47b583e6211410583dd03f21ed43ffc727038206fc462883306a645fa3dac22303c2082c422815d0fee236c0df87b508c20e4c16f8db30d691fde1c3820a8f6b1d6c3da47ed870e088a3f2cff10a091f6e23680048fa30d34764805a8f930d8c6d947c588de331c9ca47b58cfa1c4c79886b08a1312e42f7850917d91cc6162800b178e23f4398463d8cb2274c31e85d28b2f51d416f8d090b2e39b23cec6b50bd51e6e2d685ee8ec70d4c1b28e1a8ec307b406f45df8aba0af47188d870bbe51fc49b85ad1c9612e424685828ebb3dfc0fc46a590861a923a7cb6302c91d3660781648e970e341d188a9037d1d266ed88448e870bd417980c70cc5181e33e871700ce3fac24886068e6304e41c5472f8aba0b7a394c9650a091c768bf81c08d830d9477a46a58ec61d843f046899c1e1fdc4e346739a6607022efc1390bbe2522333c13d0be60302331cf9528fe015a330c07b00ae08fa31ac3bb23b230540638c3f05f1006600c82228bb7090418b45658e3615922d6c63d0c72002a294c2b5069a05041418d7701ca39c44094525867a04ea28acddb041514167bf8110882b17acab8802e88271a24aa4440384ca088a1e7c97b15e10dae56789bd15990c56a428a6b0e222b8a092c93f0fbe1b04352408f918a023a051c1f903821d74083408f8a52003c3ad871d024a24fc45c8515011e0dac0518a8f20f21d949c8856916122b9c2828aaf0b59028e1a684151172104c49f8403056a01bc7078e490ace199c18a93030146114c24a80f11386078c1e785410ba90dae45c8515011e1054209893f0806003c3ad836b1c1e39242ed844f0a4a198c31a86611f622b4c0df8a5116121ba494e46638e26575c4d94661889e0f243938635282e3ec231ac44f056a0c3410286d5014631a4237942f05e9) (q (ReplayFast.packedGroup 6 0x4fc0d981130dd211e424b86d501920c7c18b843101d6237c120917508b208b20d9c19308f2314433e84970d62088c06484590e1e10c40d9417bab1a09da09fc479118a07e42488111106633ec0e086f70445040e0298727037e23140518103027e19f4354413f80a61c9c0df88c50fc6237c06f805301461c9c08185bb044603440df88c510660704105828102f603b425b800b04ea082c419884507be04fa0bdc59f063e16840bd943e8207034402980df0e4e06fc4628833014607043ad81930446237c105828104f2044c081813b10ca0394024831e8207014c39381bf118a0cbc08881c10e1e20cc0fc8217068600f47bf83e707d216d408187010d490a1641983df10550a0615a82bd029e41ec422427981be014c0518727037e034446288df086251d41028d1d062e1fa4140882c84ef591c18c4275828e38c2068c05301be1c9c0df88c5106607e405183db1c56034428282698cfa1b9c6d28d1d20ae3ce209fc053106607e40518feb0a09034646283db10661d6c06884910a09034623c88c51566082c1da884507b620cc0e0819312a6044424b8223052a0344072830f01d604ec9d88343214a053a068c3db15660ed442288c5038220cc23c819312a6044424b82230e1e082c0688459027e1b541168d770f8908b61118193036704ec0b98e5a827f032433e86e100920b7a068c1930382088c14a847912a6044424b80c90cfa10e435881c90daa0c6c1908427071e053c1a68d610275014e0ae88cf027e20cc00380df11ce014c46d832f045a07e413b81110366034406f88e7041604fc08880530a22236c006822d10660cbc00381f91bb622bc456884507b6147c15e86cb03da0b1c18f41b3906606fc3b4800d04d215544259307027619c410b883704ea2adc2cd81b30016123441242758bf6212c10b85a50b7612a40c94269837e20cc105800d042e09a4409827484ef04440fc86190c6209d66e68832845b04fc0fc88e711b6082c467815d022205944198f7f10660fa41f381bf001a085c1168913205e210a116c1bf001a0b8a0d7c0071bb5062e09c85ee82c333ec41940f19382064a029c8db151e07e43ad813f01be233c419800711ce014c13a80f080a71d6c473805301be233c0fc813f1066001c1978839022215140b0818b0d661adc4018721032601fc33894af0d864aac23c8165078a14d20c5c75b01be239c029813f03f2236c0df87690ece05844678833000e0cbc088818b0d6a50fc30b418b8392082c0d781e10446053c1b1826502ba19c416b8d510d86007409d848308fa05940c980e50b1505862a2807f119e236c0df8833000e07e444488390222082c37486b30d6207242248161015249ac0f0829d0446053c40b86fd0a66064c5f2815d00c6354409d85c92b11058641c86e90d6601fc467832f142a05820bed17b02b905864678833107a3c1418f40f18eb6037c4678833107a20e409f811103f203c4005818b03120c7c0f68d130dd2285435940f1827e037c4678833000e07e4444832f107a044402988e704161d6c46d8275001609dc11686e910221c846ed884501e24dac7ff831e81e320f402b80f118ba06f418f80e1107a05f418f866501da0582130cdb302b908b64678833107a20e435980570a2a2114330936b04c208b41e84277919e3c144194275919e0cbc419820b04ea10243a44275919e20cc19781110ce2082c14981931bb621140a381650902307c46d883d10721acc13a8281050a0f642c7427590721ac422488db04ea152c237427590721acc41e881704b609d413b827907b30e2c18b82eb218d0a4e41e88390a9a1c8435884490526205c13a8277063e0c5c054882d0b92039408790da852720f41408285063e0c5c054882d0b920394087877c828f50fc11b95a70402414c072882c827f1d6c06f88e711b62a3c38983d90cfa0f740a395d7037e04fc03d805700fa088c0a782650392163c5f08844828f1d6c46d8a8f01be239c33e871307b20f7426587cb12ca15e4419807d00a6111441e81470dba05f432e946317ca12d414985e70cc91976319858d0cc9051e0ae875b01be236c547867d0e2606fc3718d090092051c35a44458eb6037c46d8a8f0cfa1c4c1ec8965088a1b8c7078978888b1114064883e8bb313d44b245798eb6037c47388db151e0f6440484cb8cfa1c4c1ee807b00fa0a7440b854d0a96197c4b287e51b362ada1eed1bf243e002c2a28dd3102d0f6646d8a8f0eb63fc20a3c14702c904fe46d8a8f0eb604fc7f84293888a13d436e846f063e12d4149413f91b62a3c06f88e70eb609841ee83d9027e25921ecc75b01be239c46d8a8f07ba0594130815d037e01ec02b83d10592383c0f0808f0d6a20cc0a3c5fb028d0f4603e83d107b20af426543dd8e2619f40e18c9b0ba618cc1ee896489970ed48da43dd81da0f742378d9b17fd0f76a178f0f08d60ed49eb8c5c845b0bac18c413f8e2619f48df961d243e32c4a318495027d014e46d88cf106608b42a288e70eb62a3c1ee800700a618a4317861687bb01fc3e6867d0e26205c12d829c80a707e406f88e7119e044419788330caa197426581930ce206fc3b488890bee085c04e815d07ba155441b8823138205940d9805302760d340728d28836706bc0d9943f1d8e1b2a1eec1f911ce08b428c88cf106604440ae85f7065e) (ReplayFast.packedGroup 6 0x1ff23e5c623191a1f16841836c8d971b2c577429397160a4a09fc60b027e139427692c900c6062c0988c868f832bd4571924721e904fe5eb813e8f3b19fc3c183110c161b7418984e52591023604687c08dbb182c45446cb9406297a354c6a90326070436e88330d96082a39ed475040a1cf473646cb80ee1b2c0e047818c4e182c2ae85ea846322a473a861504611aa6354809d0f022b0490d8a5c8f03377c04e8ac32436297a3bec1410c691d9e1a28a5e8e7b0c5c07282408d532bd457185b30d511c069db8af483b73004452813103b51bde31886b5057a182c60088a502620e14a1986291dee130236ec70f04451b2e0298d3d04451b0e20286a9862a1dba312c6250f751a96202876e8d174fec06390ae83171ad40c5467b9c4e2ca232fc2ab0f01000e001867a8827166c2ce849708265392327c68b09c61d42241c483026e1f1a320c2f714fa186c64c45b994f216e451b463797220442318c67d1c6118960988c008bcf165c60792da8bc345fc0fc45b59e0613ba15dc1bd0575167e5218c0f14a5165e9fb8b3c8af313bc3ac454b9dee269a11fc02f1fca17ba118c2311a4608fc2f9453f8a9614fc562454fa1064004456412589ce04922a5c88b0c360d7a29fcb03152e14fc5824549920a088a29fc3e522fd147e56a834514e114561958b570415061e10281868a2338aca95450580a6216a279c4eb0bd5132e02981f90326041c42d815c896b414420a82fa895313943ab4185805e17ac0c28e12893b0ebc13a91ad0966002c09b8da2890704c42248f6f02711126276868b0ea1111668f884488833f7c42243d9846a554425985e1273d0f4627584b286f308ec3ee875286ef16fc3c891ad287e0a321adc5bf05190cfe2df83c5287e040c2a44313ab46395400586b50c5a17aa188c4eb0c8e3954100406b80d61892163c7b113f109d634287d704e90a4e149875085471d441bb829389ca018a146c3c50c810a2609a8694850b002c96c853e81a703540698042817f04c464381670d6a02fc276802e85031ad42f742798a1e153a13ac4eb0ea109a633e8c9a8487018c09885ee84031ed435a816189d6049631485ea820716fc4ae40df89ca17aa068c131005d028e37b86f30445015e164833f0105014e0ae80df00a61c9c0df81f90382034402b8103118a20cc05183b5108a237c0b0820a81471d6c06f805301461c9c0df81f9038203440b280570206231446f820b10661f8c08887a50ce2049430588a902c2211496483bd04022d8c0c94201911211b42a3851709ae13840dc82270e7906e615e838b026e04e4005820105460a220b0c1110f4a0a346ed412580a61c9c0df81f9038203440b28103118a20cc08887a51abd040e0298727037e23143ad80df00a6028c39381bf01a2015c09281930382088c38781610c26040c46f88a904160a541218269002a126c0dc42698cfa1fcc35a8e0e837319f435b8833038201dc8ba8d1d036e06e45e18e731c560e2c2f489ba848719f4a31846b188e0324356883f0d6a081468e8da1038d040e029883300ee0344081416180a620cc03b80d105ee05943ad8727037e02744198d5f0c1622a443692c90565049633e88c50e2e267441986b308da11a403b812502c108b635a883e82c3231446f884505ee14544194125819238c41da92c911520e14330860b0c2a17cc05641038c2e20ca02bc053020620cc03b80d100ae028c39381bf024a150c0b281611abe182a0b0c8450eb622a4964846d2c82357c26e412580a6040c419807701a20bdc393822d037d040e0298727118a06fa02bc0530e4e06fc462875b01be014c051872700fe07040df80d1020619f40b2809d10660bdc03b8161024a0054102826904ea015c1218dc10d6d09d606182b284d319f41029399002a032477b8e310ace182c26088a906f24b240e3854112890496419867d024a09a20b0c83300ee0bdc0e081030cfa18dc35986b102c209a64228833045b237c28a41619c621124663846f189a193a09fc60b0f3904967188d5f0d69040e0b2819303f22d8c08840d183f2037c02980a30e4e06fc06881030c5e04942a185bb0b16166c072943f0aba010400a84cd09a611b438b88c509e64e8a092c1f901be014c0518727037e0344081862f00fe1d6c0928161045a1164a57827504d2053c09f80e5027602ec0b98bb0827f18bc72585a30366112409f4269918a392c0fc88df189a09a4105884503660a1213bc34311be082a13ac5510aaa17aa134c0e5118a07e415a88df189a082c422828504d2353c18888a9056a0014972846b038e03aa134c2b50d5a165a116c1930446392c0e0875b08721ac40e481130366039409d88df1ac2082a0d9ce6d06b50586111862f1c96027473a816108724c440e481e3287e053c4328e3102763f6c42241618c16155430985f7013a11646cd88650939049602980a301a218bc06f81f90e4e06fc0818e4b024a0054a1f85a3062620fa092c22300a6064c05180d10c5e037c0fc8727037e040c725807f0eb6032409f812504d2058436981b3019e039418780eb027605cc9d8803d2062053a0d9c62f0b420c6c2df88df27ea11041204161824a4cc468483251e7104fe08986b1295e11bc28688c52745040e23c8499091a23140e0819302221bd40b040d180a607040518727037e037c3ad80d10206)))) (q (q (ReplayFast.packedGroup 6 0xa865988889028e004420d82a1163e2cc4335926103810a861dd82b712660bcc3458109069a309430c835e828f051c143809d05422c1457f86ff286d0a86380828d276e2bba146c6ff10090a1e10581f910660704142c549020d09f64d48af484f3186c622414787760adc17b8147106607042f083db06ca476431a8c3f2a21051e0a3827795f62cf459290bf1615051e0a3825f959e2b24119c2b126d9051e059843d1326390457791b914bd03364a087dc81672bd45828071887a3902008c147041620cc0e08071065e04443d48749028e1aa41058833002201c419780b302ca19fc3c18183029e033433f87831cea229c32a8649046a191c2968583107a166a066c15d0f3a15543c1809d072e4b2411984590a6205cc06642338cfe1e0c08986b083070adc1dd8c4d07ae14b2059c1c102221ea42f6879d0e9101c63548011028e0704419820b030601c44228223052a02cc0ced07b029d02ce111867f0f060674a5780b3072e195411940b3ab461d443eb800b108a0f7c1c683cb198a497c0f994bd016506763c1904f22ea4bc41728e75072d01c612a819d295e01c41ed836503470af439e419d8cfe1e0c3ab86471caa39d4a3a8375072d01c63ce867f0f06413c358807113c63c0c3a986d3033a184c32a845509dd06763c1814f0416088c19b82950e96109a0c1c6a9002219fc3c181471066082c0c183db06ca0f7c422879d0c220af42b392ef1cea0e5c62692c90fe652bc235875101520c7c3698979203d060e0b282f70cfe1e0c0e08833013a01141598223052a303c0a1c8450c1609d436e886d071a0f341e584e524be0a143168cc5098207cc8fe81831cd90116607879c8023051c0ae81c11066064c10582170d5232d4083863700220f6c1b283e907be0f9c42282bd25de39d441688231116011419781110f524b4c3ad81430b4a05cc072882103460c7c15d943e828715544458c3d1a7618742fe8714802318dc0a3810702ba105c0e0883304161aa404e8011065e04443d481431bb62114687809a82871ea4962409b8c1615743c0882d0c4e17bc27984ed077a08d409b800b02720b141c182872ae900460a3810702ba082c04d8011108a053c1c782a91c3a088a066d0b10275004604d86370d5203340ce85a502e6050c1198005079a0f2c309825f002214a420c425f8c5e1f5c26f85411db508ce0668685115239d43098649030220fca1f80152ae608cc2da4181907a0f020a1c0cd0f162e2c73a83cd1de603140d381671e7603d432c81190302050c9ab419d813618dc0a3815d082e070410586a9033a097c110943f040a35dc09d81dd071a088c14a8277084d0776a1f88a91cea18540ee8e0484bf0334422883302ba027421b81f304be22a41c687f904f1004613e87d9078a002c14681a101c650fc008818c84fb1a143a9864f09b638dc23086e7107e49440d0865c84f3228434290d284bf15548f4419d8d5218dc04d8685028e1e2c5c58e7504fa0884a1f820501ea158c37186e104f2164c2c6825f033a199213ec75b108a1a1465a81c104160d4c0f980f50446145469e87a32b821b82066c60b0aba1e0431384632b1617bc276812f1715026e35486850c6e051c083815d082e32d40e08833041602741508255029e01140f9872502e6026c8d680f50446196419f8295058a08f4191838d0a59026e3ad8d690445011634282bd08ae09f421891ad0f2201141e2943f070a026c96483bf019a193c4e2445788120ed43eb849908ae158a392c14f0aaa20cc445835303e612b41538837054e19b433785550aee1f948b2801c84ab1a1415b83bb04aa3784403943f047a405a31bc147020e0704419819304161aa40b2872507b60d941ef88450c6e1a14365827d1abe1e8c3a880f5004509f634282bd17162e7c7568385070604a403a87410476002c24a827c8e4b051c0c98165020e07044198637028e05944198c0f028e0274354883305ee059439282b302ca1c94422868504161cfc1e683cb1f9e0a4a39fc09d0382057465a8417020e059439287f90dba1d6c07a873f0442263c35a473f908a430c60b81f30a2a1a54337866d01a6411a392cc0f0d971a1430587e90e7e18b431492df0526002c1df8131047651fc3ac84ed0589051e0a38afb268e2cf2298c5bf0cfe52bc23587512b46581472a94e5078a14c42d046c388c245d4a3a44638c161e04272886c8543189c3f442558776118a0a3c14715862b046ef8ace828f1f0412a83df028e2ab46ef8aaa828f1b0c35486cb0cfe1e0c12a83db0f820a8415e8e310e5650fc0a3800b11de1c9421891d685430f94150482d9cea189c2ae87810bde1394415c13100c510c63eb817b08620902412c40500f1208e15e83bb0c6a3bcca64473f8fb21f5c352873e90271db446346a58c5a002a12ac7c100761aa4365825506db376c457888b0f3a0db212ac67f0f0600ec3d187a90ea21d4ca57904f04aa06dc73a83970d4a204ca7d82e5a8ea0b940f24813836e2bc4a3a82e506ea3cf2352c7830cfe1e8c3a894af0d621ba435248118cfe1e0c22482930d6a200e09785ee8ffb21f43fd47e98c161a1439f92df027d1cfe3ec87d7001604dc26084e50e7e4b2a365c7c10d961fa46ef8adc8ff322341b647e99bbe280c52e47c5910e1f1401547dd8eda1f723f2c55508ca3f2a3eec03f1126) (ReplayFast.packedGroup 6 0x14b201fd4550b2d00ce3ce888b15d62a5430d8c6c8037544c00d922b0f12173466882f7006609143d3949c80672bcc8bf8af4803748ac01982f7272600fc04e8b65003500fe59395231c3500ce17b853f00662224a6840338022005c38b867d0066006c01f804b19ea0852036c6dd078e2672025ccdd152900fe39687a720562c0ca938a9e8067182c15b83bb29b218943dd8c15178251fc3c98c1d1c3e005427884c08037091457a40178022042400b8033041620cc0e0801b007e013419781110f52100c0a7804b0e9100fe00d80330656082a00dc033038220cc10580110212005c01f804d065e04443d48749020e0134088866902ba070421e84a5013a0d9c00d888b0aaa012c0a7883711161ea417e821b05fa3a1c155888b065a072c85b81fa80970af402685bb07760c8c03683b51cf618bc2c5859b01ca0c3ca1f86d705e900fe01981c11066082c008801702120d940f9803f108a012c7ee8110809720cc3fc8353115e21140f983530f465704059403f806607cc1b28353038220cc0088109002e006c44588af1066082c3d187a9022209540598761029d00ce0088109002e10f401f832100962b0c7cf8b57009a1dbc2db8a3d01ca00cc6bb805b01ee2e2c15d404b807e012c008801702120d140738f9f0a3e0134533803b0f5204fc6ed8a58827f006c44586db0645039e195803e819b05e4138409b8aba189c2cd404d809a026c3ec83c4816712440e6409b809a1944612404d8d0a0132036c32300da10241e2406d8646102c204800b0b16150c24680e50a6a0f4c208404d8922347482b943f078a2de2025cacf248e00fe21e878c803720b43c5809a802f09dc17b801b007e082c4228ddb007e059400d82f7021207043d481110d0a1e8c105884507be303c30580170806053c02583cd06563bcc11183430275005e0e087b10f5e082c3e58843123a2114841861907be303c3d487a3020e042400b81f3009a1fc4215814b2466065200bc60b0212044434281c10416004404e82b30446088414a86b51a3a081437082510976005c332404d83821ec43d7820b0f96210c48e884507be303c30582c721061ea408886850f46057410b8011094a027402682950566012c0a181450eb603346d3842b029a16ac0ca404d83e621141ef8217009a1604823404d921e154c0a4876d0722013423286950aee1a643378873016a076201fc03f15de01c457f403f807e08cc567403f807e2c149718b60807f10f4a7b8e41007d012e5c5829300c221b201fc76716c1006e17b80b302ca006c036814f02ba041c0e0820b0212004404e8d5f0d96039c2018d5f0d9604443348485042e357c365811103ce129434e8e8728a622f40f982bd007e0f9c14790fd02960e7c10e403f8102357c09f88b307b64bbc42189410cd2182c252852b03fe012c0a2803f1716018c3fd854709ca145c14a845903f606c434d413f908620bc2bf813e843b13fc3fe41ff90ce210c405876d08ca2e920f3c081115a42dc60b8843108e1a74a29857f0cbe04fe1d0881280db006c059813f0415006e059816503820bdc08480110f461ea43d787b102221a1436592df1cea186c44581070382082c252832d181e31cc036884307b60d9449688f9057a208c0a7843d04460a540ea833703fe087400d81ed01f2176a059c25f03ce098c143826303ce0a14059427989ca145a131c263027f042409f888b056e0bdc45783db07ca4bbc7778e751045079e0598aef051a2bac13181e70211098e059826304f20a14143d3b715fd0a1637f8e4116c20cec53e4279851a2bba131c0b30f52042409f888b04c62bfc58d861b0d0a060c4518c4507b60f944118a9a84c702cc3d48109027e222c15b8263189a060c73a868525de2c041ed827884c72e2c1dd82b716c20c841a382f5018a167c1ed863483cf357c09fc3bb0c161eec09f94c90e8204c47ca413f87760adc30587bb29921e2c098813f28fe3b84314800a82130044084828503ce0a1a123c55d16f1079e0f38247087a2012123c03b048e1e241319001159a2b3c01d85cd22fe0f6c0a0812316c1098e3c482dd04c61e9c01d8ddb0b9a45fc1ed814122390b7601d8ab91bb64e4c24887a3157200ec3c4854f0c322de4612943f019e1a9c68e8345172e2a82160ce4115fd0a16142827784ee20ca142c2f702120a1410582a180ee1d22142c2f7021202cc14286ff048f2b241238e4c850b0274a538231aa9a0d147f34109821220cc0f3c09d0a3e2cf4592898b10650426084843d07f62014105828503f1051e00e82dc821300440a385bb013a0adc1dd810901ce079c3ad805306d631343dd82310c920a8491c963e854350fc1af41e78022051c084832f27260a840f381f922fe0f6c191836483cf079c58e826380760b020f3c03b22fe22241ed91d90646089c64a952282130eec15b82e50836079c49982f30d160424868858b201e4dcca1f41e785ca106c1dd82b70cc6098c330860f0f0217cc0f342a187760adc00881470b7602740e08acf05421d6c62687bb05ca192411880e7287e48e4550835f9c62166c228868e85432c7c598866b159e07040a38011013a0a8407387e327262ca491c8aa1064610242058e1719f60f1400584d708f2150c29a4323856e1df2150c011028e0b9421e82a085cb0eec15b8c4d0f761924118943f16f1)) (q (ReplayFast.packedGroup 6 0x3dd4115848b040a0324138c6b5174d012600c804904e216cc13b81c315ba4e6c52e42778b522bfc9cd8a6084e3012402b827084e7189c2ae859c84e300141384049803201242d485b314fa29e40e1d0d10e3615948df88cc80932a042168a54803301240ae814f027600640f9810722e6088a00cc0490276057413981c30326053c00c8106809309dc024827995de4e6c52f41d98bd613b40c54049800a09cc024834102e6076413c4049800a0764256939100921b1c5234049800a003413b81d9095a09cc9c880490eca0a142d281730922348404d4285800a09e62568270809300340029391154a4f14153914b0aa215543138b7900922b9a13bc00503b212b49c88a7b0d8e28da123c627048d076613981c302e600140e1939103ce0762139c00511ce09cc10581bf020e053c0ae813b07460ce405d8d49044509ce00282c31f3e09c69c8886e801b0014006426f80da30da025c04b15dd098e144810684bf3f7442241a586ae0694062812084af1574851425598fa297a128c315294d0916559817a846719fc1ec84eb0c8d08761418a151aed086e559844a842b15742d681fe842313b425c41ff89e617bc09b800a83f72fcc25c41ed95ea16cc57141e7a3ea020a002c8df0009026644582fd0846186c23d8c0f04e6026447541dd8a0e13ba0edc1cf05b107663818870838b0adc127874283733e6c0c941b79a96064a0d8c67f0faa04b43a98a1712361bb422694af0d86435a002c8c5000906363e19248830707b4924415f8ec620ca0a6c6cf0d69052e249800a8293571455a8a8310f62f4c1379222827f262452c40ef80764d2c6444059955a319c575404b9252297a024c5b30e0901169208a80807f0274a48401b880a21ba00bc5af15fd001646d8004802304dc31685ee800b02740088017000a011410588330382006c036832f00921e0c33f814d056600fc71891d7287e1caca19813e809301b408880530f5200ce02c8222803701140e08833003604443d4836506a6082c00b836d008a0d941a980328037001400b8011003603bc0244045800a005c008809d112a0114025806d029235c433f814d0296060c7cf803b1c4e2ad404c8a82829b01b40a68e0b287e07743ed91748293004400b8005009601b4022809d02be052c0a4818399ee2b520a4cf9f029101b62dd871712ba0324036415f800a012c0228011002e027415a806d029a048c07381499c4e05220a6c81900b61e4c236917482931e2401d95c52aa5012e0228005002e004404e804b01de05240a595d3095a00ec3fc863f16ca08420a5cc431679052600b8045009602741b086e9028b1454a5340ef8cfe1e0c2dd8feb0e2e124429c87d7203e257404d846d09de4142025c045000a005c008804919a256f43c48976809316ec7f58717092219f43718801188e50fc024807d0b1603bc3ca8c011cea069c1aa4045800a005c00880450f0619fc0258183007e475c09f82e927f238c439587ea827f1e743c185bb027e0e5c7568e750c2a50fc1a7413f8cfe4b241df846d0fe617cc9c24109a8b62a82022c017008a042400b80050022011415e806d013a04fc0a1cb65098504fe04e867a81ef15743138e31096e1672036c71709223424a3a40458a2a006c04e80e700da006c9c9809d16ca2c9ca91804480db006c9c98b3128aa01164448bd28037004400285bb002e1c5c29c895d08da0b149648717092219f46e38d96800b005c00882f7000a03dc00d804500da04fc10588330382211408887f907be309a09fc011002e001400d80f7008a3e7c036867f0f060c84091881900be184c2a3846d22ea145c8a884e30ca60c742f2955c808b0bdc022820b054220ca022cf9f008a0bdc091859910321e4c236837f0a3e4aec26883450d4d011638b867d1f3e048ca6c881900be2e2200dc0f7002e006c3c1867f0306020c7cf8265029d006e00282f7002e004409f8833038205940fc807700361f8c08885ed008904fe07b8005002e04267cf82bd06420eec17a82f30246031433181e10cc2119c09e862481ef001417b80170022065c1058833038203dc422810900da4f5408841099066082c42283df03820bdc2f040f7832e05940e08833002e03dc3ce804b0bda044207bc19702ca20cc00282f7002e004403b801b0fc6357c0fc80459112011200dc1651abe006a036c06d0cfe1e0c38b899d203e11b4234905108ee13ba036c60b0f0603cc36e867f0e2e267480f924508d241440af80c9174e1ad42f184711a11011600d860b2b1e554c30c83db03b6313436e83bd2592151c236851709c213740c581b9038a3c7a00dc6f700d9001628a82f7003620cc0e0816506ca01148bf81f9181e005c3c18011013a182c36e80f3000a0aca079c54708da09e2022c3651066005c0228365006707042f08832803748ac01987f90832334400b801b0cfe1e0c008809d0b9a171c3d186190ea21d4c07985e70e2e407c74a844712fe01fc27740f38cfe1e0c3a987510c161b7427284eb04ae001403188111e3e057c0ac9575036e063480f80f3098a131c362403380360274025803301cf2cbc059cb65167900fe33f878325be1d4c73a8f1f078e0e5a019c01b00960274019863b159d00ce00d80170f3a012c17b809d0066128401f404b802e19fc3c1818300221c5c4ce901f08da11a496482c513c6) (q (ReplayFast.packedGroup 6 0x342fc43cd801a25ba1e5c0051b610f1e0068c8c8783003485b43bf800a277a1dec00d11b90eee00289c88757001421243a9800a10821cfc005253d0e5e0028e7e85b7001416d4391800a196a1c0c00d0b990dfe006873a86eb00346ce4371801a554a1b6c00d1bed0dae002922886d3001499e4361800a43621afc0051cb10d1e006838086870034a9a433d800a0dc2039c00500e50cee006958e867300147a54337800a4ff2195c00527210ca6002832886470034a20431d800a557a187c005285d0c2600294cc85c7003417142ff801a537a136c00d04d90ba60068c6082ef00340bb42e5801a32f2170c00d182d0b760068b7a85b3003481742d7801a15ea16ac00d0b8d0b4e0068e8485a3003471c42cf800a332a166c00d17a50b2e0068c728577003445642ad801a22ba112c00504490aae0028aa4837f00140df42a1800a2b4a149c00515150a3e0028a50851b001457c4287800a2cea142c005165909e60028b4284cb001457341f7800a2c220f5c00d06d1076e00287a083af001459141d5800a1e5a0e7c00d113105d6006873682db00145374147800a2af2086c777093d0366002892914dd02f613a884e816b008c068409187ca1652022c70322b9010e34287c30ea61c6c2a68817101e4892014c4ed0eb100660029391003200a4083804306520704002800d037e057403785fb1b51010e00c843d008a02444698005095a00a40838019038205740a79391008620ca048c0050052041c0df8019038202440a74043800a06fc3b5945900850116002800d0052041c0df801903821dac0ae9391008a34840374045803210f402240918d0e082a027c00d02d901160028029020e00640e0815d029e4e44002800d106606fc3b5821701225164021804f06a607cc153817713e60112027c00d1ff21cec4054045801a219c163851d1d89010e002800d037e1dacacc889b108a0e3400281bf0086088c6aa81f8805309e4002801900524e4421e94368087184435a8ead047a152ca19402991a6001401480192722015c0218b25087a3102021c0290032010c5b08b3d03d629aa021c005021900de21e94a680532a340028019150e2a045458029095a00dc2db85a9146e29f44cc8db114e900de0028f09151500a6540801916c22a1a00ec01d006d006600c8045004309940a7401d8ada1a0a00cc0050042011400e810702ba053c9c880190ade00a200cc005003201140838111029e4e447108222805335341114021800a011400c8111020e4e4400e80c9029e00a40068005022200840ae856b037e2f74167889e8043001415582ad02ba15bc0df87770d2600841d582d68053053c0888669283e0754111401d800a01140838019022219a40ae814f272200a40c981350dde010c467801d095a0b542a885530aaa0594313930702760cf4111401d800a04443778669037e085c3f7832f1066013c2ac8557003a2f7c0e7886b016a075c0ed8603101902d61d59562803b00143f78217037e20cc02785550aa6059431385570ab2154405d813b06123f340f989d7017602f43bb87751016007448a81f7145e0bfc0ba80d8809f1bbc3348d3b10361a542bb86030eee02d42c28bdf039e013a021c6ef0cd2010c165869a8087057441a85770dde0b4c168914c8053233c0028019008a04440ae814f020e4e441978043064212b401481470aa2154c2aa81650b76189c55b809b04e63f34244848d027603ac005833920a60ffc1054277801a20da014c1110192001416582ad055619a40ae81bf0d3609dc014802084ef001441a82cd124e06fa021c04500320444083815d008603263788222808700141978111020e4e4402180c883b715640108572819300140a781bf019200140df86691d4a053c06b821711ce0d8c0a385590aae20340ed886a828f00346b340d7801a0242064c7770752075c8244043800a041c9c8814f1066010c002814f11ce082c15381f3037e38a42fb85fb0c4e095c02440298eee00a2021c00d02ca154c419832f022219a4817847b01920e042a98217054e0aac15688770086162422f90a901ad03260068a1e809f013c3f0894310d214f422e847d095501164678044810b04c473784828093157431385bb0a9a19942f788e71869011600c92a7000a4e440228057294d011600c8005008a2a3454588e71f3e26e200cc8cf009205740a78019010a070c09a80c9095a070c06481f3000a041c9c881c30326088c0ea8fd90e120014336866f037e0a9c14981d51ad21dd40a340c9800a00342df81bf01ca3cec1398d650bf6367c10540858092053c0838085019200140f981bf0446239c6e882b081930014024815d02ca02142d381930e3606fc00c82870d0a1f0c13b8fe1243e122c65880c91b121f22042c04902ba05940a78287050a0a3425681f3054e088c0028135032605742a98107037e1c24170828f0cde19b4149808500390a4e3bb8d68851f00140c981070e1205742a981bf272234ec6b9889704c50a363e188e7000a00340df820b16f6367c3ad85fb04e10a16143804902ca20cc0a78107050a088c00281f3037e239c6e8820a84cb088c4738264850f01240298287029d0a262658222850f239c1058005001a2dec0df4049809209e613c8a7a850b1f0c342827718223dd2138c2750892126c0648d1d04e109de3e186850e36) (ReplayFast.packedGroup 6 0x6fc0a788e70307082c8c7815c828f04ec0b9903c8057239c0158279151a2b54002808da31e2bea015c8e706120234541802b14ed03e637d8a34816b0a34476828e811b239c002808d050a2bc48c78aca811b239c19e8309000a239c23189b90df6463c52d40478bf60dd2006c07d0c662adc076844e800b0064006867d0e26051c0a78833000a092c4738195016a0594105813b00fa18b409b879f03e60af419b83b508e242f402387b5041100160a38005004704ec0df814f108a0e64154830919b20572002c147029e00140b481bf108a0aa441980f902ba206c473820b07be32ec841808d1bb500160a3814f108a00640068309000a008c2fb80d591ce0eaa046cc3b0a42346a011c00d237e051c41980190e2619f4046813b01aa07cc90f800b00321c4c33e8545193618a40b2916b03e61b8401186df040a130424a812f04b607945ed408d828e00348df814f10660064389867d003a011c046800b243e07cc06ac1830b2102360df816100a6345a002d1bf037e21141cc88330e2619f435d86910fde3fac0b292e703e60fac823859101aa239c1058381000a0b5c87e808c828f00640068147032a0064125838a841304dc31687130cfa0044260845317ca2fb4068c77b008502d60ca824b0e2646fc0688047016a18343da879906b2082400540478e261ad46648046816b03448df824b0e2619f4129800b08ca02d42f785eb0262556a129c7130c520b72068d1bf0e2619f42a6825304ba0342129c569074103462a691bf0e2619f402084cf17ca119412d80630262034415185ee832b239c12587130cfa065403d862d026e094c0238011097218342574253834204dc316807d0e2615342e485750d8a199416287990c121ed485e840b04a60abc27884b924d61ad20cac713237e06541ac800b07420e3c30687b50f32082614c820887432f1c35a438fa37e19f4389800b04960b7405ac0b50e2619f43cc89ad0d410d6612587130cfa01fc2a28629008e0b7412ec25b0f69094e12e8252808f19f435a8047040a39da16ec67d0bde17ac09884ae832b15342e4857503290a8e31484f0832b19f42b4819484971c4c33e86270aba326c31e8195026e0044284860d0f861dec15141958e2619f41938730828f051c915814700320034389867d0612091c00e8ae914a627345384147801a051c0ca835914f9065600c87130cfa0c24123801d0b7221ba0a3c30911ce092c16e82a103ee051c18e838f2106376c1e382a9244610a4290891d032a36b4147419581f206541d0828c85bb092c00688e700320c2416e438b8612128216ec01b0e261534132cef110de0ac41ef92231bb60a2c3d191e71a2d092e125800c803b15742df801c84af09941468beb02d9092e00c867d0e26126c2ae82470b4a05cc00ec8011a4a09ca006c019001a00740df814f106604440ae88e70416095c0b28553049607cc16e8337857a19fc3bd8085062245541da800b217a4e143da86b50021095e00e81bf11ce082c419814f001a00641c582dc82e311b423492cf22ce10b40989555027103de37e86711f821614066401d803a2cbc4738ad50612115200ec01d14f648dc00e8293150629ec00680190612189c4738a77071648f424188ed14f228dc12b8cdb1de9007618488e7003a12ec1e7401d91ce00643488309003a2bc407b90f515bd03de56582850c4e05c4524825701222a7200ec4c311ce0074146833701ee43d413240f78c4e05c41478257077e0db4155401d8aba189c26188e7001a006418480f7003a120c4378ae102e64c1c2e5401d8612006400688e7098603dc4dc886f02e21bec52d8a350c4e095c00e87b31dea0f9452b401d803a2a7a07bcac3269611742dd8ef507ca03dc54a44c391ce003400c838b09860f3e1e78b008987006400688e707160c2425dc42708c612ae4dc897b0df62982250c2c310dd0e2e3bd80850cfe189c2ae85ef097218343da84ed054608d416287a307160f6c77a833c893f25ec580423384661ed2242c173093511762428ad6801b0c240068b2f1066239c22e400d801a053c088815d108a239c1e6447b8bee11ea1e6c1bf0732082c06b8f4d07be376c027842905ae1efc281400d801a0f34202849b861221ba1e6c00d0032153439088e7079a109e146897b03ed0f36a58801906123bc443785a505860ac41ef90831bb6109c30c87a305161b1493f41498df605b2006c8e7067a239c0068a8314ee0c24015c98914a9003647394b10aba189c2be8309001a529c09f8149164e2b2cae283cd0055003647394b10aba189c3f783090e66529c09f81491596013c006414982921bec52b8a5f260e05c451a402b809e00aa242c6f9137111ee2ae862702c217ac2c184ed0b4603b423d80ea89071be48fc447d8df61be452e447b8f8e55d2238c13711860054284446584b2278c7f744639586262452f445f965e117656a8455931229c209fcaa9027e2ad2228c75b039d03367bf8dcd019a344a226c5f7039d111e6d5813a88632024332442d87ee3632215c61f19410b7602982dc8293347c35e8590801b00340a44425801a27ca210c00d1a41106e0068c3c800b001440a4417800a1c8a007c005001d087e006821e87e300341f84411801a395a204c0052cb10ffe00286cc8217003408543fb801a34021ebc0050e6900ae006802a87a7))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec43d786bf181e026447585a702d239240c940bf80ae079c0098019010600140e0814f061205c40ae81bf1066085c05f81f307e20aec30e861f052502fe41980bf019905c602b83091066001404180190026079c05f81c1029e085c0df815d019a07cc07bc2a702ee05e416340cd837e05742fd855504de04ec0b98ce2817f19f40df87170b761244617853910021b8c3d1846d287e4b3c77d8eba80d710840ae4021a8b20572009c00500ae20cc0e0814f002607e4035816502ba0b8405f8057106600840c9806b02ca00140e082e104461c3c009807703ce0d9c0fc81bf0e4e108c699862322fe23ac13687f48043015c0ae806b02ca020c00c80051066004c0f381c1029e03dc3118621004207cc1f880cc80431c5c33e82bd07ee04940208021040e23f47ae402182e20fdc15e87170cfa17c40108ed70d6103de02b80051066004c33981f8817f34cc31180be819b085c14981be817f085c14c81be80d7020c02b80051066004c0f381f9037e1c9c0e0814f0afa091c0c982230e1e01ac1f88d3322fe0fcc28d888680d715f41b38217037e108c0ae8d3322fe05e403540138032020c0f38269259e004c18880bd096608cc1c4401384d24b3c3c38f910f6a06a40988167017e004a041c00500ae20cc0e0811101ee05942f68057000a0704419815d01ee0934422816502220ca40668193010605940c981c109021bd43d4822304d203b471781f284d3182433f878509ca0c4418940cd8612015c0a78005038220cc0ae80f7049a0594088842304d207e415180a305c20332151c1110ce20a9c1a3426980ae0c240a78005038220cc0ae80f7049a21140b2855302221ea419482170446028c05080ed03e60a9c0fa83f1082219d451780f3887e1b22076d2cf01da08d421640a18c1203ca009cc8721ce004c050947f002103ce3c280f2849b059410b81bf048307940a3c2e1096103de02b815d106600140e081110652053c0f382230482064c07b826902ba06fc0f98999028d03de1b380570846090c07b81f88487189c33f80df00c2191c3c384ed09d612cc1264241800a015c0e081110146088c0f3836702ba20cc3d48329029e06fc21185bb048209a40f982430e4e07e415d8ef504d6187c3db88ea8487015c00283290cfe0fdc718943f11de3ab49c291d7076617ca120c367000a015c0e081bf0846090439381f904d6503c066424181be09041e886468483157406f83b10481037e2ae86270f6a037c1214269837e20cc10b82690c3a187c14cc425052705e44334269883620ca0f3c057000a0c24159408396c607e2032c3db0559015e46980650526015c0328005050e0c24132406583ce01940028269150e29f4041870d0db109a602b81e684ab0fbc21541e780ca05860028196824b0d440d58c130b0e17d40cd92cf040a182432986b502490196002816100ca12b402b81e7151a266413783cb14e90196032825504d101960028161003206ac032830904a101962df867d00c909a60028269000a058400c867d061206ac2df886f03da019686887171fd6124403285390c0e4d4c251846d06d20b3c1aa425586120a644488254853331f451a4269949a224457a426598fa05b2033c71700ce3fac24885c30a761f7c3228e6a8367124438b8d0905de06ca12ec7170e3105860be816100ae2a0a0b0c25d02c2099453e86f30db1099612e86eb000a0dac0be84ad0642079c6b280e51e76162c55985dd1f8a414c41e84bf10c9097602b817c84b710149ed42538aba189c983424d87620f64756818a82f30b941bf80d7101501ae0bc8935128e01ac1fa417d82c20c240a14161800a0c24594817d150d004600881610015090602e8787069d079631183ef194106d6654800e81bf157406f417d80ae389a076c82b22cd0236a6794a6811747d4292814e80430e0c4fd92cf026e121c09c4005800a008400288e71f3d011e1ce86012bb900ae3bd87c7102d00164678004804726240b6401da9da587200dc4891dc9001600c8309000a209c01d82f706a60cbc0df814f1066174c07688e704160d8c00d804702b9006e389867d042e06fc34887ef049609cc00e88450b4a04ec1ef815d0176035c68b857700a6140412687330ef1001600288e7003609e4546808d15a9006e47380050056239c00d8023000a109c184808b0bf621bc2d483d681172bac2e08ac2805706fc0be814e8037008c01580050032239c00d808b048201040da82bd0e261b3c33e854d0522133c205906a8117006c473802b00460064002808b036b06d40df8183029d06d6184840523c9022e389867d0a9a17240f88575052203842058e6d18b9006e01188e70116001418481b50c82079400d817c83cb0c7460781f6836b008c473808b0a9a008c00c802b0e2600143208417061209940bec17d0415022e915883280470064015871311ce0794319808b0046274c12082c500120a940da81f304a606fa004c40b0011094e105813b207205720dac01900560794045871302321212011c019005607940458713023205cc184886f004504662a685bb09224caa045c63300f61c4c33e81c30b7e0684071833f0b42022c79d81b5023249245d781630861079600c871304d219f48df800b09462f1c7f58d57135a0064389867d03ca1e3c2378fc883cb00640cac7130bb2205a015c0050056) (ReplayFast.packedGroup 6 0x8c47382b50a9a1c6c09985c9069a0a44367807b03424afc0708e710236199406085f7091615d47f0876507f50416082802a811b1c6c08c40698a5e47aa015c3c928e5008e015802300d20a12011c02b1082008c04640e7800a044c3e8405783da039a011c02302d2210402781430056195c59440238056065c01588410046015c0a1810882e3202c47d4151800a0d2c0e8815082d3234c01140e797aa2bd202bc6430009013e51a8a5f11da296a015c8cf0047027401580570542008c142402b8056015c0278abf15aa0e4c6d98afa809f00ac4208057009e2ad4565839304322bc2027c02b1082015c073804f13123af452f413f8b1630b2073d1071371013e4208057027d00ae420802b01ce00ac420804f02862ca2077caf10b6e2922027c02b087626e2015c84100ae00ac59795d115f624c456a8253147100ae02b802b009e2b2c5788a9d01de4bac58040ef80ae013c5658ab507262bc40158cd11082189c602842921ea21bc2fb818f15be169491d404f80ae013c0b484ab01dd05a60158057007e022c3d18380811700143bd867f08921d44230883f0d6a07848ba86b30e4252ba027c0570056334401d857d01160e047bf82d7291a1efc734804e8117015c0158cd1007e00ec33f877b0c4e15742be838105aa0b5c3d187bf08921d4c3a8888709ca13ac0b4800b25b208bc3da880300c500ae02b802b15962bc424f8253011500ae0b8802b02ef1014a39402b93721bec02b803f007600ac52d8a592886376a015c0050a9a1c8433f877b014241d40b786b308d2018c0f094db0d6a08042af800b101e00aa0b8c057007e00ec4dc86fb0166296c52c944307be3bd202bc057050a239c034c069050d05ae00280a1120e26049ef84fd0c1a055c0f082808167157433f808680af210402b8b2f11ce02ca0b0c00503560d5c2df811e80af239c02b81968123182402f8090829f053c2768414829f001402e834b06e20f6c23992fd0e8904be00284ed0969024633f809109ca01447c8960480a301f431480510981049600280911301015e0028841007e26e437488e7299e10d402b800506963b2407b405790de015c3798512822b1b4453540ff88fa2b7c3888a6681ef0014a1f80f3069616ec55b8041138e4f64234859b0c9a1332079c00525ee30da06bc0050aba0d2c12993b10d110266276812e8123018433f8f9109ca497a043ce0b0009013e02787c480af00145788f610b6e00c4524404984a6015c024860d1cdd015e2ae85bb156e026c13987c7091a1224aba80ea803300142ae85bb156e4f6404d40138592001602b8013029e100c02b81bf00260d8c002883304c201ba002c01300ae082c0df80191156001417b815d0382053c0b28217078e0b841e0829281031ad4008401980ae004c105814f037e020435d8309010e07cc00c86910121021e0028057038206fc009820b029e006411182950132211465d83db010d026600280570382004c0ce820a810f004c0d1808080af004c7cf8087000a2a1c02b870d14a9021e0028087050e026405fc70d02d9021e0098f9f000a065c05f80d7010e03cc04c870b15d22b5c8c7806e81e7021c06b80bf0102004c7cf8019061231f45388a5f00ce23b451a408781ae021c05f80131f3e006434880810d760c2407b80f3013103de06b8081010e02fc00c8feb0f4602643868a5707ca0db206bc0131f3e006404080050612035c59e912510de019c0f640f38e16024454940d79156021c05f83a300263e7c00c869101021aec002830928aa07f45504087810e004c7cf8160810f021c0098f9f0032020400280990e1a0c5452f825d112228d2043c0d7017e001404340d780263e7c0028197013202040028247062902fe0098005159e02643868a5a8133004c40240818026020403786eb0132060c0df4087a31e2bd2040c00500260cbc04c81c1022220cc3d480870132053c0098403013220cc00281110652004c0a7832f02ba0f3442280bf013206fc009820b022200140e0883302ca1ea40a78217065e05e41e0808105c2219a05fc2bd02ba06fc00983630416053c002821f0d06463c39385f70c4e157405f80cd89da17aa05fc67f0c4e037c10a818b2486077c7c0409980263e7c0be408b91da2922043c3650559015e18494a68027234c0098057010e006402b80bf02ca0bdc002808b002612b418482b3024a02640ae40bf8116004c2568057003209bc043408b91a6015c0098087065e001402b88330032044400984ad038206fc18481ab0116059415985ed0bea0e3496782690e4e3b02045c005002612b402b8309011502ee24a86528117266415940878116088a041c3b11db9013675780f28027234c02b814f037e0014184883300260bdc1a9832f010609bc111813b010e057405d804d0e4e0ba41c6945907ee0af409d82470aba189c0c98173200e00f409b80ff019e0452026c243009a0332043c05700260cbc17b8353010609bc09d8223000a07040a78217037e108c422815d01ae02ec673841f0bf6180c3b982471016064c0b9891f007a05ac04340838026001402b81c1029e06fc083876b044610f442b4013800a015c41981c1029e085c0df80830032004c0f380bf02ca186c0ae809903e603dc15d409980ae20cc0028309038246240fc861b0ab60d9c0a7842305fa0af41fb83a90f46)) (q (ReplayFast.packedGroup 6 0x11c7c58071067203dc0b94001800a02ec0118001006205e40c08ddf039729741998a9283030a6c52f409f800a241c03181e305e620f486e8181013e18bc1e29109052e110c1338f910a2105e63f38aa080e700140d5816f1d9219fc2df81a50b8a3e44a5f400181760004143816d0e1a03cc0394001800a007c02e82b5013a02ec01183210002086c1378121062a096a090c5410e2e123c23685bc8207182431484dd0981000605d80f300022cbc585810315f5000605d812100e200043b740918a8e0244304833b0c3222d2000c0bb003e048402e80f302f2537400093eb012234fc2d489870076072c0f3c2550961048607980bb1652482c57a41038876390202ec005056a260402e921480e310ec880401f800a02ec011843d003e06140ea83c91689011e526834914d5007e00280bb008e00c441280050176011c01880f51e76008c0c7832100e2007c0d5809d0b7e437408181610242171407181e7000a002c71a89ad16a20bc422141e781ea01fc24c840708ee2e4c50b835507fe1132023c0bb087a03cc29b80f3017610f4023807280a3013c27581d108120d840288200808f02ec21e8047168907463eb84eb13d5011e002807100460c8415a821b01e610142a1817901760f542d2851900fe06ac04e803b03ce07444c1804683a316a41734047813a011c86182550962219c577810d03a1079e0c486650bee042c6e1875b009d01c600280bb00460d7c038839101e610d435189a5073d01c6038835e83ab06742918349094d07461cd8dc3008e17fc405411b873e2ba205dc0230176239c5ab40db800a030406d811a83670aac19a828e82fb038c69294e5237e3d0a05dc00502fa008c19082b511ce048c09981b30e26049c76481d11e7602ec2258327064a06840cc81170f32018c060846b12c902ee00287131d920ad43e693f52c3a02ec18c41d1800a1c4c76481330a9a1724148857503420384060811a8367008c473817d03a2048c0bf81a31082147c01d81d50365077e00282b527ea18a4275831725e6056a0eac00502660ad4190871b0b9215a414886cf0896068407083db02360304245881d0dbd074600288e7056a05f40118321024601667e182831aee4fd47388205287e03945ff805883671c0c9ed41a7800a0ad4122417d8046239c5ab88e700460c84091800d02fe068c00280230362048c190817d136e52ec37480ff0df63b24aeb8be514b6296452f8063018a069c08b865303061d6c65541b194ce0d14565417fa57616a43b382b0801b001415a821d0506050407285bf2a0e0bcc1e2841d02fe55042ce85a1018a0c3c00684bd059e19720d1c2a1068a05b20cec28f069205b20c7c2ab066605b20c6c4052975062631486a4830b29c41a48a5282b712e42f5815b1e4d060e3908eaa82fb2104b064119800a591c1f6408d83860232015c7a306d9008e04e802b0046099414340238056095c01580230e360a344bd81f703860462022c7b91c3500ae015884104a2011401580230e2605f4a39416382c6073a0bec00527ae19f42d28405287e26d440040cd800a183490a81a5107a118432580cc82d300142ae86270e5e26d40b484610b4613b40fd4169800a15744da85bf0135059e0f6875f0a1505460d88004825f29c43888ae8821f1c4c09382591c6e0632034c00506960ad436786b517f2563470c85ef0c5a01a2082c00506960ad418d8bf90b4610047c640458056011203dc00508c213b409783c30309016600281411aee081461680c12a01013e002834b056a05a413a821a805701640cb8005004601ec0278067005501f6002806f0e2e19f43ea816f1d2a1bb436f8e37091e122c2bc404f80b2065c002804f004601ec38b867d020a01642488feb188e149c03e93f50a6606cc780846128ea3b2412785c30fa6043c269404f80b2065c002802300f61c5c33e810509223fac37187d926a6013c207910319a64344127404f804601ec02c8105108209748538c7d009d030e00287170cfa054435a820503c21bb477680c282a308840024105800a01ec011805902ce04140a8819682cf00140b38059004605f4082800503aa1c5c33e836909f22604667819709221c649b8417d800a059c011807b0e2e1e1c3c2840f242a00aa0bdc005069605360a68e0e82cf00140118167005505a6002834b056a09d455983ed0e8a56340bd8e19040a00d600586b5006a06241084167800a008c01882b5026601ec084c0050e2e267483f86b280f7016421e915c80b3233c00280230056239c011805903861d6ca3988410562381c0bc4059800a008c015802311ce04242a6871b0386016403d8127800a19f4aeb407b99a200eca3982b109d205e48ae8f8f09f60a2c69c8ef480b300142e480230386239c02181090a9a1c6c02c867d17ca3fc42ba806303c205a403d85f728e621041588c0702f101ee00281a70182199403d829d102e46fc06d812702360bac0b3407b80fe01ec2e841698d8a18b431491bf10ea002a02cc84102d201641b741698f6a51cc01182b109d205a433281a1237e205c1458f8f02f344a455641698c5a46fc40b828b1f1e09ea0b1c3970bf6540a084c00500460424015412b8f6a18b40954059872e17ec02c8afa8287001438d822b040a1a141488fe1091600d415a86b50c5a1ae402185ef015e058c7374109800a) (q (ReplayFast.packedGroup 6 0x1213acdf5000907a60f4800484df2134002426da5e20012133c4f90009099613f800484bb2604002425b9256001212bc4fd00090956ad68004805b00b4002425188ce0012126c62b000909162e28004847f2e1c002416f82de0012119c40f000908c61f68004845f3784002422d97fa0012115d0dd00090886a6d800481830304002421d88c200120a0c141000908669eb8004842b3e540024211879200120ccc199000907f6870800483f74afc00241f79eda00120f6c0130759078ea0a800483c32f0400241cba3e600120ded159000906ee9ef8004835b241c002419fa42a00120cad3b10009063e6bb8004831b472400241819a9e00120bed1e1000905e68e5800482ef3b2400241739c1e00120b3cda30009058e1a5800482ab0ad4002414d85e6001209fc2ed000904be17c800482530bec002411f85ea001207fc2b7000903761db800481b30ee400240c5875e001203cc1e30009016e0f0800480770d34002403186ae0012011c005001a0004011803b0346016c3898031084e070c79d93d70189016e04e803b02da00341508989050900ee00688410076016c097851f294d016e002803b0002008c79d800d00b61ba407f803116ae4f5c0628176803f01e43da86b512ca007c418823e80b700040118841001a016c0188144818b0014389867d056e326c2df8659067e50fc0be847501821f3c4d681550f320652018c0050e2619f415b834d1076334c3c7803107b9016e420800d028a001401d8001056e008c1a6859910761e3c0c6805b043a35dc7e1800924ea06f41ed8f03059a548478981ac80f300143bd8799077204c406282b9215d01d6002834d029900ee4208023001a00042e4854d00ea117c00080230b92153401d8075800a00bc390867d024e15d45f291c900c6031415c807506ba1bb43e18bc080e300140178721056e19fc0b7820d02022f940c18f6d0f8e018c09480dc807700bc038800d01b201e406191410a9a1c8401d82d7059a1e8c080944312ce1bec593803b065a51643b483bc820300143bd867f22aa05bc43140d9a2820f94a9186fb14ad030e52f86fb15e101e600080231082003401f845f0002008c017800d16ae51cc0388001004600fc03c800d005e2d5ca6e86fb0956297a01fc7210cfa049c01f80bb8f6a007a03cc6270aba378a038c02300020034017804b96ae457201fc0050e422f94aeb91c900c604c406282b9178100be002859917ca20ea011c00d0046075c0d180d880470cac00680230e060514011802f0e063cec01f8b45000a0d342d28405020235dc0728283009500fe002834d0e06000415b803b007e16fc02d8fc301ca0a0c00483db078a16842c18bd10ede3bd45eb8f610f66142a025c2051f1a3ce2011c02300f2003403880bb16ae17ec02540798002011c02f803fa54e003401f8b4480bf00141a682b71aee3f0c0728009027d00fe195817f2921008e0068023007e2d5ca39401f800a0adc00f403f8046000402392a71689008e006803f00f200345ab805f0386008c4dc40bb87f602963ad80430ec9008e01185a92585008e52f870715dd007e042801f004500fe000800d04a605fc01f8047808e001203cc2bf164901c6006805e808f1c6c099804680bf0cac0524047852200c620592be805f2c945748d1915f5008e35a802f002213944aa401f800a021411e8c870d1a47243bf84a8801b001400082b7075e0d5c00695ad109a0bd402f80c1003e01bc4688bfd07fa04f4495819f053e110a00fc0050002027400f816d04f2239c143870d03d2063c620401f800a000447381e900620c543b780050002003447381e900623cec0d5801f06ae1694202811f0046059c02380578bf60fea023ca5f15f62b5c0c090d4804700140718f3b06ae56b402f80731f22173c089401f800a003400083af056e0d5cad682f5109a018417981bb0459003600088e7001a00141ab83af00de2ff41fe892b187e0a7c17d8443018a067c333400d800a239c21e800103d200c402b800d00f216cc0e58b6115b90036577818116c10006011800d0246004c006800100de008c5ab81a31082007c02380bb018601c200fc013004600340008b5703462104037801f017603fc061c08f02c5007e0028023001a01b400f8b570b320ad40d1800100de0c843908be52bae30842ea40bb80460c8400f800d16ae000411885610009007e006800100de008c19581a3003e01b42fd8342803f233c000400d91a600060118321017600040918b57001a007c18a823100b3001415a8058803f05cc006802300022d5c091801f0176011c28f803b04ba05fc95d876f0e1a296c1ef86a7181e030a0b9c00100462aa41a28a58801b008c00080bb008e01c4118802300022d5c09183210019007e002802300022d5c28f81230176007c29480230176000421e817f168901b63b38ac2808f491c567401f83460eec1a284a68003001405d8023064200ec04e801f000206140ce8f8b008e4ec40bc81730cfa0f2403683390dd20dec38681ed0bf6462449d8d3514d202c422c8a7309f907b633e86b5010d01b6002802300023e2c0b9801f079202ec0368315067105ce01180bb0002011c0b981a98de644020b9c00102e60b0c19c417994be0d24520414f800a1ad44c089070352183427e814f29b505ce00280230642007c00093b10176) (ReplayFast.packedGroup 6 0x41a017cedf02c9001e4678006805721141c9821e800f0004088832f10660124017805502ba239c01581650c36001c00080f10e4215344c2810080570004004802f02ba20cc015802d80a65162015c00111ce015402488330cfe1dec8aa806d041e07cc1b281f7005a01c4015875080e30004088822303261bf40f981f50a2a19fc2c194af0d6e0724223943f078a16fc2d080e302965392016c04900aa1dec036867f11ce1c842a68be5015605bc038818d00c6093c0164007800e0aea02ac001001200bc04e815d0bf60352017c0011066044402a816500ea239c02b81f9000e19c4044802f0e510226000815e805f0004024832f00aa01d402b8833000e00bc0448065011706340b38131018e072c03140898a9a1c843c7860908da02ac14585bd1ed6062a03ac00110660cbc42288e704163f3c000884511ce082c05f808b009101560048001009220cc19788e700aa015c00380750d81015600088e70416211405f800111ce082c422804901661fb2024c001011201244738111065e00040b288331abe000419581071066082c00493bd0f7a1efc07381cf00aa0e9c06440e78012003c30085ff101600040b2861b017103260008009001e059408683c710cd012600081111066239c044820b0092015c0fc8165078e0b64064959510cd0326000800902ba0cac064810b0012003c301860510150326004800104164ef408340898002239c1058111020e0cac41980c90446057400780090cd21bc42fd8ea526ee276c0448009074e0152064c0010afa0124473820b0222041c334883300ae039c0fc83e907ce373444380c907a5039e000811100ae1d72024c0010092088c19588e701ce041a024c0010446239c105884500920e1a044c0890fc1039e0ae8001041621141d580010012003c08886f10cd220cc752816526ee276c302880b01ce188c310886681cf0004419832f2105012600080090656239c073820b108a02fc024815d1956301c3ad847a81cf0024000815d0197082c99a8844817f0004419832f035d02d628281f880473f040f9400f8002085a004c1bf0003003c0008009017e0a1a004c00111ce0a8400480b4800300240008f8b00460844a3940018002008c0048211108203bc091886e8003008c00482110002048ca3940018012008c10880011f1651ca000c0010046003c374800901fe058c60986cf03f9030e1e387b88047003c0118149050902be05782748047032c004812328e6003c0618009004616dc07c40cb801e239c07340ab8d02060a054c7d501fe1afc053404b80de06d42b3804a80cf50fc117404b836a103433f80ff06f24544055831f240e032c054400f8012040c147828d0b6e0274025810300120a3c146800f01de019a081c00f001245747c5812301df0004062800902c605f412b81950452304a06cc7130cfa03fc0b986b500b6081410c8d0917b6005c37080d91cf60e1206fc67d0e261f0c0f8907509ea1b7a06ec1730d6a08140fb40bb8cfe03fc12180df01ba08d480b9242815f1ad410681f6810b063407f8167070604c48b7407581fe157403a8d870d0212dc09c80af050204fc2ef947f0f35020e030807902f101d62ae8e3080db19fc0598e31287e1cac00a828b03ba3952033c8ed0541015e05d80dd00ad012e0d98870806f1a1400680ff00960a0c008881f0f6a0744259400f801e0024147828d0b6e00dc0eb405781fe02145a980ba806f05b40ce895e801f003c00480368097031435a823d190e3ab42f489a7096500de1088b44802f04dc38d92a5224e4dcc2458138801f00dc0048001002e003c7c5915c802f00dc1958009002e000400480ff018a08b41fe80c701063ab413c4037806e457400481d5030900de473800902464572011c00901dd005e0919490801b0fe411d825a8013008c0048287017e0024006809d0346529a004c00d0046002450680170dd2019c011800101fe00ec047843d006e09ec12a81a50a1e1abc18a85bd25ce048473d844a806f005c374806700460004047843d04fe1ac42368314802f210400680171c82012a00bc037002e002402b8aea806f210400681450012000403381a5011e00dc3af875b00da01d413f810315e629a49f5834516bd040e8d693531db2002a03ac0370ed6002401182c1131901b6004800d2a99005e0338009001a008c00080ff002e1ba421e80751419005e004800d00462834000806701fe00ec04781a5002e05cc13f86b500b606f41029275029a571c1b98102802f01b47208009001a005a036c009001a008c036819680cf019c01180e680bf0b8c02f4067806e0024420800d00ce05fc5c181b080cf00240118196809701b4a5340378012008c13e400980460034004803700960c5403382248097000407f8009006e045402540378046039c0008023001200dc025411587c6063a073c1a90229017e0b88d46806f017c0734009908200340118009006d012e006804a801307ec2df8023000203fc01d805f031e3f0c072813300123cec2068c2d023a0f1405885a109320d7c08d85b305b507ee011806f001a089201bcb57006d069620581fa8047233c0114005834a0012149c71d000907160e28004851745d40024283893a0012140c689000909fe41d800482670a0c002408f82660012009c013011d032e065800484f7334c0024279872a)))) (q (q (ReplayFast.packedGroup 6 0x24005815d013a044441987a9065e005c006875b0e4e006c0b2801d1abe00041348311076a021200ec00104161d24419401b800e002400087270eb602cc03685fb0755005e00380010012002c194806f020e1dac195806a8027388c422400d91a60032008c0eb023250fc249400d8002002c0888833002e064c37a801103e600340fc8fc1044500360058001001a044441987a9065e004c4d081648027001c00580010652005c088832f0326004408981f3044607d479d86f510661ea400d80ff018a004c032823e803300c403940138026047c03980c6802700040c98321006204ec063803d1cbe04ba008c0010016003408888330f52185c00080070652058c00b811302ee50fc140400d8002002c088801703261bd4419800d03f2088c011800b000200340fc8017032604443a780070002035c194400d800e00040888017065220cc089816f00321ed410c80130d6a0034008401b8002002c08888330f52007200cc0070002002c1948017022605bc419811102c602cc0bb81650d6a1ed417f861903b217bc2f580990249005e00c801b000e00040048727002d006e000800b0032044441987a90c2e002c00080070b7604441948223003e07cc41987a9065e004c00683c5003604ec198800b0002088c0fa80a322621b2423c8ecd0605006e062867f006209bc12a8251287e138c00d401f800e00040058019022220cc3d483290c2e058c079819501ed0066000800b022220cc00f81f90032009c0f940198002001c00f832902c600ac00c80c502fa020c149825680330004003800b0652058c0158195106600b400f81f90222028c135832f0032059425287a9108a430c0a781e5105213dc4a18cac805700040038329065e20cc0f4809100b9007e003800102220ca4419802b014205ac02e81bb003e010435582670c96193426a402d800e00240008111065220cc3ad87270142007c015c0af0025007e0d6867f02c6095c12e805d037603b40ca905109da088200cc001003207cc00f81f90016000441980278616088a00fc00b000200640f988330176097a00ec001088a07ca009c0010016097c0f9400b800e00040e04007919e0004005800702ba20cc009816505ee007c30d80270326169c6af87a30039009e000801f005e014c01c401f80020024473800b000e1c4c0938027043200b401d80530056007c0e2838d043d00ae00080090076014c473802b041500ee0038055001500b600080090016001c473820b013a037c06c80530135009e00480010016001c38981270f6a239c105867d013a2f940318027005a00bc029821f1c0e0e344228131011608240f08e1f04c900be473800b01a2001a016c0090002002c00388e70416057401f884519561d6c0218052804f000400580070e26049c33e8be500c6004c17b883311ce082c06f82910ad204ac02387ff1c8a01040134013800200244738833000e002c0ae801306a60d9401782ad0f46492450b8259005900be00088e70416001c005809d049605a44228053011d004e003800b0e26004c10c943f02e5004e04680068017233c00088e70416004c0f9800b106600bc00480011066057400585fb013a370c0048001000e01140ae800b0bf602743fb834100750116467800111ce004c005883306ca1d3400480011066057400585fb013a370c000801311ce20cc00382110b4a082c0f9875b0fee1f0c1658619008a0ddc3958412808b000400488e702ba032c005403b826a4252009c013001600e60048001002f00e40ae401380120004473815d001617ec04e80070fee004c0528193026a011401d8016808b0004004815d001617ec04e80070422425201dc0010076050422b8058807317ec04e81ce802f05942d38d348017000403a8165011204ec00581f311ce0c14037820b10660574083916b108a015c0fc80b5002d002e00082230156132c000806f1066239c105807502ca0bdc0ae83c7015607e4083800b008a005e004800f277a0b8c01c87e080170004004800f07b601bc41988e70416001c0ae80ab0092211402981f9020e02749de821f021600e4441838d0bee14642c78167071230fc00b8207001502ae000800911ce082c03a8007020e015c0a1884501561d6caf240ab800e1f0c138408f9c0e0022044c001001201bc473820b013a001c0448165011e0d9405586850f86015c42280bf044e248c3a940bf801200041058845072610dc0f540ab800200240ae820b1066041c0fc80c90c0618149de800f017d023e00080890156239c1448007011e00ec0aa806f0f86015c0ef8f3b089610cc07081a10332045c18d8e6f040a112406040ab80120004044806f05ee239c1058833020e001c0528047015607e406180c98012027408540c3800200240ae816500de180c3028001001e00241058833016a4ef43f040bf8fc202d6000820b1066030c3b140ab80020024105809d00ae026e7038844808f0004003871b0466172401d808f008e1b3c14888450342036c6ed848b0cf1022600088e7020e027400381c304a615742df8193026a088c04d82730e12126424b80e31a4a53941ad86d5011207e40298f528113001c8df806f00ae55d496c8419099101d60008007011a064c111810702ba02d4003855d0c4e1a143e1815b09da087441f40719dbe07ca02ac057021d012600080090e3e) (ReplayFast.packedGroup 6 0x54006816302aa15740d38639020a03940ca818101d601e427387b5098247f40ab815904ad004e000884502ba004c00ac00100160024007883302ca0bdc12040138002002c008815d020e008c0dc4011800600040fc40058006002400380010e4d000e004800d0002004c002806f013a05742fd800308a20542001c00d000a000c009840d015100160008833000a082c0088165002a01c40008009002a02740ae80170eb6108200bc00100160024006800f002a000c00986310022159c0b288330c360bdc002820b002e0b8400c83a5074e006c27b880b0171006e0068001000e002c0c98003002618c4111827f1b3604eca6984388033000400482610029005e0068003235a004c38b899d0b6211b4234840b031a03ea00ac001001a20cc002800301fe004c06e80150f0a3e440c68085026251fc6438215183a1ad43a384b8802b0034000801300060374419800501fe02f48d6813704d206240c69281190e08d435a80268023003400080091066001400180ff00261cbca3a81f7047a0574102820318424a02002c009001a000400180ff00261a14062800502ca00440f980150c3602740ae85fb222604ec0188255023e1e140588109036d005600680370005004600680050006031400980dd0c62058c0be83f7200e304c75680ad027a038470c4005801a000c06280ff002651d416f824d04de1b5a001c0010012002c1118845000a082c0018d2b03e5000e00680150022004c001807d0faa01bc3428155010e159c05b891b20ae1b7c053830d03c5005600680110026000c03e87d50d0a04b43a990d7039a38dca57826c8023002c00680010012088c002820b052a000c4228f9303e614547c7400591a6000e005800900022114111801103e6000c695820a800700040048833108a00440f983eb086e0d4c00d809d02ba155400e819304ee000c0d58031000a05942d38f591ef6033c23f400580022114419801103e60d4c00d809d02ba0fac00e81930aaa10dc13b80031e76004c2df80051f220052001c001001a002400b800f07d617ec2aa80130d22088c399813b04220cc47bd85710b22025c22d81ef00050056000800d000e004400d8845106607cc1a983eb003a006479d80130d0a16fc0d5803102c200140719353013e007c00a805b051608740a68cc7295e14342eb875504720f1200fc00d00c2038c9a982450d3e138c4ea401980160004006822303261c3c79d80130d0a086435880e908b211e400c813b0422396a00ec0010e9a00340048d8b0025006e0068001002207cc41988450026088c0b4816500363cec049813b003a1e147c88787019900760008031032605742d38553013a004c00e86b5051643340de401d80020034018819302ba169c04e80130d0a007410e807b09da11242fb91c71b7500765d3800c80370004006801304461c5c050816f0466067c049813a8023001c1128001001620cc008816505ee0b84000801b02ba21140058009001e079a00dc00d02c60554009804f03c605ea008c00d02c6055400980f3034e065403f87d70c5e1264a1f81050dca00443568180802700040058009020e1dac195801d0002002400581070ed620cc010800d0002002c004801301fe041c11180370416006c1ed815d05a217dc00f83b50a2a35bc1c68025250206240ff823d0d69007e00687d709d62f5c00f40278f6a0762012c00d0fb2003400380ff0d0a46b411d947f00521d6409c84e5004a076a00dc0070002002c0048223052a10f4083801b0f46457a00dc00d010a182407f8685189223bc11d808080270004004800b1066041c3b5815d28b2001c005800100120574083801301ea2114419876b0656009c0b282f705a217dc016802b003500b6004800b000e0004422843d020e1dac11190c303260b840ae832b03e610dc1f582630cda19bc6b580d3060e084c180402b800e0034342815502c60144559821b00d1009e003800d01ea1a142ae822b107d004e0058001001220cc0ae81070ed6004ca2c80268027002c00080130011009e000815d108a20cc011816505ee009c0f98009001e002c1698146804f001c006868502aa058c0288ab3043608c4ac681871c3200d2011c2470019007e006868503a2080200dce070415004e1058013020d005e35d800d80020024006815d013a009a006c007001600240008111003e064c37a8017003607cc006820b0eb61c9c33f82230a2a044c14a81f524da1aca00fc007000200240ae809d003e1c9c011800b000204440fc87a5003600340af401f80020024252815d013a007c03785fb039e000400780090016005c33f801b001a025410681f7003e019c0b2806f0416088c14a85150222028c0ae81f30ee61dc401685ab005e1f84019802b1ef603f46a340338002002c00d81f3001a082c08887ab0f5a0644421402f80020024006820b05c60572016c0010012002c00782230222028c00d800d0a2a1dc43b9815d03e6017c105402b8002003c088801b03e607d4006820b06fa0f8489886c9009a0c0a013c01f00471084037401f8002002c006801b06fa044441983650f520ab200ec06b00dd006e0048001003601bc04e815d0bf6073c00380090002006c00b875b0e4e0074422806d009500760048001001a082c00d806f266a057200dc00100160034105811110661ea401980070002)) (q (ReplayFast.packedGroup 3 0xc00080070012001400a842f020e0cac211815d044610f4752869703a600040088003000e0024007810706563794191860503d9005600580010022004c0f98fdf1065004e0048005000220cc0108003001a001c000800b000a0054111867d0026055441980770c621ad402d8205038e08dc99886e9002e34f4105401782c6066a00ac0010022002c00a820b020e15244194015800a002400088330042003400381630026066c10283f702fa03142169007053e30fc09c914f239e04a2009c001000a002400980211065004e0018001000e00344228155106601dc00980150416376c39782f6802b0004422801302ba) (q (ReplayFast.packedGroup 2 0xc0088001002620cc03b8763000e000c00680010012003c008800b000a057404e8015002e03fc397816506ce108c41980771d96335c1bf815303da092439c81750cee0004005801306a607cc419842505c20b4c49284d8802f00040058011002607cc2208832802b000400180070022004c41980770ec6) (ReplayFast.packedGroup 0 0x44004800b0002000c04e932902b9000e0378001000a00244198021000e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476684 : (runProg 6 (evenMask 217) (s2476684,get4 s2476684 0) p2476684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  intro h84 h106 h112 h122 h123 h125 h128 h173
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have good : Claims4 f s2476684 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z2888,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z935,Z3987,Z935,Z935⟩,Z1566,Z2339⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z3106 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1152 71),Z4056,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1754,(R u121 Z2522 121)⟩,⟨⟨(R Z552 u140 140),Z3375,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R Z1345 u155 155),Z4126,(R Z1345 u155 155),(R Z1345 u155 155)⟩,(R u6 Z1924 6),Z2659⟩,⟨⟨(R u71 Z723 71),Z3916,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1471,Z2177,Z2783⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z2918 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z975 u148 148),Z4005,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1586,Z2399⟩,⟨⟨(R u65 Z402 65),(R (R Z3184 u64 64) u190 190),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1214 u84 84),Z4073,(R Z1214 u84 84),(R Z1214 u84 84)⟩,Z1797,Z2570⟩,⟨⟨Z579,Z3472,Z579,Z579⟩,⟨Z1375,Z4150,Z1375,Z1375⟩,(R u7 Z1978 7),Z2685⟩,⟨⟨(R u112 Z772 112),Z3934,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1493,(R Z2221 u123 123),Z2805⟩⟩,⟨⟨⟨(R Z188 u84 84),(R u57 Z2947 57),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1053 u69 69),(R Z4021 u106 106),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u128 Z1633 128),Z2424⟩,⟨⟨Z450,(R u128 Z3291 128),Z450,Z450⟩,⟨(R u121 Z1258 121),Z4090,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1835,Z2610⟩,⟨⟨(R Z631 u69 69),Z3689,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1391,Z4166,Z1391,Z1391⟩,(R u112 Z2039 112),Z2730⟩,⟨⟨(R u65 Z834 65),Z3952,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1518,Z2257,Z2829⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z3012 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1100 70),(R Z4038 u84 84),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1704,(R u128 (R u112 Z2480 112) 128)⟩,⟨⟨Z506,(R u128 (R u112 Z3307 112) 128),Z506,Z506⟩,⟨(R Z1295 u154 154),Z4108,(R Z1295 u154 154),(R Z1295 u154 154)⟩,Z1883,(R Z2642 u123 123)⟩,⟨⟨(R u70 Z676 70),Z3898,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1423 u84 84),(R u121 Z2106 121),Z2756⟩,⟨⟨Z880,Z3971,Z880,Z880⟩,Z1539,Z2311,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z2893 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z945 u84 84),Z3991,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1571,(R u112 Z2357 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z3116 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1158,Z4060,Z1158,Z1158⟩,Z1774,(R u121 Z2529 121)⟩,⟨⟨Z556,Z3382,Z556,Z556⟩,⟨Z1350,Z4130,Z1350,Z1350⟩,(R u70 Z1940 70),Z2663⟩,⟨⟨(R u71 Z730 71),Z3920,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1479 u125 125),(R Z2194 u171 171),Z2787⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z2922 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1025 u5 5),Z4009,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1610 u64 64) u160 160),(R u112 Z2410 112)⟩,⟨⟨(R u65 Z409 65),(R (R Z3209 u122 122) u125 125),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u57 Z1223 57),Z4077,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1802,Z2579⟩,⟨⟨Z609,Z3498,Z609,Z609⟩,⟨Z1379,Z4154,Z1379,Z1379⟩,(R u71 Z1997 71),(R Z2695 u84 84)⟩,⟨⟨(R u112 Z781 112),Z3938,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1499,Z2226,Z2811⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z2951 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1065 6),Z4026,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1675 65),(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨(R Z471 u106 106),(R u128 Z3295 128),(R Z471 u106 106),(R Z471 u106 106)⟩,⟨Z1269,Z4095,Z1269,Z1269⟩,Z1841,(R Z2619 u179 179)⟩,⟨⟨(R u6 Z644 6),Z3756,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1395,Z2049,Z2738⟩,⟨⟨Z845,Z3956,Z845,Z845⟩,Z1523,(R u112 Z2267 112),Z2836⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3052,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1110,(R Z4043 u84 84),Z1110,Z1110⟩,Z1722,(R u57 Z2490 57)⟩,⟨⟨Z513,(R u128 Z3312 128),Z513,Z513⟩,⟨Z1303,Z4112,Z1303,Z1303⟩,Z1890,Z2647⟩,⟨⟨Z686,Z3903,Z686,Z686⟩,(R Z1450 u157 157),Z2124,Z2762⟩,⟨⟨(R Z895 u84 84),Z3975,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1544,Z2320,Z2856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u128 Z2902 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z952,Z3995,Z952,Z952⟩,Z1576,Z2365⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z3123 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1176,Z4064,Z1176,Z1176⟩,Z1780,Z2541⟩,⟨⟨Z563,Z3388,Z563,Z563⟩,⟨Z1356,Z4135,Z1356,Z1356⟩,(R u70 Z1949 70),Z2667⟩,⟨⟨Z745,Z3926,Z745,Z745⟩,Z1483,Z2205,Z2792⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2926 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1035,Z4013,Z1035,Z1035⟩,(R u128 Z1617 128),(R u112 Z2414 112)⟩,⟨⟨Z421,(R (R Z3234 u64 64) u191 191),Z421,Z421⟩,⟨(R u57 Z1231 57),Z4081,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1825 u164 164),(R Z2588 u122 122)⟩,⟨⟨Z616,Z3524,Z616,Z616⟩,⟨Z1383,Z4158,Z1383,Z1383⟩,(R u71 Z2003 71),(R Z2699 u84 84)⟩,⟨⟨(R u1 Z795 1),Z3944,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1509,Z2233,Z2815⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z2955 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1077 6),Z4030,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1682 65),(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨Z484,(R u128 Z3299 128),Z484,Z484⟩,⟨Z1275,Z4099,Z1275,Z1275⟩,Z1849,Z2626⟩,⟨⟨(R u6 Z651 6),Z3817,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1407,Z2064,(R Z2747 u125 125)⟩,⟨⟨Z856,Z3960,Z856,Z856⟩,Z1529,Z2276,Z2840⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3076 u188 188),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1127 7),(R Z4047 u84 84),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1742,(R u57 Z2499 57)⟩,⟨⟨Z522,Z3320,Z522,Z522⟩,⟨Z1312,(R Z4117 u106 106),Z1312,Z1312⟩,(R Z1901 u69 69),Z2651⟩,⟨⟨(R u7 Z700 7),Z3907,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1456,(R Z2138 u170 170),Z2767⟩,⟨⟨Z902,Z3979,Z902,Z902⟩,Z1552,(R Z2326 u125 125),Z2866⟩⟩⟩,⟨⟨⟨⟨Z35,(R u57 Z2914 57),Z35,Z35⟩,⟨Z958,Z4001,Z958,Z958⟩,Z1582,Z2382⟩,⟨⟨(R u1 Z373 1),(R (R Z3179 u64 64) u190 190),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1193,Z4068,Z1193,Z1193⟩,Z1789,(R Z2564 u178 178)⟩,⟨⟨Z575,Z3443,Z575,Z575⟩,⟨(R Z1371 u123 123),Z4139,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z1958,Z2678⟩,⟨⟨Z766,Z3930,Z766,Z766⟩,Z1488,Z2214,Z2801⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z2942 121),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1043,Z4017,Z1043,Z1043⟩,(R u128 Z1626 128),Z2419⟩,⟨⟨Z434,(R u128 Z3246 128),Z434,Z434⟩,⟨(R u121 Z1251 121),Z4086,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1829,(R Z2593 u122 122)⟩,⟨⟨Z625,Z3613,Z625,Z625⟩,⟨Z1387,Z4162,Z1387,Z1387⟩,Z2023,(R Z2723 u181 181)⟩,⟨⟨(R u65 Z826 65),Z3948,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1513,Z2243,Z2820⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u57 Z3002 57),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1093 70),(R Z4034 u84 84),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1693,(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨Z496,(R u128 Z3303 128),Z496,Z496⟩,⟨(R Z1291 u154 154),Z4103,(R Z1291 u154 154),(R Z1291 u154 154)⟩,(R Z1874 u5 5),Z2633⟩,⟨⟨(R u70 Z667 70),Z3854,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1414,(R u57 Z2074 57),(R Z2752 u125 125)⟩,⟨⟨Z866,Z3967,Z866,Z866⟩,Z1533,Z2304,Z2845⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u128 Z3096 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1144 71),Z4051,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1746,(R u57 Z2506 57)⟩,⟨⟨Z527,Z3351,Z527,Z527⟩,⟨(R Z1320 u122 122),(R Z4121 u106 106),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1914 6),Z2655⟩,⟨⟨(R u7 Z706 7),Z3911,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1462,(R Z2142 u170 170),Z2776⟩,⟨⟨Z916,Z3983,Z916,Z916⟩,Z1562,Z2334,(R (R Z2883 u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 Z2890 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z937,Z3988,Z937,Z937⟩,Z1567,Z2346⟩,⟨⟨Z315,(R u57 Z3110 57),Z315,Z315⟩,⟨(R u71 Z1153 71),Z4057,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1760,(R u121 Z2523 121)⟩,⟨⟨(R Z553 u140 140),Z3376,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R Z1346 u155 155),Z4127,(R Z1346 u155 155),(R Z1346 u155 155)⟩,(R u6 Z1925 6),Z2660⟩,⟨⟨(R u71 Z726 71),(R Z3917 u106 106),(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1476 u125 125),Z2190,Z2784⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2919 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z976 u148 148),Z4006,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1587,Z2401⟩,⟨⟨(R u65 Z403 65),(R u128 Z3198 128),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1215 u84 84),Z4074,(R Z1215 u84 84),(R Z1215 u84 84)⟩,Z1798,Z2571⟩,⟨⟨Z580,Z3488,Z580,Z580⟩,⟨Z1376,Z4151,Z1376,Z1376⟩,(R u71 Z1988 71),Z2687⟩,⟨⟨(R u112 Z775 112),Z3935,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1494,(R Z2222 u123 123),Z2806⟩⟩,⟨⟨⟨(R Z190 u84 84),(R u57 Z2948 57),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1054 u69 69),Z4022,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1634,Z2425⟩,⟨⟨Z453,(R u128 Z3292 128),Z453,Z453⟩,⟨(R u121 Z1260 121),(R Z4091 u106 106),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1836,(R Z2615 u179 179)⟩,⟨⟨(R Z632 u69 69),Z3696,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1392,Z4167,Z1392,Z1392⟩,(R u112 Z2042 112),Z2732⟩,⟨⟨(R u65 Z835 65),Z3953,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1519,Z2258,Z2833⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z3013 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1102 70),(R Z4039 u84 84),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1707,(R u128 (R u112 Z2481 112) 128)⟩,⟨⟨Z507,(R u128 Z3308 128),Z507,Z507⟩,⟨Z1297,Z4109,Z1297,Z1297⟩,Z1884,(R Z2644 u123 123)⟩,⟨⟨(R u70 Z677 70),Z3900,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1426 u84 84),(R u121 Z2107 121),Z2757⟩,⟨⟨Z889,Z3972,Z889,Z889⟩,Z1540,Z2313,Z2853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z2896 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z947 u84 84),Z3992,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1572,(R u112 Z2358 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z3117 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1163,Z4061,Z1163,Z1163⟩,Z1775,(R u121 Z2531 121)⟩,⟨⟨Z557,Z3384,Z557,Z557⟩,⟨Z1351,Z4131,Z1351,Z1351⟩,(R u70 Z1941 70),Z2664⟩,⟨⟨(R u71 Z732 71),Z3921,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1480 u125 125),(R Z2196 u171 171),Z2788⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2923 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1027 u5 5),Z4010,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1612 u64 64) u160 160),(R u112 Z2411 112)⟩,⟨⟨(R u65 Z411 65),Z3211,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u57 Z1225 57),Z4078,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1820 u164 164),Z2580⟩,⟨⟨Z610,Z3501,Z610,Z610⟩,⟨Z1380,Z4155,Z1380,Z1380⟩,(R u71 Z1999 71),(R Z2696 u84 84)⟩,⟨⟨(R u112 Z784 112),Z3940,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1500,Z2227,Z2812⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z2952 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1069 6),Z4027,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1676 65),(R u128 (R u112 Z2467 112) 128)⟩,⟨⟨(R Z472 u106 106),(R u128 (R u112 Z3296 112) 128),(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1271,Z4096,Z1271,Z1271⟩,Z1846,(R Z2620 u179 179)⟩,⟨⟨(R u6 Z647 6),Z3757,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1402,(R u112 Z2051 112),Z2739⟩,⟨⟨Z847,(R Z3957 u106 106),Z847,Z847⟩,Z1525,(R u112 Z2268 112),Z2837⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3073 u64 64) u188 188),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1116 7),(R Z4044 u84 84),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1725,(R u57 Z2493 57)⟩,⟨⟨Z516,Z3317,Z516,Z516⟩,⟨Z1306,(R Z4113 u106 106),Z1306,Z1306⟩,Z1892,Z2648⟩,⟨⟨(R u7 Z691 7),Z3904,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1451 u157 157),Z2128,Z2764⟩,⟨⟨(R Z897 u84 84),Z3976,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1547,(R Z2323 u125 125),Z2857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u128 Z2903 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z953,Z3996,Z953,Z953⟩,Z1578,(R u112 Z2369 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z3124 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1178,Z4065,Z1178,Z1178⟩,Z1783,Z2560⟩,⟨⟨Z568,Z3390,Z568,Z568⟩,⟨Z1360,Z4136,Z1360,Z1360⟩,(R u70 Z1950 70),Z2674⟩,⟨⟨Z751,Z3927,Z751,Z751⟩,Z1485,Z2207,Z2796⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z2927 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1037,Z4014,Z1037,Z1037⟩,(R u128 Z1620 128),(R u112 Z2415 112)⟩,⟨⟨Z425,(R (R Z3235 u64 64) u191 191),Z425,Z425⟩,⟨(R u57 Z1232 57),Z4083,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1826,(R Z2589 u122 122)⟩,⟨⟨Z618,Z3602,Z618,Z618⟩,⟨Z1384,Z4159,Z1384,Z1384⟩,(R u71 Z2004 71),Z2700⟩,⟨⟨(R u1 Z806 1),(R Z3945 u84 84),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1510,Z2237,Z2817⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u57 Z2956 57),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1086 70),Z4031,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1684 65),(R u112 Z2472 112)⟩,⟨⟨Z490,(R u128 (R u112 Z3300 112) 128),Z490,Z490⟩,⟨Z1277,Z4100,Z1277,Z1277⟩,Z1850,Z2627⟩,⟨⟨(R u6 Z653 6),Z3823,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1408,(R u57 Z2067 57),(R Z2748 u125 125)⟩,⟨⟨Z858,Z3962,Z858,Z858⟩,Z1530,Z2278,Z2841⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R Z3077 u64 64) u188 188),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1130 7),Z4048,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1743 u106 106),(R u57 Z2502 57)⟩,⟨⟨Z524,Z3321,Z524,Z524⟩,⟨(R Z1317 u122 122),(R Z4118 u106 106),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z1903 u69 69),Z2652⟩,⟨⟨(R u7 Z701 7),Z3908,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1457,(R Z2139 u170 170),Z2768⟩,⟨⟨Z905,Z3980,Z905,Z905⟩,Z1553,(R Z2327 u125 125),(R (R Z2880 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2915 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z972 u148 148),Z4002,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1583,Z2394⟩,⟨⟨(R u1 Z376 1),(R (R Z3180 u64 64) u190 190),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1198,Z4070,Z1198,Z1198⟩,Z1794,(R Z2565 u178 178)⟩,⟨⟨Z576,Z3446,Z576,Z576⟩,⟨(R Z1372 u123 123),Z4147,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u7 Z1967 7),Z2679⟩,⟨⟨Z768,Z3931,Z768,Z768⟩,Z1490,(R Z2217 u123 123),Z2802⟩⟩,⟨⟨⟨Z141,(R u121 Z2943 121),Z141,Z141⟩,⟨Z1045,Z4018,Z1045,Z1045⟩,(R u128 Z1628 128),Z2420⟩,⟨⟨Z437,(R u128 Z3247 128),Z437,Z437⟩,⟨(R u121 Z1252 121),Z4087,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1831,Z2594⟩,⟨⟨(R Z627 u69 69),Z3661,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1388,Z4163,Z1388,Z1388⟩,(R Z2033 u48 48),(R Z2724 u181 181)⟩,⟨⟨(R u65 Z828 65),Z3949,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1514,(R u112 Z2254 112),Z2821⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u57 Z3003 57),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1095 70),(R Z4035 u84 84),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1695,(R u112 Z2476 112)⟩,⟨⟨Z501,(R u128 (R u112 Z3304 112) 128),Z501,Z501⟩,⟨(R Z1292 u154 154),Z4104,(R Z1292 u154 154),(R Z1292 u154 154)⟩,Z1879,Z2636⟩,⟨⟨(R u70 Z668 70),Z3866,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1417,(R u57 Z2076 57),Z2753⟩,⟨⟨Z868,Z3968,Z868,Z868⟩,Z1534,Z2306,Z2846⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u128 Z3097 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1146 71),(R Z4052 u106 106),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1748,Z2511⟩,⟨⟨Z534,Z3352,Z534,Z534⟩,⟨(R Z1321 u122 122),(R Z4122 u106 106),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1918 6),Z2656⟩,⟨⟨(R u71 Z714 71),Z3912,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1465,(R Z2143 u170 170),Z2780⟩,⟨⟨Z919,Z3984,Z919,Z919⟩,Z1563,Z2335,(R (R Z2884 u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2891,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z939,Z3989,Z939,Z939⟩,Z1569,Z2348⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z3111 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1155 71),Z4058,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1763,(R u121 Z2525 121)⟩,⟨⟨Z554,Z3378,Z554,Z554⟩,⟨(R Z1347 u155 155),Z4128,(R Z1347 u155 155),(R Z1347 u155 155)⟩,(R u70 Z1935 70),Z2661⟩,⟨⟨(R u71 Z727 71),(R Z3918 u106 106),(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1477 u125 125),(R Z2191 u171 171),Z2785⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2920 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z977 u148 148),Z4007,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1588,(R Z2404 u48 48)⟩,⟨⟨(R u65 Z405 65),(R u128 Z3199 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1216,Z4075,Z1216,Z1216⟩,Z1799,Z2573⟩,⟨⟨(R Z602 u5 5),Z3489,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1377,Z4152,Z1377,Z1377⟩,(R u71 Z1991 71),Z2690⟩,⟨⟨Z777,Z3936,Z777,Z777⟩,Z1496,Z2223,Z2807⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z2949 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1055 u69 69),Z4023,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1670 65),Z2427⟩,⟨⟨Z459,(R u128 (R u112 Z3293 112) 128),Z459,Z459⟩,⟨(R u121 Z1261 121),Z4092,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1837,(R Z2616 u179 179)⟩,⟨⟨Z633,Z3746,Z633,Z633⟩,Z1393,(R u112 Z2045 112),Z2733⟩,⟨⟨(R u65 Z837 65),Z3954,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1520,Z2259,Z2834⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u57 Z3014 57),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1103 70),(R Z4041 u84 84),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1710,(R u112 Z2483 112)⟩,⟨⟨Z510,(R u128 (R u112 Z3309 112) 128),Z510,Z510⟩,⟨Z1300,Z4110,Z1300,Z1300⟩,Z1886,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z679 70),Z3901,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1427 u84 84),(R u121 Z2109 121),Z2758⟩,⟨⟨(R Z892 u84 84),Z3973,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1541,Z2315,Z2854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2898,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z948 u84 84),(R Z3993 u106 106),(R Z948 u84 84),(R Z948 u84 84)⟩,Z1573,(R u112 Z2359 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z3118 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1168,Z4062,Z1168,Z1168⟩,Z1777,(R u121 Z2532 121)⟩,⟨⟨Z559,Z3385,Z559,Z559⟩,⟨Z1353,Z4133,Z1353,Z1353⟩,(R u70 Z1944 70),Z2665⟩,⟨⟨Z735,Z3922,Z735,Z735⟩,Z1481,Z2198,Z2790⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2924 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,Z4011,Z1032,Z1032⟩,(R (R Z1613 u64 64) u160 160),(R u112 Z2412 112)⟩,⟨⟨(R u65 Z412 65),(R (R Z3232 u64 64) u191 191),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u57 Z1226 57),(R Z4079 u106 106),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1823 u164 164),Z2583⟩,⟨⟨Z612,Z3505,Z612,Z612⟩,⟨Z1381,Z4156,Z1381,Z1381⟩,(R u71 Z2000 71),(R Z2697 u84 84)⟩,⟨⟨Z786,Z3942,Z786,Z786⟩,Z1502,Z2231,Z2813⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z2953 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1073 6),Z4028,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1679 65),(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨(R Z473 u106 106),(R u128 Z3297 128),(R Z473 u106 106),(R Z473 u106 106)⟩,⟨Z1272,Z4097,Z1272,Z1272⟩,Z1847,Z2623⟩,⟨⟨(R u6 Z648 6),Z3773,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1404,(R u112 Z2054 112),Z2742⟩,⟨⟨Z849,(R Z3958 u106 106),Z849,Z849⟩,Z1526,Z2269,Z2838⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3074 u64 64) u188 188),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1118 7),(R Z4045 u84 84),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1731,(R u57 Z2496 57)⟩,⟨⟨Z519,Z3318,Z519,Z519⟩,⟨Z1307,(R Z4114 u106 106),Z1307,Z1307⟩,Z1895,Z2649⟩,⟨⟨(R u7 Z694 7),(R Z3905 u84 84),(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1453 u157 157),Z2130,Z2765⟩,⟨⟨Z898,Z3977,Z898,Z898⟩,Z1549,Z2324,Z2858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2904,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z956,Z3997,Z956,Z956⟩,Z1579,(R u112 Z2371 112)⟩,⟨⟨Z368,Z3158,Z368,Z368⟩,⟨Z1181,(R Z4066 u106 106),Z1181,Z1181⟩,Z1784,(R Z2562 u178 178)⟩,⟨⟨Z569,Z3424,Z569,Z569⟩,⟨Z1365,Z4137,Z1365,Z1365⟩,(R u70 Z1951 70),Z2675⟩,⟨⟨(R Z761 u48 48),Z3928,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1486,Z2209,Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z2928 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1039,(R Z4015 u84 84),Z1039,Z1039⟩,(R u128 Z1623 128),(R u112 Z2416 112)⟩,⟨⟨Z431,(R (R Z3236 u64 64) u191 191),Z431,Z431⟩,⟨(R u121 Z1246 121),Z4084,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1827,(R Z2591 u122 122)⟩,⟨⟨Z619,Z3608,Z619,Z619⟩,⟨Z1385,Z4160,Z1385,Z1385⟩,Z2005,(R Z2721 u181 181)⟩,⟨⟨(R u65 Z821 65),(R Z3946 u84 84),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1511,Z2238,Z2818⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u57 Z3000 57),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1089 70),(R Z4032 u84 84),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1685 65),(R u128 (R u112 Z2473 112) 128)⟩,⟨⟨Z493,(R u128 Z3301 128),Z493,Z493⟩,⟨Z1283,Z4101,Z1283,Z1283⟩,Z1851,Z2630⟩,⟨⟨(R u70 Z661 70),Z3824,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1411,(R u57 Z2070 57),(R Z2750 u125 125)⟩,⟨⟨Z860,Z3965,Z860,Z860⟩,Z1531,Z2280,Z2843⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R Z3078 u64 64) u188 188),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1139 71),Z4049,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1744 u106 106),(R u57 Z2503 57)⟩,⟨⟨Z525,Z3325,Z525,Z525⟩,⟨(R Z1318 u122 122),(R Z4119 u106 106),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R Z1904 u69 69),Z2653⟩,⟨⟨(R u7 Z703 7),Z3909,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1459,(R Z2140 u170 170),Z2770⟩,⟨⟨Z907,(R Z3981 u84 84),Z907,Z907⟩,Z1555,(R Z2328 u125 125),(R (R Z2881 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2916 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z973 u148 148),Z4003,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1584,Z2396⟩,⟨⟨(R u65 Z396 65),(R (R Z3181 u64 64) u190 190),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1210 u84 84),Z4071,(R Z1210 u84 84),(R Z1210 u84 84)⟩,Z1795,(R Z2567 u178 178)⟩,⟨⟨Z577,Z3469,Z577,Z577⟩,⟨(R Z1373 u123 123),Z4148,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1968 7),Z2681⟩,⟨⟨(R u112 Z769 112),Z3932,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1491,(R Z2219 u123 123),Z2803⟩⟩,⟨⟨⟨Z161,(R u121 Z2944 121),Z161,Z161⟩,⟨Z1048,Z4019,Z1048,Z1048⟩,(R u128 Z1629 128),Z2421⟩,⟨⟨Z440,Z3257,Z440,Z440⟩,⟨(R u121 Z1255 121),Z4088,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1832,Z2601⟩,⟨⟨(R Z628 u69 69),Z3663,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1389,Z4164,Z1389,Z1389⟩,(R Z2035 u48 48),(R Z2726 u181 181)⟩,⟨⟨(R u65 Z830 65),Z3950,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,(R u112 Z2255 112),Z2823⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z3010 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1097 70),(R Z4036 u84 84),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1696,(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨Z503,(R u128 Z3305 128),Z503,Z503⟩,⟨(R Z1293 u154 154),Z4106,(R Z1293 u154 154),(R Z1293 u154 154)⟩,Z1880,Z2639⟩,⟨⟨(R u70 Z670 70),Z3868,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1420,(R u121 Z2102 121),Z2754⟩,⟨⟨Z876,Z3969,Z876,Z876⟩,Z1535,Z2307,Z2847⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3098,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1148 71),Z4053,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1749,(R u121 Z2516 121)⟩,⟨⟨Z538,Z3372,Z538,Z538⟩,⟨Z1322,Z4123,Z1322,Z1322⟩,(R u6 Z1920 6),Z2657⟩,⟨⟨(R u71 Z717 71),Z3913,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1466,Z2170,Z2781⟩,⟨⟨Z921,Z3985,Z921,Z921⟩,Z1564,Z2336,(R (R Z2885 u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z2892,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z942,Z3990,Z942,Z942⟩,Z1570,(R Z2351 u48 48)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u57 Z3112 57),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1156 71),Z4059,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1773,(R u121 Z2528 121)⟩,⟨⟨Z555,Z3380,Z555,Z555⟩,⟨(R Z1348 u155 155),Z4129,(R Z1348 u155 155),(R Z1348 u155 155)⟩,(R u70 Z1938 70),Z2662⟩,⟨⟨(R u71 Z729 71),Z3919,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1478 u125 125),(R Z2193 u171 171),Z2786⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2921 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1004,Z4008,Z1004,Z1004⟩,(R (R Z1609 u64 64) u160 160),(R u112 Z2409 112)⟩,⟨⟨(R u65 Z408 65),(R u128 Z3200 128),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u57 Z1220 57),Z4076,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1800,Z2574⟩,⟨⟨Z607,Z3491,Z607,Z607⟩,⟨Z1378,Z4153,Z1378,Z1378⟩,(R u71 Z1994 71),Z2694⟩,⟨⟨(R u112 Z778 112),Z3937,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1497,Z2225,Z2808⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z2950 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1056 u69 69),Z4025,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1673 65),Z2434⟩,⟨⟨(R Z469 u106 106),(R u128 Z3294 128),(R Z469 u106 106),(R Z469 u106 106)⟩,⟨Z1263,Z4093,Z1263,Z1263⟩,Z1839,(R Z2618 u179 179)⟩,⟨⟨(R u6 Z642 6),Z3752,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1394,(R u112 Z2048 112),Z2736⟩,⟨⟨Z840,Z3955,Z840,Z840⟩,Z1522,(R u112 Z2266 112),Z2835⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u57 Z3015 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1105,(R Z4042 u84 84),Z1105,Z1105⟩,Z1720,Z2488⟩,⟨⟨Z512,(R u128 (R u112 Z3310 112) 128),Z512,Z512⟩,⟨Z1301,Z4111,Z1301,Z1301⟩,Z1889,(R Z2646 u123 123)⟩,⟨⟨Z682,Z3902,Z682,Z682⟩,Z1428,(R Z2112 u106 106),Z2761⟩,⟨⟨(R Z894 u84 84),Z3974,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1543,Z2317,Z2855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z2900 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z949 u84 84),(R Z3994 u106 106),(R Z949 u84 84),(R Z949 u84 84)⟩,Z1575,Z2363⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z3122 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1172,Z4063,Z1172,Z1172⟩,Z1778,Z2537⟩,⟨⟨Z561,Z3386,Z561,Z561⟩,⟨Z1354,Z4134,Z1354,Z1354⟩,(R u70 Z1947 70),Z2666⟩,⟨⟨Z739,Z3925,Z739,Z739⟩,Z1482,Z2200,Z2791⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2925 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1034,Z4012,Z1034,Z1034⟩,Z1614,(R u112 Z2413 112)⟩,⟨⟨Z417,(R (R Z3233 u64 64) u191 191),Z417,Z417⟩,⟨(R u57 Z1229 57),Z4080,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1824 u164 164),Z2586⟩,⟨⟨Z613,Z3519,Z613,Z613⟩,⟨Z1382,Z4157,Z1382,Z1382⟩,(R u71 Z2002 71),(R Z2698 u84 84)⟩,⟨⟨Z792,Z3943,Z792,Z792⟩,Z1508,Z2232,Z2814⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z2954 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1076 6),Z4029,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1681 65),(R u112 Z2470 112)⟩,⟨⟨Z474,(R u128 (R u112 Z3298 112) 128),Z474,Z474⟩,⟨Z1274,Z4098,Z1274,Z1274⟩,Z1848,Z2624⟩,⟨⟨(R u6 Z650 6),Z3816,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1405,Z2060,Z2745⟩,⟨⟨Z854,Z3959,Z854,Z854⟩,Z1528,(R Z2273 u106 106),Z2839⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R Z3075 u64 64) u188 188),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1120 7),(R Z4046 u84 84),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1741 u106 106),(R u57 Z2497 57)⟩,⟨⟨Z521,Z3319,Z521,Z521⟩,⟨Z1309,(R Z4116 u106 106),Z1309,Z1309⟩,(R Z1900 u69 69),Z2650⟩,⟨⟨(R u7 Z695 7),(R Z3906 u84 84),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1455,Z2132,Z2766⟩,⟨⟨Z900,Z3978,Z900,Z900⟩,Z1550,(R Z2325 u125 125),Z2859⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2908,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z957,Z3998,Z957,Z957⟩,Z1581,(R Z2380 u106 106)⟩,⟨⟨(R u1 Z370 1),Z3178,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1191,Z4067,Z1191,Z1191⟩,Z1786,(R Z2563 u178 178)⟩,⟨⟨Z574,Z3427,Z574,Z574⟩,⟨(R Z1370 u123 123),Z4138,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z1952,Z2676⟩,⟨⟨(R Z763 u48 48),Z3929,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1487,Z2211,Z2800⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R u57 Z2929 57) u185 185),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1041,Z4016,Z1041,Z1041⟩,Z1624,(R u112 Z2418 112)⟩,⟨⟨Z433,(R u128 Z3245 128),Z433,Z433⟩,⟨(R u121 Z1249 121),Z4085,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1828,(R Z2592 u122 122)⟩,⟨⟨Z622,Z3610,Z622,Z622⟩,⟨Z1386,Z4161,Z1386,Z1386⟩,Z2011,(R Z2722 u181 181)⟩,⟨⟨(R u65 Z824 65),Z3947,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1512,Z2239,Z2819⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z3001 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1091 70),(R Z4033 u84 84),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1687,(R u112 Z2474 112)⟩,⟨⟨Z495,(R u128 (R u112 Z3302 112) 128),Z495,Z495⟩,⟨(R Z1290 u154 154),(R Z4102 u106 106),(R Z1290 u154 154),(R Z1290 u154 154)⟩,Z1852,Z2632⟩,⟨⟨(R u70 Z664 70),Z3825,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1413,(R u57 Z2072 57),(R Z2751 u125 125)⟩,⟨⟨Z863,Z3966,Z863,Z863⟩,Z1532,Z2303,Z2844⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u128 Z3095 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1142 71),Z4050,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1745 u106 106),(R u57 Z2505 57)⟩,⟨⟨Z526,Z3328,Z526,Z526⟩,⟨(R Z1319 u122 122),(R Z4120 u106 106),(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1905,Z2654⟩,⟨⟨(R u7 Z704 7),Z3910,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1460,(R Z2141 u170 170),Z2771⟩,⟨⟨Z913,(R Z3982 u84 84),Z913,Z913⟩,Z1561,Z2329,(R Z2882 u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2917 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z974 u148 148),Z4004,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1585,Z2398⟩,⟨⟨(R u65 Z399 65),(R Z3183 u190 190),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1212 u84 84),Z4072,(R Z1212 u84 84),(R Z1212 u84 84)⟩,Z1796,Z2568⟩,⟨⟨Z578,Z3470,Z578,Z578⟩,⟨(R Z1374 u123 123),Z4149,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u7 Z1976 7),Z2684⟩,⟨⟨Z771,Z3933,Z771,Z771⟩,Z1492,(R Z2220 u123 123),Z2804⟩⟩,⟨⟨⟨Z163,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z163,Z163⟩,⟨(R Z1051 u69 69),Z4020,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u128 Z1632 128),Z2422⟩,⟨⟨Z448,(R (R Z3263 u123 123) u125 125),Z448,Z448⟩,⟨(R u121 Z1257 121),Z4089,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1833,Z2607⟩,⟨⟨(R Z630 u69 69),Z3670,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1390,Z4165,Z1390,Z1390⟩,Z2038,Z2729⟩,⟨⟨(R u65 Z832 65),Z3951,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1517,(R u112 Z2256 112),Z2824⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z3011 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1099 70),(R (R Z4037 u84 84) u106 106),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1701,(R u128 (R u112 Z2478 112) 128)⟩,⟨⟨Z504,(R u128 (R u112 Z3306 112) 128),Z504,Z504⟩,⟨(R Z1294 u154 154),Z4107,(R Z1294 u154 154),(R Z1294 u154 154)⟩,Z1881,(R Z2641 u123 123)⟩,⟨⟨(R u70 Z673 70),Z3897,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1422 u84 84),(R u121 Z2104 121),Z2755⟩,⟨⟨Z878,Z3970,Z878,Z878⟩,Z1538,Z2309,Z2849⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z3102 u122 122) u123 123),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1150 71),Z4054,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1752,(R u121 Z2519 121)⟩,⟨⟨(R Z551 u140 140),Z3373,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R Z1344 u155 155),Z4125,(R Z1344 u155 155),(R Z1344 u155 155)⟩,(R u6 Z1921 6),Z2658⟩,⟨⟨(R u71 Z720 71),Z3914,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1468,Z2175,Z2782⟩,⟨⟨Z924,Z3986,Z924,Z924⟩,Z1565,Z2337,(R u128 Z2887 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476684 ok2476684)
