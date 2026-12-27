import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2438425 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 14093884496544365527102) (lf 286739) (lf 286739)) (node (lf 8560118009301034107016) (lf 138550679928886) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115557171377) (lf 123710025162911)) (node (node (lf 118208171548823) (lf 3162391) (lf 118208171548823) (lf 118208171548823)) (node (lf 97318524526761) (lf 126458870415456) (lf 97318524526761) (lf 97318524526761)) (lf 128107668906183) (lf 61029942616163)) (node (node (lf 10805813397) (lf 3424585) (lf 10805813397) (lf 10805813397)) (lf 106115288719541) (lf 8781650092566125297862) (lf 7181459531)) (node (node (lf 55528894308389) (lf 3408255) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472877) (lf 123709622395033) (lf 13577312605488242360368))) (node (node (node (lf 630813) (lf 141304358969569) (lf 630813) (lf 630813)) (node (lf 1053937981860438178) (lf 1572928) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6644392003) (lf 53332690051105)) (node (node (lf 84628054252200188107210772) (lf 3227941) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3557187619) (lf 139653412798566) (lf 3557187619) (lf 3557187619)) (lf 58829979623499) (lf 1071984270166769830)) (node (node (lf 6375596055) (lf 3391835) (lf 6375596055) (lf 6375596055)) (lf 136902151184553) (lf 132506252353737) (lf 8389533797)) (node (node (lf 56627600613411) (lf 126454038577176) (lf 56627600613411) (lf 56627600613411)) (lf 69823350956063) (lf 122610379350219) (lf 1007667))) (node (node (node (lf 5570207763) (lf 9482770506746634698944) (lf 5570207763) (lf 5570207763)) (node (lf 12684992677) (lf 128656283091016) (lf 12684992677) (lf 12684992677)) (lf 1630279) (lf 141302345474257)) (node (node (lf 1269787) (lf 3244337) (lf 1269787) (lf 1269787)) (lf 11437260579666835947542) (lf 1679437) (lf 66527500738601)) (node (node (lf 53330676293661) (lf 3539301) (lf 53330676293661) (lf 53330676293661)) (lf 104466222637210) (lf 12617996333166656897046) (lf 69826438324303)) (node (node (lf 127005875298467) (lf 128654135607336) (lf 127005875298467) (lf 127005875298467)) (lf 105015911309487) (lf 12839366271999406604316) (lf 66527433523256))) (node (node (node (lf 98966248267922) (lf 3178765) (lf 98966248267922) (lf 98966248267922)) (node (lf 11745452199) (lf 123159664394326) (lf 11745452199) (lf 11745452199)) (lf 127008023109831) (lf 7181492323)) (node (node (lf 837756402579759250) (lf 3391803) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953558553) (lf 7449747535) (lf 136905372803301)) (node (node (lf 2617548835) (lf 3424627) (lf 2617548835) (lf 2617548835)) (lf 68723570810925) (lf 66526426882121) (lf 131407411994799)) (node (node (lf 92919941079177) (lf 131953475846196) (lf 92919941079177) (lf 92919941079177)) (lf 35738356162593) (lf 53332690001999) (lf 8523833403)))) (node (node (node (node (lf 1335443) (lf 140203773386943) (lf 1335443) (lf 1335443)) (node (lf 10994736874783114616866) (lf 1523770) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197728433) (lf 140202699612375)) (node (node (lf 118209782145171) (lf 3490073) (lf 118209782145171) (lf 118209782145171)) (node (lf 132503030849705) (lf 138553498501216) (lf 132503030849705) (lf 132503030849705)) (lf 114912455598217) (lf 61029808365607)) (node (node (lf 14832345237) (lf 3227987) (lf 14832345237) (lf 14832345237)) (lf 106115288719529) (lf 62128917192783) (lf 15973834954)) (node (node (lf 125905424130211) (lf 3539327) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808194401697948) (lf 1117015867454570648) (lf 141303419363537))) (node (node (node (lf 1679517) (lf 141304358772929) (lf 1679517) (lf 1679517)) (node (lf 3020251173) (lf 125357211287616) (lf 3020251173) (lf 3020251173)) (lf 111063963566275) (lf 12986944728738600517664)) (node (node (lf 119307280507029) (lf 3227943) (lf 119307280507029) (lf 119307280507029)) (node (lf 1482805) (lf 139653681234026) (lf 1482805) (lf 1482805)) (lf 120410416455883) (lf 66527500755045)) (node (node (lf 14966595743) (lf 3342687) (lf 14966595743) (lf 14966595743)) (lf 9150418326558640242840) (lf 1080987069898670280) (lf 8389435437)) (node (node (lf 56628540203047) (lf 138548666662936) (lf 56628540203047) (lf 56628540203047)) (lf 69823216672815) (lf 122060556427466) (lf 1666398938913718322))) (node (node (node (lf 10134659219) (lf 3195139) (lf 10134659219) (lf 10134659219)) (node (lf 3288719399) (lf 139651399532616) (lf 3288719399) (lf 3288719399)) (lf 56630687948871) (lf 141302345441441)) (node (node (lf 50031738707987) (lf 3424565) (lf 50031738707987) (lf 50031738707987)) (lf 105015642742935) (lf 761933) (lf 62129453998121)) (node (node (lf 106113677910169) (lf 3457383) (lf 106113677910169) (lf 106113677910169)) (lf 1548349) (lf 122610110881943) (lf 110620845065368920025317422)) (node (node (lf 1035927981531660455) (lf 139649252048936) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 140200551866527) (lf 139103053766861) (lf 17249018041))) (node (node (node (lf 30238650343447) (lf 3293453) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040452263) (lf 131955757547606) (lf 16040452263) (lf 16040452263)) (lf 1035945575865442498) (lf 7181459491)) (node (node (lf 2214830107) (lf 3277117) (lf 2214830107) (lf 2214830107)) (lf 66524279136281) (lf 7449862223) (lf 136904835899561)) (node (node (lf 6644097059) (lf 3449251) (lf 6644097059) (lf 6644097059)) (lf 106115557187765) (lf 53332287234073) (lf 140203773452463)) (node (node (lf 128104984289447) (lf 102266795671606) (lf 128104984289447) (lf 128104984289447)) (lf 11806208975238779568160) (lf 69825364451415) (lf 2072701)))) (node (node (node (node (lf 1122313) (lf 1153061708313116862) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 125356808634426) (lf 102815948431523) (lf 102815948431523)) (lf 7121298999747529801888) (lf 140202699579599)) (node (node (lf 963870386419859607) (lf 3277083) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 132504104607917) (lf 131956697071716) (lf 132504104607917) (lf 132504104607917)) (lf 128107132035209) (lf 13208364209916567142438)) (node (node (lf 2214846491) (lf 3424599) (lf 2214846491) (lf 2214846491)) (lf 136901614297257) (lf 12396716465226540220488) (lf 15772237994)) (node (node (lf 125905692598437) (lf 102264782405656) (lf 125905692598437) (lf 125905692598437)) (lf 1564735) (lf 52233044189267) (lf 132506789224625))) (node (node (node (lf 148439304618014) (lf 141304224555201) (lf 148439304618014) (lf 148439304618014)) (node (lf 401453) (lf 136352327729216) (lf 401453) (lf 401453)) (lf 112713432342723) (lf 123710025212113)) (node (node (lf 119309428007063) (lf 3457321) (lf 119309428007063) (lf 119309428007063)) (node (lf 11363464594523139899412) (lf 138555109113976) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129207314784459) (lf 62129454243913)) (node (node (lf 12819095703) (lf 3490145) (lf 12819095703) (lf 12819095703)) (lf 94905178124558541550665754) (lf 6107586627) (lf 69826572574827)) (node (node (lf 96218610196643) (lf 102265856147496) (lf 96218610196643) (lf 96218610196643)) (lf 106115691405487) (lf 122060489179290) (lf 2072805))) (node (node (node (lf 1220629) (lf 3350935) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 1867876) (lf 7449468971) (lf 7449468971)) (lf 118210990497987) (lf 9445746397716005191840)) (node (node (lf 120407194837147) (lf 3359031) (lf 120407194837147) (lf 120407194837147)) (lf 855785096552431766) (lf 14027432133) (lf 128108608659657)) (node (node (lf 123705863938201) (lf 3342701) (lf 123705863938201) (lf 123705863938201)) (lf 33539064504349) (lf 122060287959190) (lf 132507192090799)) (node (node (lf 31338833174565) (lf 109963242962996) (lf 31338833174565) (lf 31338833174565)) (lf 9371810785588751548590) (lf 1135030266232520908) (lf 141303956185273))) (node (node (node (lf 47832447049751) (lf 3244303) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737416622121) (lf 123159932829786) (lf 35737416622121) (lf 35737416622121)) (lf 57730333745161) (lf 6778806309)) (node (node (lf 4093911069) (lf 3408193) (lf 4093911069) (lf 4093911069)) (lf 31339638497305) (lf 14966989007) (lf 132506789159081)) (node (node (lf 11476967587) (lf 3391869) (lf 11476967587) (lf 11476967587)) (lf 103916399665325) (lf 12691900403601495359512) (lf 9372026984762365821102)) (node (node (lf 97318121808009) (lf 117659958689846) (lf 97318121808009) (lf 97318121808009)) (lf 106115691421873) (lf 69825364418591) (lf 141304224522429)))) (node (node (node (node (lf 11275534473) (lf 141304359002353) (lf 11275534473) (lf 11275534473)) (node (lf 129204361715875) (lf 136351925076026) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933327044768) (lf 9371954918370892693662)) (node (node (lf 13745439023113) (lf 3359011) (lf 13745439023113) (lf 13745439023113)) (node (lf 1080969475564880044) (lf 128658296356966) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 8560262138234951729288) (lf 130857454854342)) (node (node (lf 2080595991) (lf 3178841) (lf 2080595991) (lf 2080595991)) (lf 136902151184565) (lf 132506252353743) (lf 8389484645)) (node (node (lf 1026919682362613922) (lf 117657945423896) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 35738356211759) (lf 104576584825608357357961242) (lf 1153054011731607728))) (node (node (node (lf 13825851550) (lf 141303419248833) (lf 13825851550) (lf 13825851550)) (node (lf 11611234469) (lf 117661166649416) (lf 11611234469) (lf 11611234469)) (lf 1026932878649893058) (lf 141302345490641)) (node (node (lf 7969822190145161576596) (lf 3244331) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846777897163456660) (lf 129207314768067) (lf 66528037642341)) (node (node (lf 1318945) (lf 3342691) (lf 1318945) (lf 1318945)) (lf 105016045559963) (lf 52232775721031) (lf 69826572574799)) (node (node (lf 127005338443943) (lf 117659019165736) (lf 127005338443943) (lf 127005338443943)) (lf 106115691372703) (lf 68725718605901) (lf 2039929))) (node (node (node (lf 86321931657363) (lf 3547567) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702699) (lf 2031736) (lf 11879702699) (lf 11879702699)) (lf 127008023060679) (lf 6913040483)) (node (node (lf 102815008776339) (lf 3506487) (lf 102815008776339) (lf 102815008776339)) (lf 31339772813353) (lf 1695823) (lf 132506789404841)) (node (node (lf 1008894837821505688) (lf 3457393) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 35738221977645) (lf 1777753) (lf 140203907735759)) (node (node (lf 89464347826474012186542088) (lf 123157382692916) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9371806279240076607646) (lf 1826911) (lf 8389615707))) (node (node (node (lf 87421443301523) (lf 3178773) (lf 87421443301523) (lf 87421443301523)) (node (lf 11215908654132681343016) (lf 136354072559706) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 128106595147973) (lf 128108474179749)) (node (node (lf 10805813403) (lf 3178821) (lf 10805813403) (lf 10805813403)) (lf 66524816023593) (lf 16040714443) (lf 9150634525732254580904)) (node (node (lf 29139809902627) (lf 3506557) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021021) (lf 136903762043081) (lf 7584211049)) (node (node (lf 8560118009301034123428) (lf 126456051843126) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744825) (lf 140202833862875) (lf 1720444884832075838))))) (node (node (node (node (node (lf 548883) (lf 141304358887647) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 139650191573046) (lf 1400875) (lf 1400875)) (lf 106115557171361) (lf 140202833862863)) (node (node (lf 118209782161559) (lf 3211543) (lf 118209782161559) (lf 118209782161559)) (node (lf 106114751783085) (lf 128657893703776) (lf 106114751783085) (lf 106114751783085)) (lf 128106595147913) (lf 61029942616103)) (node (node (lf 12684894365) (lf 3490127) (lf 12684894365) (lf 12684894365)) (lf 101717107974313) (lf 1712209) (lf 7181459499)) (node (node (lf 10773348923201055662114) (lf 3441023) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 139101174472861) (lf 136904298930329) (lf 141303419363561))) (node (node (node (lf 630829) (lf 141304358969537) (lf 630829) (lf 630829)) (node (lf 1053944579064430763) (lf 117660629778496) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13356277955) (lf 53332555800657)) (node (node (lf 84628054252200188107210760) (lf 3309861) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3557187603) (lf 131957099724906) (lf 3557187603) (lf 3557187603)) (lf 58829979639883) (lf 130857387475110)) (node (node (lf 10805829787) (lf 3490139) (lf 10805829787) (lf 10805829787)) (lf 136902151184537) (lf 1008921229322191048) (lf 8389533773)) (node (node (lf 56628003282983) (lf 128653061865496) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705591) (lf 122610379350171) (lf 811091))) (node (node (node (lf 1812127763) (lf 9482761497348356702400) (lf 1812127763) (lf 1812127763)) (node (lf 846773498580123812) (lf 131954818023496) (lf 846773498580123812) (lf 846773498580123812)) (lf 56630151028807) (lf 123709890896033)) (node (node (lf 50029725442067) (lf 3309873) (lf 50029725442067) (lf 50029725442067)) (lf 11437233557518980268054) (lf 5436448843) (lf 57731139051561)) (node (node (lf 53330676293657) (lf 3359079) (lf 53330676293657) (lf 53330676293657)) (lf 855787295844155546) (lf 12617969311018801217558) (lf 69826438324271)) (node (node (lf 127005875364007) (lf 131952670539816) (lf 127005875364007) (lf 127005875364007)) (lf 105015911309471) (lf 123709890977997) (lf 66527433523256))) (node (node (node (lf 98966516703378) (lf 3195149) (lf 98966516703378) (lf 98966516703378)) (node (lf 12819226795) (lf 125358687682646) (lf 12819226795) (lf 12819226795)) (lf 963883583378350274) (lf 6913024067)) (node (node (lf 981871590655615122) (lf 3440955) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524816023607) (lf 7449731147) (lf 132506789388489)) (node (node (lf 2885984291) (lf 3506547) (lf 2885984291) (lf 2885984291)) (lf 68723570810909) (lf 48934106505241) (lf 140203773485263)) (node (node (lf 128104447402149) (lf 136351522422836) (lf 128104447402149) (lf 128104447402149)) (lf 35738221944865) (lf 69825498701911) (lf 8255266907)))) (node (node (node (node (lf 1597587) (lf 140754603065566) (lf 1597587) (lf 1597587)) (node (lf 10994736881380318609451) (lf 117660227125306) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 141300197728417) (lf 122610245099679)) (node (node (lf 118209782210711) (lf 3162395) (lf 118209782210711) (lf 118209782210711)) (node (lf 132504104607919) (lf 139653010145376) (lf 132504104607919) (lf 132504104607919)) (lf 128107668906181) (lf 13208364209916567371846)) (node (node (lf 14832607389) (lf 3277139) (lf 14832607389) (lf 14832607389)) (lf 106115288719513) (lf 53331750395977) (lf 15973834922)) (node (node (lf 99517413499043) (lf 92369177608216) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808194401632412) (lf 1117012018962432152) (lf 132507191877809))) (node (node (node (lf 1679533) (lf 141304224751809) (lf 1679533) (lf 1679533)) (node (lf 368683) (lf 126456722931776) (lf 368683) (lf 368683)) (lf 1613893) (lf 12986944728738600452128)) (node (node (lf 101715631349911) (lf 3326247) (lf 101715631349911) (lf 101715631349911)) (node (lf 11363464596172608782372) (lf 136355548954736) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129206509478091) (lf 57731273498697)) (node (node (lf 10671579287) (lf 3375457) (lf 10671579287) (lf 10671579287)) (lf 9150449853405299277976) (lf 6107619411) (lf 13429734147099646853164)) (node (node (lf 10846928735012546469922) (lf 139648178307096) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 69823216672799) (lf 999920078253801626) (lf 2072825))) (node (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (node (lf 4228259887) (lf 1753174) (lf 4228259887) (lf 4228259887)) (lf 12027664488512367419458) (lf 141302345375905)) (node (node (lf 10404224882845128286226) (lf 3473717) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465954168998) (lf 14027432139) (lf 66527500509225)) (node (node (lf 123705863954585) (lf 3506535) (lf 123705863954585) (lf 123705863954585)) (lf 35738222026805) (lf 119311441649815) (lf 132507192090855)) (node (node (lf 1035927981531652258) (lf 100067638165556) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 140200551833775) (lf 139103053766813) (lf 16712016089))) (node (node (node (lf 47830836387863) (lf 3326221) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040583343) (lf 136353804124246) (lf 16040583343) (lf 16040583343)) (lf 1646665) (lf 106993846205060452603936802)) (node (node (lf 1946378261) (lf 3277119) (lf 1946378261) (lf 1946378261)) (lf 35737953542185) (lf 100949364644900102929465414) (lf 128108474212521)) (node (node (lf 6644129827) (lf 3187075) (lf 6644129827) (lf 6644129827)) (lf 106115557187757) (lf 66526963769369) (lf 9372026984762366017742)) (node (node (lf 101716168335497) (lf 105565330604086) (lf 101716168335497) (lf 101716168335497)) (lf 11806208975238511067168) (lf 69825364451407) (lf 1711436586065559612)))) (node (node (node (node (lf 40134926082057) (lf 1153061708313116862) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204227498147) (lf 126456320278586) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933595545776) (lf 140202699579551)) (node (node (lf 963870386419851410) (lf 3178785) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 132504104607913) (lf 136354743648356) (lf 132504104607913) (lf 132504104607913)) (lf 8560262142083443769540) (lf 13208364209366475784230)) (node (node (lf 2214846487) (lf 3473751) (lf 2214846487) (lf 2214846487)) (lf 136901614297241) (lf 114912858317001) (lf 130857655943338)) (node (node (lf 125906229469349) (lf 105563317338136) (lf 125906229469349) (lf 125906229469349)) (lf 35738356244535) (lf 52233044189211) (lf 1153054011731804368))) (node (node (node (lf 1433759) (lf 141303956250849) (lf 1433759) (lf 1433759)) (node (lf 368677) (lf 138551351017536) (lf 368677) (lf 368677)) (lf 125907571876035) (lf 141302345490653)) (node (node (lf 101715631349897) (lf 3522857) (lf 101715631349897) (lf 101715631349897)) (node (lf 11363464596172608667668) (lf 139654620758136) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 120410416439491) (lf 66527500755017)) (node (node (lf 14966579351) (lf 3514795) (lf 14966579351) (lf 14966579351)) (lf 94905178124558541550600218) (lf 6107586579) (lf 69826572574823)) (node (node (lf 100616656707747) (lf 105564391079976) (lf 100616656707747) (lf 100616656707747)) (lf 106115691405471) (lf 1810525) (lf 2072757))) (node (node (node (lf 29138736029715) (lf 3416479) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243495) (lf 1884262) (lf 4228243495) (lf 4228243495)) (lf 127007083520195) (lf 9445746397716005126304)) (node (node (lf 102814874558611) (lf 3408183) (lf 102814874558611) (lf 102814874558611)) (lf 104465886920854) (lf 14832771277) (lf 128108608659625)) (node (node (lf 123708011454621) (lf 3285391) (lf 123708011454621) (lf 123708011454621)) (lf 68723570860085) (lf 118761685827734) (lf 140203907735783)) (node (node (lf 57727649128485) (lf 1474612) (lf 57727649128485) (lf 57727649128485)) (lf 9371810785588751548574) (lf 1135030266232520860) (lf 1153058409375531192))) (node (node (node (lf 10256632915856673923090) (lf 3260687) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 62126769446959) (lf 125358956118106) (lf 62126769446959) (lf 62126769446959)) (lf 99135754527527676485877828) (lf 13134550210374361710628)) (node (node (lf 6241394717) (lf 3440961) (lf 6241394717) (lf 6241394717)) (lf 66524279119913) (lf 16040730831) (lf 136904835670185)) (node (node (lf 11476983971) (lf 3416479) (lf 11476983971) (lf 11476983971)) (lf 103916399665309) (lf 123709622509769) (lf 9372026984762097385646)) (node (node (lf 101716705222793) (lf 119858981978166) (lf 101716705222793) (lf 101716705222793)) (lf 106115691421857) (lf 105784551419033653416149022) (lf 140754468700348)))) (node (node (node (node (lf 13423018121) (lf 141304359002337) (lf 13423018121) (lf 13423018121)) (node (lf 129205167055019) (lf 138550948364346) (lf 129205167055019) (lf 129205167055019)) (lf 9445602263833815416992) (lf 9371950412022486253726)) (node (node (lf 31338296188951) (lf 3391779) (lf 31338296188951) (lf 31338296188951)) (node (lf 1080969475564880040) (lf 131956831289446) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 8560262142083443769480) (lf 130857454854310)) (node (node (lf 4228112411) (lf 3211609) (lf 4228112411) (lf 4228112411)) (lf 101716973658265) (lf 123709085556937) (lf 7181475917)) (node (node (lf 1026919682631049378) (lf 119856968712216) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 35738356211743) (lf 104576584825608357357895706) (lf 9445818464106941382832))) (node (node (node (lf 1543675923) (lf 9482770506747171700960) (lf 1543675923) (lf 1543675923)) (node (lf 12684992683) (lf 123158724870216) (lf 12684992683) (lf 12684992683)) (lf 125357748953282) (lf 123710025113761)) (node (node (lf 7969822186296669536392) (lf 3309867) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1499191) (lf 981897982156300482) (lf 62129454227529)) (node (node (lf 35736342749209) (lf 3375461) (lf 35736342749209) (lf 35736342749209)) (lf 103916399583387) (lf 52232641470535) (lf 69826572574767)) (node (node (lf 127005875314855) (lf 123156577386536) (lf 127005875314855) (lf 127005875314855)) (lf 140200686117047) (lf 68725718605853) (lf 8121024600))) (node (node (node (lf 99516071190675) (lf 3383707) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 2064508) (lf 11879702695) (lf 11879702695)) (lf 118211393151171) (lf 7181475939)) (node (node (lf 120407194820755) (lf 3522871) (lf 120407194820755) (lf 120407194820755)) (lf 31339772813337) (lf 5436465227) (lf 136904835915977)) (node (node (lf 1008911880453079196) (lf 3482023) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 35738221977629) (lf 53332287348809) (lf 140203907735727)) (node (node (lf 89464347826477860678565896) (lf 125356405981236) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1581121) (lf 53332690034775) (lf 8389615675))) (node (node (node (lf 100615582834835) (lf 3195157) (lf 100615582834835) (lf 100615582834835)) (node (lf 11216124826914795126824) (lf 138553095848026) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 119311039013063) (lf 15369543845)) (node (node (lf 10537361557) (lf 3342661) (lf 10537361557) (lf 10537361557)) (lf 66524816023577) (lf 14966972615) (lf 9150666052579047833768)) (node (node (lf 29140078338083) (lf 3539325) (lf 29140078338083) (lf 29140078338083)) (lf 106115557138605) (lf 119311441666201) (lf 62129856913457)) (node (node (lf 8560081976655523119240) (lf 128655075131446) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691323553) (lf 123710025195679) (lf 1720444884831944766))))) (node (node (node (node (node (lf 548899) (lf 141304358887615) (lf 548899) (lf 548899)) (node (lf 58827831894059) (lf 105565599039546) (lf 58827831894059) (lf 58827831894059)) (lf 141300197728441) (lf 140202833862815)) (node (node (lf 100615985488019) (lf 3227927) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030849709) (lf 131956428636256) (lf 132503030849709) (lf 132503030849709)) (lf 119311039013061) (lf 57731273252903)) (node (node (lf 14832378013) (lf 3178833) (lf 14832378013) (lf 14832378013)) (lf 101717107974297) (lf 53331750412365) (lf 61030076801067)) (node (node (lf 95119098552483) (lf 3473791) (lf 95119098552483) (lf 95119098552483)) (lf 7084401006900703232156) (lf 136903761928345) (lf 132507192074449))) (node (node (node (lf 147339658756124) (lf 141304358904033) (lf 147339658756124) (lf 147339658756124)) (node (lf 1053944579064422562) (lf 119859653066816) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13624713411) (lf 53332555800609)) (node (node (lf 88520954929301) (lf 3162407) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959873587) (lf 136355146301546) (lf 3959873587) (lf 3959873587)) (lf 58829979607107) (lf 1908841)) (node (node (lf 10805829783) (lf 3277149) (lf 10805829783) (lf 10805829783)) (lf 136901614182553) (lf 1080978823360118984) (lf 8389533741)) (node (node (lf 56628540153895) (lf 131951596797976) (lf 56628540153895) (lf 56628540153895)) (lf 69823216705583) (lf 121510733373595) (lf 811059))) (node (node (node (lf 5570224147) (lf 3162371) (lf 5570224147) (lf 5570224147)) (node (lf 1433647) (lf 136352864600136) (lf 1433647) (lf 1433647)) (lf 56630687899719) (lf 141302345474209)) (node (node (lf 50031738724379) (lf 3375413) (lf 50031738724379) (lf 50031738724379)) (lf 105015777091751) (lf 663629) (lf 66528037642313)) (node (node (lf 10625612834976808796184) (lf 3408231) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 103366643761306) (lf 12617996333166656798742) (lf 69826438291535)) (node (node (lf 819750800968704162) (lf 136350717116456) (lf 819750800968704162) (lf 819750800968704162)) (lf 140200551866551) (lf 139103322218715) (lf 17249018089))) (node (node (node (lf 98966516727957) (lf 3244301) (lf 98966516727957) (lf 98966516727957)) (node (lf 16040452267) (lf 126458199326806) (lf 16040452267) (lf 16040452267)) (lf 1035941177416278210) (lf 6913024035)) (node (node (lf 981886983952621714) (lf 3522875) (lf 981886983952621714) (lf 981886983952621714)) (lf 31339772715033) (lf 6375989319) (lf 132506789388457)) (node (node (lf 6644080675) (lf 3539315) (lf 6644080675) (lf 6644080675)) (lf 95507501207548606221221916) (lf 66526426882073) (lf 140203773485231)) (node (node (lf 101716705222823) (lf 138550545711156) (lf 101716705222823) (lf 101716705222823)) (lf 96716463925156082222497824) (lf 69825498701903) (lf 8255266875)))) (node (node (node (node (lf 1597603) (lf 140754603065534) (lf 1597603) (lf 1597603)) (node (lf 102816082665643) (lf 119859250413626) (lf 102816082665643) (lf 102816082665643)) (lf 106115288670369) (lf 140202699612367)) (node (node (lf 819742003801809042) (lf 3195163) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 106114751766697) (lf 126459138850916) (lf 106114751766697) (lf 106114751766697)) (lf 128106595131529) (lf 13208364209916567371814)) (node (node (lf 8117414157133615939732) (lf 3359063) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184567) (lf 62128917192781) (lf 130857655943338)) (node (node (lf 125905692565667) (lf 98966247473176) (lf 125905692565667) (lf 125905692565667)) (lf 9298010295745849426076) (lf 1117015867454455960) (lf 141303419314385))) (node (node (node (lf 13691617436) (lf 141304224686305) (lf 13691617436) (lf 13691617436)) (node (lf 3288703013) (lf 128655746220096) (lf 3288703013) (lf 3288703013)) (lf 55530236715075) (lf 12986944728738332016672)) (node (node (lf 119307817394327) (lf 3375401) (lf 119307817394327) (lf 119307817394327)) (node (lf 11363464596172608782356) (lf 138554572243056) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 120410282221763) (lf 57731273498665)) (node (node (lf 12819095707) (lf 3408225) (lf 12819095707) (lf 12819095707)) (lf 1531963) (lf 5839151171) (lf 1957999)) (node (node (lf 10847144907794660253730) (lf 98967321215016) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 96111964126363120197550110) (lf 122060556427418) (lf 2040037))) (node (node (node (lf 10403111059) (lf 3227907) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 1785946) (lf 7449485359) (lf 7449485359)) (lf 12027736550504451858498) (lf 9445746397716005191888)) (node (node (lf 10404368998033204142098) (lf 3506485) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465954168982) (lf 13758980293) (lf 132506789404901)) (node (node (lf 123708011454623) (lf 3539303) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311931) (lf 122609976533143) (lf 140203907735787)) (node (node (lf 1384489) (lf 102266661453876) (lf 1384489) (lf 1384489)) (lf 140200551833759) (lf 139103322218701) (lf 16712016057))) (node (node (node (lf 47832447000599) (lf 3162383) (lf 47832447000599) (lf 47832447000599)) (node (lf 8781505959783715651750) (lf 138552827412566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 48933703852103) (lf 1876069)) (node (node (lf 6241361947) (lf 3350935) (lf 6241361947) (lf 6241361947)) (lf 35737953542169) (lf 14027448523) (lf 136905372803273)) (node (node (lf 87650737709102135901454371) (lf 3219847) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557187741) (lf 66526426767385) (lf 9372026984762366017710)) (node (node (lf 128105521160359) (lf 109963377180726) (lf 128105521160359) (lf 128105521160359)) (lf 11806208974138999439392) (lf 69825364451359) (lf 17249050845)))) (node (node (node (node (lf 145140366901257) (lf 140203706269886) (lf 145140366901257) (lf 145140366901257)) (node (lf 129205167038635) (lf 128655343566906) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595545760) (lf 8265145767599913156766)) (node (node (lf 1253401) (lf 3211553) (lf 1253401) (lf 1253401)) (node (lf 864788446912544936) (lf 138553766936676) (lf 864788446912544936) (lf 864788446912544936)) (lf 7969930299079227113608) (lf 131407277777095)) (node (node (lf 4228128799) (lf 3490135) (lf 4228128799) (lf 4228128799)) (lf 106115288703145) (lf 123709085573321) (lf 7584178277)) (node (node (lf 810742502202319010) (lf 109961363914776) (lf 810742502202319010) (lf 810742502202319010)) (lf 35738356244511) (lf 51133398278171) (lf 1153054011731804336))) (node (node (node (lf 1695903) (lf 141303956250817) (lf 1695903) (lf 1695903)) (node (lf 499757) (lf 139650862661696) (lf 499757) (lf 499757)) (lf 125907840344261) (lf 123710025212065)) (node (node (lf 6789122479188201341064) (lf 3162411) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103915996881045) (lf 139654889193596) (lf 103915996881045) (lf 103915996881045)) (lf 129206509461699) (lf 66527500754985)) (node (node (lf 14966841503) (lf 3195235) (lf 14966841503) (lf 14966841503)) (lf 94905178115550791936065562) (lf 12470404365078690807826) (lf 62129856897103)) (node (node (lf 127004935774371) (lf 109962437656616) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117051) (lf 68725987057755) (lf 1876149))) (node (node (node (lf 29139004497941) (lf 3449251) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468967) (lf 1917034) (lf 7449468967) (lf 7449468967)) (lf 118211393167559) (lf 9445746397715736690848)) (node (node (lf 120407060603027) (lf 3424567) (lf 120407060603027) (lf 120407060603027)) (lf 1515577) (lf 14832738501) (lf 136905372803303)) (node (node (lf 123708011454617) (lf 3309935) (lf 123708011454617) (lf 123708011454617)) (lf 68723570860077) (lf 999917878962077846) (lf 132507192058063)) (node (node (lf 89462576903014139050622984) (lf 117659824472116) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9371810785588751483038) (lf 1135028616763637916) (lf 8523849851))) (node (node (node (lf 10256777031044749778962) (lf 3293455) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 62126769446957) (lf 128657491050586) (lf 62126769446957) (lf 62126769446957)) (lf 114912455614661) (lf 15638241477)) (node (node (lf 4093878293) (lf 3522881) (lf 4093878293) (lf 4093878293)) (lf 66524279119897) (lf 13893198023) (lf 9150666052579048063176)) (node (node (lf 93469629776035) (lf 3441021) (lf 93469629776035) (lf 93469629776035)) (lf 139100906021045) (lf 136904298930391) (lf 9372022478413690945710)) (node (node (lf 128105521225897) (lf 123157516910646) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744829) (lf 123710025195735) (lf 2089087)))) (node (node (node (node (lf 13423149193) (lf 141304359002305) (lf 13423149193) (lf 13423149193)) (node (lf 129205167022243) (lf 139650460008506) (lf 129205167022243) (lf 129205167022243)) (lf 5033730115) (lf 1843297)) (node (node (lf 48930482233365) (lf 3522851) (lf 48930482233365) (lf 48930482233365)) (node (lf 3691421747) (lf 136354877866086) (lf 3691421747) (lf 3691421747)) (lf 8560262142083443753096) (lf 1071984270166769830)) (node (node (lf 6375596059) (lf 3227993) (lf 6375596059) (lf 6375596059)) (lf 136901614280857) (lf 132505178579145) (lf 8389484621)) (node (node (lf 1026919682631073957) (lf 123155503644696) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 69823350956087) (lf 104576584816600607743361050) (lf 1153054011328954544))) (node (node (node (lf 1812111379) (lf 9482770506747171700928) (lf 1812111379) (lf 1812111379)) (node (lf 11879686309) (lf 125357748158536) (lf 11879686309) (lf 11879686309)) (lf 125358017388738) (lf 141302345490593)) (node (node (lf 7969822190145161576584) (lf 3178801) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339772698647) (lf 1053955576194228418) (lf 62129454227497)) (node (node (lf 53330676293663) (lf 3391845) (lf 53330676293663) (lf 53330676293663)) (lf 105015911211163) (lf 52232641470487) (lf 69826438324327)) (node (node (lf 100617059360931) (lf 125355600674856) (lf 100617059360931) (lf 100617059360931)) (lf 140200686117039) (lf 68725987057741) (lf 8121024568))) (node (node (node (lf 99516339658901) (lf 3227913) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819243183) (lf 2080894) (lf 12819243183) (lf 12819243183)) (lf 127007486173379) (lf 6778806339)) (node (node (lf 120409073901723) (lf 3277113) (lf 120409073901723) (lf 120409073901723)) (lf 66524279136309) (lf 5436465223) (lf 136904835915945)) (node (node (lf 1008911880453079192) (lf 3359091) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 68723839311925) (lf 66526963769431) (lf 140203773485287)) (node (node (lf 97318121824421) (lf 126455917625396) (lf 97318121824421) (lf 97318121824421)) (lf 35738356260913) (lf 53332690034767) (lf 8523833451))) (node (node (node (lf 118207768879251) (lf 3227925) (lf 118207768879251) (lf 118207768879251)) (node (lf 11216124835161333678124) (lf 139652607492186) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 128107132035271) (lf 127558718357668)) (node (node (lf 12684861595) (lf 3211591) (lf 12684861595) (lf 12684861595)) (lf 66524279021593) (lf 16040714439) (lf 9150666052578913616040)) (node (node (lf 55528894275619) (lf 3359103) (lf 55528894275619) (lf 55528894275619)) (lf 106115557138589) (lf 136903762043033) (lf 62129856716849)) (node (node (lf 8560118005452542083208) (lf 131953610063926) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744817) (lf 123710025162959) (lf 14093884496544365527102))))) (node (node (node (node (node (lf 141841429446674) (lf 141304358756543) (lf 141841429446674) (lf 141841429446674)) (node (lf 58827831861283) (lf 109963645616186) (lf 58827831861283) (lf 58827831861283)) (lf 106115557105825) (lf 122610245099727)) (node (node (lf 118208171532435) (lf 3277079) (lf 118208171532435) (lf 118208171532435)) (node (lf 106114751783081) (lf 136354475212896) (lf 106114751783081) (lf 106114751783081)) (lf 128107132035269) (lf 61029808365639)) (node (node (lf 12684861589) (lf 3211601) (lf 12684861589) (lf 12684861589)) (lf 136901614297269) (lf 53331750412361) (lf 131407411765419)) (node (node (lf 99517145063587) (lf 3506559) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808194401697964) (lf 1008925627905540248) (lf 132507192074417))) (node (node (node (lf 1417373) (lf 141304358904001) (lf 1417373) (lf 1417373)) (node (lf 3288703019) (lf 123158187999296) (lf 3288703019) (lf 3288703019)) (lf 13624729795) (lf 12986944728738600517712)) (node (node (lf 101715094462613) (lf 3211559) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959840787) (lf 138554169589866) (lf 3959840787) (lf 3959840787)) (lf 113813212455107) (lf 62129454243941)) (node (node (lf 12819112095) (lf 3318163) (lf 12819112095) (lf 12819112095)) (lf 9150449853405433594024) (lf 1080987069898670284) (lf 8389435469)) (node (node (lf 56628540137507) (lf 136349643374616) (lf 56628540137507) (lf 56628540137507)) (lf 69823216705567) (lf 122610245001371) (lf 679987))) (node (node (node (lf 5570256915) (lf 3187075) (lf 5570256915) (lf 5570256915)) (node (lf 3288719403) (lf 138551887888456) (lf 3288719403) (lf 3288719403)) (lf 56630687883331) (lf 123709622460577)) (node (node (lf 50031738740763) (lf 3391797) (lf 50031738740763) (lf 50031738740763)) (lf 105015777091735) (lf 630853) (lf 66528037642281)) (node (node (lf 10625756950164884652056) (lf 3424615) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 104466155389082) (lf 12617996332616565440534) (lf 69826438291503)) (node (node (lf 1035923583082487970) (lf 138549740404776) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 140200551866543) (lf 123709890977949) (lf 17249018073))) (node (node (node (lf 1237015) (lf 3260685) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 128657222615126) (lf 12819226791) (lf 12819226791)) (lf 1035945575865450695) (lf 7181459523)) (node (node (lf 1286173) (lf 3178813) (lf 1286173) (lf 1286173)) (lf 66524279136297) (lf 7449731143) (lf 136904835899593)) (node (node (lf 3422871587) (lf 3252619) (lf 3422871587) (lf 3422871587)) (lf 95509714830349899919622172) (lf 66526963769417) (lf 140203773452495)) (node (node (lf 97318121824393) (lf 139650057355316) (lf 97318121824393) (lf 97318121824393)) (lf 11806208975238779568176) (lf 69825498701855) (lf 8255135803)))) (node (node (node (node (lf 13020446866) (lf 140754602934462) (lf 13020446866) (lf 13020446866)) (node (lf 129204361732267) (lf 123157785346106) (lf 129204361732267) (lf 129204361732267)) (lf 141300197630113) (lf 140202699612319)) (node (node (lf 963857191877664914) (lf 3244315) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 132503030833321) (lf 128658162139236) (lf 132503030833321) (lf 132503030833321)) (lf 128107668971721) (lf 13208337187768711561254)) (node (node (lf 1302559) (lf 3408215) (lf 1302559) (lf 1302559)) (lf 101717107875993) (lf 62128917192777) (lf 130857655943338)) (node (node (lf 99517413531813) (lf 100065759117336) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808193998979228) (lf 1794139) (lf 141303419314353))) (node (node (node (lf 385055) (lf 141304224686273) (lf 385055) (lf 385055)) (node (lf 4094042157) (lf 131954281152576) (lf 4094042157) (lf 4094042157)) (lf 1459208065542299714) (lf 12986944727638820388896)) (node (node (lf 101715094462601) (lf 3408169) (lf 101715094462601) (lf 101715094462601)) (node (lf 11363446580124630417428) (lf 139654083887216) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129206375243971) (lf 66528037642343)) (node (node (lf 14966579355) (lf 3440993) (lf 14966579355) (lf 14966579355)) (lf 94905178124558541550665770) (lf 5839151123) (lf 62129856929895)) (node (node (lf 10847144912193109418018) (lf 100066832859176) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 106115691405495) (lf 120960977551514) (lf 2039989))) (node (node (node (lf 84672462880915) (lf 3260675) (lf 84672462880915) (lf 84672462880915)) (node (lf 4228243499) (lf 1835104) (lf 4228243499) (lf 4228243499)) (lf 113812943986883) (lf 8302034753247350751392)) (node (node (lf 102815008792731) (lf 3522869) (lf 102815008792731) (lf 102815008792731)) (lf 101167352037526) (lf 14832738507) (lf 136904835916005)) (node (node (lf 106113677893785) (lf 3309933) (lf 106113677893785) (lf 106113677893785)) (lf 33539064504365) (lf 122060287959238) (lf 132507192090831)) (node (node (lf 26940786663461) (lf 105565196386356) (lf 26940786663461) (lf 26940786663461)) (lf 7084410014100092207262) (lf 139103322218653) (lf 141303956185305))) (node (node (node (lf 47832446984211) (lf 3211535) (lf 47832446984211) (lf 47832446984211)) (node (lf 1450033) (lf 139652339056726) (lf 1450033) (lf 1450033)) (lf 57729796874311) (lf 7047258211)) (node (node (lf 2214830101) (lf 3375425) (lf 2214830101) (lf 2214830101)) (lf 66524816023605) (lf 14027448519) (lf 136905372803241)) (node (node (lf 11208532131) (lf 3375485) (lf 11208532131) (lf 11208532131)) (lf 139101174472891) (lf 12691792317210438467608) (lf 8855513644349823500462)) (node (node (lf 101716705222821) (lf 1490998) (lf 101716705222821) (lf 101716705222821)) (lf 106115691421881) (lf 69825364418639) (lf 17249050813)))) (node (node (node (node (lf 110512261243017) (lf 141304359002361) (lf 110512261243017) (lf 110512261243017)) (node (lf 102816082649251) (lf 131953878499386) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595480224) (lf 9371954918371161129118)) (node (node (lf 18143619768341) (lf 3277089) (lf 18143619768341) (lf 18143619768341)) (node (lf 1080961229026328744) (lf 139653278580836) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 8560226109437932765320) (lf 131407143297191)) (node (node (lf 6375612447) (lf 3539287) (lf 6375612447) (lf 6375612447)) (lf 106115288703129) (lf 132505178595529) (lf 8389533803)) (node (node (lf 1026915284316102818) (lf 1245208) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 69823350956091) (lf 104576584825608357357961290) (lf 1085498367650955440))) (node (node (node (lf 1695919) (lf 141303956119745) (lf 1695919) (lf 1695919)) (node (lf 11879686315) (lf 1638472) (lf 11879686315) (lf 11879686315)) (lf 112163609419970) (lf 141302345490649)) (node (node (lf 7969714099905612644488) (lf 3195179) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12148056213) (lf 129207314800843) (lf 57731273269289)) (node (node (lf 8191210140627843104918) (lf 3309923) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559979) (lf 1761367) (lf 62129856897071)) (node (node (lf 100617059377319) (lf 1376296) (lf 100617059377319) (lf 100617059377319)) (lf 106115691372719) (lf 53332555816989) (lf 138555109966004))) (node (node (node (lf 1243008891927830546) (lf 3482023) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 7449600047) (lf 1966192) (lf 7449600047) (lf 7449600047)) (lf 127007486189767) (lf 9445746396616225063072)) (node (node (lf 120409073885339) (lf 3473719) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558581) (lf 990906280989769924) (lf 132506789404873)) (node (node (lf 864779649745649816) (lf 3408241) (lf 864779649745649816) (lf 864779649745649816)) (lf 68723570860061) (lf 122060220711062) (lf 132507192058031)) (node (node (lf 89464347826477860678582308) (lf 119858847760436) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9371810785588483047582) (lf 1135030266232406172) (lf 8389615723))) (node (node (node (lf 10256777044239291965458) (lf 3326223) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 62126769446953) (lf 131956025983066) (lf 62126769446953) (lf 62126769446953)) (lf 119310502125765) (lf 15638241445)) (node (node (lf 6241361941) (lf 3547567) (lf 6241361941) (lf 6241361941)) (lf 35737953443865) (lf 14966972619) (lf 9150666052579048063144)) (node (node (lf 1351717) (lf 3473789) (lf 1351717) (lf 1351717)) (lf 139100906021037) (lf 123709622509721) (lf 1974385)) (node (node (lf 6789194545579406164104) (lf 125356540198966) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691389105) (lf 123710025195727) (lf 1720444884832075870)))) (node (node (node (node (lf 368669) (lf 141304358969585) (lf 368669) (lf 368669)) (node (lf 837765199746654370) (lf 109964048269376) (lf 837765199746654370) (lf 837765199746654370)) (lf 5570617411) (lf 53332690051161)) (node (node (lf 48929945329673) (lf 3178789) (lf 48929945329673) (lf 48929945329673)) (node (lf 3959857203) (lf 138553901154406) (lf 3959857203) (lf 3959857203)) (lf 1663051) (lf 127558852591782)) (node (node (lf 4228112407) (lf 3359067) (lf 4228112407) (lf 4228112407)) (lf 106115288604825) (lf 132506252353741) (lf 8389484589)) (node (node (lf 1368103) (lf 125354526933016) (lf 1368103) (lf 1368103)) (lf 69823350956079) (lf 104576584825607806998102042) (lf 1007699))) (node (node (node (lf 3422724115) (lf 9482770506747171569856) (lf 3422724115) (lf 3422724115)) (node (lf 12685025453) (lf 126457259802696) (lf 12685025453) (lf 12685025453)) (lf 125358017413317) (lf 141302345474265)) (node (node (lf 7969822190145161560200) (lf 3211569) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11437260579666835947558) (lf 1053962173398221003) (lf 66527500738633)) (node (node (lf 53328528777241) (lf 3424613) (lf 53328528777241) (lf 53328528777241)) (lf 104466222637226) (lf 12617996333166656897094) (lf 61030076833839)) (node (node (lf 127005338427555) (lf 126455112319016) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117023) (lf 68725987057693) (lf 8120893496))) (node (node (node (lf 85772108734610) (lf 3293449) (lf 85772108734610) (lf 85772108734610)) (node (lf 16040468655) (lf 119861129461846) (lf 16040468655) (lf 16040468655)) (lf 127008023044291) (lf 6778806307)) (node (node (lf 120409073868947) (lf 3359035) (lf 120409073868947) (lf 120409073868947)) (lf 35737953558569) (lf 6376005711) (lf 128108608430249)) (node (node (lf 1335331) (lf 3391859) (lf 1335331) (lf 1335331)) (lf 68723839311901) (lf 53332287348761) (lf 131407411994831)) (node (node (lf 101716168335525) (lf 128654940913716) (lf 101716168335525) (lf 101716168335525)) (lf 35738356228129) (lf 69825498701915) (lf 8523833435))) (node (node (node (lf 100615985504407) (lf 3277077) (lf 100615985504407) (lf 100615985504407)) (node (lf 11216124835161333661736) (lf 125359358771296) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 114912455614601) (lf 1892455)) (node (node (lf 14832345243) (lf 3227975) (lf 14832345243) (lf 14832345243)) (lf 94300641436780481776779288) (lf 16040845519) (lf 1925227)) (node (node (lf 29140078370853) (lf 3383707) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472885) (lf 136904298930377) (lf 62129454063665)) (node (node (lf 8560118009301034123400) (lf 136351656640566) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744801) (lf 140202833862871) (lf 1720444884026638398))))))
set_option maxRecDepth 524288 in
private def p2438425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a3a5d1c3af05992e860dd869a973f0f141a04b9d8bc61fea5cdc61117331d9c4054b9788b21a625a6c1bb16992e5613380389727231c47848e789c21fda1b3c8e706cd231e4b988c6972315cc2a84b8f8d661f025c6c5f50aa12e2e29086f10f3924f64b9893c97132bfc4564b87926622225c2c73d0d252346468897f11dd2e0e34187bc970322f4445c96b11152dfe2ba855096fb1fec27487f896f717fc4074b7980620334437888d92da22325bbc7390fed2dd6149841896e70c441664b71860e0b32458c34d0fd5215e42b88b096df1ea4462897f12b92db630384b70b612dae1b7834096d31d4c4064b6788be155a4b8c97312e12d960dd82ce96c72bfc462485390a625125b0c5d90aa12d7e18082cc96bb1ad43e04b5b8c16155a5acc6a90f812d5e149841a96ab21644674b5386420a4c0ff4b518ea6202a5a7c38100592d3618182ce92fb25fc4be4b4b8c12155a5a4c5b50fd522a64b388a891bf0cbc42dc85b11bd2d1e488896913052d1622c869e91ff259c47f4b438cc21ea25a0c29f06a60aaa59fc97f1285215614e897d1306216c42a88c511de235415683e9012e0b02576c4fd15d92cf63b484fd00712cd610e871296271d5401c4aed84d600e256ac81f10150dd656a8a830fae1f745448a8b06ea2bb4405881916252bb656a8a830fc629c43ee8a8b164e0f1c1ba87d715121ec44068a7f10322cd21bacad515061f5c54487dd15162bb440487e314e22c9c132833f06de289c3ad8a850ed22a043d58375150d2bb65768ad515061f7454587e314e22cf459f8b36967b2bb456a8a830fc629c459e8b3f89f216a21bacad515061f5c5448375162e276259ecad515061f7454587d71512203c3f78ad515061f8c538833f0682099459dc0dd00712ce61068342966f0f241e3803895db2b5454187d715121f8c53885c90b9600b41bb8b37067e0d0410680dd15d92cde56a8a830fc629c43ee8a8b07920f1c01c8b270fae2a243d88a7f0fae2a243ee8a8b16662cd638a8a8496671d64597c81910152c4e54287b116252cb6038806f15d52ca646b894992b62522589c71514fd2bbe19e85b095db2bb401c4adb819e0d0256acb2d15122b6c5458b1315de2ca456a8a6096531c1c10d821d042a2c4401c84f5096a13dc2ab800f102a202c03e83b509560124026833702ba1fb4086802c96230f24309881495b72cb45448aef1626086c10e82150fbe2c4453884b9096e12c40078039005a037c2e58b2e95ab2c4c5778215165a2a2456d8379005a133c1b78a2715aa2ca256dcb2d15122b6c5968a8916262bbc383821b16660ed41e48a27007213dc4058ad5902e2b545434b3396262bbc10a84cf005a2cc607f8340965b2bbc589821b043a08543ea87d9151629c425c84b70962003c01c802d165a037c1e4810b06812cbe1a081350b592cb65778b13043608743ea87d9151629c425c8b27001e2cae06f85ac96532c4c577870704362ca454487f3066e2c444068a8a96531f543ec8a8b14e22c9c4054b1d80da0b02583c1a5057d2bbe589821b042a2c745778a8b0faa1f7c5448a7101ba035c01c802d0e12172427f85a895df2c745778a890fb229c406e8b2895df2bbc5838adb95b61fca577cb13163a0cf43848b0d025e2bba58ecb07163a16c453887df15160d041e48b29961a1c2258ecb071626086c10a8b1d14e21f7c5458709163f20241a04b1d8b5e2c9c54587d515122c742e5802c960f2c4c10d833b163e2a2c5838a890fb229c42d88b278c1e183401c4b07963e2a2c589833706de0dd451389d916462a143d887ab14fe2c1c5434b2585de1ef2591c81916431d344064b1f96260cec10a87d50fbe2a245388379005a2c762e485ae963717240164b1396362a2c5898b0d0e152c4e58d8a8b16260f241a34b1b96261c441a28b118faa2a241bc8b1096272c6c07e8b1301ba1c2c5868a8b16221c42589cb1316370cfc385812d04d600e458cc4f90e212c4e53887d915121f7c5458711067203f41b7837706ea289c01689d909562c4c097870b0e9a1d745428a81162e2a1c40b880e962f0bbc56e4b1582ee05d2589ca710fbe2a2c01c87650e152c463ea87df151229c41bb8b0f896200b2586c76516171d8c01c4b0990de212e012884b10c52c1e1778ad6960b1cbc3464845908a001a581c4b90e212c060038025108a25ac4304aff92fe2342482c86d12d6241257ec4b715f718342d44af986d20d0257bc3a30ff12bd622c854e95b71ecc4ec87ab150e207456d82ef144d2bce2278af1896610a2576c7dd0fc62a2c538860d15da13e42d885a9067a2bbe3f6880e95db202c40a87ed067a16b2575c1a703522ba60038031109225b44374ae790de00c2572c72115092b8e42a897495c310943844adb903620645428add1502205c40e8a2715aa2b6c5304adf8106154a56ec6af0f792b6e3de87bf0d4a1b142ac8a3b08b2153c401869895b306ec34f4ad78d721ef256acad505de1ecc4ec4ad58a6e2b4e55c87be95a30b8c3df4acf8d5e1eea566c9dd0d5e2782565c2ef13d52b264f58ac785f226ba562ca530d5e295a561cac314c2159c51c4ac38aba158451d4ac193da15844f84abf957a27ac17789ca957b0b7417189ce95772aec5498a9d0d4e2aaa55dcabb151a1abc5484abb8d521ae454d4ab994b22ade525855d149d) (ReplayFast.packedGroup 6 0x1f3c0f48d238832104c081815899f3153c2ec8607149a1f7c69187d3106a1eb467c4d238dd21bbc67cca5114ae1ccc64c8cf89a0b1bcc2bc8d2299e30c2416581bb14a606cc0db819f0ab234945258d29132e33c451b855b149e20dc0aa87d303d21062678c3091a4a292c69489970ab21bcc68287d314a220d432c8cf514ae260c39986a719e134a62ac855f0ac6293c51b88371a4f1bcc3e94d179046345a692c5590612020c0458089132e00e4007845b0a9e17f45278569146e1bcc691c7d31a4320d44158d1f8f5a346e52b8cfb14b5342618482cb036606dc5d187b91a12156468d8a4b157215842b28a37132e01ec00b8cd902aa003c05f8039089e145424d81e9082234761b4836d00c5346e2ac8083011602244cb8039001e15ac22d8a4f0bfa153a68cc4b50e11345e406880f09fe345609980389a2714ac5264d1191ce265a687c8390a421e6a686c41106da0dac0168d0b8a3a1e5a684c309059606ec52981b3036e2e8c3dd86a5158a1aa43598a51146e1ed44e988e7132e01ec00b8cd9001e00e422784330a2e125a683c5210f393416184807b002e33640078039089e10cc24c4d0385aa0b744e98369082134063858a5499ff09843854cfd85de0b7451083af13dd33ee3908a5099f31964399868c99ef1c8452b4cf5906a20ac41b882314ae296c5278a5d0faa32dc5ce87330722294c679c1bb059533c64b489470d1933be15283a3066133b61cb89ea99d7070416943d388ae1a7a1e8c3d300660f42674c975125e16fc3f580f10c51339e1d58ce58be21fea671c06d0ac6150a670c46319bf13bc27e879699bb0f0c57645cf8b9a173c01645e18bc218b426e853e87eb10141fa82ca870b00a4015838499b704d41ea4cd9877201fc1664cd7942a0d345164cd585be0a941c982be99a7257c3d44cd18eb60f1c4064ccf879a203a666c25d0f29332e12e879899930a7c14e89e8998b00e459b8cc4998f0f34662c613101d330e09885569983196432d8a9890db25ac4364cbf884a12f2627c7a9189e14fa65ec81510160ed44214cbb853e0aaa65cc817101532de3ea8c38996b08743884cb38e961e5a658c4b90e1124fe4b4893e995332a44c24caf873a32ae14e8c1d05ae32aa480c9691201311e2208c46995b198439e8c64995725d462e82c091b723dc46d4ca992921a2a620c00b009a3102653c7dd0ff132963ae880a988f311c3844ca38f421fe2650c08d193f01341a04b5190322d4264ec445193714fc34589139292244a64ccc5b0fed325e0da869a992b1ec42ea4c938e5a1c224adc49f0e1125664ad895899230e5c3fc4c8f98a60b02596c2c1165a0afa438c87100613236371879c991720bc3cc4c898d4a1eea643c81d17ed24c64998930990b002c06f8c4098ff050c6248c7f0c51320e1a487ea99031f6c1a987ea91631f6c4584c7f91d624aa63ec5650f7d31ee0b9822098f31cb43cc4c7796aa0aaa63acbc30fd531ce5e187f698e318a43f5897112591cbe3978c6f8cc21a2a636c6c50f752e9e2b58ba698d71e0c3844c698d721eea633c1430c5131960d2868c90a706943d4868d10a6257a631c39d177a318615f8c5f930631764b488d498b7260c62cc969128d315e041830b0179315604180bc98a7245449988d898a301940274c4f921e25cc4af4c4d87221fea625c181056531260368540988f1cb43454c458e5a202a621c1c10d45310625e85b0987f262447ac3e910b3216447a4c3d897a16ba61dc73d0d1530e62f187f6986f0a941604c358d521eea619c73d0d1930c60368c2f87260b02616c72d0f2d21264b6884896132c240184c2b80da0b0a614c29d05812f263ee873d1791309e1a583e8984b0bbc14f834b055521864308024908f0b743df4845908e2112611c5590f753086222853e983f0eec20c4c1d86ba1faa4aac2f30f811d26018874910ea249c4aa47fd872e1ff21c4c425099a10f21c3c389004e0e1a60dc51f0f3930661848b4f837607fa1c1c383169d305e3ab81bf0d35305618482ca9827202c40783bf15d92f5e2308bd69823135421b4c0d88be303434c85570eae1d54607c08b00713036006845f18171a6434f87570389301e26a843c8d93301c36489b50d7a28f2364c6c90d7626f2604c7570f35301e5488a430d86270a602cc03147e1b0c4df4c038d561ab44da4c018aa211ec2ab4bff824a04c420b4b1b8b962c6a5fec45b08512fee1de88138eb6204a5fcc7590a2e1e6a5fbc3bb101d2fd618f815501792fce2c0865497e3115c34c4bef8bfa1932589c75716252fb636b869a97d715843dd4be98ac21efa5f3c5670f7d2f9616a87be97c70bbc3df4be18f3a097c3c94bdf830e2f760d881fc97b71acc3dd4bd988aa15525ebc7550d312f5635287bc97a71acc3de4bd18ab21efa5e7c6bf0f852f361d18b9c97971aa43de4bc9873a1fe25e3c19f0d352f1636387bc978725f44b74bc18e9a2b525dfc8eb11592ef61ce87fa97772d1c29f490d92d22442475c97f12190eb601883ad10e6254c4754bb9888a1a2a5abc5c50fe5239e17a87be89bf137c4734929862a2dd243bc31516ad2146494803110a221da5dbc35306612ed606f834697671ad43de48b390b222ca5d8c7450fed2ebe4be893a975b2b8c3f54bab88b2154a5d4c3bb16bd2e9e17d87be95c72b8c4644ba58cb2)) (q (ReplayFast.packedGroup 6 0x35b469087ab14b6360c6288a5705261064149879506421eb43e98a510e3229543ce87510e9e191c01c81490b0d3626323879c9b0f1ed44e94d85825210626c1c7ab14b61ba43778d8199ee29426bfc29d00da0b6c1618c530a8935f64b8890e9adb0c840518d210f5a314452b86ef05261f4c20984190aea15f43d7836b1a2e34e600d83471aea0802628c7ad1a7123663da8cfa8a971cb44068a5d06421ccc3988a5314aa1b743e987af0d321a6c2ba857d0a961c2c22f81b511b20cec007836d18a1356632c8a509a93295469ac71714b534a614986f10f29212642480069a3b355c20b40a381460c8452c8cf985aa1ef256dc75d1a5520ae396873d14aa1c2c10a87970436147428b802d15b600e2386cb9714a5028e48889ef10561ed44e98d35132e0b6c38680a30f5a296246ccd570829222600b8d1d19f120ae528882b1a6a22241498d5914ad222648889ef0e1a34d44cb882b08260da44e982db00222964051c5650f81004648889ef132e104c1b489d305b60a7420c813906d60d2403686f31a521f4c5b1857f0022345c0518347111235d449981f911b235b269ac82b0e1a14dc6bd8a591a6a20ac6bd80170e1a352468ec58102aa02fc68e84149af71bcc6bcc5850fa535de02580fb00c535d60b8819a9ae3005c05a4d4182e60cfa64fc0170b0a02f25b1c29d040207fc0bb819f05562d8c161482b9056327c38685370f5a35026a3c06d132d20ae64f870d0a6e20ac6a0ca591a6b33c43dd4c9f922227bc6a08d3508121c3429b8911193e351c0494d3594a220ac3868d351ae2295a69ac9110e1a14dc6ba8d349a3b012468e4d7586de104464f8125012520ae4158a509a5334a43d78997002e08046b9c1ff02de066c1208239067d35c641c8d4994b214dc69ecab90f751c3648889ef1a82292c3868a5308b235246aa8a591a7a35c26b5c41308320db46b4c12902b134f65258d490e1a294c36f891114a211646b58293050e295c6b48d3d1a6935ae22c86df082610646b1836906da0dac092808d02b200242b9819b0a9e07e42fe81b900713526525870d14a611646a48d6b14b235c661185529aa31cb434c4d499aa210241438a4b0e1a294c36f8459122235a46a44d6f8d3e35b60cf82c29ad315ec00b8081093600e4278854e9aa32944525870d14a61b7c6b18d5114b634d452b88391a96102c6b44d6b8af2154a6b4cd0d1acf1d2c6b2c71914a9358e36f84590af6005c0ff849b0372154c2a7808109e200e2386c91113de35043864d61834e19943464d098dd615ec00b814f1a1212726afc34906da0dac155802d02ee250e21a867c881f15ec00b80bb017a014420782af02ee0802386ca510e1a250c6ac8a5705261bc42098d5d86da0dac0168d5b8a3a1e726acc72114b60dbc2098415051a1fcc2e78d579a2e0d026aac6f30af21f4a4a1c70d14a224444f7882b128629626a9c73d0fed24162888905006135461b788311a95353610e833e9a970d0468b84109a7711442a9470d94a21c34525857b002e02f40a48d3b0af6005c05e89110cfe103c2058d4b0de207fc100816f0396098419f4d4b8af6005c05d80bd0202102c6a58a5919f224444f78a571a9a20ec56b82dd1a9f1ecc4e94d4d903a34d26a5c7af00c6012c1a0470d922227bc3868d418f6a274c3d68d4114b1352664f808d1a8f04ac1a04d3d86de105464f8125011934ee69d8a5b0e42295c14986f1082608040ff836906d605bc0cd4d3b802e15ec1b78413082a0a1c146814f007200b422a8513092a10c460387f28e1b24444f78a511a76296438689439286265a650c125081632824a1c2e90f791c365288d3d14ba244432c867f149615ec00b807d1a8e295c14986f1040207fc0bb819f02de003c0e5845104c209a424c842b071219cc386893b14aa25fc39e89430d19351e528891113de34ec52c872114b635163d98d4393a6350616e87bc9a7b292c69e880d101e1844662825f0eb6104c69b8a569a7f182440a4d3d903a296c4138cf69a77292c37985790fa620ae41a882b1a4734d452b4d17824603e40ac4d09886a00b2682c14d01ba04da67cc01702aa160405e4cf194b2292c2ac8ab90aca265c00b8bf4928f293c4188d3492230c2416581bb14a6342452c8d0512221a944a387ad0fa6294435586a7146e295c2bf85850526348a4a3c91106120b2c0dd8a531a1234c452c49119a0a33e452583091746342452c82cb036e345c52e8cf10376294c0d9819f00ce24444a387ad1a76295c37782930fa6104c05687af02060dac0ac819b0afe006c1004d3b9a12296469cca510f5634d269bc36f1a6b1c8452d4d0586122e8c6848a59059606ec5298125128e34c420c82931a0934c641a8d0594ae33d63538d24928f33e452583091746342452c82cb036e345c52e8cf10376294c0cf80671222106420a829314ae0dbc52d87ad19f524461848835106e33d452b8a4f13061ccc2f189691222251c2a087a30d1933e618482cb1a1229640dd8a531a0a28dc67c86ab1a4b1eb45284cf986122e8c04182cb033e06ec5298d0914b206dc68b8a5d0366022c01c8089001e341422d8cf90aea15245278d250f8e1eb43d58a5114b619643ea8d310d1a251c4b489830fee177c52684b30b5210a4699c4d5087d34c639687331a5f295c696c2930f2934ae38b8a549a4b) (q (ReplayFast.packedGroup 6 0x3472467c401080a102c20a8413050e211c05186a50c9229641498a570d7233d452848478ece00e4094880e8c930c8420a87d31af615fc6ab440b880a100405186a5122227bc324836f06da102c1b5840914b600b46908a591a06211c5288435119e2b6c3c4867d10de116434f81e1092d233e324836d06d600b4051854b080210141a4840906de296c690891113de29642058d03108e29441b489d3053a1a94414851b14ba34bc47b88cf1abd34be3ea897b13121fac3df87f70b6615642ec864e95b7295c52d8adb1075211e52c86b91ace295a324cd2114b2192441c8a4f1b8a10142008b13052610440a48d4a8c9310146908a590146295c35c8a5108021a9442388291a0e1924684c28719eb0a3467a8341067e34243b88221036a0f4a684c75f043a19f401c843301b1341e18f891113de29640518a570d722944244840508021a946508341067e341c3b880350a2a115c1e981eb093615cc048c09119e1341e20284010ebe087401c8db7025e04ac2ab8cf09943099419f46499a42296448889ef091210440aa8ca10c9233c652c8cf10f7d33d60c481dd1b6e1a7a423cd2114b2028c52b86b914a2211c2028401103a1d746a448478f6220ea415c7ad1b011a9e00b80be880b028c3528a53080a1a9c1b6836b005a211c52c882b1589211e3528cf514ae20ae1498d5a8d4f101405186a50d4e296456282931a0e3472353c3211056104a202c91113de294c2a580a30d4a101452c8ac50d52209c417883914a2297452d8a4f09121f54353834906d20db41b589d3005a0a7421a867d02ee0aac46788f712f626243f587bf0c3e1fda353c0a3080a29645628839122227bc52986a914a2122443784010f120a4c48889ef0912293c05186a51b8610446a580171a120644100440594a634c4051440181461a942028401146e1a9c52c86c51a5d1a9e51b86a50f5a294435d8d2e8803101405186a5122227bc423836913a6361c14984010d4e203452e8db314b20b745cb8a4b10de222463e89969b6735543e98d7b149615642bf89970d361a64527819f088237026c3c84706d2274c48889ef06d60db4016840501461a943ca8a570d4e004452c86b905ba29445cb886f086a1a6c34c81b908ae00e40a684191a1b077c33e486f95a62962008c3211aaa1eb46bd80111495211e05186a5108e0a4c6da86a6908f101405186a508260c8452c8db510dd1016051840505260a1c2048a57108e343451b86c51b662962686c0a30d4a211c20284091b69211e202882b85261a9e52b80a314a62b1435386379a4a2962202c0a3122227bc6908a59080a28dc36286bf14ae294441c8a4f0ace211a244c2dd1b0d101648889ef1a42296405186a5105612241b4836f06da1014205836b13a6340c0168d0d0c6d342e1558b6392d2232231bca591a16296c3528a5710761ae45288d2b086a146c1a4870b04360cec384867d0d361a6427a81e100722d8c24e80670c6e04da685c6a51a162b12244c48901461a946dac69b037236ea6cec5e9149912266908a5901462b1441c8a4f1b8a028c52986a914a22b1435287970a3a10443cb8489032200b40a78d4a89130804244867c9057348452c80a30d4a24444f788271052295c5628d9d0816340c34c845915a5152e05186a50e5a20ac6da8293051a295c2a58a59158a1b1435c880d146e294452e873114aa36e41b6802d086a19f46e5c1dd0d3536e61438db89b9303e420a454b8e5a028c352891113de0c842a5880d149629743998a530f5a1f4c34d86990f5e29442ac819f0882274c35d8a371af615fc4cb8a4f1b83178c6bf4db5814620ac39686a50f2a1de452b486f8d4a1e54562482b81461a9448889ef1b6a295c149883510722964527882b080a102c681886f17ce28da437c72d1a19218e3ea8da70e8200c4437896d10c63702415c0a31b6a295c41a8a5910561afc5288839149e159c4888dc793de211e3da884713a5370638f871d004920ae51b8db514ae20e4527883514b2209c52e82930e5a028c352882b14aa1cf45298dc50f2e0a4c6e04dc585aa370e18f89970ad61efa6e0cdbb03721a7423f81fe9b7f0834136482b8e5a028c352882b14a60cfc10d8dba905736d452b882714ba0a4c05186a5105536f621984289b771a6c34c8d411b6d36e619f821d1b6e1a626d9c6a50d361a646a08db31b6f115c2298d989b6b1de40514db3946e1aec6924d9d8eee028c352882314b22b143628a37102a1a6c34c81b908ae00e46a1c12f0681191e2958a4a8147191c52c80a3146e36746a14db18a3e194a6d7c0530141363610a833e9a87363448889ef0c8e29646d78a570526104c1b48d429b5f191c52c891113de350c3da8a510e421ecc52d486d90da00c268ec413063e34726d6c5f9101d36ae2ec880e98df11146374d8d8c8e29646c68a571072293c0518da99b1628da6d3c5bf1b4b0d8c3f54da384ae095415f4da18756367e2f387fa9b3b0c7c18a899713a615b44734d9b80aa0d8c1564d9181ee0ab26c6c64714b2028c51b8d9114b620c46c64d999b2a00e26c8c64714b224444f787211b2229426cbc7b114a1365606c834090d3009449388689b271b4c67d4d918f6a350a6c7c1090c9d036606c800e8c93104431e864902aa32842a84d8d949e362e2b387ba9b0716342a84d6d8b6a2932323c0a30642) (ReplayFast.packedGroup 6 0x254c433484f92a6213a003c953000d21d64b38874909b259c426491d92ce2472450c967114122164b3888490fb259c43e485d92ce2172335c96d0cd522de4b688b690f725b443d48b592d622d2452c96b114922064b58880920725a4481492192e6334a0b6c97302d9247e4b9892091c325cc470489d92fe2272435c97f10d523de4bf891e90e723dc43948e591ee2392275c93309d524564998922921724cc48a47a992ca1ea2484c9630f51240e4b087a8913b25743d4466b926a19aa44dc9390cd5226649b866a8a6b242c29a4875921214d2275c90309d505b644d816c90e722740b6486b913205b2018c8750061219e4398030804b21ac012486590ca0092427c8670049001e4278006909b2134003485585b6215267ec56117b51ff63f087fc979b1f845e64b858cc22e12678c3251af5327e1928c9e99b30c2c66c4bfb904e2fea65fc55d17c52bde3f08af698ef1f543fc4b43847235d24a3c4cd197d23662ba854e9193061c0c78220881708dc14c440582860bb41f443fd8216175c1e9c02b071d028e00b80bc802300441d883b300720ff405183d305262c4c36c879b09de1a621e9ca57014600441d789ef076a29741d883b300720e444af8a591192293c20587b313a60a7416e8c7707a61012244c4610d45102e52c80a300220ebc4f783b514ba0ec41d980390722296c46c872114a21b4c3da848913a61ef414e86c50816115c51b48d98022296c52c80a3075e27bc1d883b3007223644e982dd1b26251a46cc8d914b52356329864d02aa162a464c95f14b2295c0518011075e27bc1da8a5d07620ecc01c83911686296c67887b313a60a7416e88c907a7260c4b488d5057e1ef40cf86a50d8a0f4c51b48c987221fe465387df119133c63d989d305ba31de5ea89469687187452c80a300220ebc4f783b514ba0ec41d9803907222d0c3908a510da61ed424489d310de0a74230840a9687004405183af13de0ec41d980390e4229443698489128d257e6288a568c6f25cc4af8b428147028c1fe801107620ecc01c8637149e31dc52c8cf100220ec41d9803905261ef43528be699e300441d789ef19fa0ba44e9899706d2055443b4c77852631da63ec4b70e1118de051829314a60ff400883b1076600e463e863714a21b945f3463794b2187431b8c350ace28da63ec01101460a4c1fe83b1076600e463bc6ef17cd2fa627f84f10f352f9e3ca84f30f392b6e3d58a5a880b1fe43ff8ca70fbe176452a8a4d096e17142d440a394a6295c6288a5900220ebc4f7840514b62b6c0518a5095b700441d789ef09121922202c011075e27bc56e8721091229421fec3fd15b629421fec01107fa20e420286d91a4229641d883b300720ebc4f7848917ae2b4a56dc01107fa20e420286d907662c4c6908a59076200e45eb86991572115c51b89118d7e1eea1fec0111a42296420283b514ba0ec41d98039075e27bc1c883fd0da61ed424489d3053a251c488840a928f3544488c45708c2233e51b8be91495102e34c869f0ebe067c52a82bf18be329a1feca5714a2251c6908a5914ae1ae400883f9080a0ff41d789ef081636a2464ca4d14aa222625b875f0e11102e30e8a590d722b5c3dd82e91572358c4cb440580220fe41d789ef076a29741d883b300720e445298d2114b2101452887b50912274c32486e50816103e5e98a36881720bc52d87d51072293c14e8a590a2e102c4c189691192235416087bf00ce2ae42b5840f132d192656287bc880b00446908a5914a60ec41d980390d52101441c8a4f1b5218de5278a590de2145c61a8559157215ac22a89970a97005c24d440b8ff22e743fd872d0e7a292c2ec85df14aa115452684b70a01101652980111a4229641d789ef19ee296c051c6a91a89024616d8b1c8023028c0088a3701220a4c52b86c50d7618da048c011146e028c48889ef0816296435f8a510912024418f8997080315b43df40918802004451b809114a6028c2058a590d8a295c48889ef0d7e29442448b13080a10640a68129024a05246c1886e881710140088a370122294c20080a30d4a0c8420984190f5a1ebc1b58a510d76295c5898123029234e2202c011146e028c48889ef080a29442058a590d8a122452b883917ce293a205c011146e028c69284058d7e1aec52c883514ad024605186b30d5618da008c6490022101c1b489d306de296c48889ef053a0dac1b6802d069210142a580a30d4a024452887ad086a296446782dd14ba102c22c886f0a3619f4697817718ed102e21a869f03ba19f2048c0110526295c69b86488023192420580a30d4a004452c809114a21ae46ae8a568123102c20280110c920dac1b6802d06d2274c05186a5122210d4048831f132e27bc52c82dd1112116463e8a4a911310d4686869e8123102c008841915b619241b489d3122227bc52c82dd06d60db4016840b080a028c3528889029a146c04884590ae6124a56dc40b08321014008864906d2274c48889ef14b20b741b6886f08b2358c0ac8d6b024a155a467c64906de296c20284010ea61d74423cd2b14ad192605186a5080210142058847119e192452c829314ae1ae46848a50919f0a1c3b380391a86203a423c401080a102c20b884701461a9432488cf05aa33c46838ada908f1da44234cf196262ffc0948cf119eb11642ab4adb8816)))) (q (q (ReplayFast.packedGroup 6 0xcd406680470002000c44e866b0d021a240eb4043872e0e8c2c789ef1442265c0218e43149506be4f789971c9e292a0b5c97502d500161a9829f000a25d45b182ad12f224c44b7897d074a0e8c1d3858f1cae29643de81af0d8e00842df80ef0ace0d3c315844d89be24121a7c56b0ab217644f7886f1c12265a0d7c35312ea2d8c65d8179053e0ab41a78979126225bc4be885b074a0e9c0d785bd0c3e075442588610fee0cd457388b50e8208220d7c56b072e0e941d381af1096225457381450bca137c31541af8ad60e5c1d283a7053e0d4c0d787f7089a14143a0862b116e373a226c86715ce21fc45b8057008200f44818705066906be1d283a7053e0d4c2f28ae70e3a22da002c3a5074e0a7c1a98c811b4e16f40028b6319760d3c156893902f2212c434884f11fa21fc72b861f0c4629642b58057000601044818ae70f7a15742b386b5089a226443187010fee13ac4c34005800a395c2b58a5882d7260c4718c810b7a369c1d283a7053e0d4c65d834f03aa05e44258869066a2b9c45d85e50412218c3fb4005800a14dc64085bd06a6369c2c78ab90087178c4718397074a0e9c14f8e551ca6212c1a7822b118a0cd447580cd002b14bc0218540800b260c4718c810b7a0d4c6d383a5074e163c14f80051cae187c3fb8863002a0cd4115884b10d22b9c45d894f0e720824395816b16de24e200ac7f7072e0e941d183a7053e0d4c0ea88cb118a215c44e847102fe1ca41188535019a0004001866f1762226444d885f115606bc00a466f806221c444c885d0d12005229ac88f112221744548867176200540b481ae88e3212c434884f114e22fc573894f11222ec439c80cd04fa1cac00081810cde06bc0eb41d5853e0d3c156884f007a224406640059cae260c4718c810b7a0d4c6d383a5074e0a7c30f87f710c6075419a822b10d2213c45d82090002001429a41d5874a0e8c1d38047019a223c448885d115221d4433884f000a2ec40bf834f046206bc4658857002b075c0ea84710029394e4c1892f112a394c5734e578f7e296272ac983125e2244445886711261794729c4df028a18b246fc34f0456237c4624e5197562f5c5cb80810eae00e2727c57d1c1139363d68a7e9c971bb43e94e498bde2eec5d844e18c521fdc313813909c2105420c886d047e224c1c680e7028938ce2f28e329c8f1b5c5cb4077808601da722c173043d2d86469898105821fec0338b609c870c8c2be8e4199b2020c2a882cd0c0e38fe1db80389c7b28d41c98a029c77020c5d5c57b175538e623080389c6f03042d64e35849a09540eb4e3389be189a718c2130e1538be1a5813d07d138b609484169c570ab40758330916f223445b8209066a00f40664d9794b20bcc6cb44c7830219643a384c69c532a4c38a8aaa81d3262442c898111c2260c5b1829f072e0d2c0744e2784a22de2712c4f7128d38765ce8e1d0661386e70d89d29c47116436b8e218e961a6270ec8e51311386e70e8e1a9c3f0bcc1a7c29f069d38764db82f314b6365e3de86c11b2d386e52d8e198f56296270bc5331099385617c87bc9c270bcc708c6c10f79131e3398ae7098e212a707cdbb0f79383617987bc9c171b2c51e4e0981061542703c6671c0b14c44904e0383460684574450b8a16189a700c30b1bff020c166434f869e05fc1554dfd9546143c5204dfb949e37e62ad8a369bef2d1c3fb4df590b226226f9c27705d60f9a074c2ad066210141f480e9007a0444066805710fa223a6f8c3a3058137be36786989bdb148c3ce4deb89de148a6f4c3a7074a2c226f3c057000e21fa6f2c0c91601378e43e88649bc329fc53185db14e5377e3f38a4c924f09dc4934ddd8e2a2ab26edc7e10fce29f26eccd0d124226026ebc145109e225a6eac7ab14d9374e4eb85db13a937465278a4d0bb6292a6e7c895028937364db8dc585e6274a6e1c7bf1b83370417c82ef135937064d982f3139d36ee6dd82e705e6272a6ddc9ad05ba26ba6dcc2f30f7d24de1a589369b6f36dc6dc8a710bd229826dcc5df0bc6297a6dbca8b14de176c53e4db5854a0afa6d9ca870b6a29e26d4c6111b27184c01c4d8789e213ec24d4485890a122c3cb4d839b0626bc17e898e9b070ba4173898a9af727ec38c89f69aeb26ec2b389b49ad7099413481749acf06fc3514d6395261c645524d5f843a1c2a6aec4f70e11355e36b86989aa31f6c3eb8a149a971b043e1452989e214a26a4c1430c55351627d84689a731f643eb8a74986719846194d1d950616d453a4ced99da347269bc397074627aa676c7fb1a1a33b2698c12f01c134be5548719152d34765028bbd13d125b64b68aa30e322a42686c3a30ff5342627f87731a0f00cc30c4d038fb61f5450e4cd38f3e1e842a08b6b98a60b0a4bfc97f16d6159c2b6899c96d728ec2b5899492ff2a1c4d3856914891af635e86c7152525ce4b989af05c2262a4b9c2f705be263a4b6c7170e422a3a4b5c721152525a653f856b133d259e4cd806d13e5259604482cc92c71f643ed8a0c92c30a5c4aec2370e15254e01480e0832b05c40ca493983022d0249bc29f05d60604155493587260b7c1f34933897210a20cac2390329249e152839305be069415f892391a20f9a476c3af16d5102e12c840a804b23b401248ab91da22aa018c9270061217e493885e90cf) (ReplayFast.packedGroup 6 0x20e429089ef132e0c2c0aa84190cae08fc085838c98e717ac5d84401865a16f43f48dd7070e100404a80191ca631cc4404dd79b72375a6f1c74b0d35375e1cb8a210b7a1fa472988810f6e20e41d1839113de378c6eb8019080231ce41c87e10a421b8c24e84350f261e743968291005a054c32b86550b6617646398c809bc7378c4f74bef8a322fba72ec56d0ac629aa200c2f114b2100451b45bd95b616f26dccdb914b1396e28f86569cb30a4420b4e5585221e625abc82d16ad394e47e89b68453058c11482089ca31ae44de4ca982ca060a47ecca9105623f2727c0ed0029393617889969c871c5c5524db98ab236e247ec8fd14ad38fe23c84230871214638a8a668be721442f94e2b884e13d42314ca995b632a2713c6c517d532a665489b69c3718046fcc5fd007137ce0c081d89be31cec3fc4de3932e375e0aa830b0829373e0aa857718ad076e0ed81d9049209f2654c8fd195136be2e285f50ca123f647e8a589b4f1c545494ca9955632a45564d978aee38226c8c2f305d628c2654c2f31c221ec454849058ae62bd247ec2f31789237e2ad844511971a2c3d1853e86af16fc1ab87ea917f336401c48b78112003a455cbe50599229e1dc8e3e910322044e9489b8af6382244cc425099a10e2440c00314b914d63908a9680e701cc64044eb888a11ca001c003149d05fe0bf8a8483ab2d8c156417f8e423932074c72114fd000e00189b680ef25c44694003910201dc0018899105620d427587e10a6a288452682eb01d205fc3fd8b9d03aa17640d744eb85e21f8429a8a2109d603a43fd450595c63202275c2f10fc20a7c282853509d522661cb8a21106a20aa44bcae30559110e3a2844319522ec244ac7211479221e3908a8c91032b6c03b4875810a0b32437c57915e9219e47b892a90c70d2c6f9485f872e1fea42ec4f509791a0634085a880ef01dc527485b85e626da03bc077136d1a1e2db868690af2a9432d8a928e731c54552470d872e1c161a584048d0f03142cc4681825e16ba0a2c14510ce225a337c1c30d4519ae0de82ca86a30a7c1a846238da22e5a1a8c3511b211886264884a8bc30cbc101870a8b7b365c52d40038006274a1aac35504560cba285c2a51be10cce3fd83a5074e1fac3138e3306aa131458442a7865e0ccc15380cc89c3132c2914471869a050c1f4400394ba26dc23880031c360b6417982f109c2293c1968d030a6a27cc53c899b0b7a35b428544e1949e11c417882eb05e60b6416a80031c360e941d38391053e0cb468187e914b235b4640897512de25e4486897d126229342ef87f713de28844cb84e10ab21f4c16680670106292c2958df90a8e240c36d868714a516f62ec8e4f1b6d11c64db8a4f00060cb470d8d0308e114d62da85df0a1732045e187fa88e3142c52685b5190211c44ba450b949a29642da85df190225bc4be87bf0f7a1fdc2b38ab90d4a1ad4396870d146d000e0018a5c89bf196435686728007000c527434f96c6238a00ac5c1109e2492001ce1b000626dc1968d03002905fe14f835309bd04662b588e6802b163c14f835300ee0d3c16a82d905d60bc44f78a21132e390c52585e3173a260c4c08b63121a25c44708c811b4e0cc42de816b10c2213c432888b10fe05fc00a8057019a0ac408c81790a8a150420f884c869f0a7c1a9834f13de075426fcda712ea25bc5b1885b1c5507562c7829f06a6137c3fd898313022d8c62e897111c20b046408331023216f40ea44df8b1e0a7c2f184df09d6292c4b889970afa2d821a7c58f053e142c5ce87fb069e1414275450b88e2260a282cda715c6366a275c5e50bce0a7c1a984df12ea25bc5b1885b12fa0ab4198832f0ff2014c71344df8bca179c14f8353190216f426f884b10d22b9c4a784eb0ff2260c4c08b6311c2075419844eb853e0d4c3a182510e760cbc39588e316c624e226fc29f11bd13766f18056869f265c15d858f035e292c2ec8e430ff603a4510407794b20bcc3df87bd0ad6159c55c86a50d6a1b1c4cb8a3714a6394452b4003800626da039c979126218a2022c5bd0a15010e2a2853f008a01ca001c32d1c36340c021800305e20b541cb83a313de28844cb8e43149601dc0bfc5591bf21f4c69286ed19ed01de2f1839714420e8c1d283a707220a7c1a987e9065a0d3c4ba896f12f22d8c486897d12621fdc27085bd0b7e01dc0bf82b109ba015c43c888110da01cc273854489bb00ec297854080ef212c03b8ae6869f178c1cb83a3074a0e9c6408da70b7a05ac4258883112a394c5738145121a0d3c4c389310c5a178426e852f00e615121a7c7f710c60d3a0b5c7291a49010e70d832d1a06000c1798a58800b1cf454e4003800a010c238858f11c625d44c1816b1902232c462861f10ae000a021c04308e32d8c49c8d2480ef179471984df0b7a375c31640438b1e238c4ba898302d6232c46288cd10ae2e1c0218c810b7a0d4c6d3858f00ee000e3fb8397074a0e8c1d3858f10c6000c1a7c9ef14422954186834e80070e941d3886715ce2244001434f8e5a13645d8873914a6295c36a86990f261c243e984cb08f6148a03bc3a507460e9c14f85e50bc618844338ae71122221c425822b066a033403b8dae808725d464085bd06a6369c0214003990216f41a98da7074a0e9c14f884b10c605fc11587290462)) (q (ReplayFast.packedGroup 6 0x4cc7d94fd587963f327e9c3bf079228cc1a58a1a9fa318447e7c76310153f363b2880c9f9709ac3b74fc988aa153a7e3c4691f8b126424d84d108793f064108fc116f53f0e3b1875912d93f062ba85ff0aa2202c2a78fbf82622bb27dec3cd1f770f2c01c4fb9903e1c845344fb7802e08027dac01703fd3ece13480389f63022c2a848fd9bba2a523b6c7650eb625b2200c2a908011dae0e688fc80070aa400145d38ed600dc3b645d18ba200a42e94401839a10021aac7db06a9000e3fa800290bf1f8442f43578fb60d5a343c7e70d0d381e3f18e069f5f13fc6ae4c3b8cc230ea397c6b10e5d141e3ab850698e71f7c6394d0d8fc23432677c7e119dd3eb63ae86a29d3f0c2474f4e4584c239127b8c4f51ee13cce0b88f329cc301347304fab95321c5c54d4ddd9bba2a9a5f8cbf100712cf63b38b3d172a1a7a78dc04d1e353ea650087ab13fd3e9e18083bb05953e961d18db49f47177c2da86269f430aac15982a300ad3e7e1e282ca9f3b020c18282ce9f37002c0704f99869a24d27cbc85517793e562f28bb09f270e7479f4f9182e2065a7c7c1b305953e360048062986f0e4c61b4f8b8b4e0d027c4c56b1869092e1f483ed049609ea7c3c74d104e3e161da880c9f07003421e4f81853a0b0a7bfc81d079d3df61dd8c1497db1d4c5f64f7b8e8e31dc1298f7497130b0c5c481d881230a740484f7998ea1fe27bbc08f1be13dd632c868c9ee706740ba4ca385f2384216fc2df073a196435681a50d1a25344a488db130a328c74c4f71884e11927b7c52b0bd230827b6c00901c109d6139827496e3019c5b8406b80d617c42a04f6b861233ca7b4c9830fed3d9e25c85a895b31b4c56c41ed85a607b41664f6581be0d127b1cedf07d13d8606f85ae9ebf316c3fc4f5d9242234c58e4f5b8f3e1fda7acc0bf017a01240494e79893639e424e4e8d93d228746568a149be30b3c77082cc86e70dc41b9802c91d7092c6f848cb967e23ac465853f0a8a1d143d1852d0a5e3a32465cb3f11d6232a64ec5631939385e2988e169eaf1b5c22c85730d32153c3ab8e1a9eab24fc5b18e710ce5141e36c80f183721a6a022c0450c4e18a428380f116113d4e229869e9ea30efc4074f4f903a3d363b48f4b877a20327a4c82f05261e7230fc61f0f7d3d1e3fc8b7d022e09345734f458a4220e432b4f4388a6003a4a8c02512a21caa7a0c6711ce13cfe14e82d7057d3cf63f3892084eb09d45844f3b821603fc1a14f398fbe17a43fb4f37899a12ea79ac0fd01c1089611282429e6708e410f4f31820a0562797c5e30c4d3cb629086d7092d38d60d18e350d193cae0be82a1055d3ca604582cc9e4f0c44792c6ef0fa514162828b409e471d8474d4f218eba203278fc81910193c763a587089e3704ac0474f198db22e8275cc5f91d713c5e0418e090aae15ec2324f158c7e16b2789c5ed0ff53c4604582d29e1b3c340e34f0f829a1062732c3bb1cc93c361348cfe9e171054208878f10753c162958f049e131cf4653465d84de1e5a216c42d0cba19ca783c19f03f93c162f485409e0714643c94f0187422c2277fc7df0bd21fea77ec819101d3bee29585db0a813be625b874f0e113bde36087ba9deb16a4779c4ff0e113bc63b1860d1029045e08a81170ff53bbe16485569ddb097414c4eeb902a1e0c4074ee98616020c5d14ee7810615dc5c64ee5878a2052771c2d30616023a770c267038d3b7e4b888f09dbb0c2c0aa84109db7071c1694ed9904e0eec406424984a609220b0c16702c20aaa124c24907cd314e62985429daf00ec5804ed58fae18da769c50f0f013b461e3833e845b0d64155822d07cd1a860dc86a09d9f1d344214ecd816e3a142a84ecb8db21a6a764c21b068d3b1e45081829d8b13943454ec38aee1542760c21b078e0d1a75fc35d07cd3af614e82d7073601c41604ebb8c063ae6412880a984f0b5c1c98c269d6f1fec5be85f29c9720d47254eb5838a1a6a759c1c50d4504861d582c102421fea758c33f04c20882757c3ab00d20b02731c5df0fbe1fec2cc839101820d02647c5831cc523a60368c8f18910d9642788e906c93ab606e85b10e0e0d1a755c44519c53aa61738bc49d4f0ed4752c36f067d38be1ca8e2e9b3f1f841d38d9e9d47206c4054ea18af6154274fc1b7076e0b4274ec3a91b461fe274dc21b0e153a661ce82be99231f846484e978faa307274ac6031665197e394865d0cbe2c0249ac27712691cbe222872e98c71f7c6314e93817e02ec092815a9d231b6c2314e8f876a208c4074e8d8d1e01ac7014e8b913a25ba744c12b0b593a1e09683ce9d0b04a40ad4e8392261a3a740c6ed093939fe223844915d139f646d87a89cf7148424d4e79884611a273bc5210cad39d61a0823b068d39ce1a689269ce31e941554e6f8252055a736c3c5067d0dd63ed8375141d39ae2d685b10216133c0164e69860e0b2a733c6110ece2052732c82916f53986095808c9cbf014c15182ac9baf0d741768b63127e0acc155805500a61e9415086730e4e1ca42168b009b731bac00b8498960b198458244019b7210022dec581132d10062008e1314b1100652884011ca6220419685bd0fd2375c1c3883907460e4472f801d1cc1398e0aa80be9cc30e1c4f789970616055420c80bf047e041c1c64e5f9ca6220419687e9070e) (q (ReplayFast.packedGroup 6 0x32d42e98500a2a329ac2f18a86a29b0e248a6514f8bc629fa8a6ccb52297294452a871514ad2146531885114d1452652589970abe293a8a3c9e5207f40fc4f0514585de2eca8a1ccb5228325b447e513f93c2410c4ef513d95262aac3908ab0a27719d421e513989a210da89bc02d226b12c4384513386e6414a898c13102560d1a897c12b009a024a896c02900560e32895c83920812e3e17a8b8e9cb720e472d512989a2135432b5127850e44961db8418a2470a4c36c81fea243020c2ab511f8862125c2658428a23b061c80a511b84261c425f9c52117e544663ae8814a22f1a6435186d3038944560c782b8a227020401c51118da61a6a6f2c0c51bc9443e13381c4a21b0e2424b510b879a181440a51099f762032883c2c90d4544167de880ea207020c18582d09e3f1d6c78f5101836e0b4a87fc3cd007143f63018ea2a1f7296c6b2cd6514a143e614381f6a0fb437c309907ca10b1d9c8424b4583762d1287bc07f05a13b2e3a98ecaa1eb29a484dd09b14c543ce22f800ea1e3022c862507da0fa437a788cf1120be4314872800e9e230f3478850ef86ba0fa2876cfb30d3d43ae58986a2a1d3022c1dc82d2a1cf0ee41db8e38a1cb117c35150e3875e0d02870c1bb06121b647df8f6aa09f13fc82750df8112155a86ec7610ebe00e286dc8a110c94366309808b0d2e155a86bc719151943563a988271021434e25c9068a1a30c0c67950b38eb23eca253c4a70a021344214437d86fa056271bc8b1066216cc71b4471869a11c485988f0a19f07fc0fe823d053143363b18814a1970c0c7ef50c98d36070c5f850b7a16e29b2863c4ef08c542de85b8a66a18b1d9c3b48038a187210c40550618bf64182860c751217f0a243cb429784b60a5a76bc6d91e912c3e1df880c913f3344406875900711e3e3c7824284930df41bd802c839f16b42d480d7161d06b61ae824907ce0aac11681cf035a227c0c146898faa0e7434486631dad18861ae87d511e625d44c18ebf07d230741188f4701e618825c9c3e717260aaa85ec3771b1942ee85d899305c6263a85dc2fb05d227aa737c6571cde1932506c7e50fc6283276bc35d05ae0a743fc8983130226245b18c5d12e2216415f82c1183a08b4156816101ee132476b50b983763df285bc71714d142d611d822299331cf464c8c32a16725c45a44b6f926e19645b750b18e32298a857c72114c542b610c8038a1570fcc4048652a1531a8c34d86d108c5429e3b4880ca14b07040d986faa1471e3432850a18e2e299a84fc36d06d600b284ec6d117e10de61bc8377005912862508b08a1371c845365099875e0b2a3a4c7f916fa1d2284bc74f0ea200e284ac7090e220994849c74f00712d262c7896316910d961b289bd0d6a2a321b2c6a90d8226fa11ac23506c942468478a950f562a4a847c7b10f5a2ac2846d00913c61ed4549508b867e0d0410a908981ae00b2843c6d70eaa421622b869c98ab0c3c62a50838482066a72fc2ed1cbd42064128b7aa0ff183c01c507d8c2200e283dc80d1f660b4a83cc2e30f7941de328865509a6149283ac10b071541ce4448038a0e3153c2ab857b01193efe167869f1f7e1a6a71ac7171531350e27c84e78b622d2c2d483dd81fe3faa1b3c049011908be09a8d42823f0b640d286ad0cb20604339893b12822cfc57f88b316aa3dd434782bf058638d40eb82ab055e139c08f822f07ba03d44368366a0df09a40e2506d8016002421e802b033541ae2ad8c208fff1ffc62d8f7494fb41ac55a87d914f941ae3ea87df14f541a6388870904ca087a441c87b1105419e131821e9eb725244c2894b12161ccc2ad85e31eb63082792c1a50d6e1a3a489c321106a3c922a2c4450ac61cbc4898544a0cb13d421384baa0c7003425a8220a0c312c401685c701a216b25a2c6df1689417e04482d2a0bb06246b5505b8ed220527f5c12b1fd5416609a9044a0af1b3434d50558da21a6a829c0d70689414610a870aa09f09ac826c1350071412e2fe8fc8a01b40344f04fb58de23ed2806d00d13b541260988038a08f013c0075045825a16b2452c8391a59227e452889ea0871c544ed504182aa195281fc71713bd40f622a8038a0771d644055039802e125281bc2850f3140d61df9033877a00e2818c291083540be6dd87c0a05b39542e7502b8f2a1e4c148851f0b9e0e0c3f95029810e003a813c131009d07ce0f98018a04b1e4c270c4ed09c1408e4c08af6a04301e4007501f861a406a80ec8811399406e09981350599406611b82948c7718ec3cc5017836e305280ac1b503f9404e04380db009d40460e1869aa01f24844c08800a01b1c844f2500b826a1a6c34c84fb172940263d789d297872f0c42f42df8e7a0b7a803c97d11ee1fec3fb859704ae138c3a45005896e400e25c8462a0031bb4290857f1c961934191832100323a0424d8423180d3ffe376857f09253ff638c89de9ff7273415289ca9ff3133c25e4ff785ae30ba7faca11030226c27f9c131079d3fc62d885a901fe03827f7c0270bad3fb650b872114213fae02680e09fd3203c7df880a9adb35b45274fe79fca16c42d480ff09a6175a7f2c4ed0996149a7f1c3890b6216a407f84d50bad3f8604085509fbf06dc165410182b60574080801701753f76083838e9fb70c441a38173038d3f66131870a9faf) (ReplayFast.packedGroup 6 0x271c64c83f903a246523ffc25d04d600dc09a91db0c3218cc3ff51db84ba09ac35285f50bae0424082917107f225b416a86f10f3202fc41f83b71b05476637691409d67047c6038389001620268c885b0900f002c8c885b1026a201c404860d1d6600e28c8c0ff025a038208fc6752322047a8ebc93f0ce61ef48eac9f705d2267a8c8c3892322474c77a8038a3a709ac384411f8cea047a8d7cb2b235e16a28e8c03909ee3d828e7c161035932b65538a01153e32b44e351cd9ca6274a8e5c5570a9e15f473051c9a37a2ac2557caaf15693a365098e8d1361471e51b8561149547162b08a36886f13342128436a387394c4f151c1950a2a0454189f51ee626ea8dfc71714ad46f638b8aaaa3772acc5528a4514d62a74784844518b630ea2a2ca55149627bc51b8a53132e151452b51b98e2e28ba8dbca23143e28ac3978a2ea36b0a7c1a58330a36702dc16380be955f2aa438b8aaea36300dc1e751af884a003a7facff5139946b616a83f8a357181c01c51a98cb628528d3c04d011d3ace12e87ff8f3245021f7c48709a2148a08fc38907de047c75987c522960fbc1c4811f0b523acc3ff9191105a00e430391a595721a948c9c7bb14b1460e1c4917d8b5e45e606f800e9d67464c3f9411f823e45021f9c6dd1d65047e1f787ff22f20fcc8aa832d071246448bd839108561a9437686ef0daa10fc01c802b0b52181c27f85d90f8a1e6414a83af0f5e047c8b5917d13061fea8bcc38923221a942d4918100713e6e1c485a89ee7069458247ff87de09ac1d8825d07821ffc3d987ab13a62b2c3528f5b8f7a2962565cacb13fe0b5c5184acb957a2b2a3ffd17b22821a943cc87c507f245c41ffca2105c627ba1fcc7bd22e10fbe1c4919122f60fbc1fc83f307aa00e42d484ff229620bc64583f10fe50fce1c4919107e50fe61c491910d4a0fe48c18953007216a42fb91810dda1bcc47e87af1eb50fe61c483f395f600e21f7d17b1ee60e243ff8037006609ac133825d0b5e16a44a9848b091a45e47cd91a7076e322c1f986190f560fba1f9c8310fe60fcc32b43ef8d461bdc1fc87b30fe6420c1f781f687f30fe41ff91a4a34f00cc1c487ff0b5e45e42d48f9b07a2254c245825d04d600dc8bd8f730856469c8a547e58fca1f843ee8a148fcb28743f28aa8a34f2b0c1c886a50f321b5c378882d198218642a982c71fd6009c07e81970572274c4408a1d142a28447fa87dd23293e6e01983bd100e0e163f987b3070a03f47cd843ca2f30e242d785a922f24502561c04b158535466a88a1b0fca2a9a721ce43156145e60198953091a122c12e826704d600dc8bd8f730f32201c37691a7076e465c8bc83ff0c3246968d28552a31f45ac440918f1399469602691a51cc1469e352880722e20f4441f85f50c7a1ef416a82cf009a023c8d2cac3017d468e54991858e422aaa4a9c43b087e002c4a9517b890e134421f438b805200ac1c54f7388f2108c21d4b1594520d744ed454580da15123ffc7ff001a461458a8679166e3dcc01c80dd026a16ac4a384b1043a10dc38586d10dc61dca7b9c2671bbb085c0ba4d67879200e258ad1850ffe00341c8842b0d4a10f41c4843b005632d423c85a9026a413c01c8b95042e0f1c1e08d67162a1bcc3768ddd0f663dca6eed16b151e25b46ee4b15826a00e41e383b1042e2e5465a8b150f6605d48bd819ca34342ec3de5193867216ba58accb5162a45ee378914a962b0e4465a9155162a464a39ccaab0e722a4a547c9bd151a2a3c4fb8f0918b632b28aad15522f5467e8b88cc114a219cc3dd893b12fa2cfc8cf87fb234214e452a8c3b14a546864dc8ca31445467e4e48ca31469461633a9184a33b340c3f08a1aa33709ac7ec5185801a10f41c48029230946668cc8a96a2f745ec55a51998e422aba8cbc8390f3146562ec8673127625f43fd8a5ca32733042ec86a514a219cc49d897d0ff6272451a8ca3156546168c29191826a04b42d55185801246128c7c0031436284438c8a149eb722047f64ac381f6038250bc6a50dc21ba44408a07143a282c5098a15141e285c2228f5b1875156e5618a4514d6156c543518d853e2eda8c5c9dd13aa277c39789d08fff19d43ff51898e2e28b269aca551a6a295a861c3bb2185461e24584790a9d1ffe3ff803507120024006843d0052461607085aea3070e242d751818c0e17dc8bfcab91ac545f649f8c5922fe33048be517f951e298c5468a3d088a30ea8bec6730e32277c0c089c0a2f71f543ee8aa6a2f30fe41fb8798a2ef45c48bacdc10f7945c65528a930e322ac2002ccc122e21eec0028aa4a29b209432647ffa29a00343ff91738dda1b8421d47ff8cea453400686a5087a0e2421d802b0dae1bc43ff51718ff2260c49f867322df1eec549516b9a5e2ad23ffccb50b5e16a419e85d90c0e17dc3068ab90ffe05d40ce87b31ac7358c3dd8ab08fff0e440cf916922d61ffc8ab8a8e8fff1ffc39e916d8f762a928b5c7bb153945a63dd8ab29ac71eec6b15167852a20fc3cc411f952a2a7c4e38a0113ca0a7408f5165956a29b42f18a88a2c71c848a7d14f14c5458654085e314c9457e5578a690bc62a128aec44514cd456e5578a9b19322a8a8acca9b088a290a8abc7dd193133066608a8f0cc22a328aac7d50fae2aa28a6c6752299390e7218aaaa2a7))))) (q (q (q (ReplayFast.packedGroup 6 0x32b62fa85a898b732b462d91d8a31f1e4420c40a78596029c1694e5da31e39742b28a38a47f156c8c9519f8ff6467c39e91d2a47b46fc397523b85aa0ae291cc7bd246f0bbc51052359ca627828f3c04d001d38f671e8a1ca3a7284c1cb8a2aa2a345445594c399872324450d91e7141d3bd625b8ef4a15b0a0c1214dfda15a37f2779c4b71de50e3611f838ca2bb12dc2fb85a89bfb1c2c7d991d288e72a645208dfd22ba11ca919c5ad0b5e18344a35231865e046c066522f94ca31244d0522d948626944fe915919c508c61188780a4572964914ca4b0aca265a104c3350662093c10451fd8fb647f2907c03901aa483a913c35d140937263a6881089d727b44fa89f10a1e13aa07ec0fd1b9148964f68c2113f113ae4f684eb13f141ae5298a4b149e41ac51b522381aa003a910c413082e0c7c68b521fa43e27ba8ebc2a513fd0e168eb83848093012400751d7980e0e248eb85a8a43f0e4c5104385870a452a90ec70904ca1c4290dc2dd05ea263a907d20f005948665098d0d13f1485e55e87bca3af301c21e8389005200ac8eb5215830a05d28c2d16f0f764612909c0330ee548463f587db1fd9483e3b2920d841e1c2a905c0db001d482601c9207836e0b2c169830f234d481640a92030b5144fe565913ea40713e44a352018de210ea677ca05073a27a21c2cc0719de0e128ffc14d1e893b6e44091fe870b0e1484b8edb070947fe50c89b11c1a27328fec353066947ee856870aa3af16bc698800920d133be1c4868081a3034406d8cef0059459e4409175143130e651a8a23144e467461c4ffb8b52475c2d74f9b91323c7437c4edb87121c22677ce31001d201e6648ffa88070b2c00781bd00710e16403811f08561a948b38c071f36176421d848b090e1b5c378843d071200a42d78feb018204bc76d882d0cae1fcc1c284070f660d242018c8b059a1cb452e89d314b21f946dd8cef128a2604746880123f30e8c4f74cef927a231c4708ff5197633bc4fb8181135d3b6e8b38c071f3610ec245843d071216bc01486d7100e1bc423c811f0d4a3b6c8fc8ab90f6640bc52c51f99fd6154a76dcc07071216bc21e80291a6200240978feb0aa6186401b8edaa3af04bc5615167823e1a948eb91670876121c36b86f123f645c41fc916d23f229428fdd171180e17ec2fb8947087a16bc01580291a623fac56180390012065c8fd883905161e647d98cf905a147ee1c591f587f20b5415c8dc0a31f26642b08994a2cf475c403811f0d4a10ec245848d08f2121c36b86f122ce47d4603843d071200a42d791711a623fac3de804b05aa02ea8b3cc07087a0e242d78029005634c47f5812f0012154c30c803709fe071c8b382d10602463a8fccd7b0e320b9c4e051f5a2e2360c3de51ef8e7a1c6454f4abd957a2b2c4e551e38916121c32651d994362a7c5538a010e7a2bda8ebcc071f353fd65088a151fea196c3394439913210e426a85a8a367286c1cb8a32a33f28541cb8a2ca32b06044f2519185161e628b6cab1138e280417391d8900f047c775860f0c1a201c66bcf1f0071201e352843b091611e48f8880695471c648b64807980e0e242d485f922fd1ffe36b843a8e6346443f5871919ad047e33a811e8333066439987311531066654d873d1545047e3ff91ef100e066408f84d5087e1bb48c0c7ab22813dde2fb8500833319d40cc4eb384c6097412141998ffe47bc0cc8807884a1c448cd8ae1067a16c409a8eb2833306648a541d193ee0b744ed4199a3de10943ff811f03a22c6c0cc8787842a1c420ccc1d10ffe047c58d83770b96171426a843f0de21b5c246848b22f647bc2118425001a10ac4038f770762465401c87b309fe06642d8833d0f0d3dde1bb91f90d4a46048fa83d7001a002c1e1815b0f66018c8d9832b1eed46061c8826304ba0f041218177198229745478673127625f48f141d1823e135421f86d70ffe47bc212842322f647e4378848b072210ac35281d11fc616c42e380dd067a0ce40168b0322aa153c3c38177233e0ebc8958cc122e2475c4c191e28f0f1e3c1218ccb0f0e424e280803883a31ffc8f78425084645ec8fc811f09aa10fc246848b085604d40e8919b21262b820e8c1350d4a45548c081d1007147e61e383c9007218343ac8500900f04d440351f79e4645028fad1f507ae04c409a8554a3eb0f0c8d5854ea3e718248f88aed101547c6304854ea3df047c8f6c675180d47ae8cd82150e161c4425b87728fff19d43ff51e98b421c2427f8772a3cf32dc5054809801612e440451e58b8e00b28f1ca5514ba3c245294d51806a35428f0c06d13211cbe5538a4714da2a7c3978aaca3bf09ac40551c395721eec8e151d382ea003a820c82920813ace27f80388fff1ffc08f8eb30b42474c09a8faf00714776098812d208d476e1a9834d139d476654f8ab11766271a8c8ca11116228a2665c26b1995354601b83d8900f00d409689470b611ffe08f838922f6301c00591910ffe16c43528807026a2c6c6a8803907aa13fc8a591958522322a6a8c26b04ba452c3f68798900f04d42e286090c1a00e47de83bd0f66274c3d58ab915961f0452c47ff823e135421f848d0916301c8bd838908561a944038eb3026a1ffc01c91d923011ffe6a891d903a317641c886a50ffe2a545538ab511fa196c36b86f1153e) (ReplayFast.packedGroup 6 0x20bc41686f122cd34c63dd8567946e159c5274c2b93de30ac4cb4cf999f217e400284250c12335c8444cf9800a109466b86752282047c00281e3084a335c33a85af001634c407c80270d023cd47fd800d0d4a33e471286f1032e47d48b84e25800a078c21285af001634c433a8029087d33e65d78f0b0d4a46b25d7c8390bee105c401c28b007113c68cf87f683c7001421285af01ae38943d9867519ae1a04211811f0d4a13c430680391e3e078c3b48f4f0d46070c7ad41e39e3e1bd437b8431005a0ddc14087f31006078a278c005084a389433a87b319ae108c006811f175e00ac21884f10dea3a141b787390dfa1bd4352913b19f233ca89dd13f0f793a1619f82210a93098413286a289e300145d7802b084a389433a917b19ae1a04211800d023e152436c8e8509e21d5c351825b0fde1e62278c36f0fde13c2880c9d31d6306044db4e858fe61e0c75886a2975f0014212867519ae10fc8a586d70a93001421285af01ae389433a87b319ae1a04005811f0d4a2ebc21886f900c63a141b7913b0072458c30c8a59242e152488051638bea481c90b9163156544ee30385f723c53a160028baf086200ac2128cd70b5e035c71286750f661a04006811f0fe60cfc110803714b220b430c882f0016018c37c86a5227607b42a4c5491d0944ee41790ad8d4a485a5d7c005084a16bc06b8e250cea1ecc66b85d908561a9401683770fe620bc21f86f114ba45d45528a9d152627144f187dd0e7a06043fb8baf09bd422633a86a522fd3ff612d82429f1720ec9104f69841a42b2780cffd13c9078e10681e304853bd65648ea785c60b9c4d94e8d8ac2288a278c039052a13c2712c005084a37f666b867521f5377627880389b23083419f44f189e213fc3cc4cd78d023bd490e80389933207c668443993ce277464c89de800b10e400287ab22e61ffe33a914088730e1421c87ff165616a42d681cf01ba090425b8dfd001d1ffe08f838509823a348be4439870a047c3ff4005800a0e1408f925119ae10e4266840c99af047c1c280050fff4944260917d023e0e147c59250898332d42d38a8e881b10e42d38a8f068e085410d802d020e003c20691d088f33e2c7b944398b5e0cec388440d8266013a002d1b90cea480466b83850872389434085d923721ffc23c91690cea103408f842b0d4a364489d87f3067e35042608a5d105e20b40ca8ddd22ea136430389e3154a27145188a93153a3a9c55c87dd193206040d1835b06b23c040024d918bb210ac1a4836f14ba45d44f18aa5138a2a4c6c88a9c9d4f45d47b44cd78cea10343db48999c1e1ef416a8402887346e41c291690cea103408f86a5087242243788211067e0ddc1b59176890f06643fb4479a2d219d41c2811f2466037423c84870de2226457d80390eb6085c0d8828904d9121e23c8385246603748b486750ffe103408f86f9090e3a9c3068cd72466035c5938217067e460c1c7802b0879460e3ad882723213a9e08f920488f30e1491980dd22d219d43ff840d023e1a9437b86f5091611e48f891830c1a00e410b91411d4e48247add13f1eb5460e8f79088a2d30e148d78e2522f942262d485ad099a4222852c6a5042245a419f90a506d6485c72147ff870a047c3ff88891e46460c10e9253807203741a34f9b8dae1b647cd52518b52133489d51838cea460c1c247ff8cea1ffc8dc524f85b2004c0368b88a49713ec27f86a2a3df084419f8377228146e633a914aa32b1c545145169842205d28a1c35d23713da655c9169138a2a4c4f18a9d154a45446c8c1811b221cf43ee8f551ed1078e0f1826c9ec346544e348d590722352547c21d068d10ee4fb8a29073a2a3a206d1ed081a122c33a843a881b0e147468f610f6619d421d840d0dda450a206c67508760e147468f610f66103436b9142881b19d41c287b30876047c7468f610d4a103492586f1001e32d48f185a90d02181c01c8217067e0da470ad1ef14aa1c6455889c71c2a28ca8f7ca93137a385451441bd807206f46ee51e39572464a8e0ca5522b31c6452d514d957245ba206c675087a00ac1c287b322f610ec08f8e8d1ec210ac352924b0de245348ac840d22aa33040bb819702e20cfc1b48a5122d619cc49d897d0b5217643fb91ef154a28b465189c0881b0e1408f8e8d0f663d8433a843d249610ec378917b229a456401491c11e8a20e41b4815523c60cfc02f85f7057210348cb82650ee947068a691c11ec229448b585a90bee003c01c8ddd037a0b7e52989b71442295416f89eea4970e1474686750f663d848a1d143001d470606e85fb0b5537766ee8038a37728fc2b08a64a2c727fc518839d237545362fc914ca2b332d40074f738e1248743b94e8d8cea0e22683c0371a0d35ee8b1915e9203070c16544eb92ea25bc62c897d1af62bdc7464473920231648e08473187630cc275915914d113ae62c890109d63dcc0d2844513710e1692587ab0709493654689bf145624dc4ee407780ee22c27b9ca411ee626d2925c3850cea10ec3768d1a9bf737ec5254dad904236b21c2c67507092f0e5e188b0a493340c3f54e858f761ef44bf82d5157a020c7048e850171476e68187eb23b628744e68e971409491e3de924585f226da66ac1a519a9490e3f591db139a30745025227a3b6489c4e6524180fe00e28ecc2d50179)) (q (ReplayFast.packedGroup 6 0xb54165819f22b610e417989bf160a27021fcc6a50fe222641fc8dc581ba358e73a8e149133358c72143f98cee1fc472186fb000a1a946b18dc51c2a037c06b802d07f2003444c85130952135c8a98b3908aa34f21fccd6307f23856735834087f3037c06b800f005a12b42d48429167211441fc4dc58d4a1bec002802b004e371471291749bfb194c24786509b8b358c73a80df1b8a084419f836b22e9371601c8af395e6003a6b1d175075e383a3e8c6e50d4a1ed43e84cf9907a00e264dc1310212013a62dc6a50fa130ce385821516b7073c59cc5c323c92ace2bb912a90d73dc42ab483d8ea23a6a3f8c7b50fe1204e1d88cf88fe31b943528a590fa326dc6e287bc8e630d843f546799a62296233ac74710d909f643688bd04f918ce39e8c9a89d705e415081a110d512363718d30891712cc01c447380563fba21dc5b1099e0dcc1a0834504c608821f7ce5500590e16352917485a330cc52a429b953e271c5588a33228a2792112c241071d078e2d880df04220834007845b05bd047e3679140800b0a0408f800509aa11ca08fc28103c6047c16891191dd6452c16881e3023e0a044078385103a00143f88b1b2232205490187671dd6416c33c86d10da6304414d800d05be08921c2c11f0502078c1689119102a480c3b38695101e3bac82d800509aa19d416f84e70d4a44f421f83f90dbe20a46df42df807203742d842d18502001416884d50cea10fc36f86d70b8a0b7c1c284230b96078c21285b11fd6002c0708b5b0d4a37f216fc00505a22c6c14084d50cea0e2421f878705bd0b4614081e3000a135408f86751c7e0b441c2800b084a16c407f8feb01c200b40918b5b07de2c0c7cd823b046e1a948bd843f1fc6296c24586df0caa473441e8411062e48ac8c243ef89aa10fc16fc6d722950b4633a800509aa0a040f18389087e1b5c16f428185021eac33a800509aa078c14085c5087e122c71f86a50a9e478a140c67503c6047c14082d11b5a3f8a168c43b000a135433a843f05021bcc1f7843d001a002c245917b0712078c2d9811f0d4a3f8c2d885c71fd6038401a803302463dcc0e386550fca1f4441b916b05a2316c0cc84eb0e6110ee00284d50cea0a041f7838903c60b7e7f185c7156600b2140c675000a135421e800b087e1234245917b071238fc0f1811f0d4a3f8c2d885c70502342416f8feb01c2048c32a8825227a1eec3de91d924550b7e08f800509aa19d40f18fe31c7e0a042e3802d071216c406e8787228218cc412881300710a0600284d50cea10f40f18fe30b8e0e242d8800b087e122c8bd828101c200d4091865505be31ac7b942dfa2821a9437888391c290a0600284d50cea078c7f185c7005a0e243c391411cd2001426a86750712078c7f185c7005a1e1c21f848b22f61a94140912b2456358a140c00509aa19d421f86f1071210f40f18fe30b8e00b43c385b101ba0034245917b1c7e047c352916b22ee0dcc19f823905022ce43c1865502ae0b7c18282ca85bf0b7c21d4e69800a135433a81e3087e122c71f854e85030a040e34d379a6e38f26dfd247144135a6527850f146d34265bd863f23e12ebe3f5903f22862eba66bc9b7034a27ba5d7caa913be3a5c5164b398b62037459c8baf1b7e00e25d7c5191eed2ce63c8828521251b9e32c8bb88c671d64408878d0a0111ce36786db087d078e0f180050b4218cc23986090c0e2ce437386db1ee6460259cc00509aa19d421f4aa3a13e0d0a239c1e30f5611cc307860d0c6600142d08675154600e2559c787228111ce0f187ab0c66078c00285d909aa047c33a8ab31a0e10f421f85d7001a1b6c0138d0923d2088479d8472956719d431980050b423da4551d21d228118ce0f1800509aa0fbe37086ed087d078e73481e323710a061308ffc83c739a41f7811f000a168c1408b1b03c618cc50b87ff0fca0a142e285cb0846176426a842b0d4a19d421f848b0dae1bc45518b3915661ecc66b4b398f6645d2551c82f0706105c2098d690156154a3ffc377167118ce00282810b8a46921f7c0050502171458d860d0c1e20641f780390eb640da140ce6905021ffa1fccab90f76390a140c00509aa0a042eb810b0212009c73481e3001a168c08f86a50c66182433a843f0de2065c1a08edb24760fe2319c2811cd2078c55c86a514b618cc551914c8c671a94219923e850339a45d7914b0d4a00142d985f9175e296c26a85c7005a18d431981e31ed239a42ec811f0866390c7fd82810da647349238a210506092420b42818d4a282452e86fb0f7a2f0c14082d5083228825d7c00509aa171c01686350c6218cc7b48e690b66047c14287990e5a19d47fd85f922aa17ec2ec8a5b22d61fdc4c089710e6249241a48bae9ff7001426a85c7005a168c08f8e749cd300142d086a5243a3da450b91e29bfb1ecc8e141e3a3da0016002842503c61eac6fe447388e6450250bc6070c1600e2239c00d0dd21b3c0e3843308e639a450b4ff589fe1dc27b4c5f71eb717ec01c4f0ba36e28b2239c423001a0fcc5579155090e260c8a086a5085610cc6fd847314a53a1619f82590825389684f8f69005933e6145841699af13c44408983127e3fd20f1c005084a078c2d44953a146193a0f1c005084a002c0f18cf90b5e1a0466b8f350fe619d43d986810b5e254c8a586a51032) (q (ReplayFast.packedGroup 6 0x1eec2b385f5238d036e352844b0de2036c71887bb0f7a15642b08edd14961ecc7048bfc8f0b1ecc4ef46758fba354a2f3c3091f1e259400745e586960bbc1f345bd941e0a7c4ec4123824600e206dc0db033243ea109c9710e4e084a21fc9cd10be273a1bdce9f2355036e52c81990f6e06645288a5308961bc435280db1a61084e39485bc81b7179406d819908961bc43528675087e241c32c828f0bce260c62c87bb1afa156476e85f519561e144f7913d20f2084c1bd8a208bcf46743fd83910bce2824734c85f1441179e14785e69c63112c3788a36920f35f42fa8e3091330a4c18a88390492104a33ac51f206d179e18a837b1072104a2f2c44b0de21a942f28d310d4a17d46be45e58896241c44c40db81b629621abc7d50bca179c1ab85bd10c219d43fc416182c206aa06dc19914a2036c8e04e318f7635f42b38edd1cd23b9c656c9ef20f2288244cc6f10d4a1eec6be85590ace22646568f710a9d036e06d80050bb2112c37886a50f7615642b38edd1132254c7fd81510059385677c8c47988e00e2641c00d21a5311e3a891fa8f0b12e4623842881b7036c352844b0f071bc469840db9906036a109c1850426090a06dc5d91ece1a9406d800f0f7638c42ac87830f0a193206dc5ad22ba036c01c90972419320e0cc85b319061eda658c31f02aa106a641d13f0bb2112c37886a5190625bc4be87bb1afa15645048edd1c2a27bc57b872d1c6232c489ec00f00fa1542641c6a508961bc489f919d14b6063c14785d9190644f412184b9041e3be463585b10e1200e43c281231846195289ec18f051e46742ec8c830486084c107800f227a16c425b8f7100721eec6be8559010e155289ec0db2279454e2588cb4a29b0424016513f8d4a112c378913f1a61409e21c90270071451625c8ef9107a0b7a8a1c109057144ce899802ca27f17640cc844b0f6e241c5ad4ffb8a3e3fea483c371051e08540c78242827b241c09e513d9df200e289dccb1001d2bbe577870ea14b037c21c8b6d068e182c10d8038a14732d46a684b1213d424e5b18620a1171d14224868a8897112c52c451187620ecc01c413d95ce144409e862a83c712e40f150899dd2273281fd09f21153906258851d09ad112e0cc8a51136e328c22586a514422f5416a82e705fa27bc4cb87bb0ab2390455c45bd86ae37a2225c19908961be4290903717aa0b5417c82f305fa28844e989970b7a20e412481551e8a106c1488b38a06f00147fd44038602115422888a70805068e0d187471ee93ff610a802c9ff712c42e184d69f232c6c0e7444b8896295262dc2391f2114ee3d98a9e8897316c7fd87b322b1107e272853b083e112a7fdc19914a13fbe41c8f9b82aa2fca7c5c36f0fe53dde09180f902ad3dce29085730c99131e3a284c69e7711440074edd932e15b451b4edb9f562a7a759c8a7059939a641c85591132194432681531c7f147c0164e2585f20bec4c54d75a31228ca0ccc19914b1100e4b28402955f01ec00741998f6a2abc0cc86eb239912062ab84810aa106660cc86a51ae938562fa8caa9aeb326c6ba8d7da38e1eea6bac6a50f7632ac2fa8566995715642a78e090aa23dc44bf85a90b62171c7f54c9b8f7a2ff64e982dd13dd2abe3da8aaf14b12ebe8cd8038955f066437186e50d4a2aba59dc353053e0cba582c2f305fa2632557ce0f155e27344e889ad11021ef43dd82fd0ac2263477389d4955f383c3de87bb05e60bd44da8d751316158477389b8938320ec20d47d78fae32aa3f8cd7d183912b68e88b2a890f183481d440d8eb21e620ccc7b103310fe61e183c1007109b61a3826d167506660cc87f107f23bcc2068479a3364132206cef31ee612e42d084b1081a11e21fcc7f10332001421d84870cee0fe4007448781be10e459585b123d6466c25884b7005a326c01c443b897210a438484fd1ee50fe665a821d02ea12dc38582690ee506660cc87f1155d06663da81988677037c21d8b2a83c71144214419987f21bac3f8819922aa1a9419d81e307221fe44c18c591c861ef43dd84870959226659c8566895b15644e9856705de2ce42d685a901ae3dc4016854f099648ac78581550c9d121e3dd85590f7a06444e98a550ace0bbc17a84870b623dc42a7923c890f037419c833d1d66090c14683d71e163b9c4c9433b9c8645542ec8487130631646988a570bea462c008923885a316b42d480d7095a00b20f1c1e3154a1fc48e441e38cee078c1fc86eb0d4a358c06b80dd005a0cec44c817503620b4244cc0d7005a0374352821705a300e425482d08677035c0168439001e12b4168c5a9167234c20f1c3f90dd61fc400286a50322429473a80df01ba078c1a4833b06d608fc44c800f14b6067c8aa9217036e00e425985a9085216cc22d82d10fd522662e986a504da485c0f682cb0072003c18784b317fa023a0f1ce7501ba037c8aa86a5067e083411b89c1160a07b444c8039001e067c25985a9085216cc23981e3234e3b745d782d192ea316416891bb0f752c1606e80df242e3e2c00787bd00720b542598411082619142d449c1953e291c01c800f19fa12cc5fe8a6c9133083473a80dd01be07b41658039001e0c3c259808f03c610a221cc0df165639d41a085b11672042c26785d687f31a943f883f90bb2455444c8e43090e260c62c87bd1c1e) (ReplayFast.packedGroup 6 0x2ca65108a3713de2ca44db4d09901634244074d6b966600e26a1c2d913c534266208fca87bb16a41ee85b081c32074407408794b2021c3d880e0965b13e425e470794ce2c744d146fb9d46171440d85a909f23f2c40740e1870a03848a546f794a6292c59689ee8deb00d48d841ed87962052091c2fb13190386043838501c21ec437b40e1810e1ec4043838501b61bd4070881b0b8a37f475187630eca048c2d640e1810e036c35280e1103a40ca070c0db01c21d943b180870f661bec2d690ad0072416409581ec8df7021c06d86a50fda40ca33bc81d1015038604380db101620543f687090b5a3d9c57e90590962483c8fd80e0810f296c1c28087108d120e91c89d288cf00d4019876e850320a45fb41e99426281c67e8a0a810f021c24180db0d4a07a463e87b50df61d9401c917503eb20a47a841e98df6036c24186a5010e1bac3da8c7d0eca00e40f182811a12119c4998d6b0e0e19dc6a1880f10520e1c12181f503d2414a6b5c5b12236482a6a1c3bf079a485a684ce1516f634247b885b10b5204ac31f8b8c9a13155c6848e888df7036c2418c7d0f6a021c40a919b01b6202c41486a50072442c90b41e3967241842d4408789060e1406d86a52186021c33b8d430df644fc3b78d6b1a7a1a9424081e3001e114461191f0a27f310469e4d4389061a943758d30988313f46a141e3809a31042d884cf0b59021e86184830502036c35287630eca36bc37586771a7a078c24080390256021c045800f0b6207243838174990711cc64150c381b60e1432584830d4a36bc37587b51c1d40e622a91f09b5f1a94698464ba1862052241c0db070a1bd424190390dee1a9489f864b1f761eec3de855924560b5400b9167101e09ac55e8daf02aa0f3a325c64b101d459e407826b21fd44fe241880b01b531f63b18c7ca073120c89f4fbb8ec64502325c26b1c2a2bb46a1803889070e148a080db22d620a48b383850dee1a942418765100a1eec2ac864b245632b401c807f03d9192e2a88039011602048d04645945241e44fb448381b645ac4149167070a1bdc37a86a5102a120c3dd87bd0ab248ac16a80171b5e19143258f670b5211a41c490389b5f2af47dd8f58957b049c09880bc89070e1437a86f701b61a948c3857303c638548f88b950072120c12e83cb0f7a468416a8abd1b5e061c0fb516b870a45041c291670dea036c8b587650d4a1eec8228ab9222612028b5c38522ce036c8b58814a2f71dbc40a5177851a10428b9c1250599034625880d0a2d740d44215169877e00e28b3c38522ce450281cc559207248aa8b3c4b701b61d8c3844385870a29625abcb5715392ca62228cd516523c923e8c3c90872003a1c2c7d10709458e26785b09857294c66b8c2a96771f6c59d4371878e3c7a108c3710421457640c83eea1570efc1de85e09dd71d6c4064385870a29625abccd513fd1786243803888fb0d343ed88e10bc10e1652880db08fa45741c285f9104e2d5c2e283831d463bac28f90aa870b0e148e0515d8d4a036c23e8827206545661c8881092730bcc49c489f878a227a720c937136d36fe01a80370eb20f3c408447d8d4a11f43788dbe88fb036c720915908fa2dec2478e15090e456e3ad8038a2b3390489fc0db0d4a40ce81987baa24f1d6c81bc3cb101940ce2ac8ab923e218247f485509c2b1824098812d1c2a16c2720c0db0d4a209487c80db104a1a943dd87bd208a156472085669d7326f45148cd513ed390655c86f11c123bd270ac48110d5348e18f84189703357c0074783819a2e0413d40e1a446038223ec6a51af90fbe3a6880a870b0e1437880db0f0620643528d310e9a17e4405438581b60e143a6882708fa121c819880c870b0fbc1c2478387de1eda2d0c4871f79123e304880a87df348c06d874d0d4a40dc413847d1c2a1e0c1f7447d877e183c40843ef81b6348c81b80050b421be4720824907de11f400c8f87004e320c3a68eb90e1511f6013831700ba053c89343efa06e00142d086f91c82036c4138d230e9a1a941f7847d091e47c469e4eb9a0ce3ae287cc6091a7941162b587ba9d73036c775880d1a7e35143c68eb895f3183c82245a19a46036c3d9874d206e11cc4138af90e161c242d0881121f2419a893c82710ee0ae420a819721f30efc70a4af9876a20442d18af8a06f348c3528d31144229443788ca3136d3c2603e800e9d73162424a4daf8c12003c03e84809a47036c3a68eb8987f2c0c0074b25987e3c2206dc0db14b115ae4cb856b149d036e06d90370d4a274c3de82f5132d2c5e4ec856b13190dee10a8f648333269408c8a8481b7296406d85591911036e0cc80db0dee1bd46918b17164a1a9469e819901b61bdc37a8b17002e40dc35287bd17fa315c0418e0902920dea592c31f002e171441881550b0237f46d785f70bf63d648938038962f296459290370d4a2c5c87c4b25a06e036c5924b1793a62c5c5104b258d4a2c9287cc7bd21a728ac17789dca0a70b2c90b50378f66348a7fdc2fb0f793b9e17a87bc9c6300e40d890f8964b28bc59289e09a47066452880db1a4538b62e1851b0c991e3e0208056842308440c5878e81b7036c52e4d53826a38b2655d05301ae241e13183408c770a2c3a8863a8fbb425c385444ba13e0ec420b4315862a063c0fb40db94b2112c06d86f10d4a)))) (q (q (ReplayFast.packedGroup 6 0x3b7c44082930dde2fa480f8618993f18343078039077a2ca640f8eea8a5f161400b86f31b0e18640998129193d03068d38adb1056282459487db053e17642c78a2114ba292c5278bc310be0e5c2d984c90b7e260c4c0890311c214bc8c68355018221842d7888b09ee03340878618965314b4306860f103e1d3440691af079e09743d687950dde1bb459451af9faa00e2296c7ad1ac9111e2968447189d46b614681911f6d46ae2c0814b0ca1152e2c085210a95469e02f8a58a33f052420c44c78d5a131a238c32d08e140b630e80028dcf1aac3734b9b8eba3c845cd880b0c262eba813c75d104211e6405860308f22032803c7df200d362641c8d889c93037c8134c398fea30e2491c2d7124510063fa8400889311247244e8587623a12800c83920593dee41a90008c7b1aa47bd463b8c7a18ea0d1c6ad03452e3e2b68b8e89cf1824273502b907240aa5c0c765170107d630281f4862b0a3418a44eb8cca13aa8cec29f23f920264048f66a31b1f6c8c64fff8a423ffa831c1c31c7134de1968d3698070f6c6014ea38bf23a8a565c2a9159539763dc8e5c9e6f00dc8314425884a3cda7dbc31f1f6d1cd639a8ae6a3232a943d88e28a31f2b3c4f0518b8bc619d28c4cb331f7a3bf22d0c8190b423bf28c2c03d04113a2e7459242a2ff288465f89d2a15b34444e9405f8f56017a845d22f13f13fde5258a21132e0c1c4f74fcb8f3a2f9c2914d479a8e292a02fc7ad00bd2ede405880f090e1d6c5db4f079f6607fa46fc7330d62237a62fcd0314a629744e989ef14ae40cc4cb87330122317c3fc4edf94ba293c4e989ef2066265c5e68c5f0121393e2c18c30863b160c18e87d298630c943e94c039c3a0b844c64b1da43a3ccc38848cd8dea205209bc105026d017e02f8a5a91971ebc4f24319906e160c19187d2860f0a941708c3080bf360402f8e4f1066294c5288307061a400418c83210646201c51b8c0311963f2c525430794a2282416a8a211e0e0c1c2a880670f5e40247e0829f14ba0e5c4668621062231747fb89ee860f28245288b1d060e0c444668edf14b92c76504861d163a2944504831d064a23346b28bc114b93c1e528861d0aea160c58e83070622233452e871917822952727ca0900be021c41987d30aea393c78385830afe006c30e858f0f5e36245298a510f5e156402acc030fb628dc5258a5d088a01526c4c29303fe08040b790831b12106a7f3c7af100d339e32c88d311ae31744908949130614b4297908b174a339c5754f07906642ac6d64e4f80be393c04388330fa6160c2ba857f0f5e402476f8d2514a6006c5108997146e292c52e82ed088a1aac46683970c4231646eb8ba502ee3c1a76fc8330b4236b2727c05f010e20cc3e985830aea187458ec58f1639387616b82db13252c763ed8a511442265c90f89ef14960d3415282e1163a234c4b888e10e4e22c46f6c3551c9e0cc202fcadb00be360266ac2a51cfa33525dbc579007204b4098886b0b61017e02f8bc116c3359456d405f80be346a1abc585002e3f8c7f3849c8427240c310405f80be293a0eac1d50c41017e02f8a5281f70b5c5b0405f94b629743d7805f1dbe340c5048a511442274c14f83970b5a03045db88e111ca1c9c394898112f60d5c42f405f8f5e46145278edf01f6017c52940fb810e20d43e985790b5a16a48498f710aae022c7f580fd076e00e427c84ed0f25017e04388350fa63b7c3d790090b5a16a40608a4b00be161468b8a5b14120a7c681835314ba418414984190722387202fca5b146e340c52886ab20c2084c14984b1096e37b2025c04b01f6017a76fca4f215a20d42d9917f0f5e1f1c3e48e890aa20f7426785d70212041450488810d4e3b7a8c3c9c90a1626ba8bfd0ad106a16cc8bf50ada15a1ebc8c380870fa616cc5278a0920c20c9476f51878f5e16cc8c3857d149e3b7c50451878b66293c8bfd17f141142b63d78087215a46161909060a15b45f414990ac9dbf296c52e89971442274c8ed8edf0e1945fe52d8a5d149628842f18bc2965328245288a4b0cb22ca28bed17d0216041420d517d8bae45ae269879ca27f35dc05a50c38d6e26f2596c00b165a16c2050c8811425021e04387ab01412e4e13b8b928143021c3d680a09247248c79f40a18142346a849c5ad0b523dc48e55053806a484a697c7171481237e62c890d149e292c2f188de970f208c407880b0ec640d2050ca53010e414c5e08a5d14b6021c3708a51010e414c8618bc1233a02846978a090dde23364db89d3144224dc1758397212514f648589088143282404386ed1f961ebc51b80a1100e14f452586ef0d4a232e4db89ef19ae274c880924f132d14f641986ed0dde007419181550b0602f432a8f590262463a050c61d0b1e44fc52586ef0d4a111488d80558cb226dc4e99101132e0a7c1a982f1197614140b58727118a233400a88cb113a2e1c02a80f30a7a028289fc30d0dda1bbc00e81550b0602f405f895300f6171c031511b8ac6265a86bc16f001d3a267448550a187021c8298bc10dde42b63d7906191022822697c7af010d084e6608a4f1496282451b8a5114ba38542f18cb7088626041098d2ea0a7021c37090faa06747e45044fcb8aea2e34744c54f1ee20f72697ccc1177225244c287f91a5d385652a873d14b937f654c90d7153d) (ReplayFast.packedGroup 6 0x257c83088350642244c14986ef0afa1e5400d8f0683633854529419da2ae1eac5d787dd075606742bc826d233e33e42a88fc9130a39840d88d6300120ecc04641b1801e012485283b11c9106763d581b1175e1f741d587ad04da33e41d5909308e63e3c1ab800d043a476c77c819d08ca05d48e581c91cd6241a1abd145001d09b63d587dd075613043d5843a83631ebc1d587dd0f560c845d787ad06ae181c3058773196a15e43798e4b0ba600e41d882871ae634ec10b81b104d934ee69d80df1cea0d1c0cd91d89ae7005c6b98fb6996b0c848a0891305261bbc2be801b03fe08045ca803904c206c4841833e8ee70eac1ab87dd0f5613063058607007245f41d884c086af1eb41d587dd0f560c845d7835721261dcc83f43578f5a0eac3ee87ab06422ebc2bc86f31f92392c2a883571cc214446b1477387561f743d58321175e424c81f843b8f5a1f7421d821d196a428c38584b707621dca8bec0390762086c8528c3ea0ff450481fc83505261bbc8be4ff9806a00cc06e82df0442133c551443b87563f8c3ee843b001e3e3e85280df07660ec45b6803899db12e40074baf975e1f741d787ab0f5a0c3452d82cb1aca40fc2588cb51e192ebe1d587dd061a2e8c04583af12ca3fe46308f8f0072003c259845b0b6216a406b87ab0bae134c26a85011266174c41a82930dde1e723eec3ab20fe017c2ec87ab175e1eb4804860b12be43ec52d8d030fba26046768a5c8fbb23845048d371676080c3ee4baf8f5e41fc5d790609193020c18988c91bfd2ebe3d587ad075641fc02f860b0c0e0c4401c81b705962ebc87d4289851247960db81fe920f241c1a251578f5a2d828a9c79d0f26097c14a4d3b801e023469d507f8f5e41fa855c28903fd41fe3d6895f0f5643ec3d583ab20fe33e6303860b19f141fe41e8ef9237200e27fcc31118c2285a7efc17703f53c9651b8569132d25262a785511ee22522293c49b093213442934da19442265c17089ee9853288461489d29aeb35d45174d558b623fe42d64d078f56339e3d6914098cb0c446aa4c6187823f7a614c2d7185130ae0c8867c930b153c2a88427129339842d848d784820672464cb95059d225e3d789d487570eac52546f798c21fe2223c8970fd5110e4648c5a8757257c3dc91a720fe1eb43d583ab1bfa0eac85587ad0f72469c2218011149e294452a89b714ba335c356915688870eac855895f0f5a1ee48d383af061a0b2c0cf84430022293c5288a5514ba30148ab4443875e0c3416682cb233e3c6c6b183471cea341c63d43ab8f5a42ac4af87ab0f72469c8a98a532012110c1d58a4e88871eac41a82930dde0c8462f917d1df216b406e8cf88757294452d89b714ba27bc32c86ad05b21f542f1829d0756467c8a48c2b11a6235c62e893d1292260c674872918ca368426343ab93de0a7452785e30faa0b6435686591bf628dc22384450886339c79286f7128a252462c83ab127a26146748729098e32da8a9d0ab0f72469c1d7830d059640fc014802b22a644dc78690970dde317c75651578bc6455a8f1c7ab1a35476e10e883d0e161d3c01c80dd068a454c1b9404f80b601e402750ab8f5e42aa8ecc26103f13b4e3588ed287d739d41104273873209cc1f54689853a0b5c3448212a3a3183c1e4880e9d3326dc17589ef19ae0a7474c50ab8f5a42aa09fc13f0c5142ae3d590aaa39300e43e8c3c90fa13b0659b87d100722e065c080df1d811f4606e8a8f0066183c3e891c389720b7a5c0c76504362e0425c871295df183477884b70ec62bba855d0ab1a3546de1178e751fba013a7edc2cd1fb60b4a109c7d5053a0e7416b8212a1571eac8558ef921f542ae85587ab0f72469c8e186191a0e08bc0978133026a0ff41a38e750b5e0e3c0148107009e46da8e1c7ab0f72469c8dc8039107a43ea626c5e3189946e601980dd0b5a16c426783fd08e6175c1a281091c9246de8db84bd001a08828dbc4b9043a003a855c7b9234e41fe64c881f090e41fc40f8c991eb3359c4074eeb8b063d6255ac7db0fc22ad26ecc7e1054a3762593c8272156121c59390351dd542ae41390ab101d469e8d38a58a36308040fe825b0395469e6f690089f9b20d43c94ef3854a14f46244e7787962ca26f6c05514b1349e8cd8f1e993f0c8469346898d123a6202ac05514a530c63778c3080ab28243d58054818315fc73b4055a34e03042fc85f70bf617641548055193d1d4600c8e7880ab00e452d8d1f0b1e349414588370cda1d4402a831902aa0c8c2c186ef083200741db8f5880ab19b430e801b00aa1bbc6c44055946e292c88d80549b130c846c489128ea30a2c3768d0f0ea2359264fc61d0b1e327a5f0c8330dda14845f04c9f853e288452e8a5b06961f845e1839710be13244c088e11bd903060608b7396e6294a62fc83506420a4c5f48619026a36125b9c6591a49237e3d68a6281830304529452f8f562a7a060d1a70182292c7e68c9f0bb20aa45048a5714ba1f8439987f71306237c51b87ab18be473430c852f16e5317e52d8ef3108d2dce09a81330f560aa452d91cd16e6317a7e6cc9f0c1a183c56d88230f5a00e44b68edf877a3f3264fca090552327c76f519f864616147254c9f864620d464f888105261bbc5f48619026a467a76fc2a9193e3b7a8d7c9ab1892280a76fc8351496)) (q (ReplayFast.packedGroup 6 0x2cdc3b481be895b0f1c85343fd8ed2003c229869887f70f1c82d437b852a1e5a08fcb1b07f9037e06f837b0bf601544af86d5023e182c62f813501ba00cc80f91570e962a3c75a434380660d0a1bdc05501be257c36a81cf06f60fde60b803886f7047c02a895f0daa20d406f81cf107a0fdc30c845f19c20dec1f8800e87ef073c7bc8f5a87d71f5463a87f685bf08dc11042d180aa341c7919072823f037c02a811f0daa1eac0e782d1001a305c01c85fb01ba04d41178a8f0f5e0ff41e98c3c85a3015406f811f0daa073c3d587af05be1d2c828913701ae0b441f5913a85a33384168803885bf015406f811f05be00cc06e813506850b7e36a81cf19c20b7c007803907e309b45da42df8daa073c005803907e21d5c12f8cb4839f13ec27f8698823f1eac06f811f0f5a073c06e8135151e45020e7c055039e1eb48fb8038823f01543d781cf01be0b7c08f8f23007203741f5800f09721c2400286951265047e16f811f00a90b7e3d682de87e31864879883c85bf0b7c0e780df00aa45041f88619107a338485290f287e3450416f87af01be037409a83eb001e12e434083fd06810fae0998135236d0eae3f5872116290dee30c8e3910790d0e1f5834685bf01540e780df0bf633847ad8ce705a31d8410d8713176a33b212fc25f04b61a6a136c26104ca1a6a0e7c7ab00aa037c27f84fb1bde073c59a9140839f01543d780df09f613fc34c88890bee00dc01a80051246003c256847307fa08847b240df84da015406f81cf0daa20cc3aa8f028317062c899420d88c223620f1c319106e15fc24d8c9f0031073e3d580551dd6037e1368055039e1b541bd80df001a305c01c80dd1aa9037e02a826d039e0dec41986d501be003c78382d10b86078c84f8291041a00e41d98bff1a09078e1368055039e0dec06f800f05a20eac10682df084e078a106c6d500660834670833e83c70eac02a81cf0daa09b41bd80df1e0e16cc1a187ab0f5e1a6441e869f0eae03741a08391078607146c481e2875701540e786d504da0dec06f8f070b66003c16887ab10660d2411f87950e5a1d5c01c80dd1ac60e4452d8baf14b90dee3a58c32868743cc46c41cf9a0e09b402a81cf06861b6c3d5837b0f8a1f2c83b81271b590dee2e98dac8687073c10e826d0f5601543dc8b5b0f5e40243d68e4b072233841e183b301ba16b41a285b306921c2c120872d02ea06d41f841cf80aa0d0c36d826d039e149470a8b5b004e1ebc3d58033075635cc0078e49024e01943e285830ca90d0e3d58055068609b43d58b5b042a0eac6b9800f20b20e441bd85b306921c2c39683f687e30fc48488aad1f52271c5198f61053a0b5c5c943f78f5a296c1f8cbaf23310d0e6708e4a81bf037c61f8b2a84db015413686d50686393c004800d182e321401a875517ae017c5f88699036a07040b990c7003a0f5c04987af106a1e6c1fd83f707e21f4c1a2913f0b0d3eee34b879687a700a41e94e4f80aa09b436a8c850eaa10ec34c85b108ba45e2642c26d0f560d0c02a86d51c9d2cd625b8b3484db1eac1368c8519cd2cd63af8b349ed313e427a8c42990b222402a4c3fa2c63212136c3430a221eac02a8f690d9e450413687ab00aa30fc6d64f6986861eac02a8e4f99c20ecc61fc7af237109b61a185110f56015413686cf22820d0c72780df067a30fa727c7ab068616c42d684cf0972175c8cd81091c92003a136c7ab0686015467087af04d9338641e8b9515da1a6a3b8c26b0ee10d0e02a8e4f0daa33845eb834299c3393c3d5843900aa1b547b48035006e1d5402f8bf10d321174277800f036a3f3436a8b3919c13da602a86d506870d0c7b488350f5610e402a86d51c963c1c2398ff91f1f00e47bcc28b0eae1e521a1c0550daa0d0c7b4cc171b8a00e21a1c7ab0872015436a8e4b001e3c1c1a1842705be16c43ab80d70d36175c12d84d30f2d3c1e2d485ad01ba20f4213800e86871eac23980550daa1a7c34c87571f66088406e87af07fa0d0a775c7ad1dd5248e22e8af084ef09dc4914e4f9c9e1eb402a87ab1dd722248a04e8f806e00d424585a89c9f1eac3d6914100aa392e2e98e159e4600e26d6cd5f0ec200e20dfc69b037e05cc929483d8d3e3ecc34c443b89f213d434c405f8d3613f434f4055833a015441085f91b5a017c1e383c90bc201543d687ab033a17e4410880b00be36b47dd8b3683c727bc6a3843a80ab06743dc900903c601542fa805e83c706740f1895f1ed220f48ab41e3a2ae257c3d5819d107a078a6c4c8330dde393a0f1cef9007203742e981e30b5a0e4410a85b314b60d143858a5d06921cb45d741cf8056170c0e74751906e15fc64f83190ea12bce5798433001d35ce2fd85d299f3301467c8a3c9a7720cc3778d891c9e006a67cd0c3151932d64198794976f3c6c1a34baf8faa3de259cc295046e08fc19f49859b2200b2168cb3905a1085e5958217041a0b44007496184be0964385444b92c2104a141c28308951f7619181551dd51f5e08b83e88ee70a7416b84468ba70eac06e8439151e003a1d5c033006a470a0cec3ab033a182402f8e8f0f561ebc4af826d103e2edc8f9880e89830ed4407443b9442295452d87d713a509b601a91b8833b0eac3ee819d0f5e09b42bc895f122641821abc28b0f2909b63d783ab033a017c30586070fba) (q (ReplayFast.packedGroup 6 0x2ae41fe875b17f607b46934ced9bfa333661a87bf13ee2ca61718a289637294c61a8a5087f71d6c40a42d186ae14dc55c8033006e001482d8d6307f61da41de83cb04ce0dc485482d1163645c2168d05b04ce00dc89f8bed05a12c6e3dd86a51ae52b1e1718ac686af00141ab8b1b0b471d6c1c285a296371ec41ab8537163603c48d34b1b970246443d8853706ae03c249ac0051029168e40c8ccd0b4518367f2910c842f085c6c88b1a8b471d6c40c881086e3002c35184271fe10d5e29b800520b6098c1338b510ed200dc52b8357001642a452887151a010d5e29b876920b6099c35183fb006600dc7f8842708c63fe482a87b30b450016307860d007200141ab805506e23c8440b8b290eca295c52d893503861a6c3678cfa926b0d5c02a800506e23c844118a211652295c30489b71702282440b8a5b069a1d944f7921f054a24d423e88f08c131b7434a437180aa1d94307860d0c12099c1318ce11f5a1c4c36d900286af00145c0860906e2469c55c8a5306ae2b3c52b4357800a0d5c1b8876521450dc61b88a5895931c848464371800a182455c876506e21eea1abc609157200145c08357234e33b456483850c1200145c091a71a4e0f2c52987bb0d661ad451b89b72126432c8564d3d94462b444f84d2794422b444f74ac99572210c7ea8ac5159133b60028d2706ae33b43d88aba99db00145c0860906ae34f48d34ac9944227bc17187c286af182455c835714b2001428387650f761efc3528ea70d36070c5644357800a0d5c421919b1e410dc6352903e86af2964002860915721eec35286950f66370a002c00506ae01544118f4c86af0014304837119da469c6ba83571c8521463d8885099db0dc4002835719d935d640e83bd06de0cfc132880c99db0dc430486c995720ff652b8acf14a50dc60028f4f19da34d2002c0050eb60dc402a8b29103e1b54666437187fa18241b891a70d9200141c28ab914421efc56882f905f627bc4db9093132d0dc652c800506e2182455c8d7514ce288c5368be313aa1ed48584d75800a0dc46b4c7ff22fe293a65fca810d6628ea65ac7bb1727392c51f86bf151926163d987ff94aa296c38c83f08d930ff43048a590d43292c5298cfd146d0ff63048ab9000a0ff428387b51b8629621fec3fd0f6643ea23fc47f0f2d0ff600283fd0b45169e77989a68b47296452889d31c2626da1fec6d91969001600287ad2302001600287b50e72001487c8a570d720fc63da8a50800b00145528aab1c521c5c84740058c1200145428a6904ef28bc0dfccbf13c10016304800501e243e43578fab0f622a7a078cab91ef100160028769037e03c45528aab13c62864518834b0e2a2a4c82a819f038606e44ff89c5072609da078c769000a1824307860d01e241545ca90a70f62210a078c7691a7a3ea40788a8514d232fc51740f18d4a1ae436380f1137906fe3b483c7101a210c3d88739078e0014307860d21f21a940df43798dbe1a820dfc1bf07e20ff2002c609157200141bc91a709ae1eea294cd6914ad0de6304876915720de4421880d1726099c8a091110d361a948178e4286f30de43d88609196a2ae43648a5714aa1c548b743798d4a1fa43048ab90f762a9455587152121001630480050ed20de455c91471c862f8c6ba44d79dd628fc3628a9a800b0f1c40688430a52001426b45299636168c3ff44d78c12210c1bccab90f623de439c4005800a0f1c406884304da1fbc19f4005878e0014421880c800b0f1c4068529000a0de426b85a70fde241a1bcc379130944fe019803719c24462798cf31082d44ee1b287bca267209c40550c78f7e434c8638c3513b5437e0dd90849da33b442d850c7986a239c4cf50c387922052852c3650f75428e413828b070a1e52849c30f002e0a22841c36522e93ae675c8a10a0ff005c73c50738d82270a81fc26d0e15407e01a84b71fe1341e683881495972b2c55f89e29da313d42138d5481470c7c0514d91878e364210bc2171da13fe636f80f09f9b114c2144fa993c21ae44ed4cab8032125a4c2ccab130924de49b89c49ef32aec3dd40d19ece03427b0cd3f10160efc4214f5b9ece16b4232812b169503462d480d10b5933fe67f89f886af0e141ab4f4b846e1e5a783c30505992c9e5528b2715613bae35786b314852c9e59391bc9d6b0a3c0c782008a07140c6164e6d87ba0b32727cdfd0f76392e3548e498d6628f21fac3f51cd938563ad8f4a86af1d6c41383569bdf2afc3df4cff95a228aa1c6c415071a1062245c609006e118446690df091531ae230869885a31d7416884b908c633fc7d642d185a231ac1318f209b8b42ec3df4dad8d8a28f26b9c815119a338235dc6bb1525090e146841103be090a6b1c76920b6341e40583bd108534164de82e713ed33b64138f4c996b1da40784923924600e2642c28f0f2d31d635f86c11369317e0dc9110987f114c2494c3d87ba12f46aa80291fd530ce3a99140982f05041f448cd8ece23325dac75315a92e4e1e590a689173fc42458f69001d21d643a800e96b70bac4c5477386ba1dca59aca0b23c227a258ac81f2281234616088d121dd24ce9268a1291b318345cc46958ec203c2340c1bb062217867df8cf285a31d8438940df81be0b4430783c91b89149606e83c906850b4606f82d1103e32642f041bf8072) (ReplayFast.packedGroup 6 0x1aee2c689488b43038407885a10af640e22d0c00501c22ccc0df8377957634c20dfc0e101e2399c23087671696441c078800501c211845a588d9103a00d410b88cd037e02343f68b2a84ef30a44f741bf88c2153c5a58767166600d403e857b0d761bf434c40e181e2085c0028039037e03843e88277010e0ddc1e6808b1a0e2ea45a585510f6e16843648477059a0b4c18481c702de19f21bbc27701c206fc002821701e200e42d0856b000a085c01c81bf04ee358c1bb46c98b1a3a222d0c7d101021b245a58f5b190611921bbc277037e001410b80f1007203843e88d07101204c45a5855108ca15643648dc484ef06fc002821701e200e407091190eba04c4093812d1ec2391c5a585510b6216b42c684b10bae042480990f304ee159c00e8be5016909de0da8eca81c300140788217007206fc13b80e110120ddc0988b4b08ca1b242a88559079a0efc6e240e18f6203c400281bf06ee457410b8039157603840458c230aa103861bb81bf000a457455d80f101c2085c01c85a123421b260408ea08b430ddc0df80f1000a203c10b80390fda3d6a1bbc005042e03c40df803922322c9c5cd41bf81e2001410b803906ee022c33b81bf10a222aa1bbc00501e2085c01c867706ee203c69f85a10ede209c0df8851157e33b22d0c00501e2085c01c867706ee1fbc2d04677826204b47688b4a86ef001410b80f1007234fc77e876f06ee43c486c8b4b19d6417c879437781e20014407881d037e21443d98dee84ef3e4410a83771eca2c0c6b38d4d001d06fe10b800504ee00e2078ca59037e31f40df8217000a03c457d8677077634f43644677800a085c0df867701e3001410b8ab9037e03c466680391ac70efc69e83fc999b45a488c40f195722afc0df8217000a333457d8d63077634f40784d63800a085c0df8ccd0cef19dc87f8d07902a3b3c4074ccd842e341c6669169037e341c6668ab9000a3de469ec8271b91333655c8ccc9a0f06fc55c8217000a446401c83bf1a4d24d60b981c48cef06fc63e86768e0b293c51089d30e0a265a33bc7b1037e19dc0028217126a2bee87f91188cef1ec40df86770eba001449ad15d01e119de49a80050cee085c57d83cf10162c9e3f6905895f706fc10b8005164e2bec8e44b2787e200e41e48ead21852bee3b184b715f616c423980d7226d174e1e28ef10ba600e2579c7631df232f221cd1350bad0fc63b184b71f22085438741bf88720fc40df8b2688730fc455c8217000a341c69e83bb17ee2054413876f09f210e43df82d51cd910e61f88d3d1a0e00145fb88270776205423381bf0872358c10b876f15723de476d87bb159e3bac35a8af30366270a6b1c3bb1dc63e7a69ec1bf157234f26aacfb702de072a69eca5b14aa1c646e38a509a0f0fc40df87ef94b6295400291bf0e2b1d4c89943f187e229622d0c815101e1d4c42144c1950230d453f43f1837e130455c8a210b42294c5f189d3186a0fc22d0ca21042e001429288430ea616843df82f9174226da2d0c6cd21f514965cc90ff101d130655c8d3d037e35a213bc52501ba00346aa41bf9572085c0028277037e20743d884c1234e3de440783bf1ad5130640e84c0837f06fc3f780050b4246420dfc7ef042e001438a8d63037e341c5344d63945e341e77e8b3321fd06fe38a87ef000a09dc6838b33150a1ecc0df4d07800a085c8c490ff22f51c5655c8277159e1c5454c4b51847208823f7c277042e00143f791a716a22aac40c91d11ad52d4668387ef8f661fba13bc217000a09dc40e8785901e2e648b44277800a2d443c28a8514d22aac3d982768f0b1e14683caa50f62369a3c2c785145a1ec48ca47858f621e12680c1bb22211e1656982ef0f0a1ecc8214ad580fe3c1a3f7cab91bdd1aee40586bb001e06d435184f50d7b1fb42d446bb9d1e34cc49143f586e22aac8398a9086e31af472889c486af0d5c5558a910d7e290a1abc3f50d76291210bc005042e015482d919b042e00141ab805500661da406f905b04ce0dc44058037187a1f1c2a84357800a00cc10b80550ed2037c82d826706e200dc1ab913f1d223eb21abc037042e01543b4800520b6099c01980df06e242a465c8ad52281085e10b8a5885a3294c51089ef14a21aa483c4217800a085c3b281ed06ae2fec16887ef0eca466c69f4cff92e223846ba47ef957234f21abc005042e1d941ab8d06842f0d5c10b82d1006e00143f788511a021d6c5fd81ed1ac62afc67f4d75869a38da67fc005006e2144666cccd19fd358e00282d1042e0d5c3f78d010eb634fc01b885100661eec3528ce09a03295c10b8357000a358c16887ef006e21445678eda8fdf2ae485b875b17f607b469e4357800a168c1ab87651ae5168e5a885a286af295c01b8005042e0d5c42887ef1a1220743dd8acf0f7e2aec3da90d28e2b1c543d88a8c9703283c4fa8393144d21462ac856723e215442288c3c8fdf0d5c10b8033006e001482d876904ce0dc461e8b4b0aa211642ac87b107f7295c3dd83f58d7236b21abc2d110a1085e00283c707f6085c1e38b8105a200cc01b8005216e34fc4078fb304ca210c1fa8a57042e00141e3880f108627bc0088ea9136d085e1e38005101e1fbc10b42d1800a14dc1ab82d11a02469c5c083c707f6390a55fc7bf0f6a2afa6b9d19b1029340600282d10a6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x346a161c00f0126088e0c381b303f90846234800b012507be3af914083c301e40a48d70823f33cc0dd8fbe822b13cc27f86548227444c2a840b198ba1882027c11502260b02002c005009e17e402a90270f562ed4673404f823e31f4058804f000a17e408f8ca503de202c40787650e9a00e41e482111bda0fbc558404f8162001440d81e11562209408f85f9009e0b0c1bb83f0809f02c4002881b1562078450c87db105228c408f89ff07260a941c28039009e0fcc11183dd00ce02044698c2f05c2269a1f9c005104a02c440d81e11562013c1f8cded07df278c3da91a2809f0e14002881b03c220a408f85f922323a1c7f9804f1e2a2e32027c0b1000a206c0f08a19105228c45588825155627fc08f82a507261d741f888f11f32271446983850bf244647438809007229ac18389a707de1a6c0cf81b51e7e003c02789e287df02c4002881b1562209455586d312d50e16002811f0eca17e46b941e19d82047a058c11f18fa047c0f080b1000a17e41f78a56837f25743ca40b1823e078400285f90eee329421c80b1037e3b7c1c241ef800a17e45bd81ef007204c409683f288730f6c00285f9194a1ddc0df80b19faa02c21f9cb8d169616c42b98f708423084400243f18fb60f720f0c11f18fa00144128a57000a20a40f08a2086ef00142fc81ed0586303c11141e1823e07841bb80050bf207b401c83cd15ba0bbc17d89d315aa265a1bbc0050bf20b0c52941ed8eca07b2161d11907962bea0f0c1e1000a209441481be844700142fc8b8d169615cc31f8f6708c906fe0df8a2083c3047c4f780051052206c7608a2103c200144128223054a201c3da8fec84470b8c0f080050bf244641c8875d141211f483c88d30d4a2f1c6da411f94b2047c52a421780da0b0c3428542823f088c08f8217090e46fa08fc223023e00142fc837716f619dc01c4377800a047c1bb8385807207d451043778446047c1bb8385016302c401c4385870a292a1eec0050bf233fa1c2c0050bf20f6c1c280391a4e48a42b0814b17e628da1c2c76f10150dde08f8223000a17e44058753101e0f6c01c852514ae27bc693812d0262049c83c855924521b1c83b8e2d0ca226dc00b8b2d0b8e02f405b831b00c50dce85d8b5886771c7438f886486730f1440742c793660bf44c94223842e00144128846842f078452d8217023e00142fc82230df63a5401c4223842e047c46c8038842f00142fc880f0423171482c41e1800a206c52d411f800a17e408f821103de078452c41efa3be2dea0f0c0050bf2047c0f081f1010e07bc5258a570eb62fec4088d2704ba15843cd8521146d07be52a871703de296a108c03722ce07b20f8c769101507be00285f91d46168c3b486fa83c3047c00285f9078e203a0dfc9ef158a41e208fc0051036209469a40f18292348a058c60f199d0016058800500aa047c3ae880b1046446407880df042e07847438ff3037e16b42a881ef0f9e1a6a0dfc0b101be085c0028055023e44643ae880b104603c40f083cf037e1b6c34d8af903df11cc722870a83c3222457d41bf8162001402a811f0eba037c88c8809042e06fc2318fad0d320fcc0b9870a823f02c43d6811e837f037c02a88d91046233208fc0b101e20154002811f1866202a0adc42708c5047e0788b15016103c63d580b081c3292c50489ef1a8e314c7fb40d59216150a058ca5901e2085c00280e1037e02c46208d3f023e192c1dd8c7d0422021c06a815b1696139c83e8083059213b4259800f0d9207840ba8f4b0445078633d81891955056e0028c411a7e0eec1088087042e115427a845b09de16a41ee847318221e5c33e829503de077416740d58162001407880e1188234fc08f83bb037e192c1088087006a085c7f180d51696153c273907d01060b1c2ac84a909da1b2424b801903c216b423990750bae04240ad41e180322b0c79a815b8f2e07c415c90c681ab310469f83bb042200d422a84f50d923fc42d485b107ba00242399075158603543db815b1f3a0c1415c80b503c23b82108c0350915047e00280e101e202c462081bf023e2db457e901f01aa10e208fc0b1037e001407880e11882202c1bb88271a6902c60df80e1042e001405885d3023e3b92058c1bf01c2001457981bf01c203c405883b51a7e047e3ac8d34816303c400280b1023e153c2ac8abe83171b3434c411f837e03840788217000a115427e84f508c2116c2778d3f197a16a41da838508e6304408f867d0f2e062414a40b181c22bbc0df80e101e202c41da83391a7d02c607880050422153c5a581bf1fc6038401a82170f6e2bc408f8009011a02c4054818b095216a426983390a01062e1b982b90886062a19cc7592281084610881bf01c203c422a85671c9d084607881bf000a3f8c0708035042e399c230876711b2248c1da8b4b0a9e32f408f800921d605bc04686990f6e02c4054821105720ce4735411f842e00140078b2b08e6088419d811f1ec906fe3d881be86ef310437a8d3e837f03840788005166606fc25b83f109ce11542308376837f03840788005166606fc55d848f1a121af427a85a19846153a247c005091e03841e28ee5101e13e435e448f837e03840788005166600d410b848f188234247bf8d3e891f06fc070803501e200142d086bb08aa2d2c8388e61165616c43f684f9091d) (ReplayFast.packedGroup 6 0x329a0fdc23703f5149e29086f1093514962e787f28a2720c43f944f385261bc468744e7852620e45c544d18ff237d475f4499853e2dba24bcf050bd237da247c02b22a5122e3778b5288fb15fc23e4487873a0b5c14e81d4890b17a4631447d8dda39ea23dc521092911a608585d480fb020403e83f7001d118e2a681331079113e2a781cf107a04cc2a94443a0de1a7a21ccbab1c8e020458944118f4e0bd4156405f95b2117c0dd86d300be340482f800f19d6417460743f3930620021f8ce79006a361c0abc64d0caa04140ab43ef906e15fc64f43dd8bc6176c501800513e50e262ef8bc284df09bc6168c90870b13dc0c9437f8846302a1bbca5d000a0c566898a4a859338f469b8cee8587259c52f42b7933229846338a22850f097c60442438c022dfa120c1b71ef908e673a8fdd0681026614e893b12822bfc4598b551f02076404c82ae827f16dc09f42119ada296a0f7ce09059e0b3430085fd172907561ae81d483c31b7434041dd887612f20c9c1330159063e6bd9164830f250c01640a997422b641dc8aec8127114c219849680f7005c18f83ef009a0a4c8918fb70072052403d8027047209040c8824308362af409880b500c641b4049869708f63212049c4970f12355a03dc017009a0a4c18f91231f6e06d403d814918320fbc016819b0126435c2298433092e02a4078841b0262041c05a40a98f12445a049c31f00b2078203dc02b0a3a066c21a8fbb092d013618f8017009a061c0c986df07de44740c7802d00f60a4c8918fb7012600e40a480b500b602a422990d6812714743aa879680f7005c0c986df063e0fbc03d805b03c200e422b87b50f6607bc34c407b830e063c0168193063e005c36f911d01263d0c0c9831f002e1b7c88e800f00f6005c0c986df0b021ed43068fcc831f064c36f818e839729443548a52832701ec2c285590f6a2c6c52c4187809a0c7c02e814f1ae1036e18f80171aaa07fa054c31f002e3ad401680170a3a125c049c431001d01ee026831f002e02ec5fa80a90146016c0a4807b0326061c0e5809301b6064c02680a30292005c18f86df07de00e206dc0db1cf2126429384d11d6a00b206dc6eb0de21bcc06d4093809a005c18f80bb00b601ec05181490326061c0e58bf501261bcc8d24093809a028c00b831f0176016c0c98149030e003c22980391d3e024a0e5cf3b0aa9064e03d804d17b2064c05480170dbe115c24d8513005a063e0c7828d1f6d064e1549009009a005c18f80bb00b62fd48d281930f6a036a0c9c31f002e0a4c28b81ff1f6e126c0b7844f001d036e55c8abb232501ee3d9801701b601ec6c340db809a028c0a48017063e02ec02d8bf5015a061c79d8017009a028c0a48bf501b5061e0c38e3081b7154c056c615000a1862054c31f00ba053c35340a5862a00b2026c04d0f6601ee37886eb1a3501e600280da809b01e4026801700f600d404087b5014a00347e340a5809a0c7c03d81490d4e01e403f801701270adc8d8407b80f2013418f801701260e143da80a50072115422782c3001201ec3d981cb03fe0a4c68d40a5809a0e1403c831f002e0a1c7db81ff030e06dc108807d1e75024e03c804d063e005c02d805d014a02b402480a90932113c228803901260a1c8f240ad801a061c3da8bdd00720b0c22a8fc4815301242188249005a0a341644079809a0c7c00b86df07de01e401c8457070a126c02d84f317422e5c04940798dbe0c7c00b911d009a01e40988149001e1a9c229805d09361264268824922ee00b2026c31f002e0ddc36f911d009a00d41c483dd0491013600b831f06ee1b7c1f78193015202b42bd85810b0a00e422b804d04920dfc0ee82b886ff092436f83ef0072115c3da8c190126002c3d9843d0836125c28b883a809b0ddc36f8017009a0dfa1f7c1b9050e07fa1eec079001e114c88f438981520ddc36f831f002e447405682b9072600e403c8131001e104422981dd83ba1a7a1bfc4570a26125a026c0a906ee1ed40c986df063e005c88e80ad0af616042c2843108ee135400781e100f601343d9837f05720e4c01c805f0d3207743aa89c086ff0e2436f855906920da41bf81ff03720f6420c883b162612121bfc067052616bc1ee419386ee1b7c2bd80a90b0216142ac8067063e00140c982b91f6e0d241bf836905261ed41eec3dd152a2ab46348ab0832715ec1bb86df063e005c88e85810ab2064c1f8834906fe0da41f9828703ba0fba1f9c0050dbe019c0ff81b907e60efc09990d5223223f41eec3dd12ea243421c872114ee2a1477d8a68887329cc53f8efb14c50fce8628bf087e30ddc36f831f002e4474056839307de077420d8411100a0efc5f843efa10a00e403c8f53001d0f766b6921086ef0c7c05487b506ee0f7415c837f1a350f761bb81930f66346a1bbc0ad063e005c14986f11f6a3edc0b782c90492061c0c983dd001e1ecc2188d1b002e1bc428e8377092d0f760c9831f002e01ec3d98d1b0de214740c381930f66346c149879703fe09a40e542c9872607fc20882c903950e4e01b8033050e07fc5ca8410870b0c7c00b86a7093612640a784d1049244540164377863e005c1bb807d08aa1144040800f17be00e21bbc31f002e0ddc0ff8fb702de084466c807b036e00e422782c28423072c01b803304210dde14987b30f6a)) (q (ReplayFast.packedGroup 6 0x24ca591ca150e9a2c8c8cd8a0d079d13a6274824d10d924a67ce8d97036e386a1bec293104e0eec5d48ce7125204941be4ce787760c242094ce5a1a206ec36c8fbe8c7b1c9c31e8b08999f0e846724b1590420c3458a83bb206e09a41654617862615342be80831bfe01542a98e0909f604d430b40a98da602a47b5495593621b044aa47e5800a1f92666ced919b242cc7be4101861e15ec0804cc795f6203a5c5c9f70d7227f240bc81710192d6e32c8b8a86671f54199463796b618da629c7db1ae902c616b80b085cb0f6c629409985ca0262468c29d11a1315629b8c548c6719843194cc38f7210021bfc00d06fd0e963f083a486871d745f840d381b20d0a030c75d0e11003e069800e80b30164007405b80b6003a005c00b00c1018e005806281c7002c07140e580160392004c00901c5023e004808e8aab11542bd8554997b04e43274cab95ba1ef435a89c2994f00dc01980ad03d9320e4148fd5162931fe52d87d9149931f653d8a890bb629b2633cf25149d318e4118edf170e3f446c94c55a11648942a08c2100da265233bcfd5079a19da629ca6913e229b45328a0b137239cc5114c41904230fc1e483c70ced30fe410880f101a1d9457d4c3394b629345048997144211c45274c2f8d2a29da616ca810232268255acab51a06286a232c5510aae15cc2324c29886630fa611c1550b02193a53bc0390ebe2fc212dc2cb04b62c5213ec5370c3a176c13e915e89cb307480441ef810607ba13ec00514ed075e35681a5115e234c4a2898103ae04840d184e504f930660d282d90d5a37ca063c0c7161102c60588f3e96033e7c1e28821101e203430286031f6510762cc859701d610745804c0b9ca640225d6d027228125965d682aa919318841ae8d0a8a9b0c4c2be8e0915be23244b2854c919315f456f84611c1204d4464454da1e61534675460d826a3382205c20103fa102c12d829900561c44832860c978f20d469649cb96261a720cdc19b00563f2a4c7cbc7131e272c17689ea87bb27d41ee89f090df21bc5cb4c09800a2972601c45f0d312f665ec80050f5645525ecc7ab17b107c64078b9903e2359a5eccd3917b22a9a0e4c26703912fd62ff880a97cb049c83b4b5b97ca264c5ad898c97cb2f9417882ed13652f964e782f713592f7e308903a97bb258c9214bd98fc629ea5e3cc031c3a273a251cda91fe9128625184a097873c8465281351f5e02b25ddc29f12112e2e2228e8318412dfe2e6838295872b0c5264b7593e214ac4f94b6f998224cc4904a35949a1f9c5b74a1d93ce2a5c50e8a3513922a846ed849896df294450489b714a6274c24c8a2096db00d40198774942b3a5450a912721fd29d6528865b14a9285678f8afb1df928364068135101518de4ed8a11053e18da042c085001d24ce5068a150fce29d230cc80716c61864499486f8af21b6c22c886f08c713fc2314b5390463e125a5c1551072106a599d12716292cb614583bd083110263cb84090f252cae57e880c852f0a5c16543818b9e0e048184b278516449258acbf703ea2c5258cc1550b02195a221c4430d312c56301803896073f447ea8cc7007126ee4ea8dd30bc600144f34927924e26ea57fc135015911d623a913895f7180c57d4afd89fe02b257dc60500712be627d8d1481ab035448445e183761b642f04af3861e43da578c2a51cfa36d2576cb190e1512263af848892cf14fc2a185db12cd29ce1848ba28ee30f047644761806a00dc1ea473994e6293a1ebc345067e04b41eb460f8e663ce2287c50f0c1d08e66bb82388a5329745278a4d0a523e8a1d2c747074a1fe2337d0650e1d07ee3318e04830b06140fd92148ad7117c2b1c54f0bfa118e2a984630a9d023672e8a6b134e158c52240898a922b149158aed0ab2154c2a7813315e217f42ff808900720234577866f0d4a1b5c3b0877112020b543de87388a9315ac52c4089958a2be436f922b0ab22bb42a980890a9e04cc579800915e21ecc57d8549228243743854afb807207149254af98ab22bb4227922a95e71b5c5774af18da22bbe0e7883c95db48ac22c8ac59dba2962561c5df149d2afe51d85df149129ce294862693830ecc19f496b93fa25a617489a4928725a44a1458d8aae154422c858c92bb04d4661494998d2250e8ea87be89bb14ac26e49239cba1eea47ec74b0f2e132c38448d99e0600e2466c51f0f2522ae3a5879490a31d2c36c8d2c908f427c1d98416907739146f1480982aa1604051480183761b646f147ef864615f43e947ed8ca61944290858a8fa3386c2ab47cf90620e0c20a47898eaa209c6ae8ca48edf115c6ab47698db2071237ec8291e991bee1828dfe8de71d4c72345278b02005c29344dd8bd22eec77f40f582fa000479582ab01ea1372364ca35000a289235ec3cb079a437c01c46bb91ee25ba080c0171c12020c62a81290201017e680805f03762b645768131059d1a7e35f8d8a8d0b0014385870920ce00ac83242578fee095c3fd4681863e2dd22aec55d0c5119ee0fa88211dbe19de01c86031f9d18ce2f486328c7f20dc3e9463786ee22744628a210c5f0aa41a582ab2202294230ccc5d1206196475c46158abe14ac63f460f828615a431744e597621d1427286908bf31e9415082a3109a380c43887470d19174e3f186368b6f0bbc31045a38e5a) (q (ReplayFast.packedGroup 6 0x18662ea802722a50fce2ec83150c3608bc3c98a1d0e5a0b2430c83f2887b148441986ed0afe006423e849d084635ac3d6843c922f1af486848179972183440b48db9046208640687cba016202a3d2c4fb19711db634c84610aa220540988ce08e87307438b8d1c8c2b176c30a406b999e2d1c0354737812e43ba39ac0831bfe37c410e83f90aaa413c27b87128a5325e449885288a8715d46b687af0a861cc66b6819d0b661cc441540d18dba18243a58bd7142e034401c47318dba1eb42838bd716c2285c01c874b01a11cbe3a5870a8e0f0d841198e7089a31b7c5a7429787760c2c0aa8933082a08fc14b427185d609c41cf874309a11b262ed85e30d911b9e02b8001230919ee13690190f2d19762da87308c6f2eac2bd84590c461b44040854f09fe43b2302cafb1eb1150e4408d6683e31eb40f844958b7621921e3c7370e6907c61e38adb03e21db457d41f195b612541e381f11042203c135852f0a863f0c01c4543806a2f92297cbc11ac912561e3849515f61d943ad918089330d241a9833f141112561e38499104207c464f80050f56203c0fa8c1304d600e428a81150c9a41040a980190baa135424a4499893231045b0449996c2402450487f51f820ddc3d783c70a5e09ac52881f11042001467690270e9a0f3c56d812712c6489c32885b3093233c42a189750fd5150e7e08c5d1fed126639084988a5f208440743cd84d641221e3c7af10420f1c528852f079a150c8048fc115b6203440585d915f60ef430286370cb2294a31bc3bd000a258c50487f506ee24844698a35104233c47fb4605800a1fd41bb8a5114a628dc5258a0912c619645dd890b1842446c51a8d8919ed150e410854a893328bc4e1849915350f3641083c7100e150c1e643c7901a202c1e38afa879b29444108ced079a282414f8f008a97202c81b8afa8a8743f450691088a5f14bc3d588211016402c36a8bac8a5f208440643cd90420f145808339101a2dec189860515f6180c132863683e31ebc2a1852f104207c41e583cd15f62e6401c41f18a86409c5ec81f10aea15643d687ab20121f2c4f7867b0cba0b6c2a5467b8a86409c2ba852d14d919762c189968a97201c3fa837700da29d458a45438aea292c2a1882119da455a2a1c7ad0a8515163d789ce8a8715d40f88a090fea0ddc2bf8583000a150c51e8a8d13ee267c22282a519c6243c48b8b6f11b60c1c33d8a288a87294c00285750fea0ddc0f88a090cb227bc15285431bbe24822a1c8210ab215d42c1857f0fea0ddc2a18c550bb2251451b8c450dcd150e32c89ef122e236c48781f114121fd42ba83770b060014152892116de1f9c33d899b060e28920f8cadb0a5e0f241e3803910422bec405875918820f140f887f50aea0ddc2bf85830a86252c4858545214215142a58e348a8b48b453445438a5e0f241e3803910422bec405875914ae15d462090a10afe07c42ba852f076a0f241e3803910422bec405875918823c2c2c187f506ee0e441e2872d0a8a1c5c54c89a30a8627ec358891705c22ee446d87a50e0d15162bf8c411a5d14be2ba857f0b06208461f852f03e2203464c880f08ce2bec30182650c6e203c2ec85448c6f2edc83d452f987e18dc29787770f5a25b22a5c7170a8729044d18eab13f514be31b87771412197461f87f50aea0ddc2bf8559000a152c29787ab0e5e2a9c53d8a47128a252c2e9844512160a7c152854313ca2dc4500452f8a9614ba58ac7a901aa236c2208d6e8c6f295c61f87ab0c6e14b45534637962a18dc5294b1590422da231bc65d0cc220842ba85830afe30fc5ec8d91198e073450487f50aea0ddc2c187af0f5a402458a8a21093218da663c57f0b06006c4108d93136e1bbc1448cc69b270c444db4d918cc21fd41bb85591fce19fc484890b1b56315232ecc3f0a5a197264cc8211932331a32ec5751ba9152e41084ada14e331a0f8c82103e212b457d43f18dba2e820f9c6ed0a4215fc3ce87d303e60fc2111c72d0cb902ee00b82230a4216042a5849d0846016c55780ba9af718047d847d787421f5a6bbcfe90a9d35d67b187ea9ae7207c64c8cc597be33126b5c0290a3e13547374c578af6005c8498c57029238246c380389ad316ec6d2440d8a3210326b3c0df1411358e4128cd111eb2bec405435f86be31dc5d7898901e623d23c5c14d10721e2c28f88469a8f18146a34b658eaa1dba3f8c52b0b6a1fc429f425d8376421c36b8cf316ca04c401c8b1304ba0a2423f8378881b209c20647758f2a2f9c3ba4d5590722c4c7818f8e9a8f0efc86a4d3d861e34f2577c5530a9e02045774d3f8a0e00e203ec45f08c201f269ec08316c934e62c08f449a6f20e412484150826054c69ac2910059204657d88109a4f209c3a98f8481c7038c095800881c7479c09580e2983f20a460f4d23a256460c57d4bb197621d147624d159f7e0b2a0f7c57703dd2d0e5a1870a82430b7414e81209a271d2c687cde3037e3912685c6d9052634b43cb883909c116de1ce85b69a1317b41d087fa8d03055441c868083df0c2c0f74d0785f62b7257ad0351b52203a231cb9708b2118c57a4d038a4220e41438b1317e133fe0dd8f6b06123efa5e1cb9b178518fe186863e99df13dc57f408f8262023a5bbc5ef16ed33b633b8c3e99cf20cc3e9493382aa0c2c20c47e58fca) (ReplayFast.packedGroup 6 0x213c4a8887f0e0e0bd44908703066a00f402b435589f223843ed829f124210043818b3a85bb0bcc4db82dd0dcd08ae463829f06a60ac43ed88e112e208ac19a803d06aa046c1c887eb01ee1d6c65d87e9065a1c1c1798c2505ba0bd44db805710f2222c066858f1692198c373c9f513d61a0490d4663932e288410882930cbf20e449941d1810a00e2020c8c7053e0d4c15889710fb61fac07b8cbb09f2238402081d104560d5419a811b0b2a0334447887d0cbd074602080f70992213c43f865e80a7231c14f8353056225c43ed87eb01ee32ec27c80530082074432fc05705ea29620e8c9710fb60d4c3f584c90406238414f887910fe222c427872904560d5454b8335074e16540664053918e0a7c1a982b112e21f6c3f580f7099232ec27c892103a20bd4029865f152507463ed829f124225c46b286ff118e0d4c15887eb01ee13243ad8cbb049e13e447082a90dce2a4c4a882f303a208ac4db8801066a2a3401e86650cc6379a373c9710fb60d4c3f580f70992238414f87290dcd1d6e1278a56872b187400a424f89f229641ca89710eee1c843ed872506a61c5c3f588e10eb61dac43180ed233a093c0b18ec71171218e4b887210fb60d4c3f584c90e4a1c5c470829f109e21a43068891114622ec4908183049e011c0b192308eb725c43ed83530fd61324392871711c2231c14f8cbb05620bd407b86e7909e21a443f88bb0dcd0e564b887db06a613e43bb87eb09921c9438b88e1118e0a7c2dd8a59109e21a4432887f11761dac19d8cbb05620bd4373433b92e21f6c1a987eb0b761324470829f154e1d6a101c8e1118e25c43ed8353053e080c19d87eb09921c1c91b8b41055a0d44119884f10d2224445188bb1442295c38b824f007a0e5443180cc872b00bc1ca8a2d84522cea431c59512422f1451e424f8fb60d4c14f8331233a093c114475b8c1a2482334c8291dbe1d6a19dc8ef0cd20cec3adc829162a07d4585433b86762952334c33b14aa23bc4148ede8677080c8df420592e21f6c1a987eb0b7619a419d420391de001446389710fb60d4c3f58203040a1bfc6b287070eb62d041a8833b0cd229323adc82505aa0bcc4db82930dca10343ca875b00720efc7874669899223843ed8353053e19a455389208e0f13e452c4667965a2bea101c4f914b2080c5a389710fb60d4c3f584c90eee2384463829f05de309449082ad06a21c1c7a0816510ca25443338703066a00f44264203968e25c43ed83530fd613244778825000a238414f8a2512422dbc3348a2d0e16080c4319159065d218e14f87db11c223bc4128b4716de248457d8b71101919a63ed86690e3e218a5b8c3911676466c3818a2c96df1d343a98a2d1daa28aa5a3ca2112e21f6c1a987eb099223bc30e84f911c2231c52c82ef184a0d441198015154e219258ac80d10160ef457d4b019a8e355253ac82514e92ad63a6870a840b23bc4128a7514a9031e4708b3b231a081406280c691df00144b888ee90c72384703870310c52a9e2ca8e1702c64672431cde50669183611990db147913e61bf8a5d09f225c43f481f110c513e61bf8c08839f073c306437f89f20dfc02a832d1a4a19b43908d6514ae1d2c41a86d514fb343c38547fd932e1ff417889b689f313e4510437f89f228844b8837f11dd1ff67588b4086ff1ff43fa8a4d106e1f6c14f832d0f5a2944390837f14ae1b54490865b14aa1d2c7108d130e26233483248ef8fd2218e1088c808ffb349452984f90fea1f6c14f87210cb224845108a4d06ff25c452b8c81106a0c5447088c70fb60d4c3f4829f05520cb410885950a860cc44898391220226dc1bf8e4d197513e647089710fb60a7c1cb8e971676463410184f90ffa19b46b2872f14a6015432c8a7d14991ff627c877712e23a5c4708397231a03b4264829f06aa21a44a7872b0e771bfc29645c192e23a5c4708397231a03b426487db053e000c490861d0b2a170227cc9711d2e23841cb918d01da132459d829f06aa231c1a984f9007a21a44328861114622ec43e888b14ae1c8439d8cbb05da015a39dc16303063a5c07683970552073491a871710c608a4477802f0e7625f406685930ff913e615682b105d6058c52b88690e4213e253ec595124129d60fa90971dbe23d251ec671195113ae10384ea946b0a2c41c81551996106250ec02b004e175250bcf9d1dc237fa506c2b90f6a065a4e4c1e100a901960328063155e0b324b1ca0305ce27224a5c6cd00f1186636c80788aa714242ee862689f3228c0c14491837607e21cfc90124820b320d1c1a30e8e0e7c7af448f94fa037c55a447d8a3610d424e44699b3a292a21ecb390f2d108e33d870a87f3282455a8353088d0fce36d857f015e14848cf87ad03c600646818453093a301c8ff437f86320c8c0aa8419082a44b411f802d0216041c32b8c8f0922007218ec70b0e2213e425d40c18f5629f2059c3f9067d02be37688330a42123c21e857f0dda20cc3e98521015e030432680b30296361c143cbe1007102be143857f0dda20cc3e9843d06260c7429087ab03e21eb4603837f0846015423e8a7d08d202bc05985530caa0fcc08a8792850f10f42bf86ed10661f4c29087ab1ffe3a0405986570caa13ec247894b050e00e42fd861892971bb441985210afe1f4c21e8e810166195c24787ab00aa)))) (q (q (ReplayFast.packedGroup 6 0x2942092ca0914b613e44698ff681a30adc30486dd08be118443780390036034409b86010aea090c8148125036a41dc3e490ce826f078403687ab0f5e295c36e886f0036263c24790090f5a182416e80df026e332452d9227036a0614398896505323f7a16ecc670422296c29483aa826f40a44c7848f01be482c6648a5b244e411c3988051088d0346304803903c21eac03686dd0e96378c0da902904860b7406f860b01a2482c1e89135026e175a16ec7ab2052090c3a5886f0f5e263c1088a5b05ba15443e390250e110b763d790090f56402c097904700a208e466483f8856f078403686090dba0c9416e869b033e0adc6c487ab14ba296c510900905fe234c7c989ee85ff40244b884f91d2e282406f8d6c856f297452b82b70f5640243d682ff01be28241648a5b09f21c844698a291e7e27da17fccfb14f628cc5008a6d053a0b5c24242b7856e38e216ec7ab0f5a1d2c68d42c389f2296a15bc7ab0afa02043e98243108101b603686dd0eba0c9415b8a5706aa182446d833503e200143d687af0586296c6fd909b0fea0ddc00282110eba1a6422082dd05c31c846f042dd8a7e2434497873885872d0c17f42b7903e2082036c6dd0eba0d5430483f10d360cd40cf8699088207c400282e100da29b45448a7b14020e34465406d85c207c436e875d11b60fc434c84410d36067c3048335000a01b45128a7114be0b0c4f982b70f5e275a15bc14306a20b742ec8391223101b617081f10dba1d7446d83f10d32110434d819f0c120cd41aa800500da0adc5ba83dd13d627d44f885b50286157c314892d123e165c24f8060856f0b8436e875d0c12236c34d8335033e1a6422081f1056e289c511838d0a890ade0f88a4f05c207c436e875d11b60fc434c84410d36067c30481b5066a0d54002806d0b6a18548a4833b056e176488c8bb514d2143c51c8a7707921a1219dc5b50c2a24b44b88c1d112d0b860f886dd0eba236c1f8869908821a6c0cf8609066a0d54002806d132626644ce899b1352176c3d7898d22921fc2036c06d13361f644d4406d80da1f6419d8a2505c227ca036ca6d151228cc63e8a0100da157c1708cd2871b176c1a843558d321e9440b43518abe35fa19dc7a10f3e1f641ba8a5f058627cc4cd855f16d6259a19ac75d1b522e6c3e3876c85ff005c20542dd85ae2342158c753104109e628c8be90c99093e58990bf007108ce4128d6319a21d64302420985260c7c7da400f801e00b2102c155061216043758809002e1a9c8d6807f08fa00b40838109072600e428a8d871845080e41c8be684030c0c0dd90d10dbe3efa0cdc1bb1d9505be2d98c79175d058e3728c1a8233318c6b240fd8f6a359207bc0fd01c503b64758278819b05343219097232d031e18b8b4a80f30a340164047864220d414986ef09161ebc100816f033501061018a5d005f010401789710fb60d4c03c87eb118e0aa48168dc1000603dc24a4041805e25c43ed835300f21fac46381cd008248dc1a8404192e21f6c1a987eb0992010411988e1053e213c3068891008d00be4b884f900f21f6c1a987eb09920104119824f11c20a7c5188397167646340b180ed10d2213c4a78925018e24842ca802f039a1702063c2330ce21c0c3954079849e01e4029804111c225c43ed83530fd608cc26480c7019a2cec0b18119039a06044a8804112e21f6c1a987eb099208cc10182a9040a0e54440411992e21f6c1a987eb099201041198865053e183419d802f1241033602089710fb60d4c3f584c90466014c03c80c7109e237443f84f9012a0f6c463829f0746100430682ff055a1e3c49040c789f2093c55588e1118e1f6c1a987e9053e0aa419680e70b7e03b41a88a8706620b5441c815507220e3203cc05307b601040bb84f911c2231c4b887db06a60a7c3f5875b018e16fc2dd80ed06a203dc19882d5136e0e4414982dd0cbe29c430c8dff1f6e01e45308a3b197e2faa063c9710fb60d4c3f584c9008208cc470829f109e224408c8003039a1834023c921018e00bc0008163065e0cd41d380cc805f01044b882330fb60d4c3f584c910d222ec43288a1109e2244470829f03061c641048047019a00bc08d8a2c8233187407b835480a7093c27c8053155626943b580c70561014e02987070006073424880c71336046453844918b1e1c1c4cb82b192e21f6c1a987eb0992010411988c7053e0bd46cd8119002901e6184849080a71c1c15880790c3a231c4b887db06a61fac07b8053092b0d441aa405390720b5490d8053136d0d563ed804112e20d4c3f584c904661874063801481ef01044b882330fb60d4c3f584c9049e2384463893919860bcc8c6835112a203dc1aa42b18d4a1c1c70684f90cc6262c06386191335031e020897104661f6c1a987eb09920cec24a40799072146415886e709f2136401a8041049e25c43ed83530fd61324119807914f216ec6f480c7154a254484b81810f320a4c4e246e78082093c27c89710fb60d4c3f584c9046601e4331899b040a16ec4a8886503020cea331c6a51dcd01e64a5807911123592158c519107225c43ed83530e0e1fac2d9879309fe19342ac8d108457146427f879281ef165400a40538526229c20c814d09ce00e400d82888083231c14f8353056232ec12788e112e21f6c3f584c901ee014c33680410456) (ReplayFast.packedGroup 6 0xebc07b82cd05960dac1b680e3068e098463d45e399a233122dec81f16d1164e8838556875b203c80d8b2a8673207c32e8338823725f447b87fb0fee095c2cb85990236138c1d6448f8e963592064c8f720120a7c3d687af091e29744408d9f113a07844e48cc1149a1bfc2ef85970b32401c12b842101923e543328ae88a5f00f407580ca89f32d4c411830d067242645d184ff1fad130e1f783f289171a1c02a43dd9a12095c57343d59a263884802871286eb13ec1678135172909f601e8598833b1c2c0bfc261126904de40f86d50561034629680538bb2021c5c38db7033a037c50487af00a62202043c0d1010e1eb46f0408781a229340438db7103e04dc2ed8ae4826f03440438fb91b6d0346043848b0fd200144208a5d0faa037c504817f07ba09f437780550f5e034427c88d313023e4c09b819f0e5a378c8888b6082ff05fc13ec00514ba037c50487af000603420bfc1e10339021e2ec817f0e7609f45e08db71ace1cec13e817f0bb22f046db8a5d09161fa4196839706ea0f7404382a50e5a30e44c0897111c2314a1bac5d9178236dc3d7888110020152043c17f0bb21cec13e8bc11b6e021c02a832d14f90b9681d910484fb2a0c1728a6682ff05fc13e872111be0b962f185db05c32974074c0051499021e04380e914ba0b8413e87210f5a453a170c67101d3176407486e10a5d03a6245808701d2001452685db0bb209f438b872114ce378430c86e90fd20b941ea90a081d3001452685db0bb2203c40583c909861d643b190a104f9021e2ec808702fe03a4407880b07921d6426140e981be36da043c5d905c236dc04386d50d9e03a48af42e1891628241a6837514c217640028a4d0a560b8434b87af0d1227642de8a571d1622743d4859312de2394198874307aa2e0234bca81091617643308659150629fc5e083d50dd22a1449383dc85c3001436a86cf05c22a12344c0050bb22f043708a830e323782343c7ad0cef014c5b046719b6e1b5402a42bd8db62fc206ac0d5128a0af45d240f1877e03c2333ca2f05c627f228ec6f10a3a127207cc0b701f2411a0ffc4570a2e126a0fec1fd047a07fa05dc6f1017506060c0829d05b20aac463872903ad198e36a88aa81ef0c345d183af01ee438a32fd01b15f919761e28e77113e04cc0978fda87ab0ce45e083d48c331b3c30c8ca48c67203467787088c33073c79043d59faa202c1ea880e8c2b00dc01980ac835721c445481aa8c1b052c81080b6827f1a1c433813e8a270e0c2894609964e00e2302c4450c65170636b85210f250f561ea87631f7916fe45b8df087830f0433543d5a0a60f5226dc0370eb20dea13ec27d14d1130e056803923be203a09ec1431a9218a426184db0ad2212c09e459594721adc532455f9e1202da2a2c6b5136914fe5eb8b13202200e221fc43f13cd0dc63dc83710f8514a64d0856514c90c9e61a894283d702e405b81eb064d143e90d87be89b31c7c38e886089932a1c53591510bb6001453c44af956236cc22389e2875336ec4e28d4313fd0b6e1df92271fa501162b482db053a260c4c0898718ba25c44988eaf0cba1fac02283a91b4606a437b40078842001c448435b86b6305a24acd5914a5124e16b862118ba1a22248d09f0825122e51386c9144512166c4919f015d102e63a8e0b1379102656387bc87e30fc454e408f859e023c16543f98e9a3f5433b881087e3286451889c519aa27fa1e8d1d714310e5690c8aa087271b7c617435593de28245618d0c86a315ec1aa4115822a15ec1a8804d0f6a44ec5ea8462866b209c5ef8334832f3e0c0cb438d8af6153a08ac351022a1ee4569804d062e0e4c1d543458f721f041b889c31a962a4208ac11506a20ad63dc8ad2822b0d44026811510720eaa08ac351009a0eac18b83d10f660d1428d83f1071a0e5458c84cf0b020554894865500560fe42048493022a2be430d80b9056a1d2c6a2800d20d10ad615a90b516da114c34b817500b50fe61a88bd487e30c5c1ca87b3068a146c0aa85810caa0d441b48415076600e427f8bd50f250d162c0824907a205541a8804d062e0eac2908f45071a17543da805d06890f461f88fef07a10d1615c80b918b644bc1a243f1862e17dc2fd8039072a0f461a8804d07571ef44db86c714ad0e562908a3486a30d4417389ee872720a40aa86671f350e362c08155107244ac51a841506aa2bec6a881350c350d56290912b146a386a1a8c04d136d0cee0aa8d38866b2fec01c43258612017a17fccd905bb2c4c86442c38dbe11642bd8aee856f20a4599829685330c2c1dd8dfe830b1acc6c54125901620348cd8da881b317f46cb40d193762762067c21d042a036406784af005902ce019803501660f5a048c2d3059a0c3c786405381a21b74029874b178d014e36e80d1030a0c6403681e1024a1eac8048a5d031e282452d805311a6265c52589ef206602420c7c01101a1061609287ab0f5a01b452e818f00da29740f080d1053227bc6868184853303443d5900913020b0c0c2c011141104de57b83dd0fed049606886dd024a34843f741258f5a1ebc06886dd10de006c4af80479a76011a068c6dd01a21eac7108d1e81a31eac036848f03c21ebc80487ad14ba1b7415b80d11a36378c0cf812501be296c18a89ef14420a744c7835d1f26234c46389211e82)) (q (ReplayFast.packedGroup 6 0x1f64804806b042230744b788f712fa00c44db8d250e42295c3d79101132e0bc40818d7314ba2b0c0d140e38f561eb401880df1a3620d4071861882071eac52d8d2501be4024196872114ae040c19c8a5c8207296c52983db08d229340358211149e4524081413d878a16f419c40c38e2e1f6474b835d05d625bc1f5897d11ee1d0409e85990b2e068c1ee80c3094a05e442440318f560c4468f85e10061040e3ec835d183a0fac638896f0e8a05044be813d07be1fea018c0df14b6004468f81e1067229745618a4f0422288452687d906221ebc804835d183a00c41f5897512de185c39681b1121a25f447b831520d641443fd8e630b0a0e441c7810304721a9a0f0c7af13a60784160427384ea0b5c1f6827306b22c22131c7f9077a2eba01fc03f04c50a9e1cb8f4707c622344258227054d12be37d8fbd010618442aa4477903213ea069cceb01a511d614986d917d1115e7a78da8886b20747a78784877f06ec24488a71ed504be417836f076a3bf44068afd025e2c7a1cfcfd11dbe2bd21c9c70909c21e5a19ac827066a38546d44335904e3d4419a431d90322da20abc5210ae6055a16dc7950c721e5a058c35d01620a748e742ad86160e7a128cffd0639091e41c8db10a25058e1498162819f1c24007c21b042a033c01c84ab1e6e003a03cc83107061f3c209815300f107d641486fd03ea2c543b3803883d7386c7e441df803a373a0e9ce1b1b2d073e1498b4a823b01bc73f411195f6210a084c34b053e23cc4788b6311c20ab419791b504a2047401e80eb16f103be1a5829f05de260c4c0898916c6238442c8c25055a1ef419791b507d208b41f381d301de091c088803d0f0502d618f8059016903863da86d1039e038459e813119ea0f241df83910212077c0f8898f2456395a0efc0050f621642084c6d101c22cf41c983bf024e04c44028753039e00143d682c3002e2b2c0848ab90f62077a096ca5917c62882084c6d12356160423e80b702123252070c7b50726317c84e83bf024e04c4368869908a6115c88881b5172e073c00280e10f5a005c56587b1025a10d423a847703d62af402c81e50baa193c3cb8ab903bf1efc721412da2221b4434c8c5f213a04c409383bf172e115c1c983c90fca03843d887ad1596005c403812d08a6166c028867d03be02f42ac858113a60f2400282db0f7e12ba2cdc1b5208d03861e483bf0d3211043fa83770b36205c070459b877e0f243fa8377000a0e442c881f101c348ac0704591931e30ca1c9c6d10eba0e4c8888699079206d434244e39626415a0c4c1890da64052262c6b318dd0ace7118d6483471f7c60e8ae306ba259428282b30f4e0a842cc859707d603ac27181a2866727e43da8326846b1f544978975130633a431387eb0666131411a456996562fda27dc5e30e9a18cc40543998e9a1c22163ce25058d0afe0d48399057d029628c851f107222641248877024e054c5ca80a4890b1cbc3a5867a88930be45d9442985c60e741de861f17790ef64c488590f7e18941f443a19342040451f42c180d62b6a155c3bd077e00e4412875916290956180851f0a32229c69b41f39cb6144a0bdc293196104f63ea83dd10f6223474b8979126225bc47b897516c61fec1d0825706ba068c00082a101960ab4155859b00ae05ec09e41a39d2e25bc47b87d50ff60e8412b835d07ba21c44468e170b3214bc22382a3019500c60e687d506ba1eb46928287149e294c4cb87211ada2b0c0a182ed1d2e0fac6ba8c7112de25e44bd87470e8a0e842b4897d126221640188d4907da230c226802304f504ee09d83a1164905d63ea897513063a5c0ba85bb09b101ae3d6806a82cf27bc66b80bf873a02c2035c0bf03e229745298055149a28841ae87d50fd2294468d8659034636244cb806b13de084c1ce85911f2d01ae6c48997039a20cc32c81f114ba0aec79385590afe15d451b8a4b062a11a4355806b089211145ad8c9d189e09540b381aa83471fa40f88d1b14a2015452680bf0b7216ec52e8a5314420d743ea82a9136e44040578c0505d6068c3948a37109e218443f817513062d8c6eb8fa082eb3424639886c817f07c452e8a5300aa2934510835d0faa0aa43f48e9712ea25bc4b8893f121a31644be8d0918e634943368d1b106605d451b86ab017e07cc79389b722020bac4b2842d0bf107ce0f88a5d1d2e25ec42c897518ba1f544f78e99195e1dcc1ce82d71b121cdc4cb4175906628840f88a5d0afe12140f9865d01f627ba05fc1f114ba15642ba8f6f1495018e2c18055003a0c8c647831902aa02f405f813302ea018c6fc415b8876056a0cec74b0daa0c340ce8de284c700ec16040bf817e254c32a8a1d021238fa0e4c14b00fe02f20bac8330b060c640aa8323017a05d40e48abd026610643c8912a83930c8c0aa88330c121f720bac58302aa0c8c05e8c8f106600d428c87dd2256195c27b84fb1a6604242148f8d155d041e01c85190bfa2aca031c15501060a2c5a5841911ae041c0e4826302ea018c784420d8bfa08321eac74b07a90a1e33b805483c73dec0f185fd050d130e1f788370afe18fc30c86db01c5078e376852109863dec0f184fb0ea10a1e30082868cbb15fc37688330fa6319418680ae81f70a741ce80fa81c70c341d780f7059a0b2c1b680e3151e1dc40e34619861a) (q (ReplayFast.packedGroup 6 0x2482003c069149e294c56d87e90aea00ec41b805708d6314452b87ad1226018c67c89970002282456d89d3008222bc14f803b149a015c1ed805314ae1eb4489849514a226dc3fe910100260bc446281d9113a06840b58e17000d01a652787ab2012294c52681f114ba292c2f4852b0002282456d8041121e015c235803b088a3dbc2ac854700ce446c0aa8323017a1eb400e8d3b1a35015e51b803b00d207c4411805713de0c34035c3bb075a203c02282cb04d236a202bc0690f5a021c01d882300d6015c08c8ada80d700ec1918d7880af1fd41bb87af03e22b6c8a4800114120344525899713a6015c62440698f5a00ec0008a0900d201ac03a8055062a01b41f787ab0422402452d8d1b00820d4c3bb8981149e4924064896e80db1ebc0008a09010e01b444040878dda478a03ac7af00761eac52d86db00da293c0348a4b14ba014c0008a0913a6220402081bb1302313460a406d807615fc31f406b80d200ec4f7806b0f56296c03683ef07e6302a036ca4b14ba00045048a4f179a2604020900880d727bc8f1806900aa0c5452e803b000228240f18db7092a3762034c03b000228242bc91e312261ebc0f1888080af01044874053800228243f387e105c1011640590371b5100ee01d895e807b11142958c4e8077011409b803b14ba1eac52d800114121f6c3d7803d13a62884020839711e22604382870d10be2e742ec8087035e15f407d404f80024182022c7ab14b61ebc01e803b000228244e9805504222884458829f149a25d45b1838914ba207c0278045132e0bb402987ad1e4e18ba029c7ab14b6288401e803b0f5e274c02a821100022824458897516c629341c48a5d009e265c0a18045103e489c3ed855918e21764172404f800228243d58a5b0082243c02a804f0afa161418a8dd120d5013e40f800114121eb46188e4114a101166d0803b0002282490f8c32807b293c01dd00915b620ac56d8001141207c452e837f11e2234c01d8a2103c236244f78da1132e142c2438097184d00ee0008a0903e2297456d8a21072e26dc3d789d3053e0bac6929101119100c60b88b50804b16544dc400195b6000429640079182076a000c7ad00022b6c0038011004a063c003c00115b6294401880df000e294c67b874b10661b54466869900761a6a003c00115b619fc003802580d64022003c00115b61eac0f88a5d1a3620cc5288721136e1ab40188cd70cfe27bc06f80c107b61ebc0f189d300c6440451b829d05b206044cb836306c2004c04c8c19171222b40348b3f098e3dd2000c0df149a1bfc01889ef065a1eac52d82110fb2293c00083db002226dc0038cd70f5a29443d7865913a6440414e82d90e42295c7c38a5d158606041b1836103ae24f446381fb1242137c393853310c2009445a884511f605b407a842f0416011412b40078f5a001a01dc17f0cdd001e3d58a5b14a6294401d8d5f006227bc06f8a4d0f56296c529800114a200ec10887d90f5e274c14e8011136e0b6488089650692001c24c821b02fe1a6c3e287cd0daa112a01dc74b19ed001e000801101be2934018839107620ed428883b3221e29743af82bd09121a8c5258dfb015d00063d787ab14b6030c0038d7314ae14dc5108a4f01be29343ec8211006227bc19687b913a60a7460e835d05ae1dcc4ba897712de25e44bd896518ba31644ac88f71262216401e8a53057e013c01f839100a617642ee881510e22b9c39688a111fe2234297800100761e8c2988e1715d6358434986b1083d00ee481859d02ca1084426400198ba0b5c14e87d9000214cc01d89031f0219640d287250305014e029853304f9014e16b806d00a635240a1850d0a1209ca029c05300ad01b60a080eb0c560fb42cc85090efa1dfc3d1853115d61a32029c87910f621b448d83c70aa614242b8862b07c23b4a01fca2113a60b5c13b835b007e101402b888300e9013e027839b1ae900f603691011a49001e3d58a5b1442037c52687d9042200c44f7832d062a014c52587af13a60a7460e835d05ae1dcc4ba896f12ca317448188f71d7a05942cc8597007a001c29740c38f56296c51080df149a1f64108803113de29745618bbd130225c427240af88821372032c52b0a7a1502018c0df149a00c43d587af0f5a40244db8d252202038c0578a21061a0ebc27c90991746240452e819f0382019c0618a4b0206130c41b801d146e03dc361836d00ca323c4cb911b05e2004c7828bbf03b1040e06f87ab14b602bc51084f914ba1eb469280e3061a2e8c1d78901213207040618469062a29343ec82bb065a084408d896f0e421fac52b8349106a03da061c08b116e00e487d90dd1a3102be07187af00621eac52d8d25220226dc06f8a4d0fb240243d6832d0e42295c09e86d50206265c057886f0a7e28dc04586c31bae090c4ba8211183902be52d8a5d01be26dc3908a5705d60f6c33f832d062a11a40618833015e28dc3618dd70c4235941c88f231672198a081ca5d14b6295c36a867f0a9a0c4c18a84690186160c67340c3949a1f641088a4f183a030c4b7897d1a12401a071c7af00621eac52d8d25220226dc06f8a4d0fb2402452986ad01c62884035835d0e42084452b8c1d12ea25bc393872916c623dc08182eb12ca0ce47aa8c4b0c2e1e9c15182a11b6e1072081c7ab14b6038c51080df149a) (ReplayFast.packedGroup 6 0x43a680d11abe01647918061093e02640018047000a021c06a8e2b0db23eb40e28b9f0692037c5588db301861aec3f540df8e9a018404380d50d4a000c005408780020344791874d1abe018400983db0132000c002876f17da1b5c6ab834308a62cdc21290651b2a205447e83d30996021c57c812903ce079428e858900b635c206ac15b0d3103460008061093e1d3438580990006004c00280d11c8a09840b9802b20ca38846ab86a50db2071406a855b0f76037a071c971000a29349138b49141e23bc4ec40df800200145588a191b66030c35d88b081ab36a4777881481a300040018bed1bc61a9433c40c587b60b42056c001150e2ac450c8471134d01be7918bd70071004e009800100de3e1c51840138002001c04c806f152628c40098a9d0cb20014526833514d614ac3a68ed9008e000c1e88909122a256c06140999032000c3a68b2f024a18ca037ca21066a000c0098ab70e9a209c00387bb0d4a34b41b24013866a209c001874d0e2a1e2458780ac80172adc3dd40038e9a20944068233000629d4412874d001628ac00080030e9a20945fa8a7501321bd400589f9153a466c57d8039024e2b440008a9d0a522fcc8dd400b994a3f6457d400380020e4453a874d104a2fd404c8007000a293433f800b166e2c8c02380030a42004c4ff83d114d628c450c8a930a56196449083f111a60c1c06089a680271d340038099104a29d41c8800b166e2c8c001852100261a943c94013813229d40058b37002627a483c8a0480271d3404c882514ea2fd4009806f13e1004e3a680070132209453a839100162cdc591800317ea0014526852b0a42011c33f80c5054a41e451486591242234c0098581019e3bd458389b2819f1bc483f40c58a4227ac3de84091b42030637880170b0239e2001cbf50dfe000a037d0791445000e0008005149a030404a80470c3a033c06880d507a229ac5228a3114322ac4549852b0d560d3432c8af10006248444e89030352069c038806f11e224ec4718727065e0cc406280df112621840a3822707c9037e45a8845045210b206ace4b0f79034600089ff1582392c3e040cf8002033c4ff89ed13e2392c5f540cf808e001452680af1c960b8c5028a29143e288c1528659088a14ac2b0892101a903066d080d1008e27bc00080c1019e392454940d1800202342958a6b1c9642ec3e040cf8002023406087c115250306000808d0cb20dcc1e88a6b1eba269a048c00113fe29ac2d38a1880171d3475d4007800e20943a6800b233623d2005c007104a2c82003c74d0e122ad400280af000e2adc00584771abe003c7c380c10f6a033c40a834109ee064c1e99065031602446f740cf956e0f146f740c18e9a002c23b8007015e030438440c9821a0942060c047156e127c0028a4d0fea0ddc10880c10bb213dc056822f0b2e0d2448a89790fd6296a060cee51b89002e000800b015e001c55b874d0f6a202c4e988270259002e00380af0e9a1c2455a800509ee18542128f330cfa1a942464007815e1d343848ab5000e0324270800b12c236bc3cb400b8e9a2ad4384800b019200146d48f33102a030421280390cfa04c4366886a81831d3440a8ab50e12002c19a84f522421bd2005cb111abe086c01c8da90181001e3a6812510320cd43848ab5000a002c40a919b000e0f141e4833d066e00e40ae84b509ea12ac2ab85d104a20d9c08640078e9a002c40a8391024a206419a800500021ed42a4800680171d340928819066a02bc3848ab5000a184c6d4861102ba086c4b0820f019e1b8c3cb85d109961ed425d802d070e002c072810c819f00044bf84e119121e5a064c6e3000a0cd42bd80c9099613b483284251b7219f43da8194819315ec3cb8259046e0a5400b849b093a115421240c3800200145268a6b0a5613240238ab11b66165a060c4b509ea3c242ab40af8002296204cc82507f1025e57d828080c72a540318a9e810f349c21e40758ab2153a036c0010a921efa034c0011571018e0008ab1059a0b545e54059819e1c2a023c04718fd015e02c904680a736a41c2404f80023c840889118808f001452d87d514b900ee00b86f1000a14842c08afb0caa193424e810509aa1752009c0011462264c85d856516b1001e5048a4d000e1efc0098123139d004e17788e71325001e0008a871462269c4f18ab105da11c2001c2a51cfa30da000c7af12be001c01d800114121ddc3d588350daa296c4e9804106a626040278a4d0026293c6b682b114ba000c5a483550fde25bc18a80c880271eb43d58a5b0076001c36a8319132e015c02389b70026274c1788001141201044578a5122021b0c0ec819f1bc64702023c05708d600ec00386d50632006c3d68046809f122c3d58a5b0076001c36a8001106a015c235804f07aa14b2027c04f000e1b5401d8835000215d410685f5171a1f4c2b5819d1879013e00287ad050e013a001c7ab14b6001c01d883513a6297400187ad14a21b543e9800114120d4c14f805708d6014c00d8997008e161c2a19101136e0bc44b240038076000450483210005015622b8434800f0154003861d13a6018c01d87ad0f56296c08c80011412274c52d80411302001c30e806300ae11ac01d8a5d1a36000c1aa80470c2e006a031c00114120a7c529805708d6014c18a8a4b1bf63744610890f16e6))))) (q (q (q (ReplayFast.packedGroup 6 0x211a11dc5591fc204da10ec2490a3e2aca10cc42710b907b629085811a45037e3668b00808b207464383bb008a0874881403d82b6037c0688dfb00790776221883d011608a20bec183060e133c0ee414f80720fdc136817c81b30a8c06c8c0c816b053c05a41c38dca1dd43ca826b194103ae17880ea82fb0bfc1a340fb875e0cfc84c8e850826350416f40eb85da00b2059c5591c1201a2018c033006202ca072c82f1f15036603187572021021e8688b4d0db206ec3b0808b079a0fdc87288b680c70bac15f803880c3196c103817d034e21ca029cd6500a61ecc54a40539aca002c354853a809f013c03089d300a61ecc1e590cb006600dc8a08765160607b48fd85ff01ca3c347d3405380c2013c4e98da90f66450402980631b2e1ecc8a08da900c6320c00380870e420d32043c08714523fec4cf4063960603940968ba901162c32029cda9009e01848a080eb155a2a7c0298763219a04b41dd8a3301b2341c4d44061800635940d18a5a80a73ef401c808b00c5013e4e987b313a61ffc4e980030eba1c2c0279011038607b41e589011faa08643528f110c2a0b5440d8a5b0f7a2b2407d404f809e1d74030800317861ecc072812d00a62ea2027c75d0e16018400181f50672442c57d804f00723b9421d84f5096a3da48338f330d4a1a8c11d81bb058a0ae402d87b50112296c1a1834d934a28bc7fd80fa86871c8451480871c4a0dc219ec695009d0ce63ae881b08f1068e40c81a323110cde0ae8e0e8667047c4d6433185ea282402089a8865f2e54271432b83823452194c0031ac90c8e0fd803884cf3e7413386fa84ff0544168864e81db03b413f425b8602096a190c6cd090901666af8058825f0cd409743198b1e186a18ac58f0ba900262c780088627163c25f43118b1e12ea186c5af14990c1e2d68a4c85ff45e452642f789662932178c5cb14990bbe2d28a4c81af035c52640dd81ba2932176c5c914990bae3058a4c85cb17ec52642d98bee293216bc5f514990b462e38a4c859b171452642cb8b862932160c4b714990afe3038a4c857b12a452642b189722932156c4b114990a963f4804718390a8e006845f088505be269816e84c71f5413142a1873a124a08ec7e509e101c6038811c85370eec2b442978a561812143c6d705fd042e0858b3085071914043407780ee01a2140c305142d02ce4e080b284fb20a414b40bb860a02ea13bc6f118ad09d661680c284e7083c1be426190620e0203dc6df00f509463ef849684230edc80b40758c2201d2070c21101c104be119812e8487229c15641ff8dae07fa11cc6df122d08be36f8cfe84530c0475942278da230a210ec2690945084636f86bc841f209c599420d8dd646b2049c6d10125082e378909283fb00ac14141fb8ae6412a007c21d001d07c633380fa83cf14a406141e59716040a0f1c819142907860018a5c822332fc08841d9962e03120ebcbfd015d07168dd80c2835f2b3406241a9886636e20bfc0170dbe05fa0d1d1271b5106762d48a4c832716ac526418fa46e274a0c1c5b1149906061e182cc82ff06ec26881fd1dda33ca0b8cd971c3606dc0b8403b8de2424c412803a82f306144e8417181060c3c167416d8fc21fea0b5c56707f5015e784805682cb0c9c3df833305d22682017cd0d005e2602000c0010751057600083f482b700042644147800216320a1c00110ad050600087ec827b00041ab408d80020232044c001011104de0008ac4826300042a4412d8002192a094c0010535049600088d482470004915411b8002100208cc001065504460008a86821b0004552410580020ca2081c00113fd03ee0008aaa81ef000441f40f580021eda075c00115610396000884281bf000452240d1800229aa064c0010b15031600089e28187000454e408780022a4a037c0010df1001e0008aba800b3a7c1db8b5f1101000e0008007000601bc0028a5900022ae458d401380022ae48524005800e000c009806f000a02bc04380c481331a7c4f6408794a20f6c03b87bb0f7e30d435f82fb074101de00085490202159a03ac455071900163a680751d36021c002800700060264009806f00ee030c06486fb015e0d9471287bc819300041ed80c92106278a064c00107b603245ee897516c6420c5498937143103260008ab1152a384c4e340c380060264002821080ef00041ed916d00ee02b46d9407787b601dc056cef5227501de0008a19138a01dc5ab4087a33601d6000806f000e1d346d4881500ea021c01c8131015a120437c40ad8e9a01d400983db000a0e64832802b09960dea043c00100de004c1ed80070e9a115427a84ef0df21c3c3cb823709b501d63a68da9102a021c03a8b3700260f6c3a6870920a202b203ac74d1b52205400983db01861d3440a806f0132000c0098007000a293403a8556815b13b426d40758722020c05680752149021e000874d1b5220541c8880b00de0264001801307b6001c0028a4d0d4a1e3437c80871abe032424080830a921eec056c001138a269c17b80ac819336a440a80c392ba0f3a043c0010df21a946d4881507220f6c00284810a9e25742ac857b02ba00e410885d10a0212d445b91e700920f3c3dd800112e612d42558047150e2ac44d381431aea0d24064406f8e9a03446af8f23010e2c446d48e3900de3b943b48fac810f) (ReplayFast.packedGroup 6 0xde60898147008a139c057813714a2294c1cc8b5881f7044c1b780fa868b2e4c3e042c387e2277a123c113052620bc18482110406425c01c85191915080e0a683b90831051e10180450db2044c149882f048e0b0c22c8d5b0706051c589879b06f2145c01c414797fe354c0a3427d8ace1efa123c203015e159c089804505261b640a283ca84070114101811305261b64273814503ae02bc09b8a51179e28da101c20302250906089814d059a091a0a2c3091a7a006c5a74079822620bc42840558ae60f8a022c0af0f66001e3d880790226274c120885b000e0114732827d02460d12022c145022601e440e8055000e0eec4068467190e09044e98afd008a216c098834480ab044c03c89d30482216c0fa8054828b274c120885b02ba051202ac055156e0d12120c11300f2001c1c780978482025a1c7c113103a0c24035414580f2044c40e839f07ee0e3a003c145000d0fde3348112800f001c64d414583ae01e408981f500aa0ad203cc7b100f1008671986270c521134010814481e703cc0a242f1914e0bc203cca570f6601e219bc113075e3a9203cca5107ee0cdc03c811307f2220463480690ace0526041840102923a7c81e43f980f20cdc1fb86b907f22822200c57b15bd0fe60898ee900150fde5288079026231a21f8c2f513450e664cb82f513a50cde52b87b307320cdc508807907e2075c4408add151a0ad4161816a866f1ecc19b801102250e661cc8ad687eb1eec4a487bf12d207921f8c7b300f20fbe09883ca85df085417740798f6201e21a1c55902460f8c09b407987de01e41a143e39af60c8a1a1c7b3239901e61f1855906e60fd41a183f502260c2441883f10c9a173403c8fc9114d0fd608982111c350fc608983090a2a146c1f843f3960a26da1f8c8a700f10f8608988310a220f821f7ca570f66075c56b8a5085ff044c41882cd05fe0b5c1db864d099608621b9c113238e0dcc09143e38f620f8a1f6cc6d159e1efc51f8205035d012618f804887c342f42e783e087cb001c3dd43e38f661efc1f289db10b60bd44cf83e307f50f966348a5687c70dcc08943e19f16044a1efc5e914710c46266831087af125479e8a0887ab180c57d8fbd21950eb65288ad714ad0e1e1c387ba84bb26dc5d98a5282271ec40578a2104ba044c5288a530d521ef483c82f913de0f5461a425d94420f5c0898a5107ba27bc12e8ba71946265c69e89b684bb044c52883dd13de0eb455b869f19461efc51b825d136d0f761718ba70d3e328c3df8997146e26dc161806884bb0b5412e43d78226293a1eac077136d044e08980ae87a7474c50989dd0e921fe412685e487a32f2c52941138f62044a105c20b03a5044e3d9811307a10a5e8e38a5514a2294c5258a370d520a5a1e8ca5114a6063c5e543cf826e1efa089c1130759094609187be82271ecc510818f022506ee78c81bb0e5a2c4c1698af300ce048c12841138226294465187bf136e0f3c8e341138f7e1ef42ac86a508c62f5c09b840b0a0e044a1e7c6d70a4220b41e78b130f250f3e36b85210ab2048c00b8527029612742298c070cad0f363d983cb83ae1efa1e4c2e3078f27b435f89f6875b1ec41d643c5802e157a1d8c5730da20ec20bfc17f07550ef64d8817113210ede16b854e876b0b5c2a843b188b2158a1d6c0af14ae1ecc528818f15ad0ea617d899687430b9401c439b936a05c44f643998f66075a17fc2d705fd0e3e55b87c0871b27542f4843e871327442b6898c82ff0c3c0bf438782ba08e400343858bb6177c537434d8d7e292217bc2f706990e066bb8550811f06cc0474099813228a44888a1e81330b8c4fb809913e90dfe0e0808e86fb389c50341f985960ce41248291019a106a0fbc1f703f21bc400d40f1855a1c42061cd0b0e1100f61498003104e03c41ad86e50de21b640a180c3007a103481a868086f70ac4384428d9c4223f46f58cb284071b641498681114a080c58983cd0c023b0a134c155051a09a434043638082408a0a4c14906c50bbe57682ee86e720c41468b7f1632146c1c142ef842a1e1c28882ef15450dc62bb8112868f15dc70d834722790d5e160878706ad06a67918d5f0e120b0415882ad0a2200e484f8d94809305542c0804883131c2482882ad0059044e70d811280b3037484b805880f701ec69440a38fee140c3134049802e1a9c05181890092114c0d4436780fa2bba1b1c0810af6028a1b0c0170dd614542c086a71b0e363a1adc827052634b45f3915a86b30354384435786720d56160834d85b206721a3c5770ad50a364188cb1051a1492134c83907060dbc5bf851f1aa2332c826824681b72adc567407b84121bc4149826901b61d5403d41af8f7606bc47383471341034606882f513310d1e17a8acf13490bfe166819c85e32404178423d85fe0c1a0c5c80f0a961d647de412b82560b4a01bc037006a1d54366909d031634043cb845d047a0a521a1cd97026d009e0158027062908f6608823d0cf90cfe366853e86730b2c168802c8513139c00d82890ee90bc6794803885db20e43f985cf0c6a18c4800829109fe229c20b41639072058a132c28b04ca1e62175c0dd05ca0c1a16fc51905b2194a11bc237050a0f5a162c83106de1fcc2e7829120561e745f3878b0c860afe409803885471484646426d8dca20e4149814d1836)) (q (ReplayFast.packedGroup 6 0xb040c1412f807a1ca4354865917621c9c31e8de91e25042641c90970f261e5428c880281df0d9c1da40239d1a287a00fc007007a28cc50d91b3053e0d2c0778c9110be2df408485e501ea0fa412684e9117a09ec00f8023045a0d3c15340b1873a02c2095c70b037e1e5412c8294822704f43de410d88161ef2085c6d90ad61d2c7108695192e38e470d90290aa104161468d6482071b646b2874b114903ee3a585210dae108a07ac03d0fad03ae0eb822f10b50396098827700d1035e41c8155164e074a066c29309e620e4184820303ee06dc0f58fb28193020c74f81d2818b0b5c2b985211ee6193c18388391eed02ce2b985211ee6195c31d8e1a80f71d2c36c8695192e0d1a038c00701e9018616b8904808f03741758e75067101163a588390b8100f602380078f621ecc022803d136e386403d8a5100c2044c70c8007016629d4418803d00e102ce193811280e3352c2ac807116fe173c14880cd0836105c8cd80b31aa20f6408283711aa63fbc8e340b3822620c417686550a32229a038c11310621fcc289851f1cb619340a6863b080e3772030c0af000e018403d8071000e090401e81130f821a941b28b13205501ee01e885b1a9d01c616681130ab20bfc091833b238d018601e8a51136e01ec4e980b314aa0a74360803d10b6001c08987e30cb629741c7812f03ea0ddc5258a0914a60f5c3d481a500c2214c46989451f021a3c39f80708167001c0898a5d041e27ba03dc03d136e294403d86c1057600f4707407b807a26dc528807b007a3734003811302aa20c46a5855913de0c2c59382610676194470d91c6813f0c2c1a8407b807a26dc52a8997000e02cc528803d07e600643bb800702260f6c360807b1a9615640918f5713a628248808a53053e03142998531019224ec4a084eb11662d5470b8e1f055e230404f81da81930a7c235865b0ce610ac38d847b085e110447c8c3b108a253410381a110e50316504829f14a6196c3ef83d7113a251449d8c3b0ce61104215847a816727bc5288337022600f41f9883100f614846a58265068501ee01e83f3026e352a003c7b3000d019609881150acd001e00380ae801f0f445284007800e2adc0074007800e01940078079826210e42b3400f801e0f2a032c00f03ae00f412e400f8f661ec40898045105e01ec007807906de0ebc47683371dd2019468b8813082e0a441108d4121d2002408580e4801f01ec022803d022601e41b783af11da0cdc6a6800f04361c2478e9097038e43a203cc04500f6068c03c40918ab204c40598adf01060c2c1ba8e0080f7044c022882f00f602441b783af11da0cdc07d830b1e36345c1698813082e05cc1488220812302bc55b8113008a20bc01e80910776274c5b4885b06ca1f02048cab7007a22045088955139901ee0898045007a000c03c836f075e23b419b8d4d001e1c2478e90971e1a04aa03cc03d20c10196089882f06de0ebc47680fb01ae0374185815901ca105c14880ea807b1ec43d98079008a044c01e84e700ca051c0eb8a5d03ea0dcc0574079808a00f403281e314b900f60a387b3149601140648113105e051c0eb803d156e01e403d8345086a0c7423a8afe80f70114064811300f2051c01e8ab703ae0a4c41786f11ab62fe41c18a5100f63d3c21a8d53007101ee5ac8a5280f3051c01e8ab70192075c022806500f207842958113105e2a5c5458a031552279c1c2829d0fc6196c484890b235e1f0403d834c807b011403280c900f207842958147022629740ad810d02860314081812f0fc60a74034803d012103260328147008a044c149830914ba044c41791890776361414d407985c20196022814702261fd40578247052e139c13487b300ca01e408986d9058901e60eb808d068901961238045052e044c27387f504d21ecc0eb8147011a02bc0328a63179e28e2032c0c90bd214ac03c87e5008a044c14b84e7028e1fd41238269011a02bc149882f100e09e436c81f3189e0194220819f0d3a272c396814d201e3b5c1c8851f0706105a0f9c80703ae07cc8d48a1083e70de432d89f703e6267a1bcc9fb03e6268a032c80703ae14ac046806512420de459a4279998214f462a40c9808a1fd4123829704d2044c27380af052620bc0a387b3059a075c06483730db2141c13c803904830b94120426984d2044a1bcc8d31f4a0f1c3e04373a38e0d1214bc0af028e2adc12383cc80f30a5c022807914a50a5e1238113008a1ecc0eb8079015e051c14b84e706e60d12193c3e101ca14643a79000852f011412381130f6602bc0a38ab703ae01e4417829700f60c9a14bcab70689091e0578113008a051c123839f06f2139c14b8113105e0a4c184820309ce051c16682110072146416c812486f30114057824706f10e7e870811286f3051c55b87f50226438465a811304220a4c41786f10ee9091e022811306120a4c4178247212e0ee48b98418848f091c0898293105e1e6469484e10e1107ce1d188e880cb1f7c2f48064828f1ecc3d881f3022601144178379073e02bc2b3814719690e7e0a4807a86f307cc0a38045071e0de41cf811305261bc44178d5b070634a43ba87f316da09ac798439f82260a4c378882f1ab60e0c6948f49212e2ffc6a98c0086f3051c70c8b93208a07ce02283790226055418f857704c207ca1c7c3350225) (q (ReplayFast.packedGroup 6 0x394012803114ba28240df87bf006f0104478829f1442265c1cb8146806329740df80e500e200945049227008226043de80310bb239a2018c0250ae6148432781391c12010447882c907d228ac15789ea804b15cc29088390c9a386c14582a2803f02bc038801f01ca009402c8031006e011c04687be808f0374172803500e2011c29082eb05960ce40c18061003203ec04984bc80c31b3414781911966251c33e403780621b34589806101aa0ce401b8109007103560308b1301aa03d206cc1b92155035602c86cd05b20352030cb13008e1b34290806106721e5c142828f16722d9419740618a42036400c809300c1036669f908705b20bdc0da823c8063011c02c86cd01b20b9406e80ef05d6060c1688e2b086e19f41128e21006103be0a580dd05ca00d436685210b02089c32782cb067239d41e180ef196612f40c140d98d9a2c4c06c8037007203d419c8109850a1e54320879681eb2c4c366803900b20354366825f05b500de02380590d9a146416c80d506721e5c01b80ef847e08da06ac0d5033903662908581044e01865b28060808f03641d9804681b320e43668b1301b2054c07740d990721b3458980d901df1e4c3ca851f1a69036641c82d106da0b7c15f40c59072058c84f817a80b31b3416b8bd700b2036403080dd05d605f4168874b03110186366832f029d01663668bd705ae0184283803901ba0bac0c18339086e30aa012ca5d13a606fc01280e5003e016403888cf0d9a1484033ca09008223c44c08a21072e09bc2f2402581ca009400f4059837e00941698067119d009603886cd0f7e01842ac80ef026d007e0578a5d13a603940388025003e294c5108a4b0f7e11242ac8123136e471429086e30182149c00b82d909fa11f413f8c850059007e52981bf01ca0164012801f00e228840d88a5506ba103c16b85210ae603d41ce89ef113635ec1db83b5018a07ec2288339116e06340de40f581ea2eba02cca5301ca007c012805906ae288452587bf0892048c8e289b701831484060405986ae016416b830703060b4419c82b10312085484b913108c9009603880e5003e046c0d48109004a039400f812102120942090c8391fde055419d82d905ca0ce40fe803882370d5c288821b212e0bac16582ef0671042600f80e500e20c441e782d71072055455985770ca2147c28c8339213e144472c401f94ba007c05740a390721b9414982030211007e00f88cf003e039403885210dc6028c0df89d3244e282402088f1130228841cb8c9104460f9a051c1bf00ce0b4c4e94067907214844c087bf02463fbc19d85d9067207ac3968e54803f274c3bb80e500ce007c051922704ba14dc30e8a09008226043de87bf026e05c4164826502360e5200fc1d3003e073409440a38146274a07acb250b6632f2051c067244e039429b861d014603d43de826b00820cc44788981153226fc51591d304c208ea07ac0a300ce489c07285370c3a1ef450480411302047407a811b80822604469829f059209944fc820704e204842f940f58ae60b5c10580c5076e154416582d104323fac0c140a380ce489c3bb86ff0f7a046c135804111e226041988a2b01ea028a198c6b5136d09ae5028a13089226c208dc0670f7a01c437f922701ca14dc30e87771412010446988f11302046c164826513f228ac09080a284cb01044c088f1055e0e944f5823b81ea099208dc5210dc6430402a406793a606fc03880e5062208ec41c82d704d600743de87bf0d4a156409b8a0914aa38240aa829f00820d4c32888d3130216cc19c824d0522014405b8067230e046c2d1879484d70a4c03886e501ca20e4696877504d61a041e7432793ba2f4c4e8431d85ae0d540ce8f710562155c0458c47116d08ee03880e506220b5c5ea810904761efa188c83905ae3dcc15182910671070e35a86b3136900963de87bf004a07142b0854483530a4c0b18839213e070a072c0e5015d04ae3a5812a80f31efc03c8068832b1b343a5872f03521c240ca843b0cfa2b8418840e580e2039418ac7bf00d20c262b386370261039607280ae85ff2884176c449136d0396072825c84c72ecc4db40e5815e297452780e50f7e288403b89d3037e294c1ae89ef073a02fc5c1826285c306fc169c0411411039600880e484370164547870b0e1206241bd821b05820db46cc40e593a628240df8a530f7a1efc157856701ca27ba166c2af13d90b1616d8550855f010446983630d063e92153ca730422303a01ec6d90209008601e8020814700f41e94027807a028a003c007004d00ee003803a853700f46b44297800e0cf214ac00706290a36003833084f700f42144279807a2dda076c03d01d909c601e8e9c824300f40904269800e43ea132c03d1d6d098601e827084b300f44b24257807a095a126c03d088d091e00390f48483001c806422f800e346a096c0070259089600382248253001c094422d800e11ca110c0070715045e01e8116840f00f45be41f7807a240a0fac03d124107ce01e8bbc83d700f43fb41e3807a165a0f0c03d0b3d03de00380f683b7001c50041d5800e28ca0e9c00713c9071e00389a8837f001c52d41b7800e2ab20d2c007153d068e0038a888343001c523419f800e29b20b9c0070bad056e0038a9482b3001c4e3414783aa0274877414380b20d04483851100c6) (ReplayFast.packedGroup 6 0x2416a81d701ae0fcc4ed84e7071230d2010c00905aa00140c781d701ae0fcc17a89a109ce265409b8bda800b02bc00480050731007e2288455114e179a002c009031e075c774800513b2277480e827702f1001600481d7031e3ba40418005012a01c416a885b04ee159c00f802102221eea010c021034a06140d040218ace00240c783db0eee294c2da8023008226040c28a49074a2afc0208981125a01cc08b802080470614503401f85261b9404180630aae37fc66f88a6800b063c0eb8e9f000a216c4e64009815e0024011801f104a1d4c03886cd0f9612b2011c02304a2008c467801f001208cc00485810a4200cc011801f104a009401780cf0c0636fa019c02300120094038802f006e233a017ca2105da294a011c01f001220942ff802500461efc09b852102ae011c09390808047007c00488250bfe15dc1c04009856a0024012801f0de6274c0118a2080130ad4036825d037e294c0178537004a007c4e9800314aa19844f7803314420024011c56717c5002600b857b003e274c14e80710dca009400180e906ba293c2da82a5049a09644ba805102ee07dc03a8b3700463b3474981870cfa02040558e75086600241e240238a6214cc028857b012a00a407383130f1e008c43c884502be03e48f38056806727bc14e80e9244e038c50488d311e2487c5108a4f1c5e16d401f824c805f009412e80770f7d00960578033003e01c406f8033004a007c017805514a6048c5ae89b680ab294c0f691c703861f02017c033004a00bc00f89d3000603a403884e700ce01f452a805514a501f6155868080cf1b94136835a80ab201c02a852b14722e3c4cc4055811a174c469890f0f821acc51c89ed042e2652019c025056900be057801f004a083c15a4025866a007a011c4511b79007e52e80af005e00cc0128023003e06fc33f80710cda00c632389d3149628844f78031053a17a405f8213073a2d8c0f981691bea06b2017ca5d004a01540178033003e009401180e500e203140ca80af0f7e055441c8559238e27bc52a8f451fde16cc2ec864713a6292c14e806713023ce439685c080cf247c0fa870103c500be0198025003e29740df802f0bd2292a017c9ef13a600bc50440498092233a019c0250046007c07280710066019c03e8a4b013a046400c809f0d9a0cac29082dd01260f0c43a409d8d9a2e8456c8cdd0376297203ec0670066008c01280710d9a039403e809d013f02bc8e38dc2813b1b3403e85210b020c8411382dd00fe0f0c069407d97422b641878cdd19e5019e0128067119e02ba033c03314ba03942908061004a01c401186cd003e0e340df8067015d01864c0805985c2274a019c0e500e2008c019802500ab09440574033907205541858b27006600d412140338d9a2c4c46c402580e203940118033004a180448281370f7e02ba019c0710d9a2f5c5898039067e20f4311825f0066274c09b850f015d00ce366857700fa0b12012c0330d9a2f5c1b84023815e008c4678023004a007c072807113a629740df8a5314420bfc32382a113de094401bc6e30a4216040608527002e0c3c27e847d190a00b40a8836080472974529840f14a606fc4e980e500e200dc0128023003e288402a805902320184045c08b03010166300805880ab15cc371852100aa35ec3de835d132e27bc05f839d0d06215463b40558ae618040a58081002e193c003805480b302045c8405588fa453405b403794ba294c20789d301ca15cc03886e30a420094011801f006e294c02a81190032126c22a845100720164094806182ce288202cc3c10b7d01560df80611442265c52a835d00aa27bc1ce8855179101562b98a210f7e0d744cb806114aa04ec0e6832d0eee0aec02a824502ea2d8c62c8e5f00b226044c48971123e216414d82a50e3e16e426c84a110d2222c43688c3019617ac12581e1013a104202ccc730cea21c42ec88a90a9e11040b08b84806f294c072801f004a0bfc04a846b0a6e18741058a53037e1efc51089ef0ade0a8405f89190a6614c40d38844806328842db89ee804b008c529801104c5008e0578a5d037e274c5048031004a043c00f80e500e219b43df80410ab226043de803700b235ec01181c480b3010447882c900b228ac4fc862116c602c202cc0590f7900de02089810f7e1874235803714a6027c2f48e68813f01044c087bf074a31cc04f403194ba00c44e940d5829a20e42908046806300940728a09037e1efc06a81370062471a06ac55906a60a7c0a688390a4247fc02386550b66048c2ec8133049a00bc02889ef061602e2023c6010ae61952012c0af037e00941938a5d004a233c0128046819b284c3598a0680b31acc1664025837e274c52e802501ca01c43718521003e019c371883904a23fbc1158318804b29740df80e5004a16cc00f89d30a6e01c4235861d14121efc020850513021ef40bb805900c204742f680370bd6294c0208981074a027e04f8870806f025401b409f923a15ba030c6e30a42425c3cb81fb12c200e202cca530ae61ad4157805913de03344db4059813e0d4418f89ae804b009402c88ce8047008c42f86b307bd0166012832714ba06fc012804781ca28243df81370063294c3de86b30d6a0abc1cd402593a600940728a5d00e21b8c2908067037d009601280e506760942012c9d300e2)))) (q (q (ReplayFast.packedGroup 6 0x1bec7ce81c1172a016c8ee40598e961b641ac40558e96030a022c0010f6a01141d6404984020002022c0010092003c022805501f603f202ac0010f6a01546b240578002148436b85810636005c293911d03fe114c127805b0c1901560248521001e1b5c659828f0e9620ec38540458046003c02480451ac9014e36b8d5480a320e40a682e50281012603c800e808f359400086d706020cac7108b6505ba114c04282288087000436b8301065611645a2800117ae0772020c00102aa0c5c41483bb04b6307a01fc001022a33640188d65194e2c3445f8d5d025900de41283d5031500ce0018052806312bc000400f80021ed4007402f8002055418b8577017900a601a82d91eda064a013c00110720c04014815305a234dc16f88a6804b070c51f86cb137d008e3da8000802b000412a88390602080c00a8d64804300046b28301107200840fc80b28043000441c83011aca07e418e4015a12e1e62004ca2b1452289c7c48992800b0aa4000c0af13a606fc000818f00e2008c00280250012295c01086a514ba1efc1d591c701c20a5c6954009805e009c000818f0012008400a88f1130227bc1ce8c770ef63afa00ac021004a002401780270002063c038866d004619fc4b882a50e4a1c8c3bc803106ba27bc1ce827b06be0052012c009004a008c000818f00e21b4422c87bf0ab2113a012c025004100be0178001031e008c00287bf04a205fc8e3402f801200843628023000a47345a28a36804f00045104023815e00040c7802280430004241401f86d63632000c0af037e274c00f81d70042001400080eb10b602a409e8027005e2fac44a402f800a42bc013c13d14d22fac521401f803e00141d5401f803e0084128401f804200040388049003d0086002801f0002009c0eb802f10b60fcc0108240805f00041928070804f00240008071003e0ec43de80258d8a28da010c3251c76077a00fc021003e0fba010c01f03ae09f4000801f03ae01c431b82b4803f007c4e98005000242e442d83aa803f001401289e10042075c16a801f156e00043dd86a50d8e0cca012c02103ae000442d801f156e1eec3528cfe80430ad400fc01f110200840eb885b21120fca010c00100e20c243df401f800a000400f82d503ae0efc02f914a803f000418a80708003001400f81b7034a074c00081c705ea2b72000c005003e06dc0e9800110b60092000c005003e06dc0d28021003e009c0cf8071000a06dc00082051c4e0682013c001000a007c0db81a5019200860eb8adc803f007c000802303ae277442d82f51342032400480050042009c1f64021803e221c004401f93a6008c0eb801f10b600243578001004201c401782051af900be0918ace8043008c0eb83af00020a9c2f385fd08b6168200fc02305ea216c00486af03ae000400f8021005e025c4d58a6f040a2fac524402f8002002401181d7003e216c04b85348043216c06482f51cca26aa00fc01f00460bd4179885b00121abc0eb82bb00020f6c3998071004200bc4a2895713021eec0f5860f18e617b40688a0b040a0e9451c886d117a00dc2368032806f08c40768780805f216c020828d040a07a2010c7330d5e0aec1de8041128a26043dd81eb074a31cc2ac85d90bda153c2208032803f008c00f801110b5007e0748a5d00460bcc00486af03ae0aec00080050e66007c0108a4b006e17c42f787bb0a7200fc4a289810d221a2c63b8253005d00fe42d81d700820a34102837c806f1ccc03081ea80431ccc3578fed048e01044a289810f7607ac1d2802104f214e4019c6910d1600be0b481aa803f216c0eb8001000a0b5c6cb81af0ab20edc00f8136804f071410281e6804b2f1456e89be804317c41d3816c8013001452b40018002001400489dd03b2463a004c0050002002417a89a5134204c456740098012000456e8274801300040028198800300840048001004a009c5e289be804f00040028caa804b00040028cab15350026010800913a6216c14c82b48013008400288810012216c4ee89e1139a3ba406d400980120014010923515ba0282010c02103ae008e0028648804300140108ab707f900860a4800509ae34c2004cee9056900160048023015e001400481d721c23732002c009004600840028009041e075a010c0090042008e0c780ae8043001400481d705aa209c0354005815e274c010800500120bd442d818f004626844d5800905ea216c0c78023133220e414981d705aa01c4051816305861cf4012828d128a13142738994804b0ebc248402390720a4c00481d70d02229c5f386e500e1008605789d300420e6400440218012001455b818f03ae008c012802115422f6c524402190b60bd41ed82bb00220082012c071004600240eb818f10b61b9414980250725008e52e800910b6075c0c78071000a008c008800514a601644c08a4f1496462c52a402394ba06fc42d80110045009666c90968047216c10481b30dca0a4c7db8017041a2adc7228a09008224b44c08023149e0e142da8026804703c458e802d05622abc05a402180422adc3dd8111019a0104487892d1302367c0118a65147e458454c8cb704ae1d044388885008611bc79780f30c59008e3598a3923162902010c19f034a33f40d04005815e001400481d705aa063c41c80d707e60a4c01089dd00461b9405182888047) (q (ReplayFast.packedGroup 6 0x9600087b5037e00040268025001205ac334896c804b000400480031309002e1948008800b00043da8001001600140918009217209cc1f24005800a013c004400b800200245d490b9009a020c666804109ae002a00dc1f1003607c40f286b91651006e3908282803327f417389c2802f1c844d282fd1385002600087b5045e00043da800f003600640048017004a3bd46d0802b00ae01646b2403d87920182012c001001e3bd46d0802b00f603f200bc001001e006400d800901ee005c01280690f6a0262012c001002e003c77a802b1b421ed400782d5091e000436c8c03192e016c01282210f2a372c15c40258db21e4c6358522802f00040078ef50db200ac6d082d50f6a005c06c911d1d6a087c3978d64803700043da80010036006400780251b060454022402580360064004800f05aa009401e80350046040a01ec00110720a4c36c804d0d02073c124851f0f2a45ac58981350249009600d80090046009401e804380aa359201ecab702b624440d04025800200240118019001e0b5408a803d0e96009201ec00f0032359401a4025804a0a4c36c847f1aad009600086d922463ad4722872e8037000400c800f05aa006c6c18963022a0074012803d107205542bb806c807b00043da8001001e006400d8d83022a102c03287ba804b056417381da8037000400486d90526009401e88391eae006c052879c807b003c00c8025006a002401182930db204140078019004a00d40048023056500d60ed82e9038d00960048019001e0b540338001009a008c012802d8346056c34f81a0804b00040118293009a00f200cc0010f6a003c00c82d5001200942f0802d058e011400082d50dae160416e832b029601fc05c805b08a63884134402d8046009455b800f00320b5400485e1136e0be477b8a28804b000400c8009001e0b5401282c71bfe099c3b08cdb01062d9c02f4025810e000200cc0010f6a0004004800f05aa009402190e1008e0dfc0448019005a00040298035077208a469b80850862114c79640478012003c16a8025008643841438045881635f2021c00105e21d5423085fd1886018c02288b7094e34da012c0010f6a002401290e1156e010c0ac8ef702b5010e004802521c2010c023840b1245010e004802521c22adc143802c804b002400782d505e200d419f8001001200940258089005a010c004404b804a0a1c01cc567005b102c3dd40258db22d1414981448027056417e81c68013004c00480248057075417181da804b0ffc00740098026003c0048015a48a2882004c0010026003c0128009002a009c35487b50041009e09187ba80130004012800901761a82012c00100260024494800f07522882010c99f05f628a200ac9a105f628aa006c1d505f20562004c00f00260024006800b136e0be435a8a2a801b000400782c70502099c37d800d0ec2336c78b40098002002455b87bb0f6a072a004c00100261ed403b800f0f762e4c08083a90011004e0df8001001e008401580270056004c010802302464292009c02b0042009400a80130056297419d802302aa20e45f985d9001e16cc41c82d502aa09a401684cf007210541dc909480730d2464983ea805b00041248d37052a229c02e8aed18b60ae200ac001005600840078015004f360c08a8025804a35f200ac00f00560b5400980210046009c00a4029937a0bf44cf4027800201bc013883905160a440358339005a0504028840700720af40c9802900962832037c00104aa20e40aa8b2700d6194c165833904920a44063406b85b20e82015c0010042004c00787b5005601bc03591d509ce1aa4491406f800200ac3da8021022a2e4c6be406b93420ba44fc40218002004c41c800f05aa01ac0108d8312c604542bb8155003a01b605e8081020e0a2c20d8419069209241c8816f1cb50086000806b002620e400782d504aa0084011800700de09a400a879305161d3c0364007800207bc00c857301aa100c23d8071000e13541248295032e450a038c0010ae6035420181ef003211ec41c8f7317de386c453866b1a6e10c42df402180460082035c013001e0b54015806713de0ba44cb406780021a040e78067026a0f64124851f1469019e000821d039d00ae00087b505260054009c0010026019c55b87b500e201d2009c0670056008c009402b8002019c55b87b500f20004002806700561ed40358ab707b6003c04683850b6a08d403e8647132e01cc4868c59027e3c1404d855d12562944529897d025d023655b84c0805700043da802b00ce004a03ccaa1186a2a5a015c00100ce1ed4035800f05aa01e46b282ad0056023c834407d94ca298c7c4899880f3000403387b500d6003c16a8d6500f20ac416080010422023c0e8822880f300040478079061a067478d8faf045101e6108822d02e603fc10f81830cbe1c4a039ca1314223e244c8406b80022adc0268cb480cf000403580670f6a01cc03ac165000101ce00087b500d6019c038c115196901ae000806700d61ed4852406b8002019c3da8cb50002084403687b505261bc40358d6480db0004607822880d7145c3a7879680cf02440328000801f06fc00087b5001e3592031c00106020b3c5af85570772418a030ca1f0d7e28a2022d0e70b25003e0228113008a233c022810d001e01845e8810a80c3011413e405f8002) (ReplayFast.packedGroup 4 0xd943dd8001060a000c55b87351ac9004616e83c315a9003e0df8011002e00240078b93002600f43df801b238d003e00c800e803701ec6b24019800224a46be40178022006400080bb001d004600b8011001d005e0048077002e2c6a00cc0570395005e000831b19c9004e000831b0d4a047c5c94011801228845288a4f03960f744f7400f995a002600087b5037e00246c0400b8022000a004c1bf0012002c00e840b001e1eea005c0010006002c004c00100060c5c1b4804d039e00b4000800306d20c5c0e7804d001234c2007c00100060da42b391c702aa20e401788130102041a005c31706d204541d782871aca007c6a68a0d1e1a029a004c0431725001600083690285000e00087b50012003c00180050042002c67b4009800a000c00781d505f6071a002c0010f6a000c0078015001e000c002802b0036003c0018005001600aa002c001000a24a400991c707f6000400280370011004e0df800514a2002401d8cf6800b00140b580050006002403b819b19690016000800900622adc1c38001001200c411c8032800700043da800f000a000c014800900260ca400b400380021ed40df80050012003c01282b7000600643908d04804b0024001803f02d5000e004800304d1001600087b5001e009400291d5001200d4390832912d5))) (q (ReplayFast.packedGroup 3 0x160018005001a004c004913b214a0b546c18007026d004e0049044801b0024013800b001246843dd8003001a3184045800902620c8c09b400980460024117400181120002008cb5f0001003e1b48000801b0c0c000400980021ed40df832900460024007801102b2056c0068e108023003c00480110816004c77a87bc80270044009800f0816007400a87bb00020c142ac91c703923e74041826720c61f42008c013001e00440048019002d004600780030022005600480152275006607d8d64802300440004013801e00e400480f7001e004c00b86d70256359200bc0090159004e00080030026004636b80108027) (q (ReplayFast.packedGroup 2 0x400182c70f7d000e00580050012001c000815d0816388c0018d830f7d002e011800b000a04f40038009009200041fa400b804635940058009000e00044008dc4800f008c0e580048007000c0078009075e438c78d8010800b008c0df8009000a00043dd40059aca08bc0048027001a002400282c72275) (ReplayFast.packedGroup 0 0x5781bf0046359400580070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438425 : (runProg 6 (evenMask 217) (s2438425,get4 s2438425 0) p2438425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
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
  intro h42 h54 h58 h59 h64 h106 h122 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have good : Claims4 f s2438425 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3237 u59 59),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1003,Z4075,Z1003,Z1003⟩,Z1624,Z2415⟩,⟨⟨Z507,Z3422,Z507,Z507⟩,⟨Z1190,Z4141,Z1190,Z1190⟩,Z1833,Z2595⟩,⟨⟨(R u70 Z670 70),Z3654,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1402,Z2005,(R u54 Z2706 54)⟩,⟨⟨Z860,Z3882,Z860,Z860⟩,Z1522,Z2267,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3296,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1053 u69 69),(R (R Z4091 u42 42) u106 106),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1659 1),Z2439⟩,⟨⟨Z550,Z3491,Z550,Z550⟩,⟨(R u57 Z1225 57),Z4157,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1860,(R Z2645 u123 123)⟩,⟨⟨(R u7 Z704 7),Z3735,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1419,Z2054,(R u54 Z2764 54)⟩,⟨⟨Z902,Z4026,Z902,Z902⟩,Z1544,Z2304,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3314,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1100 70),Z4108,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1746,Z2475⟩,⟨⟨Z580,Z3547,Z580,Z580⟩,(R Z1345 u59 59),Z1905,Z2662⟩,⟨⟨Z755,Z3783,Z755,Z755⟩,(R (R Z1477 u89 89) u125 125),(R Z2193 u59 59),Z2820⟩,⟨⟨Z939,Z4043,Z939,Z939⟩,Z1571,(R Z2351 u42 42),(R (R (R Z3076 u58 58) u59 59) u188 188)⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u106 106),Z3372,(R (R Z471 u66 66) u106 106),(R (R Z471 u66 66) u106 106)⟩,⟨(R u71 Z1148 71),Z4124,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1789,(R u57 Z2499 57)⟩,⟨⟨(R Z627 u69 69),Z3591,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1381,(R u7 Z1968 7),Z2684⟩,⟨⟨(R u1 Z795 1),Z3837,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1499,Z2231,Z2845⟩,⟨⟨Z980,Z4059,Z980,Z980⟩,Z1595,Z2387,(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3257,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1027 u5 5),(R (R Z4079 u42 42) u106 106),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1628,Z2420⟩,⟨⟨Z516,Z3437,Z516,Z516⟩,⟨Z1196,Z4145,Z1196,Z1196⟩,Z1838,Z2607⟩,⟨⟨(R u70 Z677 70),Z3701,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1406,Z2019,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨Z875,Z3886,Z875,Z875⟩,Z1530,(R Z2272 u106 106),Z2893⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3300,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1063 6),Z4095,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1687 u105 105) u113 113),(R Z2458 u64 64)⟩,⟨⟨Z557,Z3501,Z557,Z557⟩,⟨Z1269,Z4161,Z1269,Z1269⟩,Z1880,Z2649⟩,⟨⟨(R u71 Z721 71),Z3757,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1425,(R Z2062 u72 72),(R u54 Z2771 54)⟩,⟨⟨Z916,Z4030,Z916,Z916⟩,Z1552,(R (R Z2323 u105 105) u125 125),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3319,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1116 7),Z4112,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1763,Z2480⟩,⟨⟨Z599,Z3566,Z599,Z599⟩,Z1365,(R u54 (R u6 Z1925 6) 54),Z2666⟩,⟨⟨Z771,Z3789,Z771,Z771⟩,Z1481,Z2203,Z2829⟩,⟨⟨(R Z949 u67 67),Z4047,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1576,Z2363,(R u122 Z3091 122)⟩⟩,⟨⟨⟨Z480,Z3378,Z480,Z480⟩,⟨(R u71 Z1155 71),Z4128,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1798 u67 67),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z635 6),Z3602,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1385,(R u7 Z1978 7),Z2688⟩,⟨⟨(R u1 Z808 1),Z3861,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1508,Z2241,Z2850⟩,⟨⟨Z984,Z4063,Z984,Z984⟩,(R Z1610 u64 64),Z2394,Z3158⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z3261 u125 125),Z141,Z141⟩,⟨Z1035,Z4083,Z1035,Z1035⟩,Z1634,Z2425⟩,⟨⟨(R Z525 u67 67),Z3446,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨Z1204,Z4149,Z1204,Z1204⟩,Z1844,(R Z2619 u59 59)⟩,⟨⟨(R u7 Z688 7),Z3719,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1410,(R Z2034 u8 8),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨Z884,Z4018,Z884,Z884⟩,Z1534,Z2277,Z2904⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3306,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4099,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1720,Z2463⟩,⟨⟨Z563,Z3512,Z563,Z563⟩,⟨(R Z1294 u58 58),Z4165,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1886,Z2653⟩,⟨⟨(R u71 Z729 71),Z3762,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1451,(R u57 Z2081 57),Z2808⟩,⟨⟨Z925,Z4034,Z925,Z925⟩,Z1562,(R (R Z2328 u105 105) u125 125),(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨Z421,Z3328,Z421,Z421⟩,⟨(R u7 Z1126 7),(R (R Z4116 u42 42) u106 106),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1774,Z2484⟩,⟨⟨Z610,Z3572,Z610,Z610⟩,(R Z1373 u123 123),(R u70 Z1944 70),Z2676⟩,⟨⟨Z778,Z3817,Z778,Z778⟩,Z1487,(R (R Z2219 u105 105) u123 123),Z2836⟩,⟨⟨Z953,Z4051,Z953,Z953⟩,Z1582,(R Z2376 u106 106),Z3096⟩⟩,⟨⟨⟨Z493,Z3385,Z493,Z493⟩,⟨Z1168,Z4132,Z1168,Z1168⟩,Z1819,(R u54 Z2548 54)⟩,⟨⟨(R u6 Z647 6),Z3615,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1389,(R u71 Z1993 71),Z2692⟩,⟨⟨(R u65 Z824 65),Z3874,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1512,(R Z2247 u42 42),Z2856⟩,⟨⟨Z989,Z4067,Z989,Z989⟩,Z1615,Z2401,Z3200⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3292,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1043,Z4087,Z1043,Z1043⟩,Z1638,Z2433⟩,⟨⟨Z529,Z3477,Z529,Z529⟩,⟨(R Z1213 u72 72),Z4153,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1849,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z697 7),Z3725,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1414,Z2045,(R u54 Z2758 54)⟩,⟨⟨(R Z895 u66 66),Z4022,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1539,Z2299,(R Z2909 u118 118)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3310,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z1089 70),Z4103,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1742 u66 66),Z2469⟩,⟨⟨Z576,Z3521,Z576,Z576⟩,(R Z1316 u89 89),Z1895,Z2658⟩,⟨⟨Z739,Z3774,Z739,Z739⟩,Z1457,Z2175,Z2814⟩,⟨⟨Z931,Z4038,Z931,Z931⟩,Z1566,Z2337,Z3052⟩⟩,⟨⟨⟨Z448,Z3339,Z448,Z448⟩,⟨(R u71 Z1139 71),(R (R Z4120 u42 42) u106 106),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1780,(R u57 Z2490 57)⟩,⟨⟨Z618,Z3578,Z618,Z618⟩,Z1377,Z1958,Z2680⟩,⟨⟨(R Z787 u72 72),Z3829,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1492,Z2223,Z2840⟩,⟨⟨Z975,Z4055,Z975,Z975⟩,Z1586,Z2382,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z501,Z3412,Z501,Z501⟩,⟨(R Z1184 u8 8),Z4137,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1828,Z2583⟩,⟨⟨(R u70 Z661 70),Z3632,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1393,(R u71 Z2000 71),Z2697⟩,⟨⟨Z847,Z3878,Z847,Z847⟩,Z1517,Z2257,(R u54 Z2860 54)⟩,⟨⟨Z999,Z4071,Z999,Z999⟩,Z1620,Z2411,(R (R Z3233 u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3245,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1004,Z4076,Z1004,Z1004⟩,Z1625,Z2416⟩,⟨⟨Z510,Z3424,Z510,Z510⟩,⟨Z1191,Z4142,Z1191,Z1191⟩,Z1835,Z2601⟩,⟨⟨(R u70 Z673 70),Z3686,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1403,Z2011,(R u54 Z2707 54)⟩,⟨⟨(R Z868 u2 2),Z3883,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1523,Z2268,Z2890⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3297,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1054 u69 69),Z4092,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1670 65),Z2446⟩,⟨⟨Z552,Z3495,Z552,Z552⟩,⟨(R u57 Z1226 57),Z4158,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1866,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z714 71),Z3739,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1420,(R Z2059 u72 72),(R u54 Z2767 54)⟩,⟨⟨Z905,Z4027,Z905,Z905⟩,Z1547,Z2306,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3316,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1105 u118 118),Z4109,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1752,Z2476⟩,⟨⟨Z587,Z3550,Z587,Z587⟩,(R Z1346 u59 59),(R u6 Z1909 6),Z2663⟩,⟨⟨Z758,Z3784,Z758,Z758⟩,(R Z1478 u125 125),(R Z2194 u59 59),Z2821⟩,⟨⟨Z942,Z4044,Z942,Z942⟩,Z1572,Z2357,(R (R (R Z3077 u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z3373,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,⟨(R u71 Z1150 71),Z4125,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1794 u67 67),(R u57 Z2502 57)⟩,⟨⟨(R Z628 u69 69),Z3593,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1382,(R u7 Z1974 7),Z2685⟩,⟨⟨(R u1 Z798 1),Z3840,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1500,Z2232,Z2846⟩,⟨⟨Z981,Z4060,Z981,Z981⟩,Z1601,Z2388,(R u57 Z3122 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3258 u123 123) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1028 u5 5),Z4080,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1629,Z2421⟩,⟨⟨Z519,Z3441,Z519,Z519⟩,⟨Z1198,Z4146,Z1198,Z1198⟩,Z1839,(R Z2615 u59 59)⟩,⟨⟨(R u70 Z679 70),Z3703,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1407,Z2022,(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨Z876,Z4015,Z876,Z876⟩,Z1531,(R Z2273 u106 106),Z2895⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3303,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4096,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1693,(R Z2459 u64 64)⟩,⟨⟨Z559,Z3506,Z559,Z559⟩,⟨(R Z1291 u58 58),Z4162,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1881,Z2650⟩,⟨⟨(R u71 Z723 71),Z3758,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1427,(R u57 Z2076 57),(R u54 Z2776 54)⟩,⟨⟨(R Z919 u3 3),Z4031,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1553,(R Z2324 u105 105),(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3320,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1118 7),(R (R Z4113 u42 42) u106 106),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1768 u3 3),Z2481⟩,⟨⟨(R Z601 u5 5),Z3568,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1935 70),Z2667⟩,⟨⟨Z772,Z3791,Z772,Z772⟩,Z1482,Z2205,Z2833⟩,⟨⟨(R Z950 u67 67),Z4048,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1578,Z2365,(R u122 Z3092 122)⟩⟩,⟨⟨⟨Z481,Z3380,Z481,Z481⟩,⟨(R u71 Z1156 71),Z4129,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1799,Z2511⟩,⟨⟨(R u6 Z638 6),Z3610,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1386,Z1979,Z2689⟩,⟨⟨(R u1 Z811 1),Z3866,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1509,Z2242,Z2853⟩,⟨⟨Z985,Z4064,Z985,Z985⟩,(R Z1612 u64 64),Z2396,(R (R Z3181 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z3262 u123 123),Z161,Z161⟩,⟨Z1037,Z4084,Z1037,Z1037⟩,Z1635,Z2427⟩,⟨⟨(R Z526 u67 67),Z3469,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨Z1207,Z4150,Z1207,Z1207⟩,Z1846,(R Z2620 u59 59)⟩,⟨⟨(R u7 Z691 7),Z3721,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1411,Z2038,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z886,Z4019,Z886,Z886⟩,Z1535,Z2280,(R Z2906 u118 118)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3307,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4100,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1722,Z2464⟩,⟨⟨Z570,Z3515,Z570,Z570⟩,⟨(R Z1295 u58 58),Z4166,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1889,Z2655⟩,⟨⟨(R u71 Z730 71),Z3763,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1452,(R u57 Z2083 57),Z2811⟩,⟨⟨Z926,Z4035,Z926,Z926⟩,Z1563,Z2329,(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨Z424,Z3331,Z424,Z424⟩,⟨(R u7 Z1127 7),(R (R Z4117 u42 42) u106 106),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1775,Z2485⟩,⟨⟨Z612,Z3574,Z612,Z612⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1946 70),Z2677⟩,⟨⟨Z781,Z3823,Z781,Z781⟩,Z1488,(R (R Z2220 u105 105) u123 123),Z2837⟩,⟨⟨Z964,(R (R Z4052 u42 42) u106 106),Z964,Z964⟩,Z1583,(R Z2378 u106 106),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R Z495 u3 3),Z3386,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨Z1172,Z4133,Z1172,Z1172⟩,Z1820,(R Z2565 u58 58)⟩,⟨⟨(R u6 Z648 6),Z3616,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1390,(R u71 Z1994 71),Z2693⟩,⟨⟨(R u65 Z830 65),Z3875,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1513,Z2254,Z2857⟩,⟨⟨Z994,Z4068,Z994,Z994⟩,Z1616,Z2404,(R (R Z3208 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3293,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1045,Z4088,Z1045,Z1045⟩,Z1639,Z2434⟩,⟨⟨Z533,Z3479,Z533,Z533⟩,⟨(R Z1214 u72 72),Z4154,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1850,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z700 7),Z3726,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1415,Z2048,(R u54 Z2759 54)⟩,⟨⟨(R Z896 u66 66),Z4023,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1540,Z2300,Z2910⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3311,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1091 70),Z4105,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1743 u66 66) u106 106),Z2470⟩,⟨⟨Z577,Z3524,Z577,Z577⟩,Z1322,(R Z1900 u69 69),Z2659⟩,⟨⟨Z745,Z3775,Z745,Z745⟩,Z1462,Z2181,Z2815⟩,⟨⟨Z933,Z4040,Z933,Z933⟩,Z1567,Z2339,(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨Z450,Z3341,Z450,Z450⟩,⟨(R u71 Z1142 71),(R (R Z4121 u42 42) u106 106),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1783,(R u57 Z2493 57)⟩,⟨⟨Z619,Z3579,Z619,Z619⟩,Z1378,(R u7 Z1962 7),Z2681⟩,⟨⟨(R Z789 u72 72),Z3830,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1493,Z2228,Z2841⟩,⟨⟨Z977,Z4056,Z977,Z977⟩,Z1587,Z2383,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z503,Z3413,Z503,Z503⟩,⟨(R Z1186 u8 8),Z4138,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1830,(R u122 Z2587 122)⟩,⟨⟨(R u70 Z664 70),Z3641,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1394,(R u71 Z2002 71),Z2698⟩,⟨⟨Z850,Z3879,Z850,Z850⟩,Z1518,Z2258,Z2866⟩,⟨⟨Z1000,Z4072,Z1000,Z1000⟩,Z1621,Z2412,(R (R Z3234 u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3246,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1019,Z4077,Z1019,Z1019⟩,Z1626,Z2418⟩,⟨⟨Z512,Z3425,Z512,Z512⟩,⟨Z1193,Z4143,Z1193,Z1193⟩,Z1836,Z2604⟩,⟨⟨(R u70 Z674 70),Z3689,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1404,Z2013,Z2713⟩,⟨⟨Z872,Z3884,Z872,Z872⟩,Z1528,Z2269,Z2891⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3298,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z1056 u69 69),Z4093,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1673 65),Z2448⟩,⟨⟨Z554,Z3498,Z554,Z554⟩,⟨(R u57 Z1229 57),Z4159,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1869,Z2647⟩,⟨⟨(R u71 Z717 71),Z3746,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1421,(R Z2060 u72 72),(R u54 Z2768 54)⟩,⟨⟨Z907,Z4028,Z907,Z907⟩,Z1549,Z2311,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3317,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1110,Z4110,Z1110,Z1110⟩,Z1754,Z2477⟩,⟨⟨Z590,Z3563,Z590,Z590⟩,Z1353,(R u54 (R u6 Z1921 6) 54),Z2664⟩,⟨⟨(R Z760 u8 8),Z3786,(R Z760 u8 8),(R Z760 u8 8)⟩,(R (R Z1479 u89 89) u125 125),(R Z2195 u59 59),Z2823⟩,⟨⟨(R Z945 u67 67),Z4045,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1573,Z2358,(R u122 Z3089 122)⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),Z3375,(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,⟨(R u71 Z1152 71),Z4126,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1795 u67 67),(R u57 Z2503 57)⟩,⟨⟨(R Z632 u69 69),Z3596,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1383,(R u7 Z1976 7),Z2686⟩,⟨⟨(R u1 Z802 1),Z3841,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1502,Z2233,Z2847⟩,⟨⟨Z982,Z4061,Z982,Z982⟩,Z1608,Z2390,(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3259 u123 123) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,Z4081,Z1032,Z1032⟩,Z1630,Z2422⟩,⟨⟨(R Z521 u67 67),Z3443,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨Z1200,Z4147,Z1200,Z1200⟩,Z1841,(R Z2616 u59 59)⟩,⟨⟨Z682,Z3716,Z682,Z682⟩,Z1408,Z2025,(R (R Z2749 u113 113) u118 118)⟩,⟨⟨Z878,Z4016,Z878,Z878⟩,Z1532,(R Z2275 u106 106),Z2902⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3304,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u6 Z1069 6),Z4097,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1696,(R Z2460 u64 64)⟩,⟨⟨Z560,Z3508,Z560,Z560⟩,⟨(R Z1292 u58 58),Z4163,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1883,Z2651⟩,⟨⟨(R u71 Z726 71),Z3759,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1428,(R u57 Z2078 57),Z2806⟩,⟨⟨(R Z921 u3 3),Z4032,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1555,(R (R Z2325 u105 105) u125 125),(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3321,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1120 7),(R (R Z4114 u42 42) u106 106),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1770 u3 3),Z2482⟩,⟨⟨(R Z602 u5 5),Z3569,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1938 70),Z2674⟩,⟨⟨Z775,Z3792,Z775,Z775⟩,Z1485,Z2214,Z2834⟩,⟨⟨Z951,Z4049,Z951,Z951⟩,Z1579,Z2369,(R u122 Z3093 122)⟩⟩,⟨⟨⟨Z484,Z3382,Z484,Z484⟩,⟨Z1158,Z4130,Z1158,Z1158⟩,Z1804,Z2541⟩,⟨⟨(R u6 Z642 6),Z3613,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1387,(R u71 Z1988 71),Z2690⟩,⟨⟨Z814,Z3868,Z814,Z814⟩,Z1510,Z2243,Z2854⟩,⟨⟨Z986,Z4065,Z986,Z986⟩,(R Z1613 u64 64),Z2398,(R u122 Z3196 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R Z3263 u123 123) u125 125),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1039,Z4085,Z1039,Z1039⟩,Z1636,Z2430⟩,⟨⟨Z527,Z3470,Z527,Z527⟩,⟨(R Z1210 u72 72),Z4151,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1847,Z2626⟩,⟨⟨(R u7 Z694 7),Z3722,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1412,Z2042,(R u54 Z2754 54)⟩,⟨⟨(R Z892 u66 66),Z4020,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1537,Z2283,(R Z2907 u118 118)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3308,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4101,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1731,Z2465⟩,⟨⟨Z574,Z3517,Z574,Z574⟩,⟨Z1312,Z4167,Z1312,Z1312⟩,Z1890,Z2656⟩,⟨⟨(R u71 Z732 71),Z3767,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1453,(R Z2086 u42 42),Z2812⟩,⟨⟨Z928,Z4036,Z928,Z928⟩,Z1564,Z2332,(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨Z433,Z3333,Z433,Z433⟩,⟨(R u7 Z1129 7),(R (R Z4118 u42 42) u106 106),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1777,Z2486⟩,⟨⟨Z613,Z3575,Z613,Z613⟩,Z1375,(R u70 Z1949 70),Z2678⟩,⟨⟨Z784,Z3824,Z784,Z784⟩,Z1490,(R Z2221 u123 123),Z2838⟩,⟨⟨Z972,Z4053,Z972,Z972⟩,Z1584,(R Z2380 u106 106),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R Z496 u3 3),Z3388,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨Z1178,Z4135,Z1178,Z1178⟩,Z1826,(R u122 Z2581 122)⟩,⟨⟨(R u6 Z650 6),Z3619,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1391,(R u71 Z1997 71),Z2694⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3876,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1514,Z2255,Z2858⟩,⟨⟨Z995,Z4069,Z995,Z995⟩,Z1617,Z2409,Z3211⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3294,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1048,Z4089,Z1048,Z1048⟩,(R u1 Z1647 1),Z2435⟩,⟨⟨Z540,Z3486,Z540,Z540⟩,⟨(R u57 Z1220 57),Z4155,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1851,(R Z2643 u113 113)⟩,⟨⟨(R u7 Z701 7),Z3727,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1417,Z2049,(R u54 Z2761 54)⟩,⟨⟨(R Z897 u66 66),Z4024,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1541,Z2301,(R Z2911 u118 118)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3312,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1095 70),Z4106,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1744 u66 66) u106 106),Z2471⟩,⟨⟨Z578,Z3545,Z578,Z578⟩,Z1330,(R Z1901 u69 69),Z2660⟩,⟨⟨Z749,Z3776,Z749,Z749⟩,Z1468,Z2183,Z2817⟩,⟨⟨Z935,Z4041,Z935,Z935⟩,Z1569,Z2343,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨Z459,Z3353,Z459,Z459⟩,⟨(R u71 Z1144 71),(R (R Z4122 u42 42) u106 106),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1784,(R u57 Z2496 57)⟩,⟨⟨Z622,Z3585,Z622,Z622⟩,Z1379,(R u7 Z1965 7),Z2682⟩,⟨⟨(R Z790 u72 72),Z3833,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1494,Z2229,Z2843⟩,⟨⟨Z978,Z4057,Z978,Z978⟩,Z1589,Z2384,(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z504,Z3415,Z504,Z504⟩,⟨(R Z1187 u8 8),Z4139,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1831,(R (R Z2590 u113 113) u118 118)⟩,⟨⟨(R u70 Z667 70),Z3644,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1395,(R u71 Z2003 71),Z2699⟩,⟨⟨Z854,Z3880,Z854,Z854⟩,Z1519,Z2259,Z2869⟩,⟨⟨Z1001,Z4073,Z1001,Z1001⟩,Z1622,Z2413,(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3247,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1022,Z4078,Z1022,Z1022⟩,Z1627,Z2419⟩,⟨⟨Z513,Z3427,Z513,Z513⟩,⟨Z1194,Z4144,Z1194,Z1194⟩,Z1837,Z2606⟩,⟨⟨(R u70 Z676 70),Z3690,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1405,Z2016,Z2742⟩,⟨⟨Z873,Z3885,Z873,Z873⟩,Z1529,(R Z2271 u106 106),Z2892⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3299,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1060 6),Z4094,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1679 65),(R Z2456 u64 64)⟩,⟨⟨Z556,Z3500,Z556,Z556⟩,⟨(R u57 Z1235 57),Z4160,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1879,Z2648⟩,⟨⟨(R u71 Z720 71),Z3756,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1423,(R Z2061 u72 72),(R u54 Z2770 54)⟩,⟨⟨Z913,Z4029,Z913,Z913⟩,Z1550,Z2317,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3318,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1113 7),Z4111,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1760,Z2479⟩,⟨⟨Z596,Z3564,Z596,Z596⟩,Z1354,(R u54 (R u6 Z1924 6) 54),Z2665⟩,⟨⟨(R Z761 u8 8),Z3787,(R Z761 u8 8),(R Z761 u8 8)⟩,(R (R Z1480 u89 89) u125 125),(R Z2196 u59 59),Z2824⟩,⟨⟨(R Z947 u67 67),Z4046,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1575,Z2359,(R u122 Z3090 122)⟩⟩,⟨⟨⟨Z474,Z3376,Z474,Z474⟩,⟨(R u71 Z1153 71),Z4127,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1797 u67 67),(R u57 Z2505 57)⟩,⟨⟨Z633,Z3598,Z633,Z633⟩,Z1384,(R u7 Z1977 7),Z2687⟩,⟨⟨(R u1 Z806 1),Z3854,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1505,Z2240,Z2849⟩,⟨⟨Z983,Z4062,Z983,Z983⟩,(R Z1609 u64 64),Z2392,(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z3260 u123 123) u125 125),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1034,Z4082,Z1034,Z1034⟩,Z1633,Z2424⟩,⟨⟨(R Z522 u67 67),Z3445,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨Z1202,Z4148,Z1202,Z1202⟩,Z1842,(R Z2618 u59 59)⟩,⟨⟨Z686,Z3718,Z686,Z686⟩,Z1409,Z2028,(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z882,Z4017,Z882,Z882⟩,Z1533,Z2276,Z2903⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3305,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1071 6),Z4098,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1715 u2 2) u42 42),(R Z2461 u64 64)⟩,⟨⟨Z561,Z3509,Z561,Z561⟩,⟨(R Z1293 u58 58),Z4164,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1884,Z2652⟩,⟨⟨(R u71 Z727 71),Z3760,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1450,(R u57 Z2080 57),Z2807⟩,⟨⟨(R Z924 u3 3),Z4033,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1561,(R (R Z2327 u105 105) u125 125),(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3323,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1124 7),(R (R Z4115 u42 42) u106 106),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1773,Z2483⟩,⟨⟨Z609,Z3570,Z609,Z609⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1940 70),Z2675⟩,⟨⟨Z777,Z3816,Z777,Z777⟩,Z1486,(R (R Z2217 u105 105) u123 123),Z2835⟩,⟨⟨Z952,Z4050,Z952,Z952⟩,Z1581,Z2371,Z3095⟩⟩,⟨⟨⟨Z490,Z3384,Z490,Z490⟩,⟨Z1163,Z4131,Z1163,Z1163⟩,Z1805,(R u54 Z2542 54)⟩,⟨⟨(R u6 Z644 6),Z3614,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1388,(R u71 Z1991 71),Z2691⟩,⟨⟨(R u65 Z821 65),Z3873,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1511,(R Z2245 u42 42),Z2855⟩,⟨⟨Z988,(R (R Z4066 u42 42) u106 106),Z988,Z988⟩,Z1614,Z2399,(R u122 Z3197 122)⟩⟩⟩,⟨⟨⟨⟨Z187,Z3291,Z187,Z187⟩,⟨Z1041,Z4086,Z1041,Z1041⟩,Z1637,Z2432⟩,⟨⟨Z528,Z3472,Z528,Z528⟩,⟨(R Z1212 u72 72),Z4152,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1848,Z2639⟩,⟨⟨(R u7 Z695 7),Z3724,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1413,Z2043,(R u54 Z2755 54)⟩,⟨⟨(R Z894 u66 66),(R (R Z4021 u42 42) u106 106),(R Z894 u66 66),(R Z894 u66 66)⟩,Z1538,Z2297,(R Z2908 u118 118)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3309,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1086 70),(R (R Z4102 u42 42) u106 106),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1741 u66 66) u106 106),Z2467⟩,⟨⟨Z575,Z3519,Z575,Z575⟩,(R u122 Z1315 122),Z1892,Z2657⟩,⟨⟨Z735,Z3773,Z735,Z735⟩,Z1456,Z2170,Z2813⟩,⟨⟨Z929,(R (R Z4037 u42 42) u106 106),Z929,Z929⟩,Z1565,Z2333,(R u122 (R Z2998 u106 106) 122)⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),Z3335,(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,⟨(R u7 Z1130 7),(R (R Z4119 u42 42) u106 106),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1778,Z2487⟩,⟨⟨Z616,Z3577,Z616,Z616⟩,Z1376,(R Z1952 u118 118),Z2679⟩,⟨⟨(R Z786 u72 72),Z3827,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1491,(R (R Z2222 u105 105) u123 123),Z2839⟩,⟨⟨Z973,Z4054,Z973,Z973⟩,Z1585,(R Z2381 u106 106),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R Z500 u3 3),Z3390,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨Z1181,Z4136,Z1181,Z1181⟩,Z1827,(R u122 Z2582 122)⟩,⟨⟨(R u6 Z651 6),Z3620,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1392,(R u71 Z1999 71),Z2695⟩,⟨⟨Z845,Z3877,Z845,Z845⟩,Z1516,Z2256,Z2859⟩,⟨⟨Z998,Z4070,Z998,Z998⟩,Z1618,Z2410,(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3295,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1051 u69 69),Z4090,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1655 1),Z2436⟩,⟨⟨Z542,Z3488,Z542,Z542⟩,⟨(R u57 Z1223 57),Z4156,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1852,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z703 7),Z3733,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1418,Z2051,(R u54 Z2762 54)⟩,⟨⟨Z898,Z4025,Z898,Z898⟩,Z1543,Z2302,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3313,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1097 70),Z4107,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1745 u66 66) u106 106),Z2473⟩,⟨⟨Z579,Z3546,Z579,Z579⟩,(R Z1344 u59 59),(R Z1902 u69 69),Z2661⟩,⟨⟨Z752,Z3778,Z752,Z752⟩,(R (R Z1476 u89 89) u125 125),(R Z2191 u59 59),Z2819⟩,⟨⟨Z937,Z4042,Z937,Z937⟩,Z1570,Z2345,(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z3357,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,⟨(R u71 Z1146 71),Z4123,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1786,(R u57 Z2497 57)⟩,⟨⟨Z625,Z3589,Z625,Z625⟩,Z1380,(R u7 Z1967 7),Z2683⟩,⟨⟨Z792,Z3835,Z792,Z792⟩,Z1497,Z2230,Z2844⟩,⟨⟨Z979,Z4058,Z979,Z979⟩,Z1593,Z2385,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z506,Z3417,Z506,Z506⟩,⟨(R Z1189 u8 8),Z4140,(R Z1189 u8 8),(R Z1189 u8 8)⟩,Z1832,Z2594⟩,⟨⟨(R u70 Z668 70),Z3645,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1400,(R u71 Z2004 71),Z2700⟩,⟨⟨Z856,Z3881,Z856,Z856⟩,Z1520,Z2266,Z2878⟩,⟨⟨Z1002,Z4074,Z1002,Z1002⟩,Z1623,Z2414,(R (R Z3236 u59 59) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438425 ok2438425)
