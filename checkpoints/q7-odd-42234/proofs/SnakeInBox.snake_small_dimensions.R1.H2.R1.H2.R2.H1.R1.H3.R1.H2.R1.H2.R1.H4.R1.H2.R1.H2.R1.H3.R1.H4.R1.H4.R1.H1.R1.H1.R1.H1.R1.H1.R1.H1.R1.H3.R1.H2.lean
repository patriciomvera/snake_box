import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2446676 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 109412288176132714901618730) (lf 286739) (lf 286739)) (node (lf 10846928735012546469922) (lf 3359031) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 68723570860061) (lf 132506252353741)) (node (node (lf 30238650343447) (lf 131407411994799) (lf 30238650343447) (lf 30238650343447)) (node (lf 129205167055019) (lf 3277149) (lf 129205167055019) (lf 129205167055019)) (lf 106115691421881) (lf 66526963769417)) (node (node (lf 120407060603027) (lf 16712016089) (lf 120407060603027) (lf 120407060603027)) (node (lf 106114751766697) (lf 98966247473176) (lf 106114751766697) (lf 106114751766697)) (lf 56630687948871) (lf 1826911)) (node (node (lf 10625756950164884652056) (lf 3244301) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 66524279136281) (lf 109964048269376) (lf 66524279136281) (lf 66524279136281)) (lf 981897982156300482) (lf 59930162520101))) (node (node (node (lf 368669) (lf 59930565189677) (lf 368669) (lf 368669)) (node (lf 1384489) (lf 3309887) (lf 1384489) (lf 1384489)) (lf 103916399665309) (lf 5973368901)) (node (node (lf 100615985488019) (lf 141303419363565) (lf 100615985488019) (lf 100615985488019)) (node (lf 11611234469) (lf 3539301) (lf 11611234469) (lf 11611234469)) (lf 141300197630113) (lf 1117015867454570648)) (node (node (lf 4093878293) (lf 68727731888189) (lf 4093878293) (lf 4093878293)) (node (lf 92484965266054652776169490) (lf 102265856147496) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1035945575462789314) (lf 122610245099727)) (node (node (lf 2617548835) (lf 3326229) (lf 2617548835) (lf 2617548835)) (node (lf 106115288719529) (lf 136352864600136) (lf 106115288719529) (lf 106115288719529)) (lf 15906480331) (lf 1612349146651181126))) (node (node (node (lf 1543675923) (lf 139104127639781) (lf 1543675923) (lf 1543675923)) (node (lf 128104447402121) (lf 3227975) (lf 128104447402121) (lf 128104447402121)) (lf 35738356244535) (lf 12617996333166656897094)) (node (node (lf 101715094462613) (lf 141303419314353) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228243499) (lf 3408241) (lf 4228243499) (lf 4228243499)) (lf 13356277955) (lf 122060556427466)) (node (node (lf 2214846491) (lf 141304224686305) (lf 2214846491) (lf 2214846491)) (node (lf 11363464596172608667668) (lf 123157382692916) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 128107132035271) (lf 123710025212065)) (node (node (lf 55528357404707) (lf 3277089) (lf 55528357404707) (lf 55528357404707)) (node (lf 7084382990303170461848) (lf 138553095848026) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 6375989319) (lf 128108608659625))) (node (node (node (lf 3556941843) (lf 62129856929895) (lf 3556941843) (lf 3556941843)) (node (lf 58827831877675) (lf 3342673) (lf 58827831877675) (lf 58827831877675)) (lf 105015911309487) (lf 6510288983)) (node (node (lf 7969822190145161576584) (lf 2072825) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1450033) (lf 3506553) (lf 1450033) (lf 1450033)) (lf 125907840311491) (lf 68725987057741)) (node (node (lf 12819095707) (lf 3227907) (lf 12819095707) (lf 12819095707)) (node (lf 105015642742935) (lf 131953610063926) (lf 105015642742935) (lf 105015642742935)) (lf 58829979623499) (lf 8302034753247350751392)) (node (node (lf 810742502202319010) (lf 3522857) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 105015911211163) (lf 131956831289446) (lf 105015911211163) (lf 105015911211163)) (lf 53331750412361) (lf 136904835670185)))) (node (node (node (node (lf 1335443) (lf 131407411765419) (lf 1335443) (lf 1335443)) (node (lf 127004935774371) (lf 3522871) (lf 127004935774371) (lf 127004935774371)) (lf 68723839311917) (lf 1080987069898670284)) (node (node (lf 47830836371475) (lf 1080995317645164718) (lf 47830836371475) (lf 47830836371475)) (node (lf 1053944579064430763) (lf 3318163) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115691389105) (lf 123709622509769)) (node (node (lf 120409073901723) (lf 136904835801273) (lf 120409073901723) (lf 120409073901723)) (node (lf 864788446912544936) (lf 109961363914776) (lf 864788446912544936) (lf 864788446912544936)) (lf 113812943986883) (lf 53332690001999)) (node (node (lf 106113677910169) (lf 3162383) (lf 106113677910169) (lf 106113677910169)) (node (lf 31339638497305) (lf 126456722931776) (lf 31339638497305) (lf 31339638497305)) (lf 5167996997) (lf 1603340847750594596))) (node (node (node (lf 1679517) (lf 62129722662989) (lf 1679517) (lf 1679517)) (node (lf 10920688686960707141640) (lf 3440961) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 106115557138605) (lf 5570600981)) (node (node (lf 819742003801809042) (lf 132507192074449) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12685025453) (lf 3457383) (lf 12685025453) (lf 12685025453)) (lf 9445602264933595480224) (lf 51133398278171)) (node (node (lf 10805813403) (lf 1711436586065559612) (lf 10805813403) (lf 10805813403)) (node (lf 31339638579221) (lf 123156577386536) (lf 31339638579221) (lf 31339638579221)) (lf 44535120453701) (lf 1004422578034032798)) (node (node (lf 2886000675) (lf 3277079) (lf 2886000675) (lf 2886000675)) (node (lf 136901614297257) (lf 123159664394326) (lf 136901614297257) (lf 136901614297257)) (lf 14832738501) (lf 131407277777095))) (node (node (node (lf 3422740499) (lf 139104127639725) (lf 3422740499) (lf 3422740499)) (node (lf 101716168319113) (lf 3408201) (lf 101716168319113) (lf 101716168319113)) (lf 35738356211743) (lf 12617996333166656798742)) (node (node (lf 119307817394327) (lf 9445818464107210014896) (lf 119307817394327) (lf 119307817394327)) (node (lf 91277957943850287122169894) (lf 3359091) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1613893) (lf 122060489179290)) (node (node (lf 2080595991) (lf 141303956250817) (lf 2080595991) (lf 2080595991)) (node (lf 1499191) (lf 131953475846196) (lf 1499191) (lf 1499191)) (lf 128106595147913) (lf 123710025113761)) (node (node (lf 55528894308389) (lf 3457315) (lf 55528894308389) (lf 55528894308389)) (node (lf 9150449853405299277976) (lf 128657893703776) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 14027448523) (lf 136904835915977))) (node (node (node (lf 3557007381) (lf 62129856897071) (lf 3557007381) (lf 3557007381)) (node (lf 58827831861283) (lf 3473749) (lf 58827831861283) (lf 58827831861283)) (lf 864796144299262110) (lf 53332287348809)) (node (node (lf 50031738724379) (lf 2072757) (lf 50031738724379) (lf 50031738724379)) (node (lf 62125695672361) (lf 3219847) (lf 62125695672361) (lf 62125695672361)) (lf 125357748953282) (lf 105181121531399715726917660)) (node (node (lf 14966841503) (lf 3350935) (lf 14966841503) (lf 14966841503)) (node (lf 855785096552431766) (lf 105565599039546) (lf 855785096552431766) (lf 855785096552431766)) (lf 12175328513094859710530) (lf 9445746396616225063072)) (node (node (lf 1026919682631073957) (lf 3457327) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 855787295844155546) (lf 131957099724906) (lf 855787295844155546) (lf 855787295844155546)) (lf 62127843418185) (lf 9150634525732254580904)))) (node (node (node (node (lf 40134926082057) (lf 129758144315562) (lf 40134926082057) (lf 40134926082057)) (node (lf 100617059360931) (lf 3440955) (lf 100617059360931) (lf 100617059360931)) (lf 95507501207548606221221916) (lf 745555)) (node (node (lf 10256777031044749778962) (lf 62129856946225) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 7315234859) (lf 3440993) (lf 7315234859) (lf 7315234859)) (lf 106115557171377) (lf 119311441666201)) (node (node (lf 981886983952629915) (lf 8389615675) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3959857203) (lf 126454038577176) (lf 3959857203) (lf 3959857203)) (lf 127007486189767) (lf 12913153249393756454942)) (node (node (lf 123705863938201) (lf 3293455) (lf 123705863938201) (lf 123705863938201)) (node (lf 66524816023593) (lf 1572928) (lf 66524816023593) (lf 66524816023593)) (lf 6241787981) (lf 130307766132933))) (node (node (node (lf 647199) (lf 68726792429645) (lf 647199) (lf 647199)) (node (lf 97318121824421) (lf 3391811) (lf 97318121824421) (lf 97318121824421)) (lf 139101174472861) (lf 6241689621)) (node (node (lf 1253401) (lf 132507191877809) (lf 1253401) (lf 1253401)) (node (lf 15906349229) (lf 3178861) (lf 15906349229) (lf 15906349229)) (lf 4765294659) (lf 104575551798932480008470554)) (node (node (lf 10805813397) (lf 17249050845) (lf 10805813397) (lf 10805813397)) (node (lf 33538930286629) (lf 131952670539816) (lf 33538930286629) (lf 33538930286629)) (lf 12101460473106039095364) (lf 53332555735073)) (node (node (lf 11208532131) (lf 3522841) (lf 11208532131) (lf 11208532131)) (node (lf 136902151184565) (lf 131955757547606) (lf 136902151184565) (lf 136902151184565)) (lf 1695823) (lf 130857454854342))) (node (node (node (lf 10134659219) (lf 139104396091597) (lf 10134659219) (lf 10134659219)) (node (lf 128104984289417) (lf 3162443) (lf 128104984289417) (lf 128104984289417)) (lf 11732417495893935505438) (lf 119311441649815)) (node (node (lf 101715094446217) (lf 9445818463007429755056) (lf 101715094446217) (lf 101715094446217)) (node (lf 16040468655) (lf 3506547) (lf 16040468655) (lf 16040468655)) (lf 6778560579) (lf 6241869901)) (node (node (lf 6375596055) (lf 1157563659344281792) (lf 6375596055) (lf 6375596055)) (node (lf 34638307581975) (lf 102266795671606) (lf 34638307581975) (lf 34638307581975)) (lf 128107668971721) (lf 123709890961569)) (node (node (lf 95119098552483) (lf 3309861) (lf 95119098552483) (lf 95119098552483)) (node (lf 67624059232283) (lf 1835104) (lf 67624059232283) (lf 67624059232283)) (lf 13893198023) (lf 132506789388489))) (node (node (node (lf 99516339626131) (lf 13503521126143398363182) (lf 99516339626131) (lf 99516339626131)) (node (lf 10994736881380184383522) (lf 3408215) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 35738356260913) (lf 48934106505241)) (node (node (lf 50031738707987) (lf 25233924184) (lf 50031738707987) (lf 50031738707987)) (node (lf 11216124826914795126824) (lf 3391869) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 47833655337027) (lf 139103053766861)) (node (node (lf 35736342749209) (lf 3514795) (lf 35736342749209) (lf 35736342749209)) (node (lf 31339772813353) (lf 123157785346106) (lf 31339772813353) (lf 31339772813353)) (lf 129206509478091) (lf 6778806307)) (node (node (lf 56627600613411) (lf 3162419) (lf 56627600613411) (lf 56627600613411)) (node (lf 35738222026805) (lf 136355548954736) (lf 35738222026805) (lf 35738222026805)) (lf 12396716465226540220488) (lf 59930565173323)))) (node (node (node (node (lf 110512261243017) (lf 68727060930667) (lf 110512261243017) (lf 110512261243017)) (node (lf 819750800968704162) (lf 3309885) (lf 819750800968704162) (lf 819750800968704162)) (lf 106115557187757) (lf 5839151171)) (node (node (lf 118207768879251) (lf 1657386792662171696) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094009381) (lf 3391845) (lf 4094009381) (lf 4094009381)) (lf 141300197728433) (lf 136904298930329)) (node (node (lf 6241361947) (lf 13946297033705294348346) (lf 6241361947) (lf 6241361947)) (node (lf 3691405347) (lf 138548666662936) (lf 3691405347) (lf 3691405347)) (lf 127008023044291) (lf 123710025195727)) (node (node (lf 1008894837821505688) (lf 3522835) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115288719541) (lf 125357748158536) (lf 106115288719541) (lf 106115288719541)) (lf 7315628109) (lf 15906676901))) (node (node (node (lf 1695903) (lf 132507057873125) (lf 1695903) (lf 1695903)) (node (lf 101716705222823) (lf 3227973) (lf 101716705222823) (lf 101716705222823)) (lf 9298023808194401632412) (lf 1531274456344330260)) (node (node (lf 84628054252200188107210760) (lf 141303419347153) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3288719399) (lf 3211631) (lf 3288719399) (lf 3288719399)) (lf 5033746499) (lf 122610379350219)) (node (node (lf 14832345237) (lf 16980484285) (lf 14832345237) (lf 14832345237)) (node (lf 11363464596172608782372) (lf 102266661453876) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 114912455614661) (lf 12986944728738332016672)) (node (node (lf 1351717) (lf 3490077) (lf 1351717) (lf 1351717)) (node (lf 106115288604825) (lf 123159932829786) (lf 106115288604825) (lf 106115288604825)) (lf 7449747535) (lf 130857387475110))) (node (node (node (lf 1220629) (lf 8855504637150434525356) (lf 1220629) (lf 1220629)) (node (lf 8560118005452542083208) (lf 3408207) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691405487) (lf 118761685827734)) (node (node (lf 6789122479188201341064) (lf 811091) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12819226791) (lf 3408249) (lf 12819226791) (lf 12819226791)) (lf 6778626117) (lf 68725718605853)) (node (node (lf 10805829783) (lf 3162371) (lf 10805829783) (lf 10805829783)) (node (lf 11437260579666835849238) (lf 123157516910646) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 8560262138234951729288) (lf 123709622460577)) (node (node (lf 125905692565667) (lf 3227943) (lf 125905692565667) (lf 125905692565667)) (node (lf 94905178124557991190806554) (lf 136354743648356) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 16040714439) (lf 128108474212521))) (node (node (node (lf 98966516727957) (lf 132507192090799) (lf 98966516727957) (lf 98966516727957)) (node (lf 129204227498147) (lf 3539287) (lf 129204227498147) (lf 129204227498147)) (lf 11806208975238779568176) (lf 6510288921)) (node (node (lf 87421711769747) (lf 206716306915384) (lf 87421711769747) (lf 87421711769747)) (node (lf 132503030849709) (lf 3506557) (lf 132503030849709) (lf 132503030849709)) (lf 56630687899719) (lf 1135030266232520908)) (node (node (lf 53328528777241) (lf 3211529) (lf 53328528777241) (lf 53328528777241)) (node (lf 35737953558553) (lf 131953878499386) (lf 35737953558553) (lf 35737953558553)) (lf 120410416439491) (lf 7181459523)) (node (node (lf 30239724199971) (lf 3424565) (lf 30239724199971) (lf 30239724199971)) (node (lf 33539064504365) (lf 2031736) (lf 33539064504365) (lf 33539064504365)) (lf 132505178595529) (lf 109412288176133265261609002))))) (node (node (node (node (node (lf 548883) (lf 131407546245323) (lf 548883) (lf 548883)) (node (lf 10847144907794660253730) (lf 3408183) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 35738221977645) (lf 132506252353737)) (node (node (lf 47830836387863) (lf 1080995317913796814) (lf 47830836387863) (lf 47830836387863)) (node (lf 129205167022243) (lf 3342685) (lf 129205167022243) (lf 129205167022243)) (lf 106115691421873) (lf 53332287234073)) (node (node (lf 120409073885339) (lf 16712016057) (lf 120409073885339) (lf 120409073885339)) (node (lf 132503030833321) (lf 100065759117336) (lf 132503030833321) (lf 132503030833321)) (lf 12027664488512367419458) (lf 53332690034775)) (node (node (lf 10625756967207516225564) (lf 3260685) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35737953542185) (lf 117660629778496) (lf 35737953542185) (lf 35737953542185)) (lf 1053955576194228418) (lf 55531981545509))) (node (node (node (lf 630829) (lf 68726792478797) (lf 630829) (lf 630829)) (node (lf 26940786663461) (lf 3350935) (lf 26940786663461) (lf 26940786663461)) (lf 139100906021045) (lf 5973368853)) (node (node (lf 118208171532435) (lf 132507192107217) (lf 118208171532435) (lf 118208171532435)) (node (lf 12684992683) (lf 3359079) (lf 12684992683) (lf 12684992683)) (lf 7121298999747529801888) (lf 1117012018962432152)) (node (node (lf 6241361941) (lf 68726792364093) (lf 6241361941) (lf 6241361941)) (node (lf 1482805) (lf 105564391079976) (lf 1482805) (lf 1482805)) (lf 1035945575865450695) (lf 122610245099679)) (node (node (lf 2885984291) (lf 3162391) (lf 2885984291) (lf 2885984291)) (node (lf 106115288719513) (lf 138551887888456) (lf 106115288719513) (lf 106115288719513)) (lf 14027432133) (lf 1612349146651181094))) (node (node (node (lf 1812111379) (lf 130307900350669) (lf 1812111379) (lf 1812111379)) (node (lf 101716705222821) (lf 3293511) (lf 101716705222821) (lf 101716705222821)) (lf 35738356244527) (lf 103366625961301253300994070)) (node (node (lf 119307280507029) (lf 132506789224625) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228243495) (lf 3441009) (lf 4228243495) (lf 4228243495)) (lf 13624713411) (lf 999920078253801626)) (node (node (lf 2214846487) (lf 141304224686273) (lf 2214846487) (lf 2214846487)) (node (lf 103915996881045) (lf 125356405981236) (lf 103915996881045) (lf 103915996881045)) (lf 114912455614601) (lf 141302345490649)) (node (node (lf 55528894275619) (lf 3293473) (lf 55528894275619) (lf 55528894275619)) (node (lf 9150449853405433594024) (lf 1785946) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 7449731143) (lf 136905372803303))) (node (node (node (lf 29139004497941) (lf 62129856929871) (lf 29139004497941) (lf 29139004497941)) (node (lf 32438747488291) (lf 3375445) (lf 32438747488291) (lf 32438747488291)) (lf 105015911309471) (lf 5973401673)) (node (node (lf 7969822190145161560200) (lf 2040037) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 62125695688745) (lf 3539321) (lf 62125695688745) (lf 62125695688745)) (lf 125907840344261) (lf 68725987057693)) (node (node (lf 14966579355) (lf 3260675) (lf 14966579355) (lf 14966579355)) (node (lf 104465954168998) (lf 136351656640566) (lf 104465954168998) (lf 104465954168998)) (lf 58829979639883) (lf 9445746397716005191840)) (node (node (lf 1026915284316102818) (lf 3162411) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 855787295844155546) (lf 136354877866086) (lf 855787295844155546) (lf 855787295844155546)) (lf 62127843434569) (lf 9150666052579048063176)))) (node (node (node (node (lf 1597587) (lf 130857723322570) (lf 1597587) (lf 1597587)) (node (lf 100617059377319) (lf 3211577) (lf 100617059377319) (lf 100617059377319)) (lf 68723839311901) (lf 1080987069898670280)) (node (node (lf 47832446984211) (lf 1076488969238724782) (lf 47832446984211) (lf 47832446984211)) (node (lf 1053944578930204834) (lf 3342687) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197744825) (lf 136904298930391)) (node (node (lf 120409073868947) (lf 1153058409375531192) (lf 120409073868947) (lf 120409073868947)) (node (lf 1080961229026328744) (lf 117657945423896) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 118210990497987) (lf 53332690001951)) (node (node (lf 123705863954585) (lf 3211535) (lf 123705863954585) (lf 123705863954585)) (node (lf 66524279119913) (lf 128655746220096) (lf 66524279119913) (lf 66524279119913)) (lf 6241755211) (lf 1603336999258325028))) (node (node (node (lf 1679533) (lf 62129722662957) (lf 1679533) (lf 1679533)) (node (lf 10920724715757726105608) (lf 3522881) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115557138589) (lf 6241853509)) (node (node (lf 963857191877664914) (lf 132507192074417) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 15906250925) (lf 3391851) (lf 15906250925) (lf 15906250925)) (lf 9445602264933327044768) (lf 52232909905947)) (node (node (lf 10537361557) (lf 14020088513050138345532) (lf 10537361557) (lf 10537361557)) (node (lf 33538661834789) (lf 125355600674856) (lf 33538661834789) (lf 33538661834789)) (lf 40136939708425) (lf 1843297)) (node (node (lf 3422871587) (lf 3408153) (lf 3422871587) (lf 3422871587)) (node (lf 136901614297241) (lf 125358687682646) (lf 136901614297241) (lf 136901614297241)) (lf 15906480325) (lf 131407277777063))) (node (node (node (lf 3422773267) (lf 139104396091621) (lf 3422773267) (lf 3422773267)) (node (lf 128105521160357) (lf 3424585) (lf 128105521160357) (lf 128105521160357)) (lf 34638576148527) (lf 12617996332616565440534)) (node (node (lf 101715094462601) (lf 8892402629997261095088) (lf 101715094462601) (lf 101715094462601)) (node (lf 11879702699) (lf 3391859) (lf 11879702699) (lf 11879702699)) (lf 4899512387) (lf 1810525)) (node (node (lf 4228112411) (lf 141303956119745) (lf 4228112411) (lf 4228112411)) (node (lf 31339772796967) (lf 136351522422836) (lf 31339772796967) (lf 31339772796967)) (lf 128107132035269) (lf 141302345490593)) (node (node (lf 55528894341157) (lf 3178789) (lf 55528894341157) (lf 55528894341157)) (node (lf 1531963) (lf 131956428636256) (lf 1531963) (lf 1531963)) (lf 14027448519) (lf 136904835915945))) (node (node (node (lf 10182836931263069331474) (lf 61030076833871) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 10994520702001000833058) (lf 3490133) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 864796144030826654) (lf 66526963769431)) (node (node (lf 32437673615379) (lf 1876149) (lf 32437673615379) (lf 32437673615379)) (node (lf 62126769446957) (lf 3309947) (lf 62126769446957) (lf 62126769446957)) (lf 125358017388738) (lf 123709890977997)) (node (node (lf 8191210140627843104918) (lf 3416479) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 104465886920854) (lf 109963645616186) (lf 104465886920854) (lf 104465886920854)) (lf 12175328519692063703115) (lf 6913040483)) (node (node (lf 1368103) (lf 3178801) (lf 1368103) (lf 1368103)) (node (lf 103366643761306) (lf 136355146301546) (lf 103366643761306) (lf 103366643761306)) (lf 62128917192781) (lf 9150666052578913616040)))) (node (node (node (node (lf 145138219417609) (lf 130857655943338) (lf 145138219417609) (lf 145138219417609)) (node (lf 127005338427555) (lf 3522875) (lf 127005338427555) (lf 127005338427555)) (lf 95509714830349899919622172) (lf 680003)) (node (node (lf 10256777044239291965458) (lf 62129856716849) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 3288703013) (lf 3490145) (lf 3288703013) (lf 3288703013)) (lf 106115557171361) (lf 136903762043033)) (node (node (lf 981886983952621714) (lf 8255266907) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3557187619) (lf 128653061865496) (lf 3557187619) (lf 3557187619)) (lf 127008023060679) (lf 12913153249393488019486)) (node (node (lf 123708011454621) (lf 3326223) (lf 123708011454621) (lf 123708011454621)) (node (lf 66524816023577) (lf 117661166649416) (lf 66524816023577) (lf 66524816023577)) (lf 7315529805) (lf 15638241477))) (node (node (node (lf 647215) (lf 68726792429613) (lf 647215) (lf 647215)) (node (lf 101716168335525) (lf 3457347) (lf 101716168335525) (lf 101716168335525)) (lf 7084401006900703232156) (lf 1531274456747098180)) (node (node (lf 18143619768341) (lf 141303419347177) (lf 18143619768341) (lf 18143619768341)) (node (lf 8707709976289488486564) (lf 3309933) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5033730115) (lf 104576584825608357357961242)) (node (node (lf 12684894365) (lf 17249050813) (lf 12684894365) (lf 12684894365)) (node (lf 33538930286613) (lf 138549740404776) (lf 33538930286613) (lf 33538930286613)) (lf 12101460469257547055112) (lf 12986944728738600517712)) (node (node (lf 11476967587) (lf 3162395) (lf 11476967587) (lf 11476967587)) (node (lf 101716973658265) (lf 136353804124246) (lf 101716973658265) (lf 101716973658265)) (lf 5436465227) (lf 130857454854310))) (node (node (node (lf 10403094675) (lf 139104396091565) (lf 10403094675) (lf 10403094675)) (node (lf 6789194545579406164104) (lf 3244363) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11732417495893667069982) (lf 122609976533143)) (node (node (lf 119309428007061) (lf 1007715) (lf 119309428007061) (lf 119309428007061)) (node (lf 11745452199) (lf 3539315) (lf 11745452199) (lf 11745452199)) (lf 5167980613) (lf 8389369947)) (node (node (lf 6375858207) (lf 1157563659344150720) (lf 6375858207) (lf 6375858207)) (node (lf 11437260579666835947558) (lf 105565330604086) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 8560262142083443769540) (lf 141302345474257)) (node (node (lf 99517145063587) (lf 3326245) (lf 99517145063587) (lf 99517145063587)) (node (lf 94905178124558541550665770) (lf 126459138850916) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14966972619) (lf 132506789388457))) (node (node (node (lf 99516339658901) (lf 13503516619794991923246) (lf 99516339658901) (lf 99516339658901)) (node (lf 102816082665643) (lf 3424599) (lf 102816082665643) (lf 102816082665643)) (lf 35738356162593) (lf 66526426882073)) (node (node (lf 10404224882845128286226) (lf 25233924152) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11216124835161333678124) (lf 3416479) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 56629748359235) (lf 139103053766813)) (node (node (lf 53328528793625) (lf 3547567) (lf 53328528793625) (lf 53328528793625)) (node (lf 31339772813337) (lf 125356808634426) (lf 31339772813337) (lf 31339772813337)) (lf 120410282221763) (lf 7181492323)) (node (node (lf 30239724216359) (lf 3277107) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738222026797) (lf 138554572243056) (lf 35738222026797) (lf 35738222026797)) (lf 12396716473473078771788) (lf 59930565173291)))) (node (node (node (node (lf 11275534473) (lf 62129722712109) (lf 11275534473) (lf 11275534473)) (node (lf 1035923583082487970) (lf 3162431) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 106115557187741) (lf 5839151123)) (node (node (lf 100615985504407) (lf 1657386792661942320) (lf 100615985504407) (lf 100615985504407)) (node (lf 7315234853) (lf 3424613) (lf 7315234853) (lf 7315234853)) (lf 141300197728417) (lf 136903761928345)) (node (node (lf 2214830101) (lf 2072701) (lf 2214830101) (lf 2214830101)) (node (lf 3691405331) (lf 1245208) (lf 3691405331) (lf 3691405331)) (lf 127008023109831) (lf 123710025195679)) (node (node (lf 1008911880453079196) (lf 3195157) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 101717107974313) (lf 126457259802696) (lf 101717107974313) (lf 101717107974313)) (lf 14027432139) (lf 1062977070777794724))) (node (node (node (lf 1695919) (lf 139104396091627) (lf 1695919) (lf 1695919)) (node (lf 97318121824393) (lf 3342661) (lf 97318121824393) (lf 97318121824393)) (lf 9298010295745849426076) (lf 1531274456746983444)) (node (node (lf 84628054252200188107194376) (lf 141303419347121) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228259887) (lf 3285391) (lf 4228259887) (lf 4228259887)) (lf 6644359235) (lf 122610379350171)) (node (node (lf 14832607389) (lf 16980353213) (lf 14832607389) (lf 14832607389)) (node (lf 11363464596172608782356) (lf 105565196386356) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 128106595147973) (lf 12986944727638820388896)) (node (node (lf 29139809902627) (lf 3522847) (lf 29139809902627) (lf 29139809902627)) (node (lf 136902151184553) (lf 125358956118106) (lf 136902151184553) (lf 136902151184553)) (lf 5302214727) (lf 132506789404901))) (node (node (node (lf 29138736029715) (lf 9298226494919463764140) (lf 29138736029715) (lf 29138736029715)) (node (lf 8560118009301034123400) (lf 3178833) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691405471) (lf 999917878962077846)) (node (node (lf 7969714099905612644488) (lf 811059) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16040452263) (lf 3424633) (lf 16040452263) (lf 16040452263)) (lf 11953940561512800755778) (lf 6510321741)) (node (node (lf 12819112095) (lf 3187075) (lf 12819112095) (lf 12819112095)) (node (lf 105015777091751) (lf 125356540198966) (lf 105015777091751) (lf 105015777091751)) (lf 8560262142083443769480) (lf 141302345441441)) (node (node (lf 99517413531813) (lf 3408169) (lf 99517413531813) (lf 99517413531813)) (node (lf 105016045559979) (lf 138553766936676) (lf 105016045559979) (lf 105016045559979)) (lf 16040845519) (lf 136905372803273))) (node (node (node (lf 1237015) (lf 132507192058063) (lf 1237015) (lf 1237015)) (node (lf 129205167038635) (lf 3359067) (lf 129205167038635) (lf 129205167038635)) (lf 11806208975238779568160) (lf 8120901705)) (node (node (lf 102815008792731) (lf 17249018089) (lf 102815008792731) (lf 102815008792731)) (node (lf 106114751783081) (lf 3539325) (lf 106114751783081) (lf 106114751783081)) (lf 47834057990211) (lf 1135030266232520860)) (node (node (lf 53330676293661) (lf 3227913) (lf 53330676293661) (lf 53330676293661)) (node (lf 66524816023607) (lf 136351925076026) (lf 66524816023607) (lf 66524816023607)) (lf 129206509461699) (lf 7181459491)) (node (node (lf 56628003266595) (lf 3473717) (lf 56628003266595) (lf 56628003266595)) (node (lf 33539064504349) (lf 2064508) (lf 33539064504349) (lf 33539064504349)) (lf 132506252353743) (lf 109411845445267746617638954))))) (node (node (node (node (node (lf 548899) (lf 131407546245291) (lf 548899) (lf 548899)) (node (lf 96218610196643) (lf 3424567) (lf 96218610196643) (lf 96218610196643)) (lf 35738221977629) (lf 1008921229322191048)) (node (node (lf 47832447000599) (lf 1080995317913796782) (lf 47832447000599) (lf 47832447000599)) (node (lf 837765199746654370) (lf 3162463) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691421857) (lf 66526963769369)) (node (node (lf 102815008776339) (lf 16711884985) (lf 102815008776339) (lf 102815008776339)) (node (lf 132504104607917) (lf 102264782405656) (lf 132504104607917) (lf 132504104607917)) (lf 12027736546106405347394) (lf 53332690034767)) (node (node (lf 106113677910173) (lf 3293453) (lf 106113677910173) (lf 106113677910173)) (node (lf 35737953542169) (lf 123158187999296) (lf 35737953542169) (lf 35737953542169)) (lf 1053962173398221003) (lf 59930162274341))) (node (node (node (lf 147339658756124) (lf 68726792478765) (lf 147339658756124) (lf 147339658756124)) (node (lf 31339370061861) (lf 3375425) (lf 31339370061861) (lf 31339370061861)) (lf 139100906021037) (lf 6241804357)) (node (node (lf 118209782145171) (lf 132507192107185) (lf 118209782145171) (lf 118209782145171)) (node (lf 15906218155) (lf 3408231) (lf 15906218155) (lf 15906218155)) (lf 9445602264933595545776) (lf 1117015867454455960)) (node (node (lf 6241624093) (lf 1711436586065690716) (lf 6241624093) (lf 6241624093)) (node (lf 33538930286643) (lf 109962437656616) (lf 33538930286643) (lf 33538930286643)) (lf 1035945575865442498) (lf 1008928926708908190)) (node (node (lf 3422855203) (lf 3211543) (lf 3422855203) (lf 3422855203)) (node (lf 136902151184567) (lf 1638472) (lf 136902151184567) (lf 136902151184567)) (lf 14832771277) (lf 1612345298024710182))) (node (node (node (lf 3422724115) (lf 130307900350637) (lf 3422724115) (lf 3422724115)) (node (lf 97318121808009) (lf 3342663) (lf 97318121808009) (lf 97318121808009)) (lf 35738356244511) (lf 12617996333166656897046)) (node (node (lf 88520954929289) (lf 141303419117745) (lf 88520954929289) (lf 88520954929289)) (node (lf 7449468967) (lf 3457393) (lf 7449468967) (lf 7449468967)) (lf 13624729795) (lf 122060556427418)) (node (node (lf 4228128799) (lf 141304224555201) (lf 4228128799) (lf 4228128799)) (node (lf 12148056213) (lf 126455917625396) (lf 12148056213) (lf 12148056213)) (lf 128107668906183) (lf 123710025179297)) (node (node (lf 29140078370853) (lf 3359011) (lf 29140078370853) (lf 29140078370853)) (node (lf 9150418326558640242840) (lf 125359358771296) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 7449862223) (lf 132506789404873))) (node (node (node (lf 1946361877) (lf 62129856929839) (lf 1946361877) (lf 1946361877)) (node (lf 58827026554915) (lf 3391829) (lf 58827026554915) (lf 58827026554915)) (lf 864796144299327662) (lf 8120901719)) (node (node (lf 1269787) (lf 2039989) (lf 1269787) (lf 1269787)) (node (lf 62126769446959) (lf 3162491) (lf 62126769446959) (lf 62126769446959)) (lf 112163609419970) (lf 8389369933)) (node (node (lf 12819095703) (lf 3293443) (lf 12819095703) (lf 12819095703)) (node (lf 104465954168982) (lf 138550679928886) (lf 104465954168982) (lf 104465954168982)) (lf 58829979607107) (lf 9445746397716005126304)) (node (node (lf 1026919682362613922) (lf 3260715) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 104466222637226) (lf 138553901154406) (lf 104466222637226) (lf 104466222637226)) (lf 62128917192783) (lf 9150666052579048063144)))) (node (node (node (node (lf 1597603) (lf 130857723322538) (lf 1597603) (lf 1597603)) (node (lf 127005338443943) (lf 3359035) (lf 127005338443943) (lf 127005338443943)) (lf 68723570810925) (lf 1080987069898653896)) (node (node (lf 47832447049751) (lf 1974385) (lf 47832447049751) (lf 47832447049751)) (node (lf 1417261) (lf 3375457) (lf 1417261) (lf 1417261)) (lf 106115691323553) (lf 123709622509721)) (node (node (lf 837756402579759250) (lf 8389615723) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1080969475564880044) (lf 123155503644696) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 127007083520195) (lf 52232909938767)) (node (node (lf 123708011454623) (lf 3244303) (lf 123708011454623) (lf 123708011454623)) (node (lf 66524279119897) (lf 136352327729216) (lf 66524279119897) (lf 66524279119897)) (lf 7315497035) (lf 1603340847750348836))) (node (node (node (lf 13691617436) (lf 68727060930637) (lf 13691617436) (lf 13691617436)) (node (lf 10920724719606218145800) (lf 3547567) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 139101174472885) (lf 6241853461)) (node (node (lf 963870386419859607) (lf 141303419363537) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12684992677) (lf 3441003) (lf 12684992677) (lf 12684992677)) (lf 9445602263833815416992) (lf 50033349713947)) (node (node (lf 12684861595) (lf 1711436585126035516) (lf 12684861595) (lf 12684861595)) (node (lf 33538661834773) (lf 126455112319016) (lf 33538661834773) (lf 33538661834773)) (lf 48933703852103) (lf 53332690051153)) (node (node (lf 6644129827) (lf 3424537) (lf 6644129827) (lf 6644129827)) (node (lf 106115288703145) (lf 126458199326806) (lf 106115288703145) (lf 106115288703145)) (lf 15906611405) (lf 128108608413863))) (node (node (node (lf 5570256915) (lf 132507057823949) (lf 5570256915) (lf 5570256915)) (node (lf 101716705222793) (lf 3457353) (lf 101716705222793) (lf 101716705222793)) (lf 34638576148511) (lf 122610110881991)) (node (node (lf 119309428007063) (lf 9445818464107209818288) (lf 119309428007063) (lf 119309428007063)) (node (lf 11879702695) (lf 3424627) (lf 11879702695) (lf 11879702695)) (lf 5167947843) (lf 6510321755)) (node (node (lf 6375596059) (lf 141303419248833) (lf 6375596059) (lf 6375596059)) (node (lf 31339772698647) (lf 138550545711156) (lf 31339772698647) (lf 31339772698647)) (lf 128107668906181) (lf 123709890961617)) (node (node (lf 10773132750418941878306) (lf 3195173) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 67624193466427) (lf 136354475212896) (lf 67624193466427) (lf 67624193466427)) (lf 14966989007) (lf 128108608430249))) (node (node (node (lf 86321931657363) (lf 61030076833839) (lf 86321931657363) (lf 86321931657363)) (node (lf 10994736874783114616866) (lf 3539285) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 860289795624386718) (lf 53332287348761)) (node (node (lf 50029859659795) (lf 138555109966004) (lf 50029859659795) (lf 50029859659795)) (node (lf 62126769446953) (lf 3342715) (lf 62126769446953) (lf 62126769446953)) (lf 125358017413317) (lf 139103322218715)) (node (node (lf 1318945) (lf 3449251) (lf 1318945) (lf 1318945)) (node (lf 1515577) (lf 117660227125306) (lf 1515577) (lf 1515577)) (lf 113813212455107) (lf 7181475939)) (node (node (lf 25841275035683) (lf 3211569) (lf 25841275035683) (lf 25841275035683)) (node (lf 104466155389082) (lf 138554169589866) (lf 104466155389082) (lf 104466155389082)) (lf 62128917192777) (lf 1925227)))) (node (node (node (node (lf 145140366901257) (lf 1941613) (lf 145140366901257) (lf 145140366901257)) (node (lf 127005875298467) (lf 3178813) (lf 127005875298467) (lf 127005875298467)) (lf 95509714816837451367415836) (lf 679955)) (node (node (lf 87421443301523) (lf 62129722499121) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094042157) (lf 3514795) (lf 4094042157) (lf 4094042157)) (lf 141300197728441) (lf 136904298930377)) (node (node (lf 1286173) (lf 8255266875) (lf 1286173) (lf 1286173)) (node (lf 3557187603) (lf 131951596797976) (lf 3557187603) (lf 3557187603)) (lf 118211393151171) (lf 12913148743045081579550)) (node (node (lf 123708011454617) (lf 3391763) (lf 123708011454617) (lf 123708011454617)) (node (lf 66524279021593) (lf 119860189937736) (lf 66524279021593) (lf 66524279021593)) (lf 6241755205) (lf 15638241445))) (node (node (node (lf 148439304618014) (lf 110016382146554406048989228) (lf 148439304618014) (lf 148439304618014)) (node (lf 92919941079177) (lf 3490115) (lf 92919941079177) (lf 92919941079177)) (lf 9298023808194401697964) (lf 1531274456747098132)) (node (node (lf 84628054252200188107210772) (lf 132507057856721) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1433647) (lf 3342701) (lf 1433647) (lf 1433647)) (lf 5570601027) (lf 104576584816600607743361050)) (node (node (lf 14832378013) (lf 141304224522429) (lf 14832378013) (lf 14832378013)) (node (lf 31339638464533) (lf 1376296) (lf 31339638464533) (lf 31339638464533)) (lf 12101460473106039095304) (lf 12986944728738600517664)) (node (node (lf 11476983971) (lf 3244315) (lf 11476983971) (lf 11476983971)) (node (lf 136901614280873) (lf 138552827412566) (lf 136901614280873) (lf 136901614280873)) (lf 5436465223) (lf 1071984270166769830))) (node (node (node (lf 10403111059) (lf 9298240007368016167116) (lf 10403111059) (lf 10403111059)) (node (lf 8560118009301034123428) (lf 3260747) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11732412989545260630046) (lf 122060287959238)) (node (node (lf 101715631349897) (lf 1007699) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819226795) (lf 3252619) (lf 12819226795) (lf 12819226795)) (lf 55530505183301) (lf 6241869853)) (node (node (lf 86441664369572614550798358) (lf 1157563658807279808) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11437260579666835947542) (lf 109963377180726) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7969930299079227113608) (lf 123709890896033)) (node (node (lf 125905424130211) (lf 3162407) (lf 125905424130211) (lf 125905424130211)) (node (lf 94905178124558541550665754) (lf 128658162139236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16040714443) (lf 136904835899593))) (node (node (node (lf 85772108734610) (lf 132507192090855) (lf 85772108734610) (lf 85772108734610)) (node (lf 129204361732267) (lf 3473751) (lf 129204361732267) (lf 129204361732267)) (lf 35738222010417) (lf 6510288969)) (node (node (lf 10404368998033204142098) (lf 206716306915384) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 97318524526761) (lf 3441021) (lf 97318524526761) (lf 97318524526761)) (lf 47834058006599) (lf 139103322218701)) (node (node (lf 53330676293663) (lf 3383707) (lf 53330676293663) (lf 53330676293663)) (node (lf 66524279136309) (lf 126456320278586) (lf 66524279136309) (lf 66524279136309)) (lf 129206375243971) (lf 6913024067)) (node (node (lf 56628003282983) (lf 3375413) (lf 56628003282983) (lf 56628003282983)) (node (lf 35738222026781) (lf 1966192) (lf 35738222026781) (lf 35738222026781)) (lf 114912858317001) (lf 61030076801099)))) (node (node (node (node (lf 13423018121) (lf 68726792478821) (lf 13423018121) (lf 13423018121)) (node (lf 1035927981531660455) (lf 3211583) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 139101174472891) (lf 6107586627)) (node (node (lf 118208171548823) (lf 1657386792527724592) (lf 118208171548823) (lf 118208171548823)) (node (lf 7315365933) (lf 3457381) (lf 7315365933) (lf 7315365933)) (lf 106115288670369) (lf 1117015867454570696)) (node (node (lf 4093911069) (lf 68727732019293) (lf 4093911069) (lf 4093911069)) (node (lf 3959840803) (lf 98967321215016) (lf 3959840803) (lf 3959840803)) (lf 963883583378350274) (lf 123710025162959)) (node (node (lf 1008911880453079192) (lf 3227925) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 101717107974297) (lf 128656283091016) (lf 101717107974297) (lf 101717107974297)) (lf 13758980293) (lf 1892455))) (node (node (node (lf 13825851550) (lf 132507057873101) (lf 13825851550) (lf 13825851550)) (node (lf 128104984289447) (lf 3162439) (lf 128104984289447) (lf 128104984289447)) (lf 9298023808193998979228) (lf 1761367)) (node (node (lf 88520954929301) (lf 132507057660081) (lf 88520954929301) (lf 88520954929301)) (node (lf 7449485359) (lf 3342703) (lf 7449485359) (lf 7449485359)) (lf 6644392003) (lf 121510733373595)) (node (node (lf 8117414157133615939732) (lf 1153060608667254972) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11363446580124630417428) (lf 109963242962996) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 110514274869385) (lf 123710025212113)) (node (node (lf 55528088969251) (lf 3178785) (lf 55528088969251) (lf 55528088969251)) (node (lf 136902151184537) (lf 131956025983066) (lf 136902151184537) (lf 136902151184537)) (lf 6375989323) (lf 136904835916005))) (node (node (node (lf 1677893651) (lf 9298240007367613317292) (lf 1677893651) (lf 1677893651)) (node (lf 8560118009301034107016) (lf 3211601) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691372719) (lf 122060220711062)) (node (node (lf 7969822190145161576596) (lf 679987) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16040583343) (lf 3449251) (lf 16040583343) (lf 16040583343)) (lf 112713432342723) (lf 8389402717)) (node (node (lf 14966595743) (lf 3195139) (lf 14966595743) (lf 14966595743)) (node (lf 105015777091735) (lf 126456051843126) (lf 105015777091735) (lf 105015777091735)) (lf 8560262142083443753096) (lf 141302345375905)) (node (node (lf 125905692598437) (lf 3424553) (lf 125905692598437) (lf 125905692598437)) (node (lf 105016045559963) (lf 1867876) (lf 105016045559963) (lf 105016045559963)) (lf 8781650092566125297862) (lf 136905372803241))) (node (node (node (lf 30238247673875) (lf 132507192058031) (lf 30238247673875) (lf 30238247673875)) (node (lf 102816082649251) (lf 3391835) (lf 102816082649251) (lf 102816082649251)) (lf 11806208975238511067168) (lf 5973286937)) (node (node (lf 120407194837147) (lf 17249018073) (lf 120407194837147) (lf 120407194837147)) (node (lf 132503030849705) (lf 3383707) (lf 132503030849705) (lf 132503030849705)) (lf 56630151012419) (lf 1135028616763637916)) (node (node (lf 53330676293657) (lf 3178765) (lf 53330676293657) (lf 53330676293657)) (node (lf 31339772715033) (lf 138550948364346) (lf 31339772715033) (lf 31339772715033)) (lf 129207314800843) (lf 1876069)) (node (node (lf 56628540137507) (lf 3506485) (lf 56628540137507) (lf 56628540137507)) (lf 68723570860085) (lf 123709085556937) (lf 109412288176133265261412394))))) (node (node (node (node (node (lf 141841429446674) (lf 130307900137643) (lf 141841429446674) (lf 141841429446674)) (node (lf 100616656707747) (lf 3473719) (lf 100616656707747) (lf 100616656707747)) (lf 68723839311925) (lf 1080978823360118984)) (node (node (lf 30238650327059) (lf 1080995317913600174) (lf 30238650327059) (lf 30238650327059)) (node (lf 1053937981860438178) (lf 3211615) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197744829) (lf 66526426767385)) (node (node (lf 120407194820755) (lf 141303956185273) (lf 120407194820755) (lf 120407194820755)) (node (lf 132504104607913) (lf 105563317338136) (lf 132504104607913) (lf 132504104607913)) (lf 12027736550504854511682) (lf 53332690034719)) (node (node (lf 123705863954589) (lf 3326221) (lf 123705863954589) (lf 123705863954589)) (node (lf 66524816023605) (lf 125357211287616) (lf 66524816023605) (lf 66524816023605)) (lf 1679437) (lf 1603340847750594628))) (node (node (node (lf 1417373) (lf 68727060930661) (lf 1417373) (lf 1417373)) (node (lf 10920724719606218145828) (lf 3408193) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 139100906021021) (lf 6241804309)) (node (node (lf 118209782210711) (lf 141303419363561) (lf 118209782210711) (lf 118209782210711)) (node (lf 11879686309) (lf 3424615) (lf 11879686309) (lf 11879686309)) (lf 9445602264933595545760) (lf 1794139)) (node (node (lf 85837127663781805736280084) (lf 1711436586065690684) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 31339638579237) (lf 117659019165736) (lf 31339638579237) (lf 31339638579237)) (lf 1646665) (lf 1008928926440472734)) (node (node (lf 6644080675) (lf 3227927) (lf 6644080675) (lf 6644080675)) (node (lf 101717107875993) (lf 119861129461846) (lf 101717107875993) (lf 101717107875993)) (lf 15906513101) (lf 1612349146650951718))) (node (node (node (lf 1812127763) (lf 139104127639757) (lf 1812127763) (lf 1812127763)) (node (lf 128104984289445) (lf 3375433) (lf 128104984289445) (lf 128104984289445)) (lf 35738356211759) (lf 12617969311018801217558)) (node (node (lf 101715631349911) (lf 9445818464107210014928) (lf 101715631349911) (lf 101715631349911)) (node (lf 7449600047) (lf 3482023) (lf 7449600047) (lf 7449600047)) (lf 111063963566275) (lf 120960977551514)) (node (node (lf 6375612447) (lf 141303956250849) (lf 6375612447) (lf 6375612447)) (node (lf 846777897163456660) (lf 128654940913716) (lf 846777897163456660) (lf 846777897163456660)) (lf 119310502125705) (lf 141302345490641)) (node (node (lf 55528357437477) (lf 3391779) (lf 55528357437477) (lf 55528357437477)) (node (lf 9150449853405433495704) (lf 126458870415456) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 100949364644900102929465414) (lf 132506789404841))) (node (node (node (lf 3556974613) (lf 62129856897103) (lf 3556974613) (lf 3556974613)) (node (lf 58827831894059) (lf 3424597) (lf 58827831894059) (lf 58827831894059)) (lf 864796144299327646) (lf 5973401625)) (node (node (lf 50029725442067) (lf 2072805) (lf 50029725442067) (lf 50029725442067)) (node (lf 35737416605737) (lf 3187075) (lf 35737416605737) (lf 35737416605737)) (lf 1026932878649893058) (lf 8389369885)) (node (node (lf 14966579351) (lf 3326211) (lf 14966579351) (lf 14966579351)) (node (lf 101167352037526) (lf 1490998) (lf 101167352037526) (lf 101167352037526)) (lf 12175256455500821782594) (lf 9445746397715736690848)) (node (node (lf 1026919682631049378) (lf 3309867) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 104466222637210) (lf 1884262) (lf 104466222637210) (lf 104466222637210)) (lf 53331750395977) (lf 8855486620552901755048)))) (node (node (node (node (lf 13020446866) (lf 1071986469458493610) (lf 13020446866) (lf 13020446866)) (node (lf 127005875314855) (lf 3391803) (lf 127005875314855) (lf 127005875314855)) (lf 68723570810909) (lf 712787)) (node (node (lf 10256632915856673923090) (lf 62129856946257) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 3020251173) (lf 3408225) (lf 3020251173) (lf 3020251173)) (lf 141300197744801) (lf 136903762043081)) (node (node (lf 981871590655615122) (lf 8389615707) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3691421747) (lf 125354526933016) (lf 3691421747) (lf 3691421747)) (lf 118211393167559) (lf 52232909938719)) (node (node (lf 106113677893785) (lf 3260687) (lf 106113677893785) (lf 106113677893785)) (node (lf 35737953443865) (lf 138551351017536) (lf 35737953443865) (lf 35737953443865)) (lf 5436448837) (lf 15906709733))) (node (node (node (lf 385055) (lf 68727060930605) (lf 385055) (lf 385055)) (node (lf 10920724719606218129416) (lf 3359043) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 139101174472877) (lf 5973254165)) (node (node (lf 963870386419851410) (lf 141303419363505) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 15906218149) (lf 3457387) (lf 15906218149) (lf 15906218149)) (lf 1597507) (lf 104576584825608357357961290)) (node (node (lf 14832345243) (lf 17249050861) (lf 14832345243) (lf 14832345243)) (node (lf 29140480991253) (lf 128654135607336) (lf 29140480991253) (lf 29140480991253)) (lf 44535120453641) (lf 53332690051105)) (node (node (lf 87650737709102135901454371) (lf 3490073) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 106115288703129) (lf 128657222615126) (lf 106115288703129) (lf 106115288703129)) (lf 8707854109071898132676) (lf 131407143297191))) (node (node (node (lf 82814444134824463330082835) (lf 132507057823917) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 128105521225897) (lf 3490121) (lf 128105521225897) (lf 128105521225897)) (lf 11732417495893935570974) (lf 122610110881943)) (node (node (lf 88520954912905) (lf 9445818464106941382832) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819243183) (lf 3473779) (lf 12819243183) (lf 12819243183)) (lf 55530505150531) (lf 68725987057755)) (node (node (lf 4228112407) (lf 1157563659344281824) (lf 4228112407) (lf 4228112407)) (node (lf 30239992635415) (lf 1474612) (lf 30239992635415) (lf 30239992635415)) (lf 128106595131529) (lf 141302345474265)) (node (node (lf 10773348923201055662114) (lf 3227941) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 67624059232299) (lf 138553498501216) (lf 67624059232299) (lf 67624059232299)) (lf 16040730831) (lf 136905372803301))) (node (node (node (lf 99516071190675) (lf 13503521126143666798638) (lf 99516071190675) (lf 99516071190675)) (node (lf 10994736881380318609451) (lf 3359063) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1581121) (lf 66526426882121)) (node (node (lf 50031738740763) (lf 2039929) (lf 50031738740763) (lf 50031738740763)) (node (lf 11215908654132681343016) (lf 3375485) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1630279) (lf 123709890977949)) (node (node (lf 53328528793629) (lf 3482023) (lf 53328528793629) (lf 53328528793629)) (node (lf 35737953558581) (lf 119859250413626) (lf 35737953558581) (lf 35737953558581)) (lf 120410416455883) (lf 6778806339)) (node (node (lf 30239321546787) (lf 3309873) (lf 30239321546787) (lf 30239321546787)) (node (lf 1548349) (lf 1917034) (lf 1548349) (lf 1548349)) (lf 12396644407632502292552) (lf 67627415085163)))) (node (node (node (node (lf 145140367032329) (lf 62129722712165) (lf 145140367032329) (lf 145140367032329)) (node (lf 127005875364007) (lf 3277117) (lf 127005875364007) (lf 127005875364007)) (lf 106115557187765) (lf 6107619411)) (node (node (lf 100615582834835) (lf 1657386792662171728) (lf 100615582834835) (lf 100615582834835)) (node (lf 7315267629) (lf 3375461) (lf 7315267629) (lf 7315267629)) (lf 106115557105825) (lf 123709622395033)) (node (node (lf 1946378261) (lf 8255135803) (lf 1946378261) (lf 1946378261)) (node (lf 3959873587) (lf 136349643374616) (lf 3959873587) (lf 3959873587)) (lf 127007486173379) (lf 123710025195735)) (node (node (lf 864779649745649816) (lf 3490067) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 94298575369917379513745432) (lf 123158724870216) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 7315497029) (lf 128108474179749))) (node (node (node (lf 1433759) (lf 110016824881924623630434348) (lf 1433759) (lf 1433759)) (node (lf 128104447402149) (lf 3178821) (lf 128104447402149) (lf 128104447402149)) (lf 9298023808194401697948) (lf 1531272257321074708)) (node (node (lf 84628054252196339615170568) (lf 132507057856689) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3288719403) (lf 3162479) (lf 3288719403) (lf 3288719403)) (lf 6644342851) (lf 104576584825607806998102042)) (node (node (lf 12684861589) (lf 16980484317) (lf 12684861589) (lf 12684861589)) (node (lf 33538661720085) (lf 100067638165556) (lf 33538661720085) (lf 33538661720085)) (lf 12101460473106039078920) (lf 12986944728738600452128)) (node (node (lf 93469629776035) (lf 3277083) (lf 93469629776035) (lf 93469629776035)) (node (lf 136901614280857) (lf 1753174) (lf 136901614280857) (lf 136901614280857)) (lf 6376005711) (lf 127558852591782))) (node (node (node (lf 84672462880915) (lf 9298240007368016167084) (lf 84672462880915) (lf 84672462880915)) (node (lf 8560081976655523119240) (lf 3342667) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691405495) (lf 122060287959190)) (node (node (lf 119307817394313) (lf 1007667) (lf 119307817394313) (lf 119307817394313)) (node (lf 16040452267) (lf 3375481) (lf 16040452267) (lf 16040452267)) (lf 6778593349) (lf 68725718605901)) (node (node (lf 10805829787) (lf 1157561459784024256) (lf 10805829787) (lf 10805829787)) (node (lf 11437233557518980268054) (lf 117659958689846) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 8560226109437932765320) (lf 141302345474209)) (node (node (lf 99517413499043) (lf 3211559) (lf 99517413499043) (lf 99517413499043)) (node (lf 94905178115550791936065562) (lf 131956697071716) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 14966972615) (lf 136904835899561))) (node (node (node (lf 98966516703378) (lf 132507192090831) (lf 98966516703378) (lf 98966516703378)) (node (lf 102815948431523) (lf 3490135) (lf 102815948431523) (lf 102815948431523)) (lf 35738221944865) (lf 8120967257)) (node (node (lf 10404369013426501156891) (lf 206716306915384) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106114751783085) (lf 3473789) (lf 106114751783085) (lf 106114751783085)) (lf 56630151028807) (lf 139103322218653)) (node (node (lf 35736342732825) (lf 3178761) (lf 35736342732825) (lf 35736342732825)) (node (lf 35737953558569) (lf 128655343566906) (lf 35737953558569) (lf 35737953558569)) (lf 129207314784459) (lf 6913024035)) (node (node (lf 56628540153895) (lf 3391797) (lf 56628540153895) (lf 56628540153895)) (node (lf 68723839311931) (lf 138555109113976) (lf 68723839311931) (lf 68723839311931)) (lf 123709085573321) (lf 109412288176133265261609034)))) (node (node (node (node (lf 13423149193) (lf 59930565189709) (lf 13423149193) (lf 13423149193)) (node (lf 1035927981531652258) (lf 3277119) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 103916399665325) (lf 6107586579)) (node (node (lf 118209782161559) (lf 132507192107241) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879686315) (lf 3506533) (lf 11879686315) (lf 11879686315)) (lf 141300197695649) (lf 1008925627905540248)) (node (node (lf 6241394717) (lf 68727732019261) (lf 6241394717) (lf 6241394717)) (node (lf 3959840787) (lf 100066832859176) (lf 3959840787) (lf 3959840787)) (lf 1035941177416278210) (lf 123710025162911)) (node (node (lf 1335331) (lf 3277077) (lf 1335331) (lf 1335331)) (node (lf 136901614297269) (lf 131954818023496) (lf 136901614297269) (lf 136901614297269)) (lf 14832738507) (lf 61029808136231))) (node (node (node (lf 1204243) (lf 132507057873069) (lf 1204243) (lf 1204243)) (node (lf 128105521160359) (lf 3211591) (lf 128105521160359) (lf 128105521160359)) (lf 1564735) (lf 52232641372183)) (node (node (lf 84122774184073) (lf 141303419314385) (lf 84122774184073) (lf 84122774184073)) (node (lf 3154468903) (lf 3375473) (lf 3154468903) (lf 3154468903)) (lf 97322144410151951708749891) (lf 122610245001371)) (node (node (lf 1302559) (lf 141304224751841) (lf 1302559) (lf 1302559)) (node (lf 11363464594523139899412) (lf 117659824472116) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 119311039013063) (lf 141302345490653)) (node (node (lf 29140078338083) (lf 3211553) (lf 29140078338083) (lf 29140078338083)) (node (lf 136901614182553) (lf 136354072559706) (lf 136901614182553) (lf 136901614182553)) (lf 7449731147) (lf 128108608659657))) (node (node (node (lf 1946329107) (lf 1957999) (lf 1946329107) (lf 1946329107)) (node (lf 1400875) (lf 3244369) (lf 1400875) (lf 1400875)) (lf 106115691372703) (lf 1777753)) (node (node (lf 7969822186296669536392) (lf 1666398938913718322) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8781505959783715651750) (lf 3473785) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 125907571876035) (lf 6510321693)) (node (node (lf 10671579287) (lf 3219847) (lf 10671579287) (lf 10671579287)) (node (lf 101717107859607) (lf 128655075131446) (lf 101717107859607) (lf 101717107859607)) (lf 1663051) (lf 9445746397716005191888)) (node (node (lf 125906229469349) (lf 3457321) (lf 125906229469349) (lf 125906229469349)) (node (lf 103916399583387) (lf 128658296356966) (lf 103916399583387) (lf 103916399583387)) (lf 1712209) (lf 132506789159081))) (node (node (node (lf 47830433718291) (lf 131407411994831) (lf 47830433718291) (lf 47830433718291)) (node (lf 129204361715875) (lf 3490139) (lf 129204361715875) (lf 129204361715875)) (lf 11806208974138999439392) (lf 8120901657)) (node (node (lf 102814874558611) (lf 17249018041) (lf 102814874558611) (lf 102814874558611)) (node (lf 132504104607919) (lf 92369177608216) (lf 132504104607919) (lf 132504104607919)) (lf 56630687883331) (lf 1135030266232406172)) (node (node (lf 10625612834976808796184) (lf 3195149) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 66524279136297) (lf 1523770) (lf 66524279136297) (lf 66524279136297)) (lf 129207314768067) (lf 59930162520133)) (node (node (lf 56628540203047) (lf 3522869) (lf 56628540203047) (lf 56628540203047)) (lf 68723570860077) (lf 132505178579145) (lf 109412288167125515646877738))))))
set_option maxRecDepth 524288 in
private def p2446676 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x377e10a87b69bbb160c3644a2b99960d024b9c9731455376e2c186c69bb3183c36e86351baf343c4954dd5862e0d5260dcc1b1535374e2f688969ba317b444e4dcf89f21e926e6c3990959372e26a87869b9318644ad4dc7810a371622083549b8707dc3d24dc18dbe36fe3098615187936f661a8354903f1db440f84d90f0d36ee486881d124d36e63b68db7902e1e1a295c6470a5602da6dac00713ae2576574895c9b6705ec4c5c98b006936c614c829308fd200618783548b1b20043fc858d0acd36be0ba844908f936b6031833a99cb019c6724dab954625d456b88f09b530fc423d4da7870e0c441f883389b4b083c1b5497d92fa00926c8c407070e36444944c1d983a2b6a6d1c60f1b43019c31a4d9f89ae1e1a6cec4d71aa21e1a6cdc38d11e9366618a895a9b2f019c622ccbd0f0d256e4ad8c449b2b13e43204d9395c232fc31a4d9195ea25b64b68adb11e9363e492896b92d62bc26c6c4071251362e033833a9b131e1c6c3cc1d1535361626b8787153a18ca6c1c26104d21acc35780e901e215862b2856118793606658878894a32b9c5284437898616742754435886e009c21a4d7f87de12b2689c6011a2535f61d08d7b841e096a662c431198935e610987b69aef21f410987b29aeb0e841b14d7383261bdc3b14d3d8a3634f26b8c5ad005a1bdc42d4d6f8b5213926b5c5191ad61ec432e887d10f635b6053803c9ad7003428c8d698f621edc43e82189acf359c5cb868b1725359e3478695175135962d484ea9ac721f44674d618712004405d4d5f8d921b0432e80550de604326aec6570a7e19726adc15902ca12a262bc6f318ad35662ea85c9119d355e1dc819501c1355634b87669a4b14443d84c8190fa32024ffc9ff1a4a23ca6a9c3070949354663a88f09a9f096c16887b29a9b234416888c692d725ac6a5cad911e135260e98d47840a09626a2c20706cd350e67988f0949b2b1c5264d418e3a34fe287865a9a7b21ec3d84d3b8e061cd269cccb315b134de0f587b29a6b32cc31d4d3392ea29bc3204a7395ba29ca698cc590c8134be57e8a6e9a5b323c54b4d2b931e2aec50f4d298ee6349e27c87a099ab0eb466a4d2592e62b8a542cae715092a2e1d683070945264e5458969806a25a44c94d2387fa0f52690c6170e061aca68fc10b0d913406680863a94cb29945798a8e9a3b237431b4d1b861e0cf268cc10b07d92136426802c93c325cc4f049dd95ba277268bcd111251345642888d09a2721344684cf790a233da688cc1b13f1343e60d8a669a1b1dac3d04d0b8ed61e92684c45706c9341e10787b29a0b144c3d84d0385b200f2680ca670e7633fe4b68a9092e329ac494897115f133f64fb8a26942b285420949f795e627da67dc6890cad33e638b865695332bcc54c4cf790a600b2512cae1135f2a544d74a0194022bf45124cf591e633ce4b68ada93672b9c4d94cf195b62b745144cef82d211aa676c41d07cd33ae4138c8a99d30c1c2554ce795be2aa43d14ce58c1e18da4efc3f7125125be4b789de99c7237c4fa8afd15913386390857d0d91337e4948cdd95b2336e5798af099b30e641b24c97992e08aa66bc7230cb9328e6518a0099ab0c1c2564cd399960ce2668c57f0d91333e4b989fe999b0eec183825a999333245324ccb93ee33264b58cc795b223d2662c42f0059330e56c8af313ee0cf2660c637197f25c45354cbd8c6e2a7654e8ac714d132ee19e8cb994d632de54a89fc996b2924659caf314c932c663089fa995f137c0074cad8f4232ae6478ad6995331d447b4ca795b62b745614ca58d9e24a227bc4f70f41328e4ba8ad711e9276656a89d8941b25d45064c97992e277a527c971149d328628086410b8a1e8264fc5130f6d32764c68a4195aa290264dc77311bd326630b870d0a02190264bc96f192b2b7c47b4c7398e627da4f2c9b715762792649c31107fa0ce2648c30f06e207dc19e87a513ea323e57e8aa2991b135c3c54c8b8ed61e22644c42b085200b2643c5d918f532161418812990708243e587b6990321ec01e4c7f90ea204a63ec76d103a1fda63dc2dd007931e62d086c698ef09cc1f44c75953231ce5798ad898e302340458c6e940f0d4c3d18a0715532b1c5544c6f83fa07fc610cc21000d31b602c863498d70f9c634c1690d89319e08586c498cb116c1f34c6395be1e1c630c96f1539317e042835498bb07dc1a94c5998b229ba62dc96b13ee0cea4afc95f00c225740034c5992ea298a61dc007039630ea62bc6f1005931562138c2e98a7109c212802c98a3203440982b10b4200b2627c6910cb1313616c81b69317262c625c02512ff257c4bf4c4990c21e8a623c95b00c231164ac8006988715fc4084c4180c230fe0348c3d800e30ee012895915ce25f261cc00714b62b9c4ac4c3786a630d656b8c3395fa2802618c7a5178d30be4248847005930b620b83e69857209c614c407124d309e2898654984b1424611c579098d308601a895d15d2262a60fc98b006930764928c1b92da2bd260ccac915fa2b5a60bc4c3101530561d380e09827027c32c4c11841e1eda607c37b11e930361c38b5298172d4c604c391163d301e6038ba90d022e4a603c66b0cde2e5a602cc0316a60e1c59b4c0386ea0dec59d4c01975619ac5e24bfd97fa2ffe33b866517512ff65d986611799) (ReplayFast.packedGroup 6 0x261e54a898694632a5453f4a2f952a29da25fcac7097d0b2656382c8835f2b1c0d7491995ca24624f9caed123127c6575891891bf2b4c46f49e995a2237a4e4cacd11bd271e56488de938b2b3c46f45c794b2171a25fca33097d26ee51884be937328d425f4999945e12fa190c9f30641265e4f88320859327a416441af939206ba4cac9c7035d26464e281ae82ab26ec0aa41279372049a027c995009d263e4cc804e930f265c0274035932200d24c1c98f006900964c3802493032604012496793060092003c967000d25964b2800692c7258c003496192c2001a6c1c9151b05192633786489a5b1dac6964f43871a381274ac76b1d2934a64308d289dc30efc7704ed7877e3b5a749c3a31d2535ce4a28d7298fb243463e4edd85423b7273dc59d1cf525663b587750eee001c0e7895915ce272a7a0c6731bed3cfe46d8319039a1e2279ec29f06193cee0be838508f53ce609d86ff1e6f00ac21e4f3580320382799c57d10213cc62fa85549e5f146c3dc4c9b8eca1d7c0ca86a295972bcc5658c9a9e5b064c2564f2b831e12b2794c5db0b9a233a793c8c90b9e2342792c57d10fe202a791c0190ab53c861b98c5e955f2b1c5574f1f8a261a242a94af195e223d278ec01901c53c6e40386c693f32b744fc4aab95e62aaa78cc129094d2bc65788ad89e2f055c1f34f1582c60f9a789c6010ec93c4641e883f00593c3e13d83e49313262401a4f0d82da1cea785c6e31e13103c4944f07858e0b141a9406380c6103c19d4f0582460cea781c03d1e033be41f34985804a2a244c24eff8c2e190277ec8d90f0d3bee09c87609df304140074ef7921a3bd640c89268eb31d644684ef39192169c4674ef182ba12aa777ccdb14e13bb60c984a89a5734ac01a495d92ba001a775c5e511353ba6177897f804a25fc4f64a3995aa28e2773c2bb05720d4a772c28107c93b8e1f783e49dc31f8434d890a9dbf014c09580769dbb06cc0f34edb8032036276cc1b507c93b5e00c869b01c13b5648786cf12492bc65798af1124d3b4e12d81b103ce0ab415083e49da31d2c2514ecf83fa1ddc3d14ecd90ce21a401a8d2b08a13b2e3f0868f12153b2614183e49d8f142c32c4ec582ae04a40cc4ec3831a04240b54ec182520f9a75bceb70f413afe26485df0aa92afe4138eb295472afc5514ebd8956129409981989d7715ec2634eb982ce00f275bc8d90c8d3ad64a68603119d3ace44c89271d63336c5604eaf80f60da242bc3ed07ca04b4628484d909e213242ac8550056215a756c9eb147b2b9c51e4eab841e0d8a754c21506d5119e014802710b11196233803708c9192627c88f11bf21922753caf515221b8c494811d0e693a9604286710c8d3a8e28e85cb0bb2232a750c463190d3a7e46b8cd28def31cc19c46f58dea1bdc0164249849609242ae4e9d8e121ce424ac5b50c81121e24a848706c510ce014802b08653a6e0b484689d3317b44308819112d3a5e3308dee9d2b23cc65587a49d27117c04d83649d232ddc1fb8b8a9d1f169c3024d858ed63612746c3771d170c5c744c44106a53a1e56588de9d0b135c5ca4a0783ee281a741c6750c2237ca740c311061e2d4273ec1c91cfa386273fc1650cb92f7e3b5876d17bd262657389889cfb32c419c4e7b8986160a696c7a11a5a1e1a6ffc8df1bfe190255bcae7156d39ce2778e729cf300d4047898f157626a273bc311067139d63198a9d0f1539ce03d8646996b135c2988cb50c6539c657a892a9cdf243440e89249cdb0bb444e4e6b904e135c734c9251a1e18ca533cadd14cd399e469892495372b7454d49ad95ba26b2732c30f1b1a0dbc7324a4b95ba292a732caf5140a0d52504ca2d1411377600580551bb9398e005851901521972730c76b104e367a72fc4d70c7539761dc84a29cb701541f34e59887e11f272bc17d0e75395627c8e538c821e84728caa914e9382e3348e0a9c9f08243d94e4d8d0e23e2725c4ef0c812b165638ac49c9317b42984e478cf632de4788d390c6529ae5358cb70675391640b8e409c871f444684e418eda1e221a8c3510f4d38fe1aa8c7106a526364c680349c7b13e43234cad995a23c271dc96b1c712a4e54a8a929c73243440c89249c6f002c0858ddc9c6b33744964e33904e1e1a718ca8d0e6938be48883fd1251277e48889de9c5b23544944a8d9a5e2a32715c1b5050d38a647988271839389e3b58dc29c4b24a40e48afb199e0ce255fcafd157d388e444880a9c4330744794cf599ea2bd270fc8610ee61e8270ec68115b617b434087329c370c3c19c4ded89de37b26fdc6851bf538660e48c8a9c2f20543c34c9d993a00d256dcadb11e1385633b88f09c2719e40be87349c23019c19e4e0f83ee1e8a706c6751c1717b43994a0595ba2812553cadd154d38260e48339196232324bac8df159225d44fa8a97067a18bc3c54e07813e0e8c0704e058cfe019c701cd9311ed380604f80e09bff29c45798aca9bfb183c27c84d70c8231643194dfb872633fe0be88f50e6a2b6e67f8ada9a6334c46f34df99a5e2b5a6fbc0850c8929be042897514de19126f5cdeb067537d617688989be7135c3194df187de0ce26f7c60f0c6537b642f87a09bd734bc4fa4de987520d9a6a8cd511919379e30786349bcb35443c44de398ea1e2260cc8df183223da6f0c2150f71)) (q (ReplayFast.packedGroup 6 0x2edc330860f1d2e379c81a89c9096e01a422983d507a606b44b089b501ea1c2c0a0873488a719842298153028a1cd2229c6611bce01a474b84b7206a183c188845305820f5c07a89b51366269c4b089bd011e1dc40bf86470a521cea229c4531442270c01a817f1d39410636e8e2f15ea33cc4fc8fed159e2fe481fc8e317b940f64c289e704d940ee030833ea07301a419f50378d263ef281ac61500c218d2819caa9138940c63b58e08a05f170c3205007a00e2d3a816c76d168d40ae03280baa05319dc4c48c1f1f9a407c701863309b213444be805f12b9409e3e28d04a04b144c3dc50238ee21dbc4ae500797a2401c5fd50219f9a368480fc6130c2a257280ec9fd135e32fc4fd8a4d18c2019c33c801109ae3ff46b087310a6d406e0da8284a0330ef43498e93013e195c1b28721202b117401e50078622401c59a9015163619e41c480672032333c5718d9b2021406619e81c91fa1405680a9010a02f00541155015966a0e2c33b88f515b227dc80a8b91159a3f4280acb35071619dc47a8ad913ee3eb47f08ae115262b7c4b78a9915ae02c448a88d30622239c5ee81c913fe1e24646878b067a0fbc1e784d90c621344030897d004a26044ad8ab512f6264441b801503de08bc5b382e1112a0e8c39d816d09593cee1f88f3aa027183c5db5007966a401c808c8e117f1403e5c8844116cd40365358de6a017271c54b8788a01331843c45007871619dc47a8ad91f1e3f42802c09f2001400e390803ca0031a4428986589fff146c01e4ffd89ae18cc7fdc8d919193fe615e82c5044d3fc633b88f515b232cc7f84ff78c663fd625b8a349fe7262460f897d1f9a136431d4ff19312263460f897d1f9a13347f789609f1f27dc54c8677062207247e48f8e9fdf18540308e02899b184c26686329fdb19dc47a4feb89ae1e324f2c0f513ca09b27f4c6130ef2272279dc0671e7633f419d4fe784f220327f2c60f0c893f8e1f8817508f53f8618883fb1fbf01a419d4fdd82ba12a27edc0110a6d27fe0e489ff1ced3f660e4878c9faf23845fd4fd58ba639ea7e9c8750f613f464738bdc9f9f130432e4fcd8dbe1b6c6254fcb87163eb61888fac9f930cf4314c8d90c521e2a7e3c1bb038a36fa65dc067197636827e2c6130c2a256a7e1c6db1f693f0604f80dc9b4319e46d04fbf906e009455a4fbd813e195a7ddc61d14693ee60bf873a9f6f07d40f88c209f6b179c3994fb383721e6a7d8c2ed08f13ebe04f83649f5b0fe40e283389f5728f451b461f8c3e18740778c209f53239c5fd4d339a662b5a7d3c6610cc62e5a7d2c5d90a393e8e3de87b09f4301ec1b24f9f81e230f27caca330d663e7c3574a8985da2a22003c4db000e28ea294c4bb0b6a18d431980610a52163c7ca4f9f8c8219147cd8149146a03cc1898f9d92c226d27cdc76b0ee229127ccc91717853e5e2188c2e9f2b136c51b8a3d12b61ddc2824f9382fe3e464b389c094ab05fc2b48a55138129162dd8505000e29127c7c311196627dc51a833d1cee1dbc3b8806900c20fe44ad897d1f1b1b6c7c5c4d90c653e2630b86449f0f3e1c1c8838716393e1e591838b16752b361f88acc9f0b2f445db870317853e0e18b83529f0309d44074f7f8b9a175c2ad4f7d88820fdc23c4f7b8506215a7bcc5eb0bca262a7bbccdd1b753dd67ba8b1f072a2c0a7bac38106fe2bfa7b9c4c30d8d3dc61ca8011045d3dbe5e886cf17853db60ae81989ed70b5c16d81b69ed3084c3dc4f6785063c444064f659e22202a7b1c03b0ba6204c55d82849ec31f143d84f5f922224345bb4f5d8bae174c26340ad82ce02b27adc5d70a493d6605486589e9f3d3c7abcbef103a2f727aacbef17ea2f9c7a9c8610fed3d460b1810c9e9f2fbc7a58bdc9e9b2f7c40e87869e971db43c34dd99bb22fa440e8bd69c4f2f7459a8be71c4e2d9a7a4c5db11123d1e01b87269e8b229c459880a9e7f24445bf4f3d82ce02aa574cae91e7a1a043438b0c9e7b2e5c3428b0895d32f3458b868317412b765748adc9d0f059c0574dfd9bfa2c7c1bc8afe9bfb0e3c1bb8b029bb320644138bd499db2d6c5678b3695d32ba45d4867316192bf6052836495e7243c4888b6e95db0c2c1558aeb853e2032574c66b0d0a2c2a573c9111c5e24944138b4295cb1ecc3dc85450fd52b765e68bb30cda2c5a56ac3fd1222209c5678d11124d2b4e014810c95a3202c55d885c952b06cc54a4acf8392324a566c3110706072419c4ac988820ddc23c4ac78afe131a55dc80b054a204a54ac2a103c12a2618b844106ee07dc1a98a0108f129fe0e38c8a94fb0c3c79f4a7b8cc2376253bc6631bf9296622b8cec94470b2c79e402594460092003ca23000d274e51189d29343288c4d04035951200d24b2ca8912c9290e5448a4293872a244e149839576260a4b3cabb12cd258e55d896294ab2aec52a496195aa25824e7cad5139d269e56a89a6933b2b544ce497b95aa25ea4e6cae91399266e574899a92332b9c48c499795ce265a50dcae71435278e57389e293ab2b9c4ea49a395ce268a4e4cadd139128d65798e8693772bcc4dd499595e62652027caf3009d28ce5798a7c941f2bcc50749c795fa271a4cccafd1331264657e8990945b2bf453d4155945a05524c7ca2d131d284e5168a12936328b44d849b9952a26e2093ca95024d) (ReplayFast.packedGroup 6 0x457e7058a91151e29cc66d864111aa24928aed0350396070c8adc06922b313642688c3ca2af271c5774c598cc2183c6fb8c591b4145560ae819aa2a720cc204892ca2a3072c720514f947e1412728c845108600b253cc1f70eea0d5c045896094eb00a4013885a88e7191c72887a4845b07dc04284f900223a9453a8a7912de26c4504822d017211cc1ac514d8fb615728a5c4ff0a0230828a4ca0911bd451e30886cd1b414516036800ea287183c3339082a283183c333806714d618da89fc6030ab544f62608524a277180c3b45139810a2c6a89bc6671b45316e62d8a02a26b072459a513387ce0a8c1f65131861e1dac70c8e7d03ee2a5c2038c8f18661e8c1ab8353029e3b32544c3f7151144be44b8ca711e544b615f81a904d544ae176889aa253101c1c181c92239449e6fa912595322b02891c76d215e3912890c355220611244c4511f924e249420584090b22427a88eca9b13f2446e3c4911991b60ce288bc15d032d44568578786a2271b14364813b0b3e00b2888c7710626272261dc1c31875443e2068833124d44363b883131469442e1cf8362a2130ff43698cb9867632e431a510782be02a2882c153183d440e1aa82c306ad440610783a904b143fe02d90fd862a0cea87dc7d900321562624c773189143e60ca80e293ff0e2c4ff50f790ea1eca87acaf51c5d43ce3438671176543c62488d12a1df32c482850ed8c021da2875c1950746038a874c4a90eaa2342873c3050951439630886b2a1c72b6447950e1860a2332179c2f3044d437e33f80671b364376639833aa1b719947f250d983460a3c13650d7834e073a86ac66f11e1434e332860f21a31914867cdf911e93fa6030896092bf3fa43bd895ea19b06547e050cb95de28b435750c994262bea7e0c3a31f81431e65f89e8a18b0e146c550c381220d52860c5c90c0d42fe3ba8a34a17b14ec26084e6a1770fbc73b50b9898a174428e50b78ec61da42e68606a16b1dec4b04e4583923912859ccb90c6d42c638f871d007942be63089c4a15b2b1444b422b839208aa855c143030542a60ca868d1c0d429e21786f4a14b1844188806101e2261a851c9770029428637687170ec5427e2f79039804a29821fdc31107f640e2623c3111f5a3f8419e8c4712f9427626c88291fb1426e3688632a107019c31b506d8d12309a0f6c1ed169d414e7dc86e312fa1b8441689248dc71b8c2008928a077123c1b44fb987fe34de4178926948f0af4162822c93bb117c80a44538d223ef2174c77703e21e8a114c4c30b3a139a0f6c45307960c4459a81ed1e7e0ff45238bf920a60e0c1c48b9112922fd47dc8bdd0392209c4938af515ee2a6c4ee89f9158a38647ec8789067e2f9c3b7877109ae136481d806900c22e944bc89610f9200544c0908305d2217c69b8228a0a72cd45e88fb917ba2b3c6678afb0dba38ba7dccb35148e3e3e4718bf8948f2f441c5907083db2fec47081ec934f25ec4c04895948e14c20f6cbfb166a2f44188845317f20e2c836867715b22b7c56b8ae1134e414c54c89f712de2a4c7d48bdd039227fc7c78acd067a0f3c4698b9100ce018464687890f16250c2cb84d10c622fd44c0896712f625844e08015132208bc0f688951f72426639981470e7517ae2f58597112d425e3088632a12b1de44b044f189e24212849c17b02461cd2848c0410121423e3b58be6a08b0aec11641ad835a411281dc1c92076408a846c05901bd392e3078e4aa117336c5014d119a2238ba844c3891b15421e688833aa10b1864320508385d220bc44c5081897a15a2523cd2f148d3cee1c28f3aa0ff183c320507d8f92341283dca3f0a0512ee25d8504a0f31a3c6135077871236b47d68c4aa0eb13bc26350738ba2160a833d0670d8141c636e8fed20df3374717506d871623ca835c9e304d93e4639a8733028605fc2f58f90a0d30044299506782c61b1a832c17f13062702831c7390b221cd2830c2170f71417e1088362a0b70c4482d505d8f7e341282dc3fb1e0941660dd833c9b5b0c441fd8dac9e770c4479d505795be2aa43d3505584be2032829c38b11ea31cc7f049a78716269a7dccf791f71114e2298b4ea0830ffc493829107a5401e4198a7e9b0707dc61b88f28b67166c30244538796401c79f83fd0622114c59a8bc31ede38bc5778a0d20aa0f541e980e901e203bc2d94a5581661cd22d9c25f1ede38bc57c8a9315de28b457a8a6717862f4418883cb1e7e41043088a5506da0dc41c58383071227245b38bf917222c6c22e90530d5e360c2af85b317de197c330867512162edc5d2809f200a1f6c40986590bb2222282acb35087e29567b78e2f15f22a4c5778a2d15ea299c5e18bd106220f2c79f90410c220db41b8838b07060e244e48b6717f22c6c82986af0d6603a407880ef0b6619847d78bb68b6712f439a873302fe16cc4de8a550ef6256a52ac6330e6a1ccc2c78a54a0a71c0481b8f84808f052402380f4a0a31dac3c54a8192ce2a02827c6851b35413657c8a930e693ed63708fb4a097306c49350498082186c3225047938205fa822c7f304d9410e73b8fad203306ec61e4ccb8c36011c32249c3936e03d24d3cccb1f95114e3538311200e0ff41e58f3f17a22cd436e8e2f15ea2bbc57c8a6714e62834549904106e20e2c1c1838916ce2fe45c88b1b2032))) (q (q (ReplayFast.packedGroup 6 0x19bc6d58d28a5af042c1f54d4b9966352a96ac81d0f114b4e4ce806aa07340e42f84d89904e362272ac66f1ca939a640c8e68a5a3042c36352cf9d321b745608cdb1c714b362f684d7112e44943c352cb9a5e36526c3c6dd0cea135c6c2878711aa361a964c3711cf94b1e54c8a70a58b31d46cf50599db208624b1c31320b10c864b18320a587038c0708051015d4b0640a88caa57f156c89e855ca57b210c270880b0bb2131a95dc457257604ac61652bb91d6009c22b8399068e0d8c1f283e7036a04a40f1823109454ae61fb8b50a56f0c1c464528b8f824a2a95ac8170fed4ace56b8c3311ae0d5c045808506a6053c4698adf155225bc3d184f91e0e452c4c481bd12ee405a6f9c8d50cf637ca941c90d19b632cc46a86dd0c6640d4034928312594ac61b3920906c94abe0058074a55b0a0c40852ab883e108401652a992d22af2626c803055e313442b52a7924a24a4416840112f94a9600d8556a5470b742368039110d4a8617688f3194e226294fc8171b3d4a7639181070d894a6e2d6813b00594a66094810ea52f1f1428986890f62195443e90b0a52b184433d8c18a5272a6c4fc91190f154a463e3928f841a1eca6e5c8311b9517867da87330e6a178408e898aa51b250c18388d0a5171f1c42e51f38cf647ca944c603129a1da2943c50d001d4a168fc831912c124764fb8cdb19660e1c6c6840724ce40d446b890d1d3e24747ef9283853630ec2cb9281804a2ad441a527f91e631d46dc527d861e0dbc1a9527b82f61b7c39a527985d6262a922c1cb248942162589084a4ef019c0be9255247e02ec810927592f2005a51bca3709b549ce09d812f07d144c61b89130a2bb45746f350ada15a2b7a938d1ab11e149be096810ca4db0a84142526b826212a2934c13503311bde1ba830f0dee23ca882c5b72209499e203892c987713642688c3a9373328427f856b13713ede3b5925d24b649847db52658c061f142ab52638c8e1704322525b991629fc92d4fb79f6e307c1138297189549860fa8ff90f45497e0418645028e02d292ec1c724b706f461e52598c1e18dc0e4925509a20cf41a088db062a46643c48961053a260292bc3a108ae3aaa92ac1c306260cf2929c8f71a7334e431b525180ce32f2927c0a706c949363ee890aa4971d242aa4d119a22324a8c2c881230947de0088fdb23ee14ca924c927248f234c3c45245a21e103474f524382be02aa451c8a30ec949063e38d06997b135c65e90b2a47f100c0e58340a47b13e430b87030c8148ee39186569e1b177c7864d2b9a56115291cc0830e1e3f9291bc2e7038e089a91ac4f909ae41a2919c603229948860089220a4630fc41888e7ca3c7086c16d91e2a45f129c25188c1129d42ce0e490b311b63232916c5df0aad48ae0f58258a45317ec463522782fa02d248ec8d5123a32da912c9770025488e4ad8013244313cc299521f8dba368c46e8da0a43b185c3818644a4371b746f751018f96440290cc775242f1ddc4b052158d82484e2ed880a861b0b3c186521180ce47aa907c3a3241b027c684520b813e1a3467c520985b2086a903c2db0435481666d8a26a4070e8c0ca84a2a403244449351ff921a24a28fdc2c323f547f60d581a1067147ee15c8478a3f30c6c30a8a34a3ef16d42f951f58e7616dc2f851f389ae367c46c8636a3e3243456551ef8cce37da8f6c6d3121e24a28f5c6110da618d26dacdb5040547a6201833923cf0a4c23c498f80c2263a8f2c28107d9478e169880ca3c30a0440951df85ba11aa8eec28707d5476e187836f089202341aa5019838a40627efc4051fbd33c647a8cf108f536a61b784411b5147662688960a3af101c86f4da3880e019c36e8679067627f44fc8cbf15ea18d446a8d8c8a57183c333806722820cec4fa89fd1a5e26bc2954a6b80ce199c5358da2a3ab209c4964e5f8cfa397a80ec0672039474e4a487db121542ce0e490b2a3a3421c49351cf84321eca8e6c2190f71472e4188fd90b2a24928e4c04301e534de2068d36a38f23d48e2cdf90c8d470e20991c192ce285a6a9c9431aa546fe33288f4a37b2b8c47a51bb8dca249287cc69921f139c64e48e70a3730dd483851b78b7e46d62598566a213184488451b3811a19128d8cc3306ad10464b38a17082146be08486c910120fb2884c067221146b647991ab938e2b5a673c1f706fe339c47951a9882e0f927f1c4451fc5469e1c690dea34b184431a51a39dce226a8d0c6651bcd467e23e811d08f146762c785911bdd466e8cc847b023e046c6f35199824a04846f351978d22195a8cac6111e85464e0e1901ea3230b947838898a31f0bec16f518d85c2177c44e50c1832a1d8c3b286972181462e1fe8af0a313082c22e8368a30f072c2018338a30b0a04406518399b645e449251818c4a28d28bfc7830c6d45f6318833ca2f721d48135179996628d43bf8632a2ef0cf43c2863aa2eb0e2c0e4876d0f122a5c5508c61138e333c56f833d0c4623da8b9c1c91bc7378c47951719f8a272c0e6516f8ede1dc44ad501d8392407419e50b389ae323419e88d9216545b63b7877118792b261768ac8a2d727a45178ea49bd7183c33380671bd637da514c1c905da447451484789c1b183c6ca8a8d1c1945a641d880aa2cf299439a516589ae072473a51638f9214728b0c5d50d91) (ReplayFast.packedGroup 6 0x4baa059c60f0cd618d439a9049023602cc0bf806b133626fa849c733212640e2a14c6dd1cdd509e3e485570aa61a6c00d5425985e2032a11c02d18ae15cc36048a39142228a9b5c3670f6e4dac3d94eb19d62225a78ac12f271528560b48f1493c30dc40fb876b03921e2c54b8aa1191e30cc4f08ccf26321e941a9835724c2089c19c833d0b86053c14a84710242262450a542185b60862942c8d72509507e3348d9494ab235c46a8bf916ce2c6c33b8fed15ae2b847018c33152629541aa541d97f6243c5e1541b91a6378aa0cc81110160b5c142541785aa0a12926c3bb12924932a0ac5d1098a1602a09c00d0af60a1aa08c577005a1bbc07e86c4a81f1f2c3d94c9f8f9a327aa06c0a506d5502e0ea8f6aa81300dc01d851d280f002c055538b82be4e2aa00c169280150163dd87b2a80719ec26b8530a803058436253ff82521d929fec10307d54fee13d880ca7f30b749fbc16900794fd63ef9366a7e718843c553f1929a4ada9f7c01904a54fb6434914aa7d7328471f53e9922e184451a53e783ee07f40e645e988120bac23c44d58bd2135429853e592fa26044c489cf14fa46429f1c1950ecd41ae571897315ae30cc56c8a0f19b624441fb831713be4bac7dc8f8307aa0f4c2cc8119103225f48fd81a920d5472635a86af029a47229f0c7df11a143461b1836b06da01ec86853df83d64c629eec76d18314f6e18284aca7b30c5c8d553d7998a24f29eac0a3001d4f4e0b28056a7a320542ef88c6a27b44f4126801aa79f0efc78e53cd8b9216ca9e5c60f0cc639aa9e4c095001d4f1e48088fb0ebd4f160f68b38a787059c0b48364a7830a7c18453bf8e92064c78888cca77b082c6ba404b809603ca9ddc68f261d4ee61048258a76f028c0838056a76b1a2c32a4d2d89ae34b29d9c2170f65463e0d8918f03d14ec615683e4a75f15fc2bb8103021600b4626800ea75b1c6401e53ab842606da9d4c7db0c061a548e9875f077a0eec00d93a7a29a156c2608d64a74b135c27c8d2ca747183c3318d84a7431f6c34a8552a73f23945a7539d96720c5c59b539b8b3e160a9ccc6610e061cca6e2c36f1b894e5e3079395a2ae24929c9cb7303922c82676cced163d4e4636486c1025e04329c7c0270dfd4e365bc882716e54e2e02a810c9c93135c33a8e48a7131dac3c35387813201dc071453d8a7a150c2d74c3f8c26070c61f5385a7021b24360812f2707169437f53818b92166c304537f886e1b24360812f0b521bfa9bec67902fa459c6d0537b84160d8a913c067070a489a0cec19b033a04c49bcc01901bd4dde1408856a6eb04dc21e48958cc2183c27c84d70bda22546ca53738a1e195262dcc5b18bd4dc6292936f8ab2156c2d184eaa6db20544058dd8a6d705946435369803209729b3c01904b54d9616d803ca6c7029c32b53459b462c2a941c6dd1249454619b92828a5323642945131904e44c2829c91120a540761c4901c845b19c41164cff872233fa6f5c30f1bd53d363f68f4c910b20848a84883825600b237dc8830076221237cc6f900521bea7cac6171f294a1646d9284a1bf19fc86f4a29870628a2734c90d1cd1462e488918a845b0ddc11650419222410267fc68519fd4af62b692bc9aa319ec6a852358cce48d2884c3112211475e1c991d6a2e70e2c8b94deb86e637aa95ac76d256948c61c192309b470e146d14fc38cce48e2371c9110dc53ee64888fb89f3719d47e14a458972291225ec4bd1f353d8e2ed8f62a53f24449a252918eda4a7a8c4c87d25210a461d09188835b0a440d6501b85a6406a987c5d1261d49b60d9926ca20f01548834d259a4a00f2921c05524854d865b288e116c538b633b86dd11f22b646598cdb1c5a18ca9afc6dd19754d763848640a0f7219c83d535b8dba3a5a9acc4071c370dbc70d535787de1bda6d9c1751b654d5665388f8a6a70e1c2038e9f1b194d4604f839d06cd4d3e34088f0a69b002c086496d8cee25b29a5c91107fa47429a4c06706e60cea9a3c5310e5a36529a2c3fd124d361e3b58d86a6870dc40e48fd9196239da8e0c1b303c510568e08414a683135c0dc863b267f01641a3533d8506203277eccb315323bf299dc20706c54ce600480769bab11046ea53378d0a23c299ac47b08fe0aec17853338726019497f88d51c054cc63f0855ca65f08043d24efd9dfa18ca996c30f06ad4cae26b93298dba3622924c4091b624922993c77103421e22954d2a910e54b863b692e0a64b165c8e1532383723792790c30f1e414c8605592b0a27b453489e855aa63f136465b531d8b32164c39d531b852a0bc298cc76b0f454c5e0f481b6a43f0e1490f5315872223ca989c82b12f94c4612e825b0362079a987c4c50a3d4c367e68978a617047c23d497f92fe0bc2984c407260f0c3c19d4eb789f23ada982c00902194c0e0a78644a603183c65b52ff88164bf6373892889a71b942698632a5f70dec1ac527985ca49e297cc82f05d6226297bc6af124a157c40a880aa5eb10244178af0a5e7019c1a052f187423aaa817c5c5205d4bbe4c98710a5db209c6c752eb92220fdc49352e9881211e2973c5b70b8a225a8bfd17f1c214b962bf86c098231f0460852e387124502970c8171bc9437e1c690df00ce347296fc29708f14b76092833aa5b70dac11f8364a5b323c463a878a9b57)) (q (ReplayFast.packedGroup 6 0x5524474954b969e2fe459a8bdd03924b62aa4c30912a62332892cbf9166a2f747ab9173169d3a665fd8bf517a22e945f78be71e9e449474c5131a2622fd24f0cbdb17ca2ccc5b28b4d061e2782a9ecbf517f644c659a8bdd17ce2d3c8988b6694ab2954471953caa8b2f8427c8b9eaa7b295400684c909d610dc27485a30a761f24aa2953c97bf2f7c5ea877317a5551638c8721255a5512aa3cbd10cc22edaaa2c8e117f654bea979541aa822edaaa1c90d17dd29563c98a54aa4f549c5f85541a6b62f42a93cbeb2a4e2f32a9fc6dd196d54f695686fb0bb954ee39087192a5b54b45fd553997fa23c2a9acad915323d3aa96cbfd2a59301e6038bf894ab003426484eb086e13a4014854d0a9e14ec52a552daa6a3d3a52ad2ad0072002421f86c10d8e1c8438c85db07c20f745fe952d14aa23a449e8077169e255c247848b08ae038ca924a5597f61f945fe8a5503722f745ef92d917f1295601c8a5511d954de36e8bc4aa6b318456f8e8791e22fe252ac701001210fc0db82072a1e3a1c52a552daa5a06c43dc55338eda4b62a96c701001210fc0db82152a1e3a1ca96893d11da2fec52ad52f17fa29541d780df00b218dc31d860f2a631b745d4552f94d231847a74a5597fa01d41a3836d17ea54c436e8a552a5e23643078d89175554c65e28bc924fe2f32a97ccb71cd22faaa96cbfd087e253c247848b11d203845a79525aa4a2a646598b1b19ca54ae5d58bb11b722ebaa94d5290cc2199c5865529975219e458555278dba39a2a92ca0315b223c45b18b171e422ecaa91cc29170b249436e8b8496972d2c59b8b49168e2d0c601927eaa43109c016551f8b461392a8ec103026e0faaa8dc723007954662d6880aaa2f00b42bb8f64aa2b203441e8f112a274aac9fe551182ca057c1f6550f85b211aaa86c15f00aa02baa85c8170eda4452527c4f90c1e14c452789e8a7c725349f15509a63232ac47955078cee19945e88717176d54161b688f2aa07112c2268c1eaa03077ca7fc3ad068d53f60b9873502a202e2a7dc1f510da1e8a179c1f105e553e64a681950d1a0ebca7c84ad19aa0bfc18290b10ec61d9c6aa8601003e00b409c80e2a9f30ebc3468195129a3224214860121da1d9c94d871f0e3a00f417f84ab20562332876c94d21d953de2d185a90ed153d64138de4a9e70beca78c45d095553ae18387c704b5183649e802b11c22fe45d288e717ba135c4748b4f17a219d414686cb0bbe181430685cf0b9a172c2e4880b17de53c45248ad90a6253cc47b94eb17cd53ce47b948709f20e345b38bb71636027c32e54f18eda53be26b8a991966207c61fcc8d206a18ec61f8632a9d724f41b688e117f253bc59a94eb17220e1ca7654ef91c22fe41c594ed91d22d3aa75c5a5060e1f1c2568f270eaa1812959cc57085e1bcc3768a5908ae042425284a90746066264ec1f715be2aa498c85c315ae30cc46b92b306ae0d4c7838503029e3272a74cdef0c6618445d354e789ba155ca72c59b098d538e0e993b89aab180c6aa54e18c2e1c0c3358640a9bf0c7c4e354dd8f621ee43e08218a6ab0e441769354a9b7076c1a354d992f2004aa6bc2d310254d5634093551ba13e7e3e087b281d303a47cf4fb187223ec2a49c5132925535621b8556a9a732cc31954d1812e0f22a67c1c90f1153367228817224d532e0b183ed142a0a8c14350c9a1920f521b4c3a306d1532600e8252a98f082c1b554c585f6094aa61c519001d530633f867b161152fe28d94bd88c252ee231803ca973029c22f836aa96f117c22e8ffea96b29044c054b38a321ee2a58c3a128fd52be22b83e6a95b083c1d087c729574dac97854a987e22dfa9fcc2cf119940ae2ed93f882ef05dc81554a780ba4972a52c88110fe00f2a51c8cf118e0aac18454a1939e2602a4fc57f283152761cd8eaaa93704cc0cb5499873651fa2b6c56d0bba168c263549787364dea512c395002223e451280b6992f0e540088c96a92b1ecc10b8d24a9271f343da54918b961472a47cb4f291b23ac5ee54118e365042a45c87929130bf4465548786ea23daa42c2cd0615520e1dd84a5094e0c0409a802ca9031f1c94651c58cca183c8e2943ca8ff083c1b3547d8d2e4d4404f8faf1d263504681547b8cfe366aa3cc6d30d6951de46088b3056551d636286c1020651ce2bb802c99fb11e467e8338a8e30eac1d4801aa8df1094787546da8da2c1c1bd8b02a8db0e4c1c08b52a22f1da488b875ea8d70a8c1445469959a1dac6714fa58f663e943db546780361552835c44120d5519613f803ca8c71dcc8d654618f721ecc3df851c917f22fc3b1545f88361064016545d8f7e3492a2dc45706c5516627c8dfea5bf0a7496f51e78532479aa2bc27707c951561f09416a8a721dc43c803ca8a3202c40882d7289f21dc01e4ca58d4e2bcc652544d979a1b345df544b853a1042a24d44917b623845ec544991ce238c5fb51ab8c1e46ac8df544787ca0f9c13d9445820600b2a21c1cb19160a7419c54418f8a21ec28887b49c030e9c700543f870e23caa1ec66511e138f63378e3ca5ab1db496a543b855a079aa1cc253193e0072a1bc3a71f5d50d61c290fea86719ec47840ad8ca602b2a18cc8f1866370c46d8356a0d70dec835542f8ec61d9c2d28606a0d741ac479542d85620abc1a3542ba40a) (ReplayFast.packedGroup 6 0x23a43a1957514aa250c46089412bb612bc01e86c70e420f841ee8103169e192426e87df005a0794159464997fa132427685872b8a2ff45c88bf9176e2f9c5d283872af21922ae2c7c72b7b2f745f7876d2a955676ace893caa9b1d0c24584372aea56c452a84c92b8a5534ad495df007a1c642ed91cd2b7a56328e6c7cb2399577eae2958b0992115cad7c8e52b5d577633a8ba8abb710dcae6c6c72aaf042c007554d89161d0cae284372aea56d426487db0fba1f0c276801f007a00ac36386c10e42176c47d88cd0612123422b88e52a9a543476f80d92aad571621b95750992571436055a9886e1b026dec1f718911d0e24584372aea56c452a843f099200ec16e82d908b20b5416784610d8e1b0408583dd0206003c257874311d224f44708b4f0f723034aad87012b6213244a087271b7a01ec32c865f0a9a13b42c38bf92af32f7c4798ad915c22a645498dfd97ba2fbc5e88b9125b2221493d81c312fa3f144ad80412acd30366068b6306de2e32606cc03181936f65e88bf916ce38541878dbc8e8756d4ad884c90e86137401682b3037237f4ae6959e9bfb1f6c3e287df2af51d0e3a18dfd0f7234a65f78bf52b6e2edc5f38ba5152e323c6944dfd8e2e1ee4ac64743919a23ec4a987170e861d2ca86955906da37f43e38bdf17f256a406e80592af155fe33d8b92aaf32f745fd8bb71eae541c3078c449bfb0db400f92c31bfa56a45c65559aaf256da245c4372aea56d4264957f2ab211a401e86c10e42176caed88e12bad120624584811279576e4a195d5090624f2aacc4372aea1324aac8ad3007a1b0438c953b0fc25766472956aab9f2f745f78ba517f62fd45e8876d26555716a9d803caaff56d4ad8843714aa00ec01b82dd05b20b3c36386c115a615342a7957f2b9e1174aea95d90e4e2384ae255d9928a24f42428768ab8b1ee43f295c511d224f4a1d848104a55716245848f2b8957564a188ccab9f55fc4708037086e2954363957f0d821194569854d059e0b7401d95b52b621324ae795d52baf2edc5fc95d118ea50f2aeac71712ae196449e812d2715574e5bf891517dd57465ee8bef1b722fd2ae7d571119a1f7c4a087270cb20d749c58027025a078c1a3956aab8f24f44748433025a4d34275557f806e10dc3638ad30d821324ae3957f08ba572cae6c7c92b79572e26495c8aab72fe4aad8b4eaae3014cab855c997f62fe4a83953511e155fe21b86c7006e2b4c16782d905ba1324abf8abf8f921f8455f557f88ca10dc3638ad30a9e1534ada95b109921ee43f2957f11d9549e5fe8bf71766183ca9355c7806e2b4c2a7854d059e0b7401d95b52b62132446687df0fb6565c22e95812a9a123c39395c58cb2570602a95c1220d570e02a80ab2b8355c407155bf95ea2a6cadb55bd8fc256426dbcbdb17da36dc5f955bb9bb2249aadccc1b25d556365ee8ba517f62f9c7ab8d8717a155fe1cd8253037255fc32a958cab6f3d3c5fd4ad389d213b40058ad2ab6b152c2d184ecab67168c46655b18a76130427455af97f62f745a78bf517223d3c60d8c2aab5b2f745a78b67166a2f9c5c88f57061e0dc42038e7cab57075c15955a997f651b4abc8f4eab4f193428e55a585da2e1a55fcabf08ba5642aadcbdd17de2fd45b3837524fd4c5e6ec95a517b5295652a800d2ab64c5c3cb9599007a04240b486c31cf615dc14184e5101a1efc3e88888ab330b64acac27d036d4c5eaad8a55001a1324275843709d200ac95686c102d200f4681827d08c25654acc87e10fb656444749316ab4b2fb440b8bf2ab3305a401e846108b209f468192ad2b3223a40db81e90fbe567aad1d46d11e5568638b86c712ae0f7449e559fab362fe2acec3dd0d8d56669568bf92b321f7cacdcbdd17de2e445fa8b6706f649faaccd2ad2b2f2fe45fd95352b11565613e87c9036e564e0dc957f97ba2fbc5fc876d2afd564659a8bfb17ce2fbc5fa8b671e9e07dc54b8c8f1891563e5fd8bdd1eae3112ac6cbdf17f22f74abd92d90fbe2ff44a8875eab17550c5fd5589966a4c545c8555b8f26556aac3c2dd05aa2032ac2cb3517f22d3c1c58b3517ce2fe46c18b66aab7003427584370052556a55fd583166a2fec5ee8be716fe2fbc5c88bf505da21841fb8abeab073cfc5fd5581929a2332abfd50725b155f69758b90aaf72f7c5ee878b18c22b7c59a8b91262a2fe2abccc6115be55de4798bf8aab7556cabac16902c21b0aaadc0092ab555ce405902b0d8155c6095810caadf1f5cab5556d83da2df26e7cbb717ce373c5d2556b83da2dfaab4cbdb2ad22fca691c3111a4555a66dc8beca6870ff49a14a558f262952ab3cd3911e104c606f80e1026201daab2c7730f45558e3078bb0aac321843b98ce6aabf2d246728b14aabb183c5b64a5594aa00e421b8009001a13ac014955b821a1b1aaacc4370d8d555e5d28b3517de2fec5ee8bb717ce2d9c58d84f91e9a07dc042837d28622a5aaaacbdf2aa71e2c7a68b4703922cbaa96d2ad2a59553624584891199295652a800d2a9a55463ed87cf09d155363c9954caa7f2fe45fd953f17a1553e5fc8bfb17222d3c7c3840719e1553652a800d099213ac21b84e90056168c3e287df2a9944968928bfaaa9b4ab45ef803b0d8e1b041f087210e32176c5fe954d036e06e45fc92d917b955365ef821d08ae)))) (q (q (q (ReplayFast.packedGroup 6 0x3a049ce4493aba60d7426484e71aca56a4274854d0a961f143ef8bdf09d610dc01486c71ea24e2c0b1803f2cda25043b4893d2b8e124c1b2966aacdb139c27487df2ccd59ae5ee8b7f17f22f9c59a8b672a0e0c5c0fb837f11ee2b6456f8ad7153228d45548c330f16184c713931906a606f44ae85c32a0559a60b19570accf2dfcb32c8e903d9598e585866f1611572e10b836a89cf572c273566195fa596e01e905f001d59669c586c6ac6b2f3433c8b169807300c6068b36ac2b2f745f78bfb2b6e306c7374c9597f22d9cadb8b1b18c20e0464a55e18a9a152c3af44e79aca56a2114c22909ce557e2d486c09ec707245a64481aab224a47378e9086bb1e4c1ae43dd8e021b221aec35d2cb23d8c55f84c1098600341ee84810b52132427695b50fb61f843e486fb2abe009c47086ff2bc21184ac855e1807a56fe38c85dcaabf315c01681030276400cac854779a3e003a1eec79307b94c8616a82cf05654776aaf8bb0a00711848ee43dd86ba59641ee8f6389862044ac38c1707c21b240b48f6287bb12042d484ed0a9a56d41ee96590982130c1ae86cb09922afc99086ed28ee1bec801952b2b7e116401e87210bb956fe62b842508d60b5432a86bb07d5400e23090032a5551dea3b952b97fa37666ec952b260258345f58db917e155ee5fe95bca8ef58d432a532189020f7436584c92b7d0f76b2c84c306ba12041ee8c572642513e13d8810a6430f741ae848118ae109437986ed0b5213b43ef87c50a9e1534ada96590982130c00684c9157e4c8422c8931007a23a42ed81e50d920f84a275321884a51dcb2d846b001a002c231819b11d201dcaf083c9264151de16a82cf056606e45fc8bdf0e7f2f745e8867725b10f7624085a909da1f141ae965909861304ada87df0a9a132439f937f0d921bbc08483e107ba00b46218655289e06e4abd93e328ed54ee5db96212c0d51de5ef8bf917ba588496c544fa8ee0acc9fc88ab2c291cfeb2c95b5090216a4276854f0a9a13240b4873f2b0e513c60b473f82d2562ca9d873f007938ce5ee8bf51c662feab2fc7d30fbe139a55fc169157d56feac595beacbb115cac2cb67169e0c3cac2565ba00611ac0b281690cb5400e23190030ca9596624096578f263592b2ad58704f6594e40688110afa2222b28d2ad001d593e16a964d88b600f2b25c16500795926141800eac8f0f14256435d8f260d72b22cbf92c8758345db56418d72202c2ed8888ac7f0dfc6c1563d91d655aab1dcb35169e422458d537d97a22d3c5c8937d163558e65fc8ba517a238745fa56378dde00b2b1ac1690e42340c01e82dd0f7158ceaf48bf8ac63183c5da562f92522fea743caf519e63a1ab16caf519e658aeaf788f0980300e4600562997fa589e5fc81ed2aba32dab12c06f2c4706dc00756218cfe1994585561fabce2492b0ac5dd0079581e6648dee9ec7176c01e435d86ba1204b0f86b92c0e05a46b2800d1ec53cce13c8f330079564e0b281612ae52cee1fe83f7167555ce02b800eaab32dcc4ef8b86a7f30b749fc4c01807611b252ad31714aa32bc56c88f118021e1c6308af7124a2f3c3358bb4995f4c5c6574abf8072058473d86c894ab2f645fb8d8917e10d7624085a9099210dcad895b51aca13b4005854d0a9e295455f86c911c205a462b835d007a11a42ed87212bae24c618295d486bb1bb462b82dd05b20b3c3dc89310fca0b3c16a835d08ca3314ac982b286bb0b640b4803b0e4e0b3c32c835d2b26094a498c93111994c069808bd89bb32a7c6308cbf15be23c46f78bb2957f12042d484ed0a9e1534ada86cb0992560cb0f8169157e00f4b0a953a957f560c39f87db157d1cfe5fd82cf05ba00ec0b48dd90e4e1cfc46695d69bb30b3c16e86cb0e2e1bfc09c81352ae62fe4aac8dd906da1f7c46680e312a611747ba561f890210dc6b2800b14aa1b22b0ec317235558563ed95bfab7e2feab06c60f0cca32daadfd3172ae756fc4924caf9532336c4928db694ab04bc0b0810c89031204ab995872c1a2954b0e81692c0632bcb0e84812bea5852b0ed60d09022954b0dd2e52c33319c007561786f623caab9c481086e55cab0ad02b1015584e3ed87c911115836b068a5509025004b088f639ec600f2b08c6c12c1f15f401e560dab0e1202b05cb7f169e23cc18890dcac132d6c1c08b0eac0f0b7440544818f261202ad0cc672b421b02b02c00f2c0700f42e992d0ac032fe44788ad9196655045fd55ff97f2553447955fd97f257ee5f78ba517ea2f9c6d58bb6a59f2fbc5fd8ba517ea2f9c9678bd0abf3197432a8693220d57de5bf8bfb169e579c94f55f58b3a130c27248c18cae230432a55f3a18e37baaf8cf8711e557b6af695ef974a198c5db55ed97de2e945fa8bb717ce13e4307877310c2394aaf5c6490cb157a6a8388f0abcf2fbc40c8bf4abcb0c441f883d4abc7101c71655e181b60d7407155df87e2469aae2cb7f17222d3c58d8bf90622475aad0c4c3001d56763e58e98aaf34e4c59c554d96ce0dd45a7552580a2003a460c0a50e8714540074649814a003a245c0550155120621b848b2a9a567447d848b086e5534360959d11d21d0caba843f099219244608457090225142478b4f0d8e3b7c01e87212a1a2ff4a9280dd0a9a1a72460c6c12b42575a324c48b086e5534360959d0e02) (ReplayFast.packedGroup 6 0x2a6c7a74b4baa1a2d2c60680db23ba2d8cb4c8bb2a3bb23cc56c8cb323ba437c589927f161d511636086c50b3a5112b8bc4932b425c367ea95ccabb7124c1ae970d1e4a4614aed82832e2b00f4b89c10907d9576e3c995db09255c4638d803cae1b1e4cb8687c509d15c3e2eb85db0f715c363c9849324360d7426484eb09d210dcad8802b0f9a4b4483386c103d2003cb8587210e32176c52a87b91bc23b6420e959eae175654109803cae1309dc0db57078f7a1f242745301846e0b7a7b1cf631665295652a9300ae0342544c64c9b929a326ab5fc4071de9549e14183eca437595c90d854d0f2613a290dc8e5243532be5ef9317195e1e1c6308a9915ee2b04a938b3317ca2fcc5f68b8f2bbb21846fa5527925a514636e8bd0995f2f7c98b8bd317b62f5c5958b8717aa54dc486886105da32bcaee521b8f2613ac01580292b6213a4249835d120e4b4447484c928a21f143e696bf129e003c95697012b2e105c1f2827d0616129425483af03312956ac58bfd2a4e2954478876d15b232cc90d5701807200dc084888707da06d43dc56bf8f2613a4a28849311d20d7448392d12e025c1c007841707ca5bf476c81b32d7e5652b83c7cd0992565ab80c493120e5bf4af0cf252a5b461401e54518f26124c47484e906ba241c96884c928a257843ef800f255a54b436090670e4200f413e9700ae0b3d3460d8dbaaa5b23a426492d12a5a003ab81c03d2b2a3dac16688ccadff00f41089594a6032ff45ed8bab2a6e4c02af0d4510f26124c474890725a213243f2800f255a074c5ef958b14aa1b0483387212df551463c984eb0056124c47484e906ba241c26496fd2dfe1f7ca2895e103c606ccb80c3e5082e565aaf0c4c909260d7448388e925a21e4c27596fd2dfe13a43ef95b528a200a4acb9289129a105c0ca95e107ca01d438c8347093a560416b888aadff124c48396fd0f2656c4ada92d10fca003c95681d30df656fcb7d56fd82121c6c36156fbab2a081401e5595ab2a00f2b7cc80b2d2a2222483c793086d124e24988e1120d5bdeb6a80aa9e8f00ec7a35659842e0d8a918cb35169e48c45c849078f26124c27487e12df255ac249879309d21f243ed84eb005210dc6b2835d0992241cb7b83a52cb1241e249879309d21f243ed854d09d600a421b95b51aca0d7426496f7120e5966b2c8364a6532f745fd8be717ea2f443b58f3f26515be64728492adef2f745bf8bfb17ce2fd45b3876b104e3cfc18b96af20264452711d695242a388a544cbfb16fe2f9c5fa8b3517222a245b34907920e0eac88b5343904e4d0a688c1c91a2143be0e490ef15995bd6746908b13bd5bce30786611ce948c64139230abbb2b0444c4fa79f4e57745c956f197e61b745e55697ad2e2f92249c79309255bbe6598deeaddb3cfc49456eb91e223cc574836d1806027c7de915501b95ba67178b4eadcf3cfcb724e8d83ee3a32b72c92916762ce46c68b68ad632cecb588b38adc7026c01e53478cee23c456b8d2f15be29345db90132c1a13e49a356af8e2e1b02b31cbf917de2f9c59a8ba516ce2edc3b9837f0cde13e4b5788f69187230c25550f3acc643cc3398b92a4372fb45d7921b17914b2e5f38ba52bde2edc80986372596298ab70c819113155865fa8bf917de2f9c59a956116cd5b7e02a800eadbb403c5bf56db97f22fbc5f388f10ee62b7c5548dceadb32df436e8b70adab059cb6a56d78f5a1972b6ac15f0d85415e5fc8be7174a2edc47884f920ad5b4e440803cada35b3c01e52158afa4852b67c2752d9b0bdc15956cba8ca588ab64d465036d484e2be9212ad8f2d3c1c38b909387139cb628b7f17ea2fec5b396770086270ab62d0dd169d5a2601c96890e461b12a64c3a1007a082c14882fb012e5322b61d6c10e365a2436256c18afa5afe38c86c0ac4720349b29622ad7b0f4cb5dc14b01e95ae6824806aad6f1dd4821429791360a5c44b56b5ac422ecc3338b16ad670f5c1ea82c104d959d64889674ad63101c5b449c392223ee4493892907ae0f4c2cc844d12ce270a78cc12d1e315abe56f8aa91b855ab6108836aad570c5c6ff526b826e49aab54c101001d5a9e0339566ad4b5a5401e56a3894a12a41dc8ec4ad4352840e6569faace048c65b55a5ab4a2caab4ec03d1ed2003ab4dc08b2295437686e88f2aa932fe4aa48ad72b4555266978bb716ce2c6c3078f408927124c6b284372a921b02b4ccdeb162d5a5e36e8bc6ad2b202c16b8810ad272d3c581c375071a2c0a719cbdd211e38cab48c2752d1e003aaa4cd6509d610dc014802b2a915a3e10281b6ad1b07440db568b86da12aab44c037111259b2b43c1891e395a16496892912224e32b3fc107001d295698b8a548927124cb3f5683ad0200f2b3fcd65099213ac27484372b6200a42a6967ead03082c1b1836b074e122ab3fc6c727161964aeb4c0d981a2d2a52acbfd2a4e29544788ad9153236dc3c39536a75b1c6c9d6567d8fbe13a2b3dd06728a159e60c69288acef2dfc5fd8b4f1e7e59d61fe83d6ace7519440644939aca124ab38c279102155263638f5100125062249c4932ce210dc833539da0ce15dc01b966d0d8a059c38d8057273a5522b36c0fd020e59b2b38d453086e202aa68c36b06c65344007566f84ea00f2b36d39d0059571e36096690d8d4e767f3800e89cf)) (q (ReplayFast.packedGroup 6 0x8a4261823f11c214ec360464f995e2d3229dc7970c9e08a4261854b047e0d74264853b2b22567c3e493288a774774261800b09922b4cada89070f921b1c484853a920f00dc4834ad389be1c5c3808e549213252c7a88ad3025224243b451ddab064eb46fe926f22161f84ae7510ba4de00348ee959f0f92086c885956aab3f560cae7556f8e42546a937c00d0fae1ef410d91dd221655ba6fec5db110d32be5d18b3317b62f3c80e8b188f2f1e5c6fe822909861b1c081864f0a9608fc1ae926f2b2232bc3f0959c995f1324ace84dd0f9200b465782731dc55676ac595ceab23137c967c7bd259d49be264879324de1f84ace526f8986419c01e85db0e421b1c0819155001a002c8ee8901120623941b2836300ee5bdc10d80e30f92007a3cbcdfd0452130c363810320ce193c2a5823f06ba49bc3cb958b11f6240c606945f09ba573aaa9c6dd16b149be264803d0bb649bc3f087d72b3949beac5800d23ba0e941b1879304361f24ae751dd8982003426491cd259e1f54ac84dfd8452130c8338719007a152c1ae823f0d8e040c3278dfd2b161c5c38084c923ba56ba597cb2f1e962d1a8eec4df1cab1ef4af64dfd8f2e252cac584c917f63d3c6308af72b760fbc4818c0c965f3d2c7ec8b2e981b0f9416584a48f2f1e5c2708b4ba8be554c0164ae985fe12a2569cf191ea1193e11f88e1047e1f3c3ed82290986152c32787c32b19193e11f88e1045208fc32784c30e361f6c3e7890795a61b1a45fc6630cce2c22327c2290e361c6401e823f128e130c3638103120e0d74b4a87c30f9e13245a5423f8452130c11f86c085170c1c1d084a2849f22fc3b0423f8452130c006800b06ba193cad486c720ce152c7a8926f004e04a449e828b0f2623a426490670d8e2b4c6068e5512ae08fc3e691dc847f132437d87e5047e093c01e453b96fe2fec29d83f7172129be5b38a6f163508fe17d84a3047e0b7a327c229098656a43c9854b098200341ae84c915d200ac26e864f0fc637f420e8bf90fd61f8cacf8eab06da531e4798fe995b22a64ae84e558e2e575a6fec3e5050e300e16982d70f71193e11484c32b521e4c474854b0992193c3e391dc95d308a426186c7020656a43c9854b20ce0d74264802d09da10941f28273007a1c84aeb87c50c9f08a426186c7020656a43c988e90a96419c257800b06ba13245ef96050b0e168c26e87e900ee2ba41f7841d1bfa00f472a872717f2300ca6394370c9e5bac56c8cb3169e437c58d4c0397be1c0460188f315b22b8454c8a9317de2f745a78b9117a21cfca838b6724f622140e1830f13023fa486e4e5585fa1c044a08717119a217c5fc8ba517ce2edc8098e549bfb1c8438c8bf9174a2f9c9a38bd095d308a4b0284dd0b0e00ac261854b0d8e040cad4879311d20394833800d06ba24f41f2828700762fe44a087271286002c03b87e91bfa4b6ca1b807b0c9e2ba4b758ae1135e2d3c5c88bd1244e2c6a5e4cb4717162f249138b129bfb25044a18bdf0e0212bc2648c0311e62b645708ae315322a4c5f78bdd169e2e445e8873f2a0e2d9c6fe927b110a070c187898112fa25847e2898eac0b08a426195a90f2623a42a584c9181a13b2aedc4071c115726042932cab670b3415955a98452130c2a584c90f265722ad0c4192aa709ccb66555191e23854a2bc67b172d4e763078d94a60309cc98082b29817302c1bd837f1645241e1658906a4370a7c1f24fd5807a3a662e685db119930363ef91dc96972d2c1f2490784e60b5cad9802c8a97419c90a96a4845308a44708229120e152c1f7970709921e4c29d49078a9608a4249921b06ba238448395a128ae5112483cfd520ce1324ac595512e1a3b641f2827d007a175c2ed87210e321ee448393171d322f7c3f08bfb181a2494a9b9553153e32fcaa049078faa4b3a2a5c4930a96241c63386c10d8a51d408482ad0afa5b2c007490786ba124cb8d89072b99152e249835d1d9258641ae84931d925c5cae642298452124c1ae95a92c0a08a490a95db0a960d7424997192b51152e1ae8493045256a4b8d965f2cf60d7424982292b525c6c3c995db0fd2152c9ce571ba55a1afca93539dad32167462996990d7e0fb413d8281101200b420d8137001e4e74b01565facbe1674ae6567bab5208a4249835d2cf559f6b4c86bf2a4e0fb413d8281005a04dc007967d2c055c66b8b96f8acf759ecb8bc6bf07cd5816b4c859d0d7e549cb4c86bf07da581413d8167001e00b409b8056ac0b5a6435f83ed05025812b4cc6c707be2042b3ec16700ad56a6114849306ba1b0436294750afa09ec1f2827b0212319c156962284973dac01e422984961e4cb3e82290f26486c26491dd97f2541cade4b4b87de14ee5ee8bef2e0a2fea114c24b2bb6124cb8b879317be486c1ae8229288a1f7c13b83e5084a4492125c79309265c5c90d835d099256a47ea906704960f9476c8edd2b2a093e39095d68497124c1ae921b2bb61e4cb8b95a91faa1b1c08180090fc6419c8ee8077083a0f7c1f787010a76153c2a686fb0fca1324127819b2d322d2c3908659007a441c1028f1d049656525a5cbfd16955a661038363049606da127c00900ee1c0438c8717007a5a0c102950d05be093c09896b5032e2d2a8eec4c92b162fec60695bb07de0f9413e803d0e421c6452a4c0d95ea) (ReplayFast.packedGroup 6 0x55ee36286c1020615cc016554f8216319c89983e70d923ed409d95498b3e1bfa980d133260154ae7da926ea8af3094007541f88323b64b84538f8ebe126c3b05301a2260f9a937c7650aa21d8a066c7d30fa203340b98ae9007a2f9c5fc8ba524de1c0438d8723180e2f445db88f115ae34bc809941ea4df23ac0b98ae9007a042493791af0d8a0f9c899813b2a2d49be21f84632b0948be0b2813900ad44a63078e3c9dcb561c7724fb58dd658da7c3c68d27c52ba6ac385e083c34ec40f045e190f24dda0b9c57d10ee202a066c7d1174a1f4c5f780cd2b1605ca1b4c45706d105ce5fc8be70e02541c4788ad71a5e05cc5db90131b2905ce5f38b350ee62fe4a8388f115be2aa4a7d8ae115262b6466d8cf317f61c041e587170e421c8c5e8803d1d4e3ed436e8929124a1cd41f7882502da17840a2817502e62e44a258b1b08b20c8c91783a32b090c8622c8ae8819b23ac190846f019a562c3e887d307962f9c5f78bf917a22cd45d28bfb169e1dcc3a78e150dba0e2c56c8adf15ae3fbc66d8aa918663c2c494892529f60fbc14e8823189626044be8a1d1f0e115c1f2825f217a25847e284cb2a7d42f60dd8fe9862607c44c84f8797f22d3c59a838b17ce56145b38451061e07dc0a783569ea315e401e4e5580564e3a3a7c67728ad0c86066958b0fa21f4c44683cb0e9e2ff472a832317ce2fbc5fc9663166a5b6c5d28bb7172258043b98349072207c427c91ab0996471402483209cab2ff45fd8bf917a22d3c5c88e5511e11d3e06687d1111a1d3c360930f11d6197432a865f0d4a027c5fc8bd117f62d3c5c895ff1cab1b74937474f819a1f4447586cb111a2fe45e88ba517f62d3c5c8867524de23c2245c3e707d60b5414343c5898e003a066c48b0fa21f4c066874f193618043628103078a00b2657c68d032a093a066c48b0fa21f4c3a788eb195e10fc0664cafab162fe4b168f872be22b6456f8ad715c632cc5548d2f12e62f9c5f795ef166a5b6c5d28bfb176e2d3c8098b912a9e4bfc3b98ca103ea30a42698d95028e262496f897c819b598caf796db03d60d8c1b583c9019a031c127474f91d6122c3e896af261e1f4c32e865500f6197c346874e98ef00f42bc800e8e9f2fe459a8ba5169e2c6c0338a2489270ab421e448b8dd61bbc01687d309261d3c1e2c8eb078a10fcb2e43c5860a2534a2f83c50952480c0c6913307ca122c13b82a11ea20daa3a7c8eb0dd61bbc01687d10fa61d3c32a930f0a9a1e5472a474f8dd61bbc0168305129a517c3a787510d1a115cb23449389262fea483c8f315b232cc3c9d1a1176d124e47587d30d96562c7f48af509251536364810b04ee09cc0078515047d124e5a782299b1a2e42086c2f5021a08a42d48c76847f00f408486c8821b0bd41148caf0b521e4c27687cd0dda153424984c10de608fc26186c92716002c0868cd7120d15361148caf0dda315c17a823f0b521b2c2648793217a10dc276944f0a9a1f1432a952a995f08fc11485a90d961e4c85e91290926002c26186c9025e4e2c0868cd7195d376632a868d1cc50bd6aa488e105e90d7680989c685eb1e4c21b82290b5213ac11f95490d921bb4379800b09da153485e86cb09920bd432a810d17fa00e41ae96f91bb10d763c982290b5208fcaa482f50dda42f4276854d0caa2ff436584c90fbe23a4b1342f58f2610dc11485a9047e55243648c572b6a42f41ae8425289e0424abd87e50df6177401e82f5260155ee3c98437045216a411f954918ae513c37684ed0a9a42f426487df11d21954abd5549845216a43c984eb047e4dfc37784370d92002c276854d2b6a1b2c2649129021a00e40ab87672c2a3d14b7c5129845216a43c9823f26fe1bbc01684370d9613248944f519ea2086a3a7c6ef0ea21d3c873802caa77042401e52cf8afe003a939c75509510f164a6830528be12a42528195078949be48e8ad8a3bb1dac693510ba2162e42894d44f2c29442e1fb8b7e9fd333ccaf88bf89cab0c14a2f82b298ef1ef43e484ec95a70a8c408423f847e08a435d85a906ba13245698e550e2e1c843918fe90faa1f2401e8c7711c24ca263bd10b18ee315a885c6ff02760f9a7f4ce550e461c8438b823f15a608a435d86b90b520d7427687bd0fae00f4b7c92cf18ae31dcb1e4f6da8be0fa272ac23f11c22b4c11f82290b520d743c98e551e8e13ac27686ff001a1f843e480271e9259041439273221539563c982290d721b2c26493ad2d2a5852569c229047e1f3c2d487db09d914ee5b58b2517362d547468b80847f14ec1148ad3047e395437687010d9613247b68fe92c653db626f96389ea30b4cad94e558a760d7411486bb15a6315c11f8e552ade31dc17c86ed0de613042d486cb0f2613b42a687c50fbe3d445fc8bdf2ba613243808bd12a0e2e4465b8dfb0c2a2c6c609966a9ea3250c66284a9094a3db4063865898ef109463b4e5584521b2c657c4c92c892b4e29d82290d9613243c99614921344a457a454f99be23c229dc23f001a002c11486b90e0216a41ae84c9182e310c9099695275a55bc01e816702ba14eca0c802705460a7c37f854f2df2239c27687cd120f1b2c26488e92c511e5ea9d8bf88a9f50640138f4510ea239c47484a909da01dc2a6854f0fbe036c10d836b2a9114ee5fe827b18ae580211fd6570453))) (q (q (ReplayFast.packedGroup 6 0x179cbb6c9792e6d5d7e6f98d9f191a1b7cbaf576b98a624f28c9ca99146a464c3c5576987425d9e99d8afd001d5d961f8838708f15d8e41d86ed1282594c49e81730d8a04b401682a318a222a443c87652ec3055c01e575f85363efabaec27b03a25d6e96b800e9b3b19ec6ce575988ae5d5ea2f9446aeab13cc4dd57538b8616e4a0157519b962364269574f9c2e070c4be8fc5138e5d361978636ae930c0cba4574b860e0eb44a68c890949594e3009652ae930eb4214894d094930fe26b8a99196630fab8fc63b0c6601a46df55ed907e5c7a75bc8f12c561d3ca608eb7241657b4b0b867b170131de633841f03b60acc13b82730d8a1b040848c76ae8f249494f96d8ae8b003cba1c1732e835d0401e549f801a527aba0c8792ce55cfe4a68cd4ae7b15fc2638ded1ec92d065b88e2f16815cee13a880c83a3074413c82b2ae73076c0158c892e5a5b3cb085737802614dab9ac18d0eaa514cac057338772065425657318afe2aeab97c00f0132195ab96c94d031a3352b95cfb528e95ca62bb92aca7a7553c9e9803cae4f544c2bb8810ae4b15fc0b98ae9047d5c8e01692ab02720d1ab90c1030d91544ea89802ca7bf217c9ef571f883e0c0c13d81db05655c7608186c4ae3349ec3998c4b0b6a297439b57178dda25043018765127a1d7c09986970d8a04240cb570d8216553c67083ed0e465c26140803cae0f4ab476496f78aee517a39bcc1f0be205d439b55ab84f256aab75c57f2b3d5b6e63a82f4ad9b005411756b7a556511ab3ec5b50f4159ee41d85770bfe1bc42d75521a88e51bca90567795c22a4c56c8a9902fa1a1498e873b0b1e4e22b35c1bd0f0a18ec65b81211b7d594e41e810d2ca55586301868919f2029ca29966b107e22ccab056618732143c28589dd2cc159ae32a86570a1e142c0529673001d29fe571897315b22a6453f56638b321e1ab2fc02d032654aab2ecc8908ae4aec1f2965784f600b2b29c83d0aee1bac2d7530b95c625cc56c8cdb08164c2c494564798ae51d297ec83b0dda2504301893d24de1d7c09986970d8a1b040ab8577198a065a974c5770b5d0b9e17392e89c2f103c97e42f58992385c17a51c18542470253fd2df14fd59163739199125158e600281f10a061e92b1bc4d910621e1ab19c94d032a35526ccc41d12792ace1c5883715622acc4c2806912c6366419e562780d210141a055d78d2e56460ab8fe98252065a785c6030d121d7a137c38b0cee1b747858fef130a26044f3896104de3fa2ab0cfb50ebd42fe05290578a16003a81ec9dd06c93ade4a6865f2b221d8c3af819315ff18040164a7987220e4c57f40cd91ce03324e1c5ed17491e56b578bcc8a5b1c6c36240cd91d640f43ec8ba513862fec0668b7f122229e45fa8bf917ce2d3c29683110f2a2edc33788f115b22b7c56b8cdb141e2aa47dc929f1c5e205441690bf1d6e217c4348867101a097cb3b9603029604644c54eb79a5e2e945f38bb717f219bc82b8eb703d601ec1b350bf87420e9cae24795819a29e45f38bf90a5a2d3c81e87d9174a270c5fd879515ea410e67994328f2b2dfcaeb929f1c5e20543658ef5242a388c2bb96890f2a589c01e958725b540f60668a7917ce23ac59a8bfb16fe24445fa8bf9169e0c441c583fd21ba23cc56c806900c2336c4fb89271c5e20b431390bf2085270e53c8bf517f603345bf8be7138608844758b67062e24445fc8b4f2a9a57fc1fe90dd15b21bdc66d8fb91c5e01843138959146914b65f7877317ea21845fd95e7169e57dc66d852c9387033453c8bf90d4e55843f688eb1385360e37386e512f9270e5fa8b7f17f62d9c59a837f11e62b6466d8fb9141e27dc5f383171b06112c5a796e907fa4a7c649905b105a06ec81e89c2ac5b025c00756298eea1e82b02d1e32c0a0844b2945458cba151432b5627814a029c00796cb0afa484c9c843518cde13e41a88eb694f303344758bfb16fe24443e88ba50fa62cd45fc8be7169e07b418883fd071629e433d88f715b232cc4fb833b1fc258ec030920b202628d426996b69b9f4f8c58d4a79966a2d3c1c58b7f07fa0c445d28be7003e2d9c0fb867b11ee2b6456f8ad7196627dc5548c331f96324c19d8fe12c764cb47c181bb00b201ecb6e819501b61a345db90131b9e29e426989808a6b25a453085348be705442f95605836a478ab01c3fd06220f4ab00c77714f157c61c58395160141160fa90448be7051c05c45358a6614d42c785f2abdb19ec5aa55d78f220bd2066c78f0199573ea2f94aeab67116401e55af924e2feaad4c36b06c60e8cb7b522f88320a941f24f55820610f22c5d60318cd033647380cc85bf0fb416f953a819b0434066858b2b523d54909922f2b0e4fdaad4d2ad05062b0c2bb857d101a076401688890206561ca934f559dea3d54007522fa4265be42bf86b90aee59f4b8c4f558216553c63386c92caa561c2bb857d005a48bc01e4ef58afe131c40585d92df12b0e9568283036e15f440682db1111162e06683cb2b162fe45fd858b158323ac5a7458b97de2f9c5fa88610ee6579c2968cdb155638e477a96bf1a6e3d543fc81250b1626144f389ef225a31245548aa715be2b0c479889907160adc177452d954a2b0456c87a1112e23cc478852d07162e943ec8b34ab3f142c26355919f6a1d3aac2c1950ec1) (ReplayFast.packedGroup 6 0xdfc59a87df18ef2e949a08d50916b1b2c0668bdd17f2385456c8cdb1cde2fbc5f3876b153258dc191842308de31dc3ef8ba51b0e135c41988b51c5931de21180cd17f21fa42938c76a327105c22b965d295e3b242d6810b1b9f5c940074c7797ce2f7470a8ad915322cd480386cb19b639bc5f7876b2c6e2b7c5548cb30cee105c191846f116a24a44968e2d11aa2054268863500b231dc1a3839916ce32747134c7783c606ccb9348b58796104408a8f112e4a045463b802c914f1b2c5fd8bdd2f22550c7ab9615124a135c57a8ba519e6180c47885678cbe19fc6e74423819a2f745f3876b0ace229c2118b7f07de2fe48c98b4f2d8e0c444ff88f321ba2cd456c8a9913ee510c5bf8b91169e5b1c4798ad913ee369c3ef8ba519662a6448d888d0cf64b143f6976317a222d436d975f1b814b165bf83112ba62fbc51a862729dd464e47485669a3f13443128a35063e0c744ad4423914e159c0668be718a6214421384252846315c633800f2e5204345fc84232d8e2e445ee876b2ac22f4421384252846315c633800f18a621444a086012e2e444c2d78ba5021215bc6a881b92e05229e2b38b91019a2f745fc8be7258a2f4468f919311d21b1436096c72ad655843ef883b25ca05cc2bb8ba5261e24f426b9347114e1974406966d27165194b545193819a2f745f3876b17f21b2c62b828d11d222d65e88e1515be293456c89f7196619dc5bf8b91169e5b1cab583f1062240d45668da71fc21f7c45a91a71876070c5d291932ede5c7a68fc567258a2f445c88bf917ce03344598d1f11d25b1cab0cb4f17ba2fbc5fc88f315b22a6444289f70ed6207c33b87370dbe25f44c095490fbe2e9426b8d5103863f14ab380610d82256c2af9754aa932d3c5ee8b352b7a0724268863112c60cf4a3bc31512c11cde5fc867717de23cc56c8a9917ba207c5a7888515c22a4c56f8aa912de27dc659876b111a53bc81a8736a58b25049ff4d1f97de2e440668bdd17ce1dac5fc888d0d96315c376828d17a2385433b8ad915be2b8454c89f712de2aa4549881f11d22d3cb638fef29de1cde5d287df166a56f40e494fb09a2347cb13876b12fa312c7db8a3d12b6297439b870b2c71347e43587a10b825c62459c83b2f325c9462b92c52f2d159e0668bdd2f2a2bd42b38d1f11654b1635e810b2ce2003a68fcbfb07de36ec5f78bf91a3e4b1440a82b1125a5caca2852c597f60fbc6dd8bef25ca319c00797431d6f04243624d1f97f60fbc6dd8bef0d9604ec4948f112e4a22d49558c778b3e26ee9569476916b235c5a796c711e62b6465989f71be60ce45d281c90fbe2cd22b3c567116703345ee8bfb17225e5457a8b7f25d620cc4188f5707ee36ec4ef8f3f14222f9c3b58bf90d4e4bfc36e897d13022f444d989cf11661fa45d282210cf6135c6a888f115b22b5c65988b52e9e073245ac001063a068c1e983d7088a03d2459ca5117221dac35387df166a56241c88ad915be2b5c5548c331a5e3a345b39561176e404c33291ab19420c7c18e856b12b6134427f89ba8acf03345f3979515ea347c55686a707965e64aa48c77116622d45fd8f572a86249c0928b9108122fbc5ee876b17f250a43728bd112fa1d7c4f18a510cbe159c47887df15b22e9454c8d9e98ef0334aa4979515ea2fec7ab9543124e04945c8840918522d3c5568be72a922fec7ab83cb17ba1dac5fc86a70dca25f44f18a510ace1f7c63b8ba506063ada2b3cbef17ba1dac5fc8b352b12159c56f8aa929f531de5fd8f5717ba2fe43ef8c77174a3ade9628eb68acf2fec3728bef1eae550c5ee876b17f25624acb8ad909a2189431591f11bca069413587f90ffe21ac2b3579998ce4b9400782831d920fac0b081031e225d0a68fcbfb17222fe4365954913be347c5bf579597f233ccac488f10fbe5e4e33d8ba4aa935e4c5fc4d1f8d962fec446979117a2347c2d6883f1e2204bc70a867715b224745a79513100e1b2268fd7912e4a5524ba19795001e15f468f579784f60faaaa4c10907ce0fac0b28283001e015c36481392a915e56ba1803d001e0a0496b57918dde3ed4788979104f621dc43c803d02120faabc9cbfb17ba550c7ab9615124a135c57a8ba519e61f7cac4579184f65c947f3975aaf1f1bb462989390c0204349fc85af0d7e0fb416b88a985962332096c8a902593f760b48fdcaf1b24f4b8e8cf6af173f2455253ff8dda24f445a93ff19ed5e269fe81032f0f0b541f353ff8dda4ffc36257858622271a9dfc2ff10f24efabc1c6c10baa5604a1695710d895e0613983e4aeff0c1c3778f112e6a5cfa9f9c1c907160ce47e489fb13ea2b6463089c727e623dab52c83b02e65dfc83396a4adb712a42528745032a0db400d88f72db61552bbfc83b0aee4f5a97ec853085e24f2096d653107600b449e812d0d8922a6429893d084a009c362938b05464b9497e8173101a147c45488790cba1d943af803d03161a8abbcd7791b3631d4442577d860e0eb4252977d0b425ababbec601021a16bcac093f90ade222abbdc5df149d5de63b5831100ce366c1c68c1915b22a644fb881f1fc249546df4f819e2221e47c05777a8be116425457758d1a4f8c454880c9f932a644fb8fc914695dcea4394ef15b134d66cd80671a6a2b62bb8c3ad03b6094a6e0c311038630fc6e08a34aedf)) (q (ReplayFast.packedGroup 6 0x404c21188f68b730e541bf8b1b16ce065422e968a88471dac56c8adf15ae2b8454c8cdb146a2aa469790072c6e4e2418f906f09a224ac200925a84df02cc5bf8bfb1e7e03343f48527025a2f745f38bf9111a2e44bca958907ee2a4457a8ad915be2b5c57096ed124e2a645548d2f106616e438b8bb716fe3cfc5f386a72a0e404c83740b3966a2fec211875117a20f2c0968701019a2f745f3876b17f2541c36e8e1515b22b8454c8cdb15260bd4737873517de02cc5a7838b04dd02ce70a8ae115262b5c6978c3315be2aa456c8cb3082e2854059810302163c44b9e97448167105c50a832308de1c04a5783e716ce10fc22c837f03ee00f41ac8721028602cc5db4751884603343f48bfb025a2fe438c871b129a180c01e82ff114e2cd45ee8be72a0e1d445a7838b19523862453c2ff102a3d5c43c95808ea3541c38c871b007a11645ee8be70ed6105c60696db2a0a0e64277860d95be2aa47134423819a1fa42938b3517f604b45ee8be717f222345c897952b122a4457a8ad915be2a645549007084616e65e887010ed6541cb1b86dd24f61ccc6258a5d0be216e4b3e442397f2562456b8d2f15b22e445fd87190e3600f438b8bb7166a1c045ee876b17f22234a83901321b6190427f860d2ca61d4495584228ea32f7454c963713ee32cc59a8bf907222d3caa5891d0c624962306cbdd0ed62a64b1b95431eae4bfc51a804924b5108eb29828107d6544c35f81031f0104b60668bdd17ce1dac5fc84230ea2250c4748b4f025a2f4433b88a70fbe0c1c5d284d711662dfc30686c10d8a5a9498795d317de5de458d83b9188e10c49c5865d268d311e4a1893d095a063c67b460d91d22d3c5bf8311060e2f4433b89430d96315c49d89371a6a183458d89310772354c25693f9031200f464388770baa574c6af9340916723a45a78943083a22cc5f7978d0ed61b2c62b92b3051a5dcc5b348a797f21d44211812d17a219dc4748b4f1286246c0668bdd17ce1dac44687e9166a149c3cbc1c9071623dc56c8ad7153227dc70c878b102a136426885670f2e2dfc7d68c47156609a485e4797883a115c49e83e518ae0a7c959456797ba2cd40e48be70ed62b6454c878b09a22b7c5548b671c4e0c3c64e8fc8825b1d4421188e9169e250c0668bdd17ce2fe437693ff025a107466295d317de2dfc30087650ace0654bbc8b1a8ea3229c5bf8bfb1e7e108c0668bdd17ce1dac5fc875117a219dc36e8e1515b232cc66d8e2f2dda31dc5a747518ea2229c5bf8bfb1e7e108c0668bdd17ce1dac5fc86a70f2e1f7c5d2867b09ae32545a7831127e632bc5db977b19354fce5bf8b4f06220ff48d38b1a992b03345ee86a708462fec4538f3f16fe1d443cb87df174a135c5fc867b129a2f9c3b593f318c22b7c47b94231912594c3008765032a06342428c950d82525c2b7803ca847108c1d683070fbe25345fc972d2e7e5ccc252819316360e045b3845d007a17ec64d96c12efa5e0c01653f397ba1f7c5d284d71b3e56dc40a96532e72322401681932e7d1e5e4a68bdd17ce1dac5fc87e9166a49bc30181950ebe159c58d8689072a2edc80988f715b22b7c56b8ae1153232cc51a8aa91a5e58dc803831d20de1e5c8d084d100ca4f6661f897ca0df1dac51a831d063e2a64b1b86e712fa294468f895b1e9a26e23a8c8a716fe2fec79f8423019a2f745f3876b17f21b2c3a88b4f07fa0c449f98b350fbe2e9433d84d71a6a2c6c9a093d920de55429ecc307129a3ed4b9982a30562482cbba8b672b6e31d4a435341976e404caf947518d96229c5bf8bfb1e7e108c0668bdd17ce1dac5fc875117a219dc70a8ad91966336cb768c7787de44943ef83ad18ed44965e88bf91c2a2b6466d86e317ba2f9c3b58a992c6e0ffc4be8a3d124a2b7c5548cb315ae19dc3f48b350a4e59ac39f84d1187e07c418e82e91a16460c2e1860f0a0530fe7e294df12b51d4621180cd17ba2f9c3b58bf9129a1bbc3758fb519120c1461f87df2e5a0eb466a81db2e662e943a883472982135c02c80752efe3254ac78009299223048094c3f88463ed418286eb1912253436588a716fe2fec79f80cd17ba2f9c3b58bf90fd22cd43018567187e06540c687511636006c1ca88f715b22b7c54c8cb315520bd42aa84ef1c4e1e841cc966110be2edcac091a100b250b261fc7671b9a12b43448b672a0a404c9ec48b589de342a453c423019a2f745f3876b116a229c8928c3ea3270e3458d512598ce5e64972945f001e367641e9728987f2fec5ee8bf91eae44943ef8d9d1749229e36588b5169e0f2c5fd8423019a2f745fc8be7114e0fbc20c8fb517a238541378ad9071632cc66d8b3512521f7c6f98ba4914f1b2c45a83cb17f6108c0668bdd17ce1dac5fc88a717a2385456c8adf1532336c55482f51cde2fbc137954d08ae52bc764812f02165cf4007426f97ba2fe470a8ad919b639bc3b58a992c6e2b7c554896f15ae19dc5a79245187e2e943ef8b352a9645cc0e484d124c209bc48f8e9e916b108c20b832307962fec23780cd17ba2f9c3b58bf9116a5e647ab8bef23262b64478943d0cfe2edc58d94f9258b38545e851939532336cb1b87891cde36ec14c86e7082122d6211841717f603345ee8be70ed62fe436588a717a2395433b8e1515b232cc66d8e6f17de464c5b388b506da) (ReplayFast.packedGroup 6 0x5ca7e426f80a22f440668bdd17f602cc5fa8bf90fca0ecc137879795b23852137c82717ce2a646598cdb19d606e436e867723aa24941f788d518da0d1a028cbf900a223cc1378b4f2bfe0e3458d920b084750f45db426f97f20144478826f069719fc58d426f816603343f18bf900a223c43cb88f306da197c5fd87e5032a0064a8380e301c219940378bb708460274552834b1e7e09bc32a93730a165bec007434b86da2edca3e8b6717ea2f745fd882717ce1dac293892115ea2a6c7198ceb0c4213444e481a506960c6c3d18d0b12ba41ea490c19515651e5e4798b912c2e0e4c5b38b1b2416020e3328bb680a302cc5fa80cd17ba2fec4138be70ed62fe43f287e315b22a646598cdb1c6633ac7d68083169e4a7c5bf8a7f1f3641bc5db8bfb0772065434b801901c60384028805911ae2d3c8d08edf00ee248401490dd2b9e5532041cfad176e2fec0668bdd17ce02cc5fa8ad9153233ac0dc8e3315ae34bc65988270ed62fe43f187e50646020c23783ad0f2e2c6c3398d1f11aa562c79f8417068e01646f386cb2d824344380871b1e8200f45b38459292d43466339475004e01d268fccdb124a165468f4797875a11bc19181b919662a645fd81950d2e006407180e10cca58dc02c806f00f6347c6f390db2b163cfc3658701082e4b943b0800f0bee1b1476495992a75020e1918fad176e2fec0668bdd17ce02cc5fa8ad9153233ac0dc876b05ea2b8c4b98ae1135e2b5c6978adf15522b1466d8cb30e56209c5fc87e30a4e1f941108b9112a24bac5bf90130cca58dc65090d12b161e5c58d83932302488c7f28641010601fc92592f903824fb2925c97d1896262452e88690bde44ba911c72b0a4e1a9c3809125051a36c40b6952aa3031b9c999512592fa312c54289790e22005c2f9479787661a5c00c87970e023f94320807b09de492c07047978d2e0ecc09692ab068e016403780731bce00b436596c10ec6062c3cb50d199b6249c97f8a35081226040d289cf03993eb60668bdd17ce1dac56c8a9905ea2fec0598bf519d638cc56b8c3319b6209c5fc87e30fca108c5a7929f16fe29fc7cd88d72b165bac7d6906f9636235c46a91a712423d0a7d6cb4f0d120ee40ca80192416038c0708b672a9a016403d952506aa4374141843f1dc53e6e66d8927124a0cac8c04a7f969e2e44b638c29080e499c46b863121b9108e06680b30fc61a2438b8bfb17ba2f9c5fa8a9919d606e43b582f51c66336c41387e5064629fc23796371f36347c79f842308b611649b9803c9a3f336c493892505321b9c2088d1f12f93e6e1d687170d12065400c80e1013a2accac58f3f2dd65cbc9b996fa95671a2449286cb15661d8253fc323019a02cc3f186890e2e2f745f3876b15320bd45fd8bf519d6336c41387e504422e444a892eb025a2dfc9558a7f2c6e1b2c7da91d522a62494205958b13025bac13d89cf25ae07340cf800e9f030cbc3c54dc18caa142cbb44423875a1c5c20b826f07ce553c21183469abf0814a624caf804a327654186e8992b0dd44004c77850606da559c5410ca929fe344891d8ebe1504459c6890ca9229e5828b0713be2c623cbd2e52d2200f22dcd1df15a1108e081807484df076c0e98fb52af65862096c6eb0bfa1d7a059c0cd17ce2fe45ee876b025a1c04059826f0fbe108c183894311d2541c5a785b90e2e1c84391803d0e6e2dfc3cb8ad911ee366c1b688a72a991e5e5e88ba51236223454c8d9f102a1e5c2c3881f0c0a2fbc43c95d48f2f2a6464681cb1966370448a975e8e6f107422c96a307cd16e65d284d717ce1dac5db92cb273a29c45178a9915c232342b3c33511ed108e5c8826f0fbe2e9411080b3025a1c040668bdd17ce1dac5fc950709ae159c5e88d511c2a2b6456f8ae1153229345498d9f24f63e6c14d897d130225ec2118b4f03863f14ab3806100ce488a2b3d5070e0223a438b96c7176e23dc6fc939c84df02cc48d812d019a2f745f3876b17f222343f48b350a4e09bc4a188e92a0e1e5c5a7426f819a2fe409680b30fd209bcb338b91019a2fe409680b30fd209bc5e88b35072223cc5708a930e02541c93d8bdd17ce1dac56c8a9905ea27dc48d888d08462d3caa581c922e6165c26885b90fda159c559843f14fd16e65fc8bdd166a1dac5a791732a96165c1c888f315b227dc54c8bef0e6e2214aa489808acf59eca90442391d202ca137c527166a1c045ee8be7128223a438b87190e36180c5a78bb7007a0e2ca8388f715b22a641378e191722205417f958127f2404c9b290d10acd09be38c871b007a23a45a789410dda2a644fb8e19159a20545bf978f127902ce0668bdd17ce1dac5fc8bfb01661f7c5d2826f17a21a044788ad91966336c2dc8422914f11747d78b1a8ea33dec00745b98d021b7426b8d511be624a431d81b907de016419b94ff169d108e05987df174a03345ee8bfb17ce1dac5fc826f17a21a044788ad91532372c5708a93025a1c044468b9119b632cc5fc8bd10d022fec36e927b09ae24746fd9153130254fc31d899d0c2a01aa137c0b30fbe2e94096870117f22f9c38b8bb70cde4e746fc962a81672fec09680cd17f21fa459a80b31e7e2dfc137842317a22dfc79f8bf90dba38548928ad919b65bb2211cbdd0e2e1c6438d894d0c0600f417f88a70b722edc5f386a72a0e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c6c0dc81c309b21344541803f0c2a25f461f960b079a0f444c7807b1dea4854098800f2d961a447498bb727d62d9a1e7cbd11c2a2b644fb8a99169e2dfc1888be717ba510c7f09029077200646598677021a2fd4414897d2132016425083cf198a126c974855101c50f3e8098bb700b20ee400c8bf517ce388c90a8577079e00b40c780d9027a543404d803d2b0e5a0a1e7cb4f00c201645e88e1515b227dc54c831117ba510c7f0897d14a22b5c6978adf15522b8433b87ed0ed61a9c18081d10e7e0f3c31881c31372256a250c3b900325bac348924b01c6037c0c784a101324e2c00786c703a251ca84cd255067a40ee7e287850c6d40a61dc8bd11c2a2b7c554810d17ea2f745f386f118ae3314146830103a226645bf9029095a12940c495871dea00f4236800f0afa025c55d93df06cd40a65e88e1515b232cc33b8b4f0d9640d40588ae115262b5c6978adf15522a64086846f17ba1dac39f954d205218cc31a84d100b201a481d8bb7194242847c68f1b189625f4385909912b6307c0fd9318a1433e447f2509990d2223c84c8c1ea0775bac9f6800ea05300648098691013e4924700473f969e0c445e88e1515b232cc33b903513ee2a645ee8fe11e3620a48bb897d00b20f3c0e187852e3d0f3e5a78311077200645e88e1515b227dc5ee876b0e7e39dc7e484d1079e256c4ca81eb03fa094c5b38edd1886003c04b903b1db5266613d926f1886003a17ac91d17a203345ee8be70ed602cc5fa8bf900a21f8c3f28b9112ae0bd45f7881710c223a45a796c7287e49fc6f19509225e2b6456f8ad715c213240dc81c3039607ac2ef85e5196627dc5628aa9186626bc44c8e1f05c20b942778527044219dc8149277163600641298555074e1a445b391db176d0bd65c88bdd17ce1dac4748b4f2d8e50fc56c8a9905ea266440a8c2f18aa378c9c4811516fe0fc4b058a8380c230ea4ccc8e9169e50fc57089af15b227dc6598bd117ba149c110899916361a1493b499980322fd45f388e9169e50fc56b8d2f15be2aa456c89f719662a6457087ed17a22f743b586a70cee2a0c49e83ef1c46157c9c0857718a62dfcb0583111fc2369c030944318763c6c0e188292e3e25f43138a5112b626e44cc8bb709de1a442aa4a8397ea2f9c4748b4f287e2b644fb8cb315321b2c62b91d51fde0a345bf8fe11b4e30ec78d81c3124320a4b8f491d819a2f745f380b317ea2fe4028891b0fc61f94353872b150642844a288e9163624745a78bb7071a19cc4798ad915be2b5c5708cb313ee2b145548d2f135e404c033913724be49544908bef102e218470f8c4922fe226409282b921fe452a490c72b12361a9c4908815185e04548bf4a83819a2f745f380b317ea2fe402887e30fca08845418bef10c2205c5c8872b0ed6149c4748b4f2d8e50fc6f1927f2a1244bc56f8ad7038613642688ac5155230cc44c8e1f05ca16d42f78a5b13aa28f44c4820123b6140a541cb91019a2f745f3876b01662fe4028891b0fc61a9c3f68a83102a30bc08a9333169e5b1ca1f8de315b2072c54c93891e36136403083150c2a009486e8a3507e227ca999c8e900a12a0e5c888e9169e5b1c5418b1b2666019c5bf83f12c152a0e5fa8b9117ce23a45a7943f15c625cc56b8c3315b227dc54c96c70e562f7448d86a701624ccc5bf831107e2369c7f094432c16018478d8c3b1052312c01289bf15061ba4b068bb724162d9c6d48dc527fb050c0c052f9a5f2388a9ebc5771c4524864a286ed021a24849eb53338dda04344908c5326652476376868912394fce46e8fde9e371dac9f94c55985e1bcc62a8f1aa7e7322c61d8786a5f315dc97c53ed814a151435d8056a2ff0e344798ad913ee32cc033867f193a236446d917e993b23cc56c8cb31532378c3c381cb1939247638b891ca68f0dec2248e3e993b136461d8025193a40d29a0c3ef12794cfe38b88b2a5f34854662944708b64be2999cef52d86485496d52f9998a4b6e772803ca59709ec62183012eb94ace46e8e10a4df09ec96b525982ce1c9a925c41d198a10c42bb86c72b8e4e2c06f5249891e4b6a850c3b900321bb44a281950d2e49bc85087190e364b0ca79803ca4470ab415482529e37040c78d93fca3ab315c42486f12caa54828c0c56f0ae61492868c697076601cc0c88f1c924317f4974426f9f7a4d447d787210e46340a028c0cd01661f945fc8be717ba2fd45fd876b00a22f44137892114fe2d3a83dd6eb20df003c7d6c10b2e1a33847cdc45b2b65347eb75800e95670a0c0db81eb040e1e8c5b3954d10be0d4c21f885694ff209c36e86771c2a4bb4a7a8ad911aa32cc66d8635066e24b2490cbd117ea2f745fd8be70ed62fe41d686dd0cee385497694f515b2235479f81b9196618d420b933e84df01445e880b317ea03345ee8bfb104e2fe45c8826f169e50fc56c8cdb0dba499a137c05117a202cc5fa80cd17ba2fec5f38bf90fc61f94110826f163624845db933715b22a6466d817d104e0e4c571897324922b5c6978c3315be2aa45628cb30ed61a14a7a81b90442183c36e91812c6e18d465091d51bf601641f7870b068e4f941cd8b6692434cdc56c8a9919b605f4413839315c625cc9248ae1152626bc56f8ac50ed6149c353863d07261a1441386dd230258dc6fd897d13024b9c542897b0e2a) (ReplayFast.packedGroup 6 0x12b2b31c5a511a1597e1fe8e08a78b07b49e28b72ac572ea458683fd14d555e627381ed2aba2ce4abc8cbb1609565e76f80d88547014447082a2996b13e42f68cb4975f2eac59f8b83164e53345d7553f814a4ac2680cd0117e940765a78ba5166a407458d4d0197ba2d3c5d28b9117a22c6c26b85ed00ce05f4680552b83da2dd29f6d0c70c654f163b581ed278a2c845b5957916e22c1426b901d11ba39d2857cb4f174a2cd48099164a113135c73a4d2d974a4b345e84cfd85da33f2151cbe700a2238c1514b15a066349a151d53f00a20a8c3f0890129fe2c525a4cbdd17ea56046968ba4962b2fec79f8b7f17ba230e9cf83112c562fd2459c76b174a4cac5e8454180ce2bd4533863a8547230ca9f80510fce48c4acb869512960a8c45993b509de15043b38195162a2fec56acad516fd2c565eb876b169122ce028953f273e2fec79f8b7f162a2fd2151c0512a7e1f9cacb8695118648c41d282a311664dcc67c850b014a029ca9542a380a254fc3f388c32462565c84486cb05462fea844c3a512961a54096965f004e4f1c3b186c50bee5d849c5845d06c90a8e028939f2a7e230c91883a52b2e3cfc5bf83fd06222c54151931727da2bbc4954b1586222f743b58827166a404c8578e188547252c3f38695025a597cab18b3117ae1dac46f89c9199e2bd4844892b162a20540ca87670bee0a8ab1ccf3f17ba58ae3b58827174a404c26b9114ac4f1b14360930f2bf15866aa88bdc95ab2f7459a8b67169e0dc456a523197ea2fec5bf923117b934a66948bdcac27252c252524ba4962c62b05c5ad10b9580e5d293cb176d2d265988bd716c22c545a495f3839232460338c90ab7b209c8db4d118d9634445a755b9976e29ac58d4d1197f62dfc5ee8d11166956de1888b4e8547252c15182f72b0e12aa151c94b0fce584c576803d101a063415184acab2f230cab5558f861612aaac0c86117dd55862e4859b0c0d551626b8ba49a532e9426b8d28a0432de45d89563173e551458a8b6112223a948108a70aaa3209c5d2955117213ac67588924aaab561c2345551ab723982a9fcbe700a21f3c5ee876b17f63cfc5bf87db174a1f7459a95512a0a404c472953f169d554602887cf17ba1f6c5d284d70ed62fec5bf87dd166a2f4436e88c3169e0c441fe81c9203a3824b798b1b06e22edc81b8b6691872394028424f849e230a8b5c31722d5552e51789e89187251c3ed87dd003e0ef40ca869901c21d9c9618165118555261c48e08aa7f0c440e489c7152e3232127c3a50fb61f7400f81950d320384071824f012e1bbc03b552f8362003aa95c9dd2cb553fea7f8656aa432f7426b952eaa332e9426b9554aa0b1a2c67c94ff8caa4c3c78a4cc98cca33248d054f98c02322278ac6c11e2a1b22a77c08506fa0d5aa6fc635150701a454154c993c643629cbc6dd272d432618b891107ee4bac22090c8a7db2f84ab18be927da2d22a62c5d50b0527965c5837b16bd0ade23c847b056e05044f254978b2a598aa39c5d90baa0f12a33c9bf03014ffe72888030dde4ffaa11cfb528221b029ffc0fd0d854fb63b990289bbb01546ee86c90b3e1b129f5c6a128cd3d4e3b98f52a7bf15f455d53d98afa2b4221ccc51054610e29ebc15b02ca0382999c3ad03a60d1a997cbe117a62dd4b4b882712222492810d56320422d8297cc12108214ba62bb9518a5970c0425152c98b5a1b02925cbb5226e2d32924c59f0d9148064889602a3ab1aec89949b99532336c55589b8a36f0c5c1fe92c8a2ff3c440b950ff8ed6244436e892915ea2a6cb1b8aef141a299c33a84d7191a361c319863b1066237430983d507a6045c0d193d8a1331b2c363505587ee244466d8a0f25d60f4c40a9054a0532454bc25021862e28d24f9c38b159d27ae3328bb4937324347378f4d1b76207496a859507de049414c83e512fa097c52887f9236e1ffa48ecb9917a64e745d547e58c621e2a39fd58328a212022a5c1930ec90f461dc84aa85eb2cec90040cd8afe152a059c099001d01fe1f7841d06760c445bf4051816603345f387e5044224745e882f508de01445fa8bef10c22f7440b8bf91c2a19dc56c8adf25c22a646598ac515520f3cae888991892134414982ef034227ac4f6895b139a3f3481a81cc80a30bd4237891d17a203345ee8be701662fd45fc805112361f8c29387e504421a9c3f69333169e01fc40a8c2f022a1dac70a867715b22b7c5718de515322b1455481c303964e2478d84d909a20c5430a8c4b004a28d44eb89ed147e27cc1e782ef113222744338f7901d6263c04480870a064cba1e7caa9158a21a498c82b9113101fe0869333169e0bd448e8bd101662fd40668bdd17f22f9c02887e30a4e1f941108e150cee2b645708a99196627dc4d783cf1636019c1c6925507a24be45bf960b062236b41fc8e11204206e44bc8ef5242a388c00b8577016e128478d803f00fe003c5db96892d951286414909912f90f465a78b1b071a019c92a86cb0de2315c7a1863b198a0a349658fc509b22dfc6d6897c879f4ccc17a891d019a2fe402880b30fc61f9481492f9079e24f49eb8cc4879f40a41e7954d242a3a4c01e958727790f3e5a78b7f062240a41dc801917a2385456b8d2f18662b7c5548ad913ee2a645718677021a2f745f3876b1fc2510c1e78de52712)) (q (ReplayFast.packedGroup 6 0xeec8838d110d8908b65bf8bdd118604aca828be7118604ac9da850b0a1e1a2c32b807b045a0a8c3279037073e0294053800f007a596c4728211059e0b54918825b2d1a150c7da87611fd21b12327cbf5104e2d9c5c892eb11ca0c5c57a864f169d230e5ee8b7f11862f9a56ac94b0d320ef448548ff862e0ff41b991409187244409588ff129608b41518ad5074a242c34a88c295ab1dac09588ff129608b41518ad527a2242c1d883bd09ce58e48104ad58ed6244409588ff129608b4151869512160db41d883bb09ce404c5a788df15aa333c5678b3091ff2f745bf88ff17cd2c8618b83791b8d23fe116876b202623fa1cfc3a9073e48c247fc91111ca4e7c18889c915ea0bd429dc82717e914ae27785df0aa508b609582a3128e359c1b6822d074a4ea41d883bb077a5414273853b16e62d6c5d58b43161e2e6404283fd0a5514ee273853b11fe2db4aae8b3916422c145b588bf24a114ee5d688bf0a7523fe3b588ff17262cfcb2f8b2691ff1dac488860f117e271c51a93c5152e27d45388aa518be58dc6768ca111fe540c5929077167914ee5d68b45165a2c449c98b9a845b359c0958947054608b434586572a0a180c1aed3a70ece1d7c09a8159032d08b60958d67054608b41cf83a907560d745b98b6d2aba2ce45908b050cce4944672435d9ace08b4a3883ab07520e7c0958b3b06ba2f4c5d68b45165a2c443078667062249449718b9b09921a54919435d97ba359c116839f07560db41ae8b4e845b04ac6b3836d054614ec5ba8b732aba2da45a8876b045a1a641db83bf274e2ce42738b212bb62daa116cb6916da2dd41518b05045a33965b58695227908b633384d709f208b47528b2114e20ed46598ce5167114ee5f38bdd0256359caa88bb70ed624444a382a30c1e45ac1db83bf09ce28d45018aa5274e14ec33188fea74f251c3018d550ebe03549d3516b8ed62444151916b227b251c30187670ebe04d47da8197007200dc89e88d1119e20fc44555518ed6244409586950d3245aa9e8c9110d324f4262fc60f0ed628d45018aa518be23fc5aa4d679ace2dfa9c9c60f24a30e249284d6782560a8c4a3890b0d164e4c34c8695003a1cac472939f06220ff43ac8d67165a2f4c5888bad1736135c9714d6797ba4e7c1fe83111222197c3b593c529fe359ca95d549164d53fe03383fd0622244430789c714c62bbc4fa8ce5253e1e1419f4759860e096c12e81b12876079c25682af0eb14f463b5916aa7274e4c095516ba0262e945db8b1b16ce13e48b553938546251c48586990d161a5432f88e5273e2f745f3831112221dac1ae93c5070a2e0c9c98b80a78b1dac5848b0b2727183c819d03311fd0d7659d876b06220d72915c1b924554d161b78373160d0d764888b1b00ce0cec1ae89f497132dd45e38b89168a2d045884dc1a2ae30aa527c31722923a32095c12b1b822f9c5fd932b17a22dfc527923107520efc2738540949f0e7c1da8a4e9b832f9c5fd88e5054604ac5e88dc112aa242c5bf93450d1e1a4c5ee939f2aa25bc4b15534582562f444729344a6570ec41dd956a9b8337045f35015a65623647354dc197f604ac472956b1e7e2dfc9a2901516362fd45ee8b4f00ce209c4598311269637041b98b66a02b0a8c34990c729fd370634786570caa3704053850f20294d165bf8f3f17ea2f745db8b4f104e1dac1889396a18f1a6c00c937f270a1572527c6dd17222d9cb7a8b34825704ac5e8464f940a37122a0cb912d122d3a095cbfb0a8223940958f3f16fe2e445a783110dba368c58d90370d262d9cb6e865700f639922a0cbe717f623940958f3f16fe2e445ee9013169e0c4436e8d8d0ed6455a095c54111ca04ac1b683bb074a0ef4a958bd109ce293c32786571923441c362464f8cbe1a3c32786dd2789293e5fd86dd2af104ae0958bd091ff183c3b589c518c2135c8ee8a4f0f0e217c9e8412b8a8223fc0958be691ff0a8c4a4890b0d1e1b143609627261e1974053938b0052009c78c845d007a15f42ea85c910b6231a095c2a3025623f636e8bfa82572524485812b17f64e7c79f8b7f17ba2edc8098b1b06221dac863913682574e7c32f869b17f63cfc5bf8bdd20262e94188966a80eb014c09580748a832f9c5e885411292324447288fd11fe4e7ca7f86571e2a167c37f8139026a2dfc0f683111e3a2fecb448b90a1ff0fdc87f4c918a82252472a86cb054623f447288ff273e4dfc5bf8c9103da0c449a28fa72ce14d1600c914d0ab217e4462852504ba00340f34c9197f62e4458d8b4f16830c446d1454199224e7c472854117ce0a8c48586cb1682195c03d8b7f03da0ea45fd8b9116ce5b7479f8e6496832f44ab583bf2a524d122a0cbe70cbe4e7c47286cb272618f4347869317ba58ac5e78d6716822c3426b8540ac572dfc5fd83111e7e5b9457a8a672c565a266d18b1aac572e0458380671cbd4e4e32f939f11ca1b2caec8bd1268b2dfc18896711dc22f743b58bfb1e7e5b9457a89c90c1e4d145c14c91a73e239436582a32d120db41dd83a5077a2414a95962b0caa13bc0f68b7327262c845828b510ed63242af9c76b2be558ae2739579179e58ac5b85689acce0c1caec567b97225b7458d8f3b169d59c65fd8bdd20262e9479f966b8ed6135c9f65667acc6599c37f56638b5a598ab33c13b026a) (ReplayFast.packedGroup 6 0x5572893d1271c31537e17288989c6738cc5a7537d8afe08fa719cbfb26fa2f445f390132a8e2e445ee8bf50dba101c413892d15ea2a6c5338e3329be33aab44ce552c154dd650a913326ea015ab3ad54717a21b745db900d14ce27e4aa0954995060ce29bec8e1273e5524b3a85cd0bae1c045f38bb717a2404c5ee8bfb0dba1dac53b937d174a1a6c3ed962b0aa62cd426481c92de559d6aa488e1273e23bc3e7937f2d022edcb3a8b90ad0315f4b90917eaceb2fec2038bd10dba2f745f3958b1eae56346c68a7b0bf22bd40338a9b1636386434d8b3500324532b29d58b17a2404c5fd8b671eae1b74b24c30f2729552647088ef0f9e59243938f47142a058c0b381691e720fb489986c7087a00a409b80572a915926470939f11de1f3caed8be7176e2f4401e901317222f745fd86dd2c76101c3b5958b17de3d5c4948a7b272a2bd41978a9b25a958ee574883f1e2251d479c97888337066c0999788abcb2e445b3836f061e101c5ee8be7166a56b473e881515d1576e01b81090d8a1b242cf8f391caa1bfc1f581391ebe5526a7f8583001a0a1aa7fc57f2c915166046969aa7a70bfc43c93bf095a3224b298ef2a2771a649614ce392222fea3e7c7cf17f12e1612e8259059a087a537ca6f14c52c9e18b9458961301bc00747cf8f9e4e7a48ec91125d62e123e7cbf905eb1f3c17a48bf87761f8448547cfacea2f9a17acbe716fe238417a47458d2a44ea17ad3d3123a2fec488871b0e321c0417a87cf117e1d145848bb72bde2c9a584c7d517b91d164a58ad516120eec48587450d2a007401e82fb0956340c12d4b278622183caa44b0992220ff418883232026338cb1d48bf92220c4480989c715de14ee29d929e8f9f244419182f506222c9c5848bb70c1e27a4517939d117e1f3c3ed8b98917f53fc30788bf2a9337fca95c4f9174953fe34a8603249a49ae00d92be964f252c56a8195077a1a64b3887dd003e4b0c07180e1012e00f403b82ff08ba49aa584c3fd062254ac3ee87db16122c2c593954917252c2648883110c1e22fc6ff94ff09f22c22a95c77d07fa0c4419195db007a2c2caf28b93003a1d64a9555e58d2a353492691d3102a579459355db9222252c188860f073e271c5778e2f253e1b2c40a8ba512961a5430192892bb6474a3acc3bb0eb2493217ac2f5176d57961b68e7ca4db2e448628b1a85eb183c188832317f624444f489c7145e2bbc9ce82f5007a20545d28d4d17ea209c81f4d4d928e1f6c3018d4c967f0bf4af2491da7a649b45f388e116fe2edc3b5832303da1c0459f962b11c6247259fc8e3167d24767d38bdb2a6e24741fe8eef2dd93bc64a483bb060e3ca439381691de12cfe5ed9537167e2c3ab3ac76b207d3a3e4678e8f119159c61de869b23a5597e89b8b1aac732c6c6fb8b66ac571a6c00c87e11efe1c9c0b3815d1dad2eb64308baca4db49b47eb5607a06a3c6a936cb7f176e183c9368bd0abcb1f7446455db893a2342ae1c30103ba48caae0c69703161d8aadcc4e300593c8e34b86031e45569e4be898112b6273c030833b067e0e0c0e75579888a579268ac5ff1a29559603486df0c6955767c6947d18963f34a9fc0690c6951f641581cb19154f4e0958bf8a2bb19948ae515f9f72457a69ac67b1a69463e8c781e6a5430e449504b3b861e2cea512c0092a7d1a1e3438a24a77705a4a3e52bb8c224eea4c7c315131d4a9e21092ba894320ac2505277870a49da850c6612141457e48892a68cd319a48af4759929a1d627afc10b27a51cde17d873689033d7c240518f9dba463a706c6751c19376628c8dd8aaa32434b5f4c0d88b23032a82c15f2b8153ee0af95c2a9e700dcb4054cb8cca581a64bc687192d51f601b94caa75f201c9d753a992924ea2a18c1f7286131361418c4ca0ef1ddc83b53bf8e964efa9ffc71b27fd51e6379971ca4a319f492854138cf623da9e8c77329f54f3e3438d9aa78b0e74a3e53bb921e51e2913c679244d4e663669398a6970c449a54dc5861e37124c7c615131d09be1ce826ea73b198c9ce53a786025dc285ec777217924c64298930a7430c44b3a4d239222348a9c9c3a129e5433634690cca47b19a491e53698c064e824b1c38b12c54d1610b8ffe918711bc46152fd92864bf2879c8ef21e54b8e2eb95a6a53300eca0951b58b1246d20abc15725314a6e158929aa59b312c4be8c1f20ee256a936c3110dba24448ab8e2ea4670ee49b4522d8bd6136a8b5c0690dbe468289ec70b217f05d439a507790d207ec3d1503390d247ec3d1502190ce307a80ec7731f1a510c650897d13123fa643681ff2ac93cee66d8dc99b1a45449a94dc7907205ca6b3c65727761972688c4ef245933b67908b5e99cb1a3c32b90bf0ca932d658d8b4f1e762e4262fcbf517ba2edc5f38bd1202632d45d24c5ba03a2f725d6c817259904ae470812a96eb2344793860496d356e45a74b5b867640a44fa412b91c604aa5a0cb91169e2fec5bf8bd116822c6a5a8d36504b52d1630d8dc8967f38bc68791369677019c1b98c5a965b1a6c9e74b018d322c021dbc699076e242a580c3bf1215230e9a283791601193eb4a926d10210d764a3860306ba242a095c12b17f50e7e331860f0ed640ca116c9470d2a242c9d3913c825704ac15188c30d16195c116894b15aa2394485836d074a))) (q (q (ReplayFast.packedGroup 6 0x18ec62dc0251476136a5c4c6550cae38cc287976e966f195432b930f1a01152616982d907c909262ad85590b461822098c549026209244708a888a9304c4124854911ca2cdc13746238c460cea59bcee111c225522a4c24911c21522512d32f17c915264718b7f17ce2fd4b0c8bfa84df2f44b3d8b7e826309245cb88e112aa09bc51288e52ada04c45c488e3246104c6347809f075604c432c8549121528965cb8b370d2609bc12488e514492cde137801f04922e5c4728131144b238c59b426f91c225545cb824902561c8c39083a911c63b2c01e959d04160d9c04f801d06c60b5416782dd2b0e204c12982af0d7e31e2098c26f013e0eac5128130966f2dfc5e88b4f0622316a124c8e104922cdca668aa2aedf441c9cdc6c927361b12a66c24911c2238cace8bd1166e255477088e5273e2fec5b38541861e15027acc65726e637747ac4b37849223844aa8b9711ca238cace8ecb17ce2e445ee8bf5166a2fbc59b8b4ea4ef2fb45a68b8f17e653345994ecb87523b2a33cc67924ed4dee230937aaebf205c6fa4b1d86de0ddc58e5745966a2fbc59bd58129992c7e59b8b5f16a62d84a668b1e90030dbc400573997be2f9c5ee8bd117ea2e945d68beeaa5707743cd40a582165484052846100ae0f9c09b8078a5b7195432b8ddd0ba21b22719c6550cae1314680d1070d910926472824911c63f5c48d83cb172e4b6c7198d01001e54ac898564195863b94b02c2ad03d154ae5cb868f2a565a24baf865726e61b0436280a72edd4b6e12488e31fae246c5cb97392c825d1400789052c0a1c8439192db297a596ab02cb972ee22b0cb0281e91caa589abb8d6890d8a1b04084857d2edf4ebc01e560585065814956880d06c615f4bb1c2dd11115d165cb88e31fae092448d83cb2e1a042c67094bd22615ce647182491fae246c5cb8d012e8a5ce4b4492db2e7a5d7e39087232dfe5d7615781e8ae7b195498786c0a5b70f2c8984d0191c63f5cb208b9684933f5c48d895511c62e5c680868f1dc23b2c1d496411c66003c1418f590e421c8c01e82052d1a06dc96d885d0b4e16ac12452dbab0e5c6a7acc65726e6576c0544e33ae1a042c670973d0216338463395db1e725a2496d4d019fae238c48d8bd10dba2e5c719801d2c825d747ac865f1a013d660048b972e725a24baf96270e421c8c28f8f58aebf0a0c1d49767040e52f4b46872128e95d7600797452e1a042c6708905120252f45c28edd28764b5ab20c91b0afe5904b4492e50d8e55bc081828110260b74baac3e52e9f0ac421e5745801e5c340858ce10a3e1954b9ec723007a0a04ac392d72e5f0ac463c4e339fae246c4718bd1172e1a4c1df972f1c665ce440a8be717ba361c5d2573985064ab4406857d261e222416e971b0ca9351604f8d44ae5f15fcb20968925ca1b1c833956f1dbe066c06e8653158e5bae2d584ecaa572e5cb20952b05062b0c956880d03d215f4444961f855a3b92a95c00f19ca55bc230970caa4340dc1d58faf0e4252f28d7cc5b17a124d649a8c530aee4b42843cd0306cd38ce007809902161964670851e9c575baca274b97972e2eda62fd08712512e5e4728be7235e38cc62f88e111c62e5c5e8860f2b162f7c3308bfb0dba2f745a78b671eae0c3c6c289c7174a298cb38965e972f23bc3e78e3318be46bc71588e111c654ac5e79521172d38ae22b83a506ca0d8cb38924326020fb48998f471c5554ae30788ef0f9e38cc22b83a506ca317c47091af2b16238c330939f1fae1b745ee8f571b0a2e94b388b1b2486019ca5783ef14f511cea958472a35f2f4430788ef0f9e38cc62f88e311c246bc5f3972f273e19845fd86dd17ba1dacb0f572f91c2252418387dd07763bc4b33968128ea1b1441f81092deb2ba401e561f966a2d9c0e48371061e42bc65d9671163546be71988ef0f9e115c1d283632eae00a4015883d2e52545c8f194530fba3bc48d74c5f91ca317a72dcbdd19d62fd262fc8e318be2f7c470931717a22fecac593972c3e1b744928af515362d3c5ee832f0f11317e47088e311de1f3c1e58bd10cc2183c5fd86dd273e2f9c5ee8bf518be1dac4138e5b22622d9c187972f0fc258ac8634e5b97ea238c5ee882717ce38cc4708bd10dba198447787cf08ae0e9468483632eae01ec01585772dea396c59a96051c32582c54b86c11a5e1c047f2572f9636019c1b98c59226e311480687090e1629a426c840f081a0f3c4c54e5b9a12115c99d800f012e396c58d83ef226e343c496561f8cc21b746f38a6715ea587ab96c57d0d8d3d267a4880aae4b299c4e491d98c660c6c18c91d8ae433d5c5fd571d86362582b81c8fd17a1367614197032a2a21dc01e810907d636749555719aa8e34c63078d30ae2f01bc04a8056ae0721e41409514adf74ba40164c7990ba582c63c56f58afe590442e960b0b564b948338f5d0e4d59062bf8e231dea5a54b20937eade70b4c12a4e3391ca38ca6ded2ab005a040c2454aa397ce2e445fd8bf517de2d9c59a95e72b0236f45518df498d331a423556eb8d7a0fa2b72d133050d5b6e1768b349b472fec58d84070dba368c46b8928ac5313fcb1441c592ee25f400a81c5045d5b2ea8680dead872cb45d256bf82060fb2719c8e31c655a9618789c8ad47336c933568b8dbe05e439a4e3391c238caaaeca991966) (ReplayFast.packedGroup 6 0x4b9437584ed15a22b1ca3985229d7b205442f8be7176e2e949d28bdc9d0315f4a5e4b9bacaa09ec94d83ea972f0c3c1b78c5e95cf270c084954f2a4e003a4e1c03700724df2459c10908c644cc7da852c826300e4aed40a5972e0294098812b0e421c8c47288b30d1e270c926956a9387238c472939f11c24cac01e89c32ad61f8417d8be72ad62f447408b7f17ea2fec5b38bdd07fa1b745738af5153627e4675934903722d469198b1a93871a3c843845d06ca0d8c329820b059a006c12488fb1d7922ce4728b97026204ac3918721014a22ccab589490776493418387dd0d263a3c00e8b509167238c9cf88e1026204ac3808bd113862fec33a8f3f17362e7c4598b989da72494765cbf51c67209c5ee49c397a22fec36e89c31b9f38bc5bf49c395f22a4c39989c317e9361e033833e9a5b00a4013885c843b0b6c4094131814a2e5c0988ed311c234b4347821d0e421c8c47288e31b9e2524b3887db003638cc6c3803d04fa116417f83e528be10647d68ef29c671c8c390800b021600f49b7951b0ca658626e7c3cb2a7908765cb8d2d0d1e238410e8ed302620f2c0528b890caa195cb38809d11c6143c2858ddd007a003c22c827d07ca105ca9e4d2d843a2384471958c9a3f2cd45b38bdd1c4e0dc40e4830f2f1508764708131014a2e5c10e868f1a3e59c4765865726e638cc8838d2d2602002422d80a89a3f2e5c10e88e11da6029483787210e46373c47288e3007a116414093772eae4d94015857703d22044aca85ab1a3d41be34786550cae143c2858d2d0506544447288e3007a1164b209377245e3eb60f48f6a9a5b003ca92970d08b23d7a10ec8e11da604c40528b9711c634b410e8ecb8e421c8c01e84590bc1373e39187212b665c3210ecb972c4e39547d68dcf001a0a0c6ce968103d2147c0db95f9043a444ca8d4dcf9d9620f46e74d2d91c2238c0528b971a5a23848374ecb972e3b2cb134ed391ca2e5c05288e1077604c447194cd0e421c8c8f095210d1e1f848e986fb007a116417d8ed32a4609f410282deaa47361c085913307da079cb794ed380323b4c91955218776567492683070fba1a4c00e825b04ba340c01e82d3040a50ec1f251e1972e5334391872111c6029447083bb23c21a3c3f091d317a200f422c82fb05024ddc1f2975726ca0fbc2bb82552df206e440a8bfb0dba24b457a8a9b1cb7396c5f351e1972e5334391872111c6029447083bb1a5a493418387dd23c21a4c00e825b04ba340cb86952e9a5b1c8c390803d2a4611649bb8d2d2e3553364718b97014a23841dd81312c76589ca669520ac77238c5cb80a511c20eec098868f0fc24dcc8e98657218e441c7cd9300a99b2e5c05288e1077604c4b1394cd20df238c052906f2ee20a0c9569707101a15f422c8888ac33015c20d8078abcb2d345b2830f169a2d9458c956d86e63842a91c03d08b20a04b86800f0afe310c4098d2d902a217c5f38bf517ba1dac6965521ab3a53364a483070fba599a9d8c039006e042411f82870b3e3db2837cb9726fe04c405296272d123bd48374ecb8dfe066e08192cf0d9104c6052845711c22e5c1d28d09014e2bf41b18faf11c604c43908653007a4d94b2d82cd05a64ddc1f283ed28be1afc76284c7095613744a4959c826304c4052845711c2238c1d28b971a12029c765836303365632765c68f19ca4dcc82f803c83375d5c015857728ea16b495691e282632e5c05283a51a12029c22b8afd1d964dec99d803d001e15e428a86c90d82040c47086ff0b4a16a42d685dd158e1bec4a483070fba2342052c0a511ca55ac5cb80a50256239447093b11682238c9cf87230e4204c41df819b299a1cfc5fd54cd95ea281401e96dd17225634a908b6683372fec5a094cd140600f4b6e8b9116ce066ca90c2fd24fa07ac9fa54cd9e7e336c50795232dce2054b6c900f2402097ca29880ca76323844728b97014a04ac39187211682421e04f83ab210e3eba87fc2fd1acf082c12d419b96fe5b745f38b9117a22e945fd90ff17b902960988b97033623849cf88e511c602946b387210e463b86a668bfa9acf029447088e311ca2e5c6b3868f033604c4770956c814b238447188e5273e04c46b387db172e1a3c0cd9521003657949d8956f08c20294b0c850b0ab213245c88bfb17de2f742039704ac334dbc00786532d594ec647188e511c21a3c67293732bb652f4b7f8edd276207a2af2d32f2ade3b82ab6d5ad17f5546ebc383eaa3c315fcab7887923c15336af2803ca65f11842f04f5991a2231c168830893c32f6c5d184d713c1066e0988b971ace23945e8932f11c21d0c5fd8b671eb21504390872303354cbe5e88b970262359c47288e10e8653349978bfa83371a3c47283bf003200f417e819b27ea3b5c07182d30132547403b4f5991c21a3c4728f5926e6195432b83bf2bb6142c04c803d001e0bf410293f4a99b238434788e5077e5334770d63b26e63b82a66c7210e4600f42f082fd1a064fd23a1c68f07523b2c3a1937b1d8f4dcc6b64d87801e02a47634d6791ca04c44708bfb17a2238c5ee8be7174a361c40a958d172e359c57481732a354cbe2a08b66a46357e43644d67ac7648c23a1cecb075237a432e8d6706ca081c36484631a06042c3a15231ad023b86aed803c9d970ea49bd956e8a8315045a74d018c26)) (q (ReplayFast.packedGroup 6 0x9361d28457014a252c47188e5260229ac76f8ad5032a1a6412787e701c508b647188e511c202942908947045a1c6438d84730a461a543ed860312164afcb28824d078203543a291d51f6909363ed965128460932291c473014a08b438d87190a42238c472939f11c23b8423980a5045a1c6c38c8521128e238c47288e10fba2e6c00e803d05fa1d7429196512a1e477c3008257167e0abc42d452385fa1f7447188e511c259ec2918a75167d1d7646185e088e7029411687190a42251c23986950fb6180c4859471257d11ce052822d0e02148447188e10d4e4eb4997846117be2fec5f38bb7174a2f745f7939d137229c21e2cdc1007908b629083cb11c6239447080a50eba08b41e28473116756b44f04473878a02944718521045a23843ae958b128e23949cf88ef0fba2e6c00e8473116610fc89248b397361f744a388e311ca2384980810902065644291803d0bf6589c3b38fb5120a0c0c12e82af1e4d148e17e967b11923bccb56885a88e751249b08ba3176a2f94187839e878b02944718521045a1d745ef88e5163a0f1481885fb0076251c36093c70baa528a116c7db04590f1647088e3014a22cc01e84612a9e4c0429089470a4611cc5359591248624143b3876306d6180435e821109da0f12239cb1d11c61d7405288b3007a11845ef83ab20be4ac41b1807b03d62f9c5db90132bde11ca58ec0a5116614844a388e30fba37045cd822d007a17ec58e810b2b22490c3b28de90dd63ed410384ed060651cc4674b1d8d8a1b247da83031ab129ae980924306c91d7629083cb11c6239447080a52d021d74b95827b107e513c6218ae9086e14949b48a6b163a2e6e4a387dd160129aeb40803d15ce230e21f91268ebb029499788b30079148647188e5273e2384052872b0d4e14842938a6b0e321c6c01e8b9b265608846e08b670eba230a6e0c3a926f52e6e471871b11c21c6401e88e51d7a0a045cd92d12f06477c8374b9b87ca0fb408186bb0d7e5d3c75b4a6b91c2238c9cf8a6b2b162f7c5cd8b67061e404c5fa8b9117ba37045fd4b9b94d61bec29088e3273e02944598b9b08c252f4bbf932b014a238ca5e85f70d2a1f84a79810b07c24df400785d1040e1b04b468fb4a9e71b143648d650ba2154a5cdc0a511c222cc4718a6b0df614849cf93012a9e2e6c995537d8bee1a5447195bf086e1af49e38552a6572f9c5fa8b912e8a2f725cdc3a92d0653cc99d977f001d29ae47188e511c202945358deb15862e6cbc182dd20df21741588ad11f5b4ebca8d4ac39bd64c04aa78103288e41bcba784931586003a6f5c02b0dd651d2535c0a50a421a5447088e3273e22cc7eb8fad297a17dcb60857d0d961bac7da8ad12caa217c643881514d62f9c5fa8b911bd62f72535c7e10aa6156c264801917ce2edc5fa8b9117ba2c6c3b58d89080e0e1446b8a6a9f5b029447088b30a42239498081031dbe3eb499596c10afa1bac7da94472e9e513a995c03d05024ddc1f293652ef13eb634a87e107525a0c48583652d821d5c59692428a4323844718bfb0a421c049be4ebd88c24ddc14093651a320dac1b183ab1e79148647088e31a52029447088e311ca4cac7d685210a463af49724fadac463eb49688b9b2f0613b4140885d055e0ac456395992eb53eb6aa7977b1f5a444c7648f7b1d7a4d94bba5623ac464b445cd978309da0a0442e82af05622b1c96b9690ac47553cbbd8fad22260a0c7bd8fb51d7a4d94b46532b814a238447188e51166444c3778fb504f63af4a5e932b2a9e5d3c249906f2c453af67da827b0dde1bac75e857d26565d3c4084f55a8a63c4440742df85be0f941f682a91ea95e1e5f38ba52f0b2fd47308bdc96934c5c5a48be6a4d7252c34a88bf15aa49aabaac5fd0e92517cac6978900595bf676e802d283e5684007977f007909363ed824d007a233c46882d72cb729d4baa5651a3be596c23554238fb6093401e8879119d4b4637585772dfa477c23582d510253ade96880cd2ca12e6e235871b02123adc5cd9422af07561cb2a846b1f6a1c6ca3a512797f644965db8b9116ce2d3c58d8407167537ae8938b3491872f9c5db8bf517222f745fd8b4f1636230c4138407061e45043338a6b23c237ac26c86e713f627f46308ac5135e51f497391248ebb1a543f0801916020efc95f875d25855dfe2fb85091ea256fabbec76b153a1e1a8f7c60f23dd5dee38d8ae6aef3553c01d906f001e5dd6aca9773952a5afeb5f84929a3f2f7cac58be7176e2e945a784f91a3d1d664a387dd0eb22c0400e577189a6262a818c6cb2bde40c2bb7cf5f001d40c68578bdc963b27845f38ba517222f745b38b4f166a101c58e830f2061589eb1386990ebd5c6e184829f05520f92b82c3ef2c815bce15781e6adcf3ed4abd56adae9e5e02b3dc03700760b5c9b283ed07ca095c0818492acb70b3c4675641976e2d9c5a78deb163558ee41c8ae8ac4f1d94ac886c4ac33319c13e82732af6003aac6c2f72eed1f9e3f38251095544ee1de81952275548e0c9813caa4309ec7288810a99b2fec9becbe7176e404caf78ba517ea2f746ca92c71cc14d263758fb528be4cac22d8459007a3af6b2a8ebd27b14cae7da926f1d923eb28f0c30f2691444e63386c12d8251d47d6803d189a3b941568ac2a0df15fc9728fb52536513a7d6c00f0afe) (ReplayFast.packedGroup 6 0x1b02461d2491c6d04c60cd8f9b11c204ac4f087bd0f92567409589e10f7a1f2c09888e102562394461803d2e165d748c249e18336238409589b98ea2116c461c8e52bb504c60cd8f9b11c204ac09887c90f7a567409587bd11c2066c461810b07c2003c97296891885230e09587bd11c2066c36486c50b3e15fcb4486ff2b0e04e4bb7413191c2066c095875111ca04c23a8c24f1a06321c3d9454d8272546c7af447385ba221a0cdc12b08e61f0c2a68d3d0335153623988e12a9e04ac3e1854d007200ec43d812d040a34943d885170b96003c7bd8209036a3b641f681030ea22524a2f92c9118d1d463e1971b1d4621345e88ba517f62f7436e84d72c29153609587c3033715343a8894911c2553c09587c30336003c1168e552762093c01e850d05fe21f4747454d82561f0c2a687519aee00f408493008a9b2384aa7812b0f86066c007822d0a9a131411f86c910fa040c3d986ff059a16b42d288ca845b1b043628109045a093a0cdd54f0e86066c788454d91c2395409587c30f6e1ec443e9365050e04244728f3907d111ce095854d11c2553c23987510072146c32a865d0d2602a41d2836311c6240410a937f28e61ec23a8c12b0a9a238423988e511c61d444619301021200f4b85827d04260f9420c81e9193e5672461c12b11c211ccaa788e313721d46aa7812b0e865a2436092e510061d42239c12b0a9a2384aa789e108e6238c4618ac316922c740964b8991f612925a4c00d1aca238476c820928be169459fd59d16171444a134ac38256003c9bf8a6b8a2e308a239c9e1025615344708a6b11c62b0c58e800d0256238472a88e3262e562c36585e1078214743d7888705a23dac16b81b907ca0fbc20b81e9273e11cca948bfb124a2bd453389f9161618d459bc06716352c2e46e860f1b0e2c2a561ca6b02562384aa788e3001e2b0c58ec7c92b392b0e2f08aad8a1a5672551c3bb041a0bec12a4a6b93c204ac2a688e114d65a243a14a6b91c21d0c421975693c315340958c6713c222cc00786c100761754102856f0ba237843e5945f20b21ee24f0c54d11c2319c09586c10d8a157c08489e12b1600f4b0c8a6b001e160c47283e52e16084c01588e307de06e40f4918f1aea1f2c126885f218e2fd45518bef256a2f72551caad155e27e457b95bb2bc929aeb0c957b08320f924f0c54d18ce4b94a3a84191d92003a4dcd4c30caa24042f0475d89265c2a2a6c54d007600e4471812b0eba1f242888d250b9e26e4470954f13c200346418d65284d27869bf945693731534095875d0f920814360475d8a9a238c09588e10eba230cace475d91c21d72461cf2505ea5a223aec8e3025615343ae959c91833fac5ce48b3807600e47a886c08fcf2e945a78b35163649445ee475d98ce21fc97287508a9b238c09588e111ca553caed875d0f921534b448f390e860f9401e85e104fa4a1a2a6c12b0eba1f24980810311c22394aed954f0a9a00f42f096190a1a003c1f2849327551d7647088e30eba2384471854d2b391d76b44959d02561d0e573952c8bc31edc3d882db110d16e63e5820d0f6d1536aa7812b15ce4b940078523ada63dea290c88723990f063d98213036a5c521aec7b92d3a06d4b8942f58de2314c62b86f3185e09ec71542df97ea2f7440b8bee849f1edc9b287b0849b1474641800e845b131400742058baa17443d8412d8f6617643db412b814a23bc9cf812d05ea1c5c095412d91c6239447080a5045a1c5c34593b50cae0f14102894b049a4dcc9d4812d007a11641e0424d8e2e195c1e2973d261e1bac7da945f0a9a0f9422b8459166e00f40ca85cb0ecd0816052822d0e2e1a2c32b88e3049a08143ed835c840b08b4052868b0e2e09349b98657078a00f412793b50a16238c47288e1040a543c8ef82cf05be2e2455184738fc20efc9b342df9bd65cacb2a8ad1004e5d3c7d642058e2e195c1e2803d2a9e2b0c00786fb04fa0b7c1028aa2878b04240b29300849f23944708ce50e86029ca5e96ff152a5dcc1f2424d845a029438b93b509de1a2c1e588e311ca2384b9e930f0dd61bbc7da86c90a9a04241268b37049e2e6c7aa88b2849f1b240848b490b722b0a126c0a5045a1c5c9da930f0d920424345973d1f6a153437786cb11c623944709037032e09344a38f550ece562c2fd803d078a11841f283ef17f624a457a8a9b2a322f72126c0a5045a1c5c9da930f0d920424345973d1f6a153432b88e3273e0934a5e8c8706c2230455d968d265509364708717276a4c3c364810911c623949cf8ac326560ea41e285152ecd08b647280a5045a252c126824f0e021c6438d84730d2a00f4baa926b120630341f7945f0dd61da40ca964088e756cc47188e511c253343ac803d0bc2347a127c22d049a02944a583cb11c62394470824f0d2a22fc9d4953c8783517c980954f08e60f9408481030df62154b7e424f845a093447188e511c2029412783c11a3e5a04b95883f08e62ba4b2644739bd65d5a1e0c3cb11c608b412688e511c2093c89889e0849f08b447188e511c202943ac824f08b634a49a49112849f029411688e111c623943ac83bb2602040c127945f005a0c04b09424f9bd634a2126c0a51296115c1d28d0906c6093c9d683a508ae02944a58a6b049a065434b812d28be129a127c2d3059a0fb425581952485)))) (q (q (q (ReplayFast.packedGroup 6 0x1434ac5875d17f63b8cadd48c185a20b343d9475d95ea2a6c244cbf517de2f749488ba4847f0b4c16b87b28337238409581310bb6175c3d887c90f963e8cb87803b007223940cd8ac3042a11ac244419b8256239409885d70bb63e8c3d885d30e3200ec01c819b1e4a2b44b4485ab0b1629ac007419b8e3200ec01c8855021a29ac007858b1caa3ce414392d6826304c4095819b047e1f0c4a3887b0bf6081446788c7055608b2291cbb7169e2d9c7908b1a89133b641f793172b162fec2918926847f066c0988489047e1b042e493c6847f066c09584890f9204c44708b2f11c608fcac588c0891304ac098819b165e1224471800d047e2384096820504121b043658d65163e1d72597c51b27691d76ac5875c963f17dc5854489825604c40cd823f007623842448b1f0f7a21540868a6b001e042caa786c908ae17546214b1f8256081436086c90dd6042c0078517098e1ec42e78a2911c613b2514cad512961a542ad88bf00351226095819b026208fc47084890f7a21540868a6b001e042c09587c90f7a238448092db2b16319c460c6cb0ebb2f745db8bf517f64f2c5d2448982622384095819b11ca08fcac588ef040a1b0436486cb0dd6042c00788c30a2e131c3d884c910be173c3ae88e309124c5c46089248ebb1b2c9cf88e309da1a542ad875d17f626e62038b9091832bd457b8a9b158a23045fa8df5166923065978b868ebb562c00c8bfb12522bd45338483acbe2eda11fc57d10fe4f7c116cfb50d81066e098812b09061f0c3ae819b001a35dc01e81092735066e095813109061d744a387c30336003c11696e70dd608fca2f8305145200f422d8d5b1d8508fe098812b09061d740cd800f2dce26e4514823f098a2302514c7c3006e09cc3a883e4918326e409584830f8604c43ae819b1186238447287b1049e1edc43e810911820f9a4dcc12b09061f0c098875d033608b400796e711862384472894705524a6c464887d007a08fc08484c526021edc460c43f08c608645cd91268ebb21d4b95852184f620fc406435d801a002401b845b110e0d72246c1b103661ecc23983e489071234006813111c2120cac5812b11ca4e7c47193172736042401e970b037214843e587c911f6240448181e9285e00ac15689b90c0e30349e386cb17f6249457a89f90e872e449ac8b668a8f4b544604521801a4e6c084803d042609f4b8588e311ca23842f0875107820b441f28521055a252c56a81e90776096c4858547003914860068d1f0b061b0436486ef02121d72246c13111c2120c095848d0f7a21543e588e50336079400788c30e865b9c01595a1083200f408495cf0a41230ea6193b48e871d0c24645218336003c3e587bd11ca079447088550d921b142628fb50a4209cc99083e88e871d0c09588e50f921f2c00f813111f62404481942f1372230c76f96cb2b21230e980951b118526e64dc8a2926011d0e09587c9026223844728d1f0c0e0fbc24187bd262e1f2cac593c70d961d0a514d6592a7526e623088c382b600f2246c4830262238409585e111ca066ca61800f045a131428686cb0dd63ed411f80370ea2230c4718855091a252cad0945f29060792246c13111c23ed413986ef0d960f9409587b310be239447783ef09264e7c4dc848d06d60d8c1d5940893730b44b3d8255077e0072461c27311ca562c166820d11c64c5c42a81e505660fbc3a1cbfb1252148e57a8a9b17ba5514597448da62e562c2448bf5175e3acc30795a5163e4f2c1878b9d22462c92244d2772891120e098812b090612243e488e1091a5cac47d8901285e056c01e970b055e4612246cae70a45122624182830262238409588ef2e5623949cf88e3091210fc3a8846308b604241f583ef055a06dc104848c89132b9c3a182af2e15120e09584830f921ef409888e11bd65cac30384891186319c937803d25364612461d6d3001e15fc5684489ae56009c47288e1006e270cbbd800f1ebe056c03c88fb0d321d9a241c13111c204ac6f5972b11ca009c244803713865dec0078f5f02ca116c03c84830d2633e2244c7512a9e1d0c00788450afe00f44408ad0890704ac09888e11bd62394b958027090623bc01b89c32ef6003ca008f5f087e05940ad926f0d96016403c83ef273e238c24487b70a3a3b5c246c48d17ea2e4459a8bdd104e28a2246d44917e64d845998b8f1ec60c3c1b78cfc8913238c9cf88ef03d6086476b848917ea2e445b38bdd104e49f4845926689132ed49b08b8f17460c3c1b786632019120e24187510e865d3ca23448388c65dea0cdc10b1186319a098c12b02621f0c0cd8be5001200346bb89b9007221ec69e812d1a4a1ec41048215036a524400f846b015e23944a488cf091a1224241890b07d6565c34f4d298f5e232a68fc0291e6d2f9609581310f8626e443d82050f621b2428b9556937304c4470819b02561f0c4dc4b3f969e2fbc5ee876d2ca52b0e2be8d1e82632384561813102562f944718b1d26fe4e14095812d04122cfa68fc87f190933962ea85d11bc12d2613b83ea958704c401d819b02562d2422b8ac30baa0814621c5d123992b0e098812b11c21b043648e550206042c016800f1586138428b84c697cb04ac47189e0969304ac0cd813111c2239401d803908d6238c4f08ac30216319c72a8f3920052786792857d2d12) (ReplayFast.packedGroup 6 0x4e04a6a461b89fe140430d8c710c890fce93c8c4b07e611e2801c3f3189537de17696cc838319843078e151c3a2b6456f8ad715c232dc6598aa91a5e2a4c842858f1bce436c83f8df720921cd40468501023641940e09077000d0706045850109fe02346378e1515be2aa456c8cb30cc2183c3b58f8d038221a498c4ebd8f96240a21dc60f15b22b5c51a8d2f0eee41fca2c90da82671294255945f19120ac4099843a9c7f134492e92d48c37186c46e837b1d7a38fa0e0c4ff011a022c966914b105607046f24fad95320dec18b844123f228d41a991e724ba4c9c8b84c038f9a300a7d3c8bb059620327d1d26909513cd679a86c884af006412b4f638f8a01427aac3a7003243fa7a8c38526953cf60ee82549e6b1744262939a99870ee479a47fd998623ca3fdc7fb0ff93cde98b8a9919b62494ab4458f8b2a163c3994bed97da1db45ed4f218a1a131a777c8611892226414993e69dc74b9436086c50aee03f4788966c9dc35aec1eb4ed783d6342a2f4cfb9240a17a2761c39d06c93af62248c6e9d670c0c0ed825c9d4723c463a93889cbb0c0c12e82af119538ae083939a8ff7234c3fd47918602128c11982b2821b1e440864e0b902e42b44784a6b94d600f26f4c1891cb920765f58bd9103a2fda6bbc40721b93466286855299fb3c542c1939b00524e2a601c20d0f692ebe26287b09713490c1b54b1f880e2e5a576ca9b19d52786095848d13c1299624682050d91240e440928e91f71474127487d841e0ea43aed36b1d5514f610284c5049d0d763e5820f0752503c3db8c871d550796440881283373464007413182620d7438d812b03ca1f0c0cd87231de205a4084803715da14f443a9527239d14f6095819b03ca0d7401b81310e361c8c08481690f863bc4576853d11ca12343808749142a0fb41f781b50f6e1474b3896408e9300dc5f2453d8f86003410c87b310ea2f921aec12b026207943e1848d06ba0f066bb803c86bb066c09581e50f862524098848d049e0d7439385190ea233f458f800e86bb1234b88887d05fe358c77987492eed079609881e502d20424095819b02ba00dc1ae87cb226623ec481958e86bb238c09881e50e46238438d80390e020f041ae84ef0a3a131483386cb0eb90d7609881e50e361c8c1e08fa702d204241ae95270256059c38087b10a7a003c68c80571012016483386cb176e2f445fa8ba51bce2994705453d8afe131c29e9066878304c40f28723033605a4084835d2a4e04ac616871b02ce1c041e0800f00ae2854bab8059026e15dc03c90672c561b2c6b285a5284e13bcb8c8bb695db0e949e1475d976e2f445fa8bfb174a2f7441386688a7b16a427643c186ba15fc09881e50256066c0b490670a1a131c2d4975686bb04c40f2816902121c8c01b819b02562f9401b8039110e00341ae916307810f7e14f828683cb07944708131025614f43de8eb307be2b0c01e43df825604c40cd81e511c214f43de8eb3007a23843de8eb30f965c3c2e985db1e4a4f7c10c881315da31e422b83a507be2e2229ec48d11c63acc01e41e591c204ac29e87bd0f921f2c0cd813111ca079447d89030eba1c64ace475d807a5c2cb028c0c83cb04ac29e87bd0f925674095853d0f961ef447281e510aa1f240cd81310e2e1c6401e84592b421d74007851d180634623aecfb5033604ac0988719007a14f43de8855021a002c3ae87ad098a2eba6edd0130fcd2ebe0cd812b02621c6401e845912961c5c472853d0f921f2c00f87012b52240c89d970518191d7622c8c03098e1afc2b98f6c8a7b04ac098848d0ea200f411f8d191182093c0cd88e50eba0034b85821307da0f9447186bb0d7e517c42a96050776096c29e824d09d21c5c30585ae8ebb04ac098848d0ea200f411f8d19049e310ca6183e5025608fc68c813103362b5479e88e50e020fbcae59640833704c4095819b0f862384246875d001a35dc01e871b021205a450a952711ca3ce468f8dda8ebb04ac098819b0f861234470870111ca1d7443a8fd30a4213bca8b8103175e1c6c3918de9001e15fc286906710163e9c3658815176e404c5c88b4f17f619047779266975f1d445d7803c8ebb04ac098819b0eba00dc084816917c91d763e188e5091a23843a8875d001e00f458fc23f1a311d763e1848d0ea2002c01e8c4310fa08fc460894711c6596c464448d8bae176c3d8419b91c2066c098812b11ca2c7c471848d0f921d7408481692a4e38aa3aec12b0262066c4728b1f11c612343e4939f007a3acc3ae448d891a00dc08481692a4e221c1e0448d8ea200f4b85827d1d665afc2464b1f825623940cd8131163e1ef475e8ea31d6600f40848de9001e15fc8339689101604343d48ac69d7b04ac58f87bd033604c475197111d674614440828110261afcb97951a9d4704ac58f8e378f921ef44728e2b969e1d765fd958b0eba4c5c6148b9098871c9ca61824e963f2c7c0cd81310256310c7158727049e1d44b8694c29c57310c58f88e5026204240b48de9001e15fc8338f3907cd37a60b3816926e933f63938fff049d310e58f819b026204ac2f08c43006e3d1c11f87511a32530a621c19b02624eec01e4be5adca0fb258fc12b033604c438d87512e222ebc4718b1e975f220414088131a324b3a58fc12b033604c438d8751049e00f411f8d19001e)) (q (ReplayFast.packedGroup 6 0x209c8258cea9c3700f443d8d249c1b02540c48eda9c170e3418a805b067934465ee9013269257bc6224c9d8cca2b6456b8ae1196634bc5498e9729c21ccc2648d109887173c2ed8766980b399c6f24b978e562edc7c28e0c95f718445e14a7b839239d465e806100d245b2525cbdd17ea2f0c4708bfb283a1b4c9e59615176e3af48588b2f13c3301432b45e984de242c353812b0262238c5bf88e1273e2f7443e8bfb19c62d9c1fe89e11296251c5c896dd17ea0dbc2f48c2b104e4d2c57a8aef15f6432402c806700c201a454d89f9141a25cc58d8e1b240236a40e182b702da4a44b6149e184de04ac9cf813116fe23845fd83fd10fa2d9c67188e317ba23944858bd10dba38bc57a8a6713f2478458d8b97249a2fd44138a4b176e2cfcaa08a7b1d7a27849a480592d0e00f2525c26f121604ac0988b7f11c24e7c4718bdd10fa2d9c5cb924d17ea2fec1fe8bd10dba38bc57a89f923c22c6c5258c43193a027401e824f1d7a144cace4c9da00219647248ba49887238409589e10e42309cace4b9797f60ff45e886dd1c5e2bd44fc91e116362bec4b98ce306222e444aa836f172e36a48c4967500b205b469e80dd180b027401e426f87520eec60281312dba2e441da8b4f16ce0efc58d8b7f07e22cec1378bb6980b0ed45a783a916ce0c3c1df8b1b07762e441b68bc30c2223845fd941d080e1b4c8628b6913ea30144e3426f969e2d9c1878b91163604c45bf83f1218a27d46198dc500f633e41374c0591ca2d3c1d48b67061e0efc58d806707762e444718bdd11c21dac3b68bfb17ce2fbc2a084070da63af45e890c5216227f48368cbf1cbe2e925f5c3b91db52eb68cc833a8c9b1c8432685e0852f2fec473829693cb404c81b8bb6903705140a18354852f2fe45fd881b175a27945fa8bdd08de2f7c5f38b6717de2f44b9c95072b02339c40b8e150a4e32b414b92e11c162b6456f85e515322b141e795d11132134414982ef1d5a140a5d6cbf511d21c5c39586a716ce2fbc5ee9507176e55345a7955b0eda205c47892e1193a0c3c56c8a831966466486e49e590362fd44f287210e461c045f78bdd17a2541c01e92e11c2a06e456c8adf15c22a645628a932ba24d2428994ed103e0ad440b846f110a391459a87cd05f6300c919885f16362264b458ee893cb1c045fe88f115b22b5c54c8cb31a5e2ff45b38bef17ba2f445db95d125c23f9404594ed22d630ea40dcfa917f227945fa8bdf10361c5c5ee870117ce2d9c5c89507176e23c4ac0928f06f62b5ca848c331a5e186a40dcb6717d618f45ef870117ce2fbc5c88bdd17a2566ca838e152b022eb46568e0b09b2134456f8ae10bca2b145498503103649eca5a4beb97fa2f9c5f78bd1052e2eda4f2c9e517f52f563328b8293cb239c4f24b5fa4f222724f2cbf517f62f745fc89e50e562fbc3538b671722541ca76961715b227dc1bd88170eda0c3c96749e596be2f744f2832317de2fe440b876d2ba61c045b38b9117a2566c5bf95071c2a136426892e115b22b5c5708ae318662a4c4b9927b1f5927965f78bdd17f2205c602927f13ca2e44a548b4e96bf23a45f78bdd17f2205c3b68701180a23cc93f8de315c227940dc8a9307de28545c88bd1169e541c9a4927b22e630ec59a803f0f9a1234b858c4293cb4c1c5f58b5f13ca2f545a386f7061e49da983cbdd17f21db460288f31bc62b644fb8b67169e2a0c9835349aa8a2f721bcc379162d2bae41f8aeb11914d1e15582b109514cbe56c91be808f011c1ec50598cca0dec97a9058a657279c1354e3f9032207c71f8f4aa0b319946078ad71a5e30cc56f8aa915b2336c1bd91bb20b14c06411882513014b6e5918395160d4b5e1718988a4df4b9c24a8896a37720b48dd505999b64bfc332860f130249bc94288db09fe4162968d11f1cd94b3e7ef8c9ca51f1e846559616a4ef2a0c86e526f8c1e19948d587750eee431c0189346a4d7183c1ba948715b22b5c54c8cb313ee34bca21916b1f1a31c481b898a87a306241e852699dbe0372928c3170eda4e52924c4c50a3928be5178646a45b213c46552058f761ec28eac4c90c75473e33f86771619465e04e9196a2bf2de45b98b7d2db24bb27a2ccb313ee55243194c7f8afa31fc9ef8f4520361eca6c1cfb91b06457a832d06516e144964349124a0cb2df4b6c91a116e623c456c8cdb15325a145bc812120c947360da8218a36748cc0d8821ea31f4c5c6c75163881a24b2893c76d24e142d64c087792169444e1ba9126a18f26044be89612226022c8814f3b8dba3cea777c6db12f936ae150828698e31404863429791e22b7c56288610c1e1dcc56b8d2f15523284b148c491b562b6481b81ff18e2307c86d89cd052e205c970955d1ddd290e52189d090370bac40d8898a277226444b919d24f1449e18791aaa24b07fc98c4a9d9f1a2a7440f4f9f841e3e7a761c09b1d85444e4c4895b0116498a863c70920fd2dde5bb844116bd42b6104812ca117135cab350779742135c5ec4e4989de392240ecbf717d624343b9860f0dba2f6440e9429272e2bd418d831914e65c9481b898d22964d72837c911062e460a832c76b2c6e1b7467592ed14fe0a644888410a0b3471c1a787a4a06f1c2c8d94c0986f6302214bc70b12d2307c51d922d2c1a1cb414b8fcca03b0c3c8b5901ca063) (ReplayFast.packedGroup 6 0x62406185f5001e143426286fb02ae00f414882fb09de4afc5c2825b11d6076c1a18d0326ca0b4c01683e30b4e203c5ef95831f0a2edc5e88b670c1e1984b558b7e8df7029402886c127064afa2fad0570cb5077e04b80951a7e1bec04b8019012a350c6ab81df014a01445d58301005a17d42b7955f0ab92eae37d80950032355c1dc80df014a01440378d4304b648cc0d8800f03b61424a73802c8df7350c00c87cd0a22156c2fa802d0b0b076c180923283bf0c8c9cf88e9012a330c0b680190772037c02c8d5701932ff45e88ead17fa2efc5d9944d1c461c0c8b34097812a00641dc80df00b2355c04b8f7f0bae17343e687e100a215542648bf917a219dc57d9566812f0254661818900320ee406f806f1aae1c9c06190570032025466181891aae025a061c1d31abe00f204bc6590e4d025647480c90b0a077c04e8099012a025c3f080510186350c087809f0772006437d82fb05b2094c9d381d3005a003c26e85752b3d1bee01e846d0a1e105c1f5827b050600b400784dd1e61161606480c3012e1f8404a81df0fb2027404c80510fbe0ee400c88550b0a003c5d581d3099256d4ad884371abe00f45ef8bf9283a1bec2ee871d17a2385456c8a991e6e3dbc6db45858186350c0ef809f012a025c3f080510fb20064006850b0b0a155426e8c89005a076c9d39321043d350e1dc8073151b063c78e4585ab6a131c2cd85c90b0903260ef809d0132030c1dc8019151a2eac285855529ca030c1dc80c91e3a063c82540c9877201cc05e80c89757003c0e98d5f007a143c2aa85cd26e52a360ef809d013e026404a80970fbe1f641dc8019151a065405e818f175600f482584dd001e074c6af4bab899200ec5d5800d09ba087c5e6d3a700592eae0079333082e4ca2546c1df012e1f64ad884c90fc2025404e80510fbe030c1dc80191e3a016403980c909ba54940cf81d31abe00f45fc941d151a253c5e884a70cee385420b956722be350c56b88d90c22184c57a8bc1177a30fc8294a8d8e3a2f320efc095012e1f8402883b903be026c5d5805900e602f46fc8e31151a13245fc8bb70cca359cab34e318bee17f401e845d01912a3600c80c3012e1f8403d8a8d0aa937e604a80970fc2014403d92ce9757025404b87e100a21f7c3ec80c300f60ee400c8bab1e39077e04a80970fc201443ef87d9018601ec1dc801903be4b0c5d5c16d032a23a45d54bcb9bf223c25d5cbfd17a22eac5df8bb3289a1c0c718921c975723c456c8ad719b634bc5d58bcb26ba2ed45d39283921e209c941535d91e22b845498ad71a5e2b6465991c5243a13bc5e08f6f26b63afc39d52cf97fa2fe45db8f8511e237e486d41df812e1f84061807b077200640c48f1d00e6077c546c4ef1f59077e0b280c900b21f8403d81df2a4a13742aa85df0bfa16942cd96d511d22ff454641df82ca03240b387e10fb21f7c03d800d11d22f345fe81df0aaa177c9c085a52daa2a365e88a8d1d5b23c456c8cb31c47359c9b08634951b2efc5d9921d151a4e620efc00d02ca01ec21b8d652daa23a40ef4d678c22183c5d34bcd8bfa15546b2876083bf2ff44a78bd117f2129c70a83ef082e077a04bc0950186006404b8039013a23ac5e6800d26e12f3606183b9012e062478e8095013600641a28b84812f025406183b90032359c96788eb11ca2f3401e850f0a123ab4004809711d22e1410f81b904b60c1c7114bcd81864b3c04a83b900320bec919825b03a6082c5e6809920ad359e04a80c3077200640378073017a351ca92935d0ab21424285803d015e0bec6b34d47801a074c4758d47007a3ab4287936ea6bb549426e8c89005a0c049ae409581860ee400c87cd206e025401e8511259e156c03785cf1a0e341405740958f9a0ee400c94e3018602540b28189001e3c7428680730ab615642d180c999124b2c01640c38186353c0645037841a0bec12d4e5b8a2232762fa855697972ef45e5921d17612eae5dd8bc5243a2eaa52acbf7176a2f3c5e088f10d9a1c0c64e41df95b22b5c66d8d2f03be2ed45e7921d1781077e7b7968481930ee406186910d2e1a6c064834707de10b420b8bb717a22fe4a1e8ad919b62fec36e96ec81931a6c34880c90372077c4748e22819303241dc8019060e1f7c9fa923303624d7464481d303be06e4348869b14aa003c47484dd1c4600643ef85ff206e155a52ac1df03721a4434b869b0772006404b88e91c461f7c2ff903714a9388e5db8bf9287a2b6454c8e5b17f529560e981df0aae132421b85ab0b5223a452a83071196096c16d821e94ab2edc5e88bf914aa583471193619ede1b345e0535da60e096c2518361043d4c1e01d803705f6096c68184a2a59f0ee400c8f1d0ab615640c785a320973224a6d802ca06f0ee400c90370132143c285809d001e35266a4803c979b087c01d8037179940de277807b11ca3eb65fc91c5176d3ab600780af17c7074c1038258979b149400580ae903b2d8c5f18bb3103a2f326a7c3b900321f34a718ead0a2214340078e0d1a9e00f2756c8eb17ba0c8c9cf8bf911d22fec1dc80190f9a538c3db87b1041e3ab4007936f1c1a197c34b824f17a221ec43f86dd17ea562c9764ead8772006400594e719120d1c0ed8231005a063c06c8f1d09461a440b280ae9ccf05942364d4f841a353a724cbfb17ea))) (q (q (ReplayFast.packedGroup 6 0x283c4fb843f1b4e0fc418881b907a60cec12f8ad380b206dcac94ab59822146410787c1025a3e7ca06800f1d52502c6b648bf9c6a385241ac94b0d2a22fa2a4ccdf11e5130e94d813b0b52130c569802c8a7f0334ae6400399b632cc487861123da2494319829d0242165c4be8967004a267c51d8ab5106a000c035832d0a7e152451a4003800601148c184da906b32cc30886330b2e243c51984d7099620d429f806b008a010c51a87f1257514fe65986330b2e40d429f895a9c63243c0018043257643942dec5bd0ad1388e1fa90029c1b04c45e14df99fa621d4a0a880a9b83510401e4db7887e0f9a5b2d55316c935a62608d689afb1b345e14ba98c1e2ea26b1cb5325722d926afc3eb07ca05848ef4d57887e0f94b6e4d4f9746135c5ed4d4389ae311269fc6011eb1247648e8b7e9a771b4c5c74d29a01e3e0a64ec8c11ac52cf659e934b16d52f1e5c88b4f16ce4c245fd4a55958e37b4b984a25944a410c5fc4a4b90524c4a512c52726922f745338a4b178e28945e88c9d0392070c0e58b350fba295480986111f8a2f0c2f486931636019c72f86df1ddd32765338bdd0a4e4d245258a2517a2327454d8c8c993b236452ac6330dba3f5a512cbc70a4e4d245ee8323153629545128b9117ce1d643e18b3515aa07247fd87e6978f292c293934917ba299c54d8bf511c22fecba888270f0e1e3446c87710ede072c6208636978b209c7eb4a4b95362f144708a4b17f52f1633e8b1b0cea2f44293934917ba29545128b9117ce1f0c56a4a4b8cfa2c6c33a8bd10cbe149c9a48bdd17ea39844138be71fb22cd43e585e91495295652a8bab880e3f5a52ac52726922f7423789f9153629545cd8b350706072488c8c8c94ab27e45338b1b24da019c33e8d1c944b299c54d879d0ed604ac6468bc30392184459a8b9b1636019c33e8636915b48f45e1487d96ce2f9c0fb932c903b083c64f47d58392209c88e47cf8f921f545f38bdd039233aa3c8c9f914ce0e1405891e1218a019c5b3831106822dfc0988bc3228e2f443c88b35039240fa3c8c69502622f0c6e088e117f61b4c24190b11d8e195a258c4b10a05088e6458899264e0a4c11196a08df73dbc5e086cd179d17d67de836706ca1c7c38e8d028b470dd418792948b0b27dc51a910d06820c544ad840512f915268b78779106914fe8868313106a14963bd8a3489bb1f2c43e449b96fe43245c843e3898a0ab61028582843b406c10e42a1ab8656e20efd0130c6d044612d82590602079a061cd071822117c64340a595b22fe4aa688f4812f143426f855680db00641dc9037012a0c1ca758d7d246600f40c4806d055e0a8415681dd0f2212b49eb8943129a1a4404b87af0a7e397204bcfd3167d01b600c8095060e0ee4a7592330412025c0c48d7d206e00b40f3806d2a5e143426f8557014a0f442568165026e0362052c8ad29b901b61dc806d1c19025e014802b0bfe079c271884d1a52155a04ac3b9003202541f181110f9a40dca7181df005a025c18394eb2466029401e818901b201bc061850d2a5d02962ff8e5b10f616ac46540978222025c0378d4e812f0f8c0ef802d02220ee400c87cd29c602949438111077200643e694e3001e025c00c81110f9a1a5c47590311e41077e08887cd0b09044647480970d361a441f186970cbe02541dc801903be0164475904b1db605b40c484dd103a168c0dc85f5060e4fd40f5849b00ae2fec29281111a12152406445258bfe002c08587cf0df61c049bf85570a4a46042ec92c911951bee4788ad915be2b8454c8aa91526289437d8bc52a6e1cd2512d6970e6a2f1a37dd3191916217c96045f597f6077c02c88eb012e1a6c34b84dd012a17d45fc8bd100ae385436e810b15b23cfc66d8ed28beb0ee40ef805911d6025c34d8697012a197c3488edb02da2f442fa88f115c22a4c37d44dd812a0ee40ef80591db605b447580970d361a4434b865f09ba20763ef805117a217d44788ae115261bec5da8bc10d9a34ea37dcf6f1f0a1cd22facbd117e22efc5fb8bd91766209ca268703209a3b5226ec0950772077c02c8edb03120f8c82580190b46074c2fa825b05f6137400745098ed6379226ec4dd0a1200f22fac0950772077c02c8edb03120f8c8258019001e13742fa8d030a13142464e45f5801e025c34d8697012a0ee40ef80590b4608c424d83e32096006447586910cbe336425280c9129e0ad416d8f47018617fc46584c5102a20f42d686c1103a562c52a8f6f1b1d126e0ef80590b4608c40dc809507723b6c1f1904b11d6025c34d86910d2e197c23783ef082e121424d8cd901920b6c7798bf9176e23c456c8cb319b628948328ce31c922f722d1c09507723b6c1a3849724650f8e04a83b900e6063c76d41df812e1a4434b869b0cbe2fe45db8bd11c2a183c56c8cb311fa18d2064c3b9003246cc12d40c387720064759802d003217fc2ab80a589ba003a04bc0950772006406f8d571a86330c02c806f02da0624474809703be030c2fa83e30df6032405280510b451bee0ef80951986062400c83b90f9a40dc01e40c98192168e95f85590492168c759802c87c7025400c83b901be01bc04b8cc30312077c06185f511d205b402c8d431aae003c28684c50df60f8c064c7e101910f8e04a8cc300320ee406f806f1aae350c474809703be) (ReplayFast.packedGroup 6 0x2fec49981870b6524ce5c88b6716fe5b7418b8f7d20aa289a2d9c8750f8e03e44648303005a04145fd932516ce2fe495b8b9106f60bf417088c701462f44446880b0b924f3401e902701f62ff46078ad915c627dc4b9823907ce10845a78f3b178d08e621f816502b611e423e840702fa2d3c58d83b300e63b6a082c8750f8e03e446482fd0606231c406880b0b361724016803d21ee1ec480d941518a62854a3c40f981462f449928b670f8e21d45fc8239128620ec5c8880d1016462487b87b1040a07ac10484c5001e00f407c802b2036041449988e9169e0c3c1bd83e71fda10fc61b40f98f8e08e441d8875101a202c87b87b104124624102803d01f207ac9928b6717f2250c5c8837b014600b4181900f11962dfc2d983171d12409c5048bfd237903e6262800f0052009c07c941520361bcc49a8c6a8eb70e04aa68095163508e65fd80a312a608e441c88150f8e2f44992887517f2462487b87b104121d6c5d2934f15b2336c76a8bc315ba4b3cb408c7e95bb2f445ee8ba5269e2b6466d8ed5178632cc01e8a0129864a743658df3124928069a495408eb71f1c43a87b109de43dc0f580a3264a2d9c5fc8f610eb508e63e383070472028c9928b6710ea2fe446592b303d61ec427785cb0c0a1d6e036902716362b745db8381010a46048e38ad711ba46c211cc875107a232c0c3c59b1015028e3e3887517f208e40518187107a1804465418797f208e44a080a3264a2d9c4a68b9117f61f1c8c4875b102a20fc0c3937115ea33ccb0b474ba04e2e920c3d32516ce25345c8894106f61f1c05191890eb6205441f8f11117221d43d88187007a34947ff96c1174a2edc337874a830f4cc446281870e96197c3b090b10105231607e86c68eb721d446587530e8e17ec01e8ee31bf11d2e47a8ad919b62fec5e1941d0da62492051d32516ce25345c8837b12821f1c46288bb06060bf4051874b0eb628040168187032200f458d8d3d1e4a2edc5e186170ce602148e384ef1fa5280617e87c710ea43dc3d8823b101616742ba82050aba00f428e81590cad028e17e830310ea36dc01680a3007a15c440540a390ea1f1c3d98039060621d46db9517178600b417e82e1264a2d9c5c8837b17f61f1c0f58209047628044058b7f0b3e16742ba800f020a1ec4051865f0ec21574858851c8147003c01c88f515b232cc89c80a300ae01648f5513989de2edc28e86170aba1a5c89c91c69b6f0c0c3e38875005236dc9b0880a9b6f0bf401e8f2500521f1c6fc4239a64a2d9c3e3887517f236dc170830706060bf45c8837b26ce00b411c803d08d634f42fd8bb7118e205441d8bfb1cba2dfc9ba937d091a1d929bec191293656441f3537597f64dc466e91be847321d43e382390f654dc63658fb5283a24929b3c83d0c02231a11cd3251b6e0c1c17e83030f8e21d411c823104764d9c41d86f5101a202c463893d2036166c629536797f20b845b38b9106f607ac9b38bfb14022dfc6078ad915ae336c4fb8c3326e2205441e8f11117a061c9be8b4f26ea499c5db86cb21621d929bec18708425c8c50a8764a6eb2d9c5a78bc7265a016403d808501b22c6a9b8c87526e14d9e43a936726e3202c463859b26c14d9e32f8f11117a061c3b387692162059c09c80d92c4128067be8a011a5136de3e3887517f2232477988cf0bf6462401e8db7107e21d44099361a6623f4a6dbc7c710ea233c2fd88c9102a3c44301883917ba20ec8c4803d174a20fc779932516ce1ecc0c38bfb03d6082480d936101f62e44b0b837b15b22b5c54c8cdb1866367c46988db124e0d4c1f78db6a6c300dc142935da8be116c2545331a8225052993c195264d4ca609284a0a64f1a5c6615325841e4ace3e390f6a1672cd458d8b4f0fce0e249594cb180ce19f40e48371061e384465890b2a1eb246c5e888fd2a82299c87a53218f862054b3888e31eae21d47e9880b118e1314a484a6fa0262edc5378482a6271b4c5e153098da62efa979c7650ec6180c351517f99c215f439086c1025e21fc7928abb22fe30bcb054f618a223d82967c03b2e1e12343e38218a5830a7c18552bf801a00ac2d59418a5770e747d7504d8d2e00648264e018c224e526a3c50b1a8d067600c8fbd013e38040ae819ca5733e7c55a820f1822321c0b2836699d30ee467452878cd61cd258ac617162948f61d891b39296242a8c0c67311e9459e448847ea2bf00ec235513f94ce379a88ec0192661446619e833902420a748e150c991a6235c74f878925b20cf4090829d2649428e0088534a0cb33640f64acb92262b2a1a8cad7186607dc1bf8adf15521e8c46d835706a6053c3ba87a705d234bc4b78351010a022c8a5895b2146411282bc59912fa0a6c9794cbb8d9a184465d4d39a79e019c69c50538da6391a826c6030fbe156a821c3070fbe3ad275fc31128d13ac67588ebf1b113a96752830f2a9533363ee8ccca0631a543ed913ea01f009c13d9424a00721149fd46198c321de451a4ffbaa3600f27b7c6890a26196a7a3c13b0df9351e34880190766027404c8d47001d3cde1bd8fec9e63027404c83c1001d3bbe3298167049d3b4e34785130f923b1e32a848d049e059c32c4ead80ca18d25dccbb917821beca0e90149cbb50ac7be4e49a8421eda71ad001204e02746404cdf91ba0e3419d435b86b6)) (q (ReplayFast.packedGroup 6 0x1dac36886d5044626048ac89d90f165a841958b94844751f44158222972b06acb50830f064e40cc1004b9397ea2f745f788171a212df61f583e502c211aa579ca991966581a56ec3e7245e04bc01649eb883a0f924bfc30f2ad924ce14183ea8f53371c41c963b0a42202c406951729fe319cb2381391ebd1e5636790cb1da9152e4a6854a8ce31dd47dd46518a32162e32a871d0a3b19647778654868b43cc5d98b170ce22e82128c34b17f1091e8e79634848b1efc11d423d855e078a11dc48d049d08dea608b170cfa2e820d3cadf158a22645fa419b91ca01bc64485a10b0e105c94d82b107de02544748add1ca220540cd81a7046e1d3c332867b2d5e2e4a11bcba10cc619d43ca8bb2834f205411d81a717ee2f6c6a7823711e22364631423b902a0c8c11081a717ee2e8c5ed8d4f16fa23c46718ad91532283c77e8d9f1fd6048c46d87710475069e40a832304423cfc4938af515de2a6c6798a0d11e22fc45ec8b7b174241dc7f58787034e236446d8e6b0dce08ee63c96a101ca0a3c1eb419b882e32242c383ef012a0c8c110819b047623c456c8adf1532336c5078ac5047a2fcc5d18bdb1782353c5be8d9f1fd6184448b969f11b61dbc3b896a1051e0a4c1e983d71132227407780f1058e178c610423d95e6249a11dcbf7177e2bcc3088ba683372fe404a867b17462e543088db6813347ac3698dd680df23a456e8e51012a0eb404c805900de066c11d800f11ca08240e981b7054a201c14188050f662174b0595c70b4e091428d9465048e197c346941d047a18445dd8bbd17722e52123c09d0312195c070816904a225fa122c51d0bae091c32f9585180d08ee04c8345047509060b392c28477066c28b84c50a3223a456e8e51012a0eb411d88810f521ebc01e825506022394b0590671ace37e211dc3ad0336145c11c84c50a32003404c805911d22b74728809504761ecca078ad110262aec2d68e7f12fe0bec128803d050a062483383e71ace090211dc19b0a2e083401e81890472131428c800d013201644748add1ca202541d688e515a2204c55d85ad1cfe406c83384a307ce359c11d8241aa1a5074070865f047b08dc5d388f12ace2b6465991eb0489066e04c806f012a23a456e8e512dd6066c43f87b904123aec007419b813201bc02c809511d22b7472896eb075a066c3d887b90f960834104823d0482003c499803d27ae2b1c0c4865f095a253c34682479ace36dc11b42459d0a2eea11bcbf71a9e559a0cdc099012a23a456e8e512dd6200c402806f068a131c0078209036d061e22d83e481330eb41a380990312061ca528236830f02640c48195075a23a456e904b0b420d1c0dc8e51285a582c04a8815033600ec28d85d72c2223940c3419ba6660eb401e8f7d05f63af44a784a481330eb44748add2096169c2d0834703723944a16960b012a5bac40a809905f6091c11882450f6e04b406c80e309de00f4b6a8651030e43e40cd41879ace36dc4f54099875a0d1c0dc9333012a12b42518e8911ca3cec7be803b10fe204ca0b94550b16015c4a7941d00f602644f58d67046e13bc2eb87610cbe061c5d342378f6208dc3dc4ba797e22f649848e6b1741061e47891c5030e1b4c5d34f7d9cfe079401e4f3b82c25c5a744c3ad09460d1c0dc9333012a003c47284c70a2e530c4f58e7f1026321caba8d671b6d39feb27941693d72fdc4f58ba317b623c463a8fea9bf32fec6dbcbf9178631fe5d2934920a52b760148027085601cca80885c92ff128c06782529267083411e8de9007922f645e8933094a0bec11889358f6604b4443493382b630043a848bd895a129c11892a30f651d6e58d838116cd1d2e32e86570a261a92334c1691cfd16ce58d8b67176e0e0404290d287d31f1c183825484732774a4e419b9f0a2fd45d28bd117f61bec3348bb6830f507456c8cdb020b24945fd40f982c2128a051cbf910ea4c940518bd101f2041440a883b107a3c445fd81871e7e066c2d98ad919b623f4492419b96ce0e04aa6837b16362e440c78c8919a9061e08280f901462f449928b6710ea2fe40c3819b269e16cc3ad8ba483371f1c43a8307119e177c41e945f10762fec788881517a24c9456c8ad715c2336c6198a931daa2f0c081819b1ab2201c9e6806d2a2a0fa4813843f0a45066e5fd8ed5178642645fd8ed517861b2438095070e65061e082883b17f63c4441e881501f2028c5e8932516ce1f1c43a8bf904422e441bd85b315b2336c76a8bc30206061c17088cf0472204c140819b080e2d3cb5b874b08d508e641d8bfb102a2f4441c887517ba2fe41bd85b315b2336c76a8bc315ae30cc7888115111a201c9e69515204e2d3c5fe830f24ce491477386e112fd061e0828f11107620540518875264a2d9c5fc8b9106f616cc56c8cdb15c625cc41e80f90f8e22f40c38bfb17a23b545e181031722204c140819b080e2d3cb5b846b047200e474748bd820a3c4441d8bfb102a028c5e88875264a2d9c5fc8b9106f616cc56c8cdb1daa2f0c081883d01f21f1c45e81870336101c5a796b72ca21d2e0b486c883374264496418790ea20ec2d98ae312e62fec41e8807030e15fca8a8b4f080e11e421f8f7b033516ce5e88bf911ea4d3c3a58bfc830f50547e9410581f24c945b387c710ea2fe495b88c711922e44170837b020a) (ReplayFast.packedGroup 6 0x33f432b424d82560934345871719f2230c5978ddc8ccf04ac47285b909ba041c3e58209041a08b2326c12b11ca16e426e81070f960bf43268259041208b6095813111c208b469e94c3007a335c28e87b12ade01ec78a865f0d16217c2af8bdd17f61cfc57a8af7135a2abc63e8bc88c9b041c098812b11ca16e43e588e10462503c457890b0d162d022dcc8e502561f2c09888e10b72007432683a9041e44046bd8bbf054e079a326cb4f16fe2c6c5fd9349176e23fc5b345b991c2239409587cb026217a434a8b40820f239409587cb11c216e408384dd1cc62cfa083c5b9020e238498b88e5025604c43268b4f17ba2c6c03388bd09ae19f433348bd97020e1459e466780ce199c5c18f5116d9199e033860f22863114531876d186613745c58b7719d9193698b8bdb17da2c64b188bb5169a353c3338d968b73041c472812b0f9609341aec68b0bd1093647081311681041e126800911ca04ac3e581310776041c1ae864d0b7222f412e8aa3003a00f43919078917b0eec00488e502561f2ca1d81e7004e01e49db87510332128a1aec3bb0f96252c41a801d09ba0d7412e464d91ca04ac47084dd167d16e6095872120f22cbc64f410785f6041c4a5824d11ca04ac3e588e109ba2cfc116c22d007a3ffc24685b8845b1c8c116410785f60eec126812b0f9604c44708dd7121613740838e490c9a08b401e8fff0b730814918422d801600e4715410787761f2c485800b106a1a2c083848d25c61782083c3011f6a20d400587cb045a1b14102810711f50d76a1d88bc849b375c098812b049a2dbc1ae87cb0b72320c3d8422d860208b22dcc12b049a2dbc556835d0262375c5d785b9190714347004baf82561f2c5d78131275a221c01c939086bb04ac3e5835d1a0e00e401b888696df00343e594c31bf216e43db820f16dd2ab6470824d025623943e58aad0f6e083c59f424d825623843e581311bae003c856820919061ecc44382d108e600dc1268c9f0a2602ac7548e48993f2384ace424d8256003c10487cb049a1a2c64f8cf9003a02a41d4825a849b04ac3e5800f215a0934731c6950bd12ebe2b98bae9c934c5c5f78bd116fe2f748098b6717f623f49284e0197de2dfc8098b67062e37f65fa8bdd2692542a6f4cbef169e2fd45ee912316692ebe6f48baf055937e628c87b09bd3175444394c5006e14f26ebc8e12b1536de5f789131785368e5fa8bfb174a2f7433a8e6a8fab0e0c61584070faa2bd2687cb1b1722368c6878da099772f445e18b1b16ce0c3c65d4d9b8412327a5b7cdfd110e00e47314b0596de2c148a38b3885ab0b54830924903c9344618889e898cf0bfcaea4c21969e2f745bf8b91166a2f9c7cc8ebe980f00e401b888a968740b45a14bf3825e0f9a5f8d5b716fd0286050800e97b31a3c3e4851320f22b762ed851c95a706544a684ac8933232c24c88c6945f16b494d8adc9423128c90d948506c510be37a842f27b5283617f94f08d5b0654355c6970ed1187e3bb8a3503561e9230ece490f61171e4a2893c80e301c400745398a72547a1adc5db0e4d09a625384ad059e0c2a133c5d71d7104463e39325041e1d741b683a9074e2c6c088836b00f62fe43db87b309de3204053815f02ce2edc33991c70c2e1872096ca2f13d104460888bd90eba0e845c883a917f20e9c1b68bdd169e4c945f7876d041e1f1c21f87b70f6604b43a8885f1d4240ac0b08b7f2ba60c441f8835b142249b42778bef0eda27ec4fa8aaf141a0f541e9826904c2099c2e3861d9e6a2f0a2e3c61f0c3a1aac35685c701d2164c3fb4a1187e20c4421f89c9138e28444fa83d31b4e0cec12f81b915a50d6e1b6835a8ebb083c3e3875c97b3083c3e38bd88223083c3e3811117b30e6c9b5949c82231f1c10787b70a322edc2868ba50f6632048c4800d264a2f745a78111172213745fc866f17b22fe2088c20f0f8e0c1c1d0811108be0fa400e943b1bd12f665f7876d070e23dc56b8bd916fe404c8144bd99d420dac0af8be4977f00347d24a078ed61db45f380a317dd2296a0890668b0b0e0c0e4876b153227dc70c878b247e0cf42cb84d111ae23742c248a18cfe366c56c89f71966019c1c6882b1142559c86f88dd26512286033838d24aa1e147058341024a45620acc15b02b20daa44fc8672cfa225a402c03922bd11964ae84cf189510d641d8bfb10ea20ec7888839100621e443b803d086a227c0ad8161114a2284402885f102a10fc5ee8be716ce1dac5ec836d17e211945bf8317177e33545038b34977f2dfc2328b6717ce2f745a791b7166a0eec5df929e97e320ec41c8879100a21d443b803d02c23c44401843507d52f6625683eb08c92ef618b91491f05227e5de8be7113e2f725dec46316fd227e3b58463102a217c44f88a502c205a422f8bfb1e7e2e445ec88e517f24bac57a8a9b154e33cc64587a311e656240dc81eb17792f665c883f70ed62d3c18886c9178618443698e70977b0db412a443582b605a440a83ef253655d4451941d177a117c231843511ca56bc57a8cf317832f4470a8bf8977b2fec5e0941d0df62ef25e0c421085611925dfcaf519e657fa5decbdd169e2f9c5b38bc30ed60c3c7004bbb901a17544084bb990fe3cba5d9c3a11a112e9e23091e497430bb41134b97807200ec2344b95825635f45cb46d18356)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c5c32a4909921230a264bc1c317464432641c195074612aa63ec8d511a631eea4b931e975b235c0348bac98eb19945b6490fa6a22d0410590b090a7184448786b30d5e38c407980310ad1212e18386030fbe410c468883b1096214c67b8d710a96064c2ed8fdd18f612a2638d34f18ea3d2a62cc71f013a3dba622cc4b1302307c9429102982b1b9c0328e0297db08540504bdb9056100c0e5911a97930e1c4798cdd18551c961d586530d26027c7d7812b0cb23ef42eb81690e49030e3e080c325e1000e659800323d52efe03d921c976b0e9c0cec69103392ebe18a806106792e8e46a88d911ba3f225c1d21d0e064a1c7ca81432836023c4d18a4a88cb408c3c48787038611925bbc7fb0ffe2194431970096df06343b24b4d8d12162a5a0c68d1f7910ee332843a967f199493542238046088a59ed5ef215d1cfe48d873e9667236cb00489f8ed6227a597c67f1a7122fe36e88be96030d246944afd801a35a2557c66118e11d261688fa6878b3be43a440ff90ea3d9203bc1670789003e07f800e80a7014c007403f807e003a005c00b00ed043e005810e8227002c08940098012043a054c009015102ae00480aa815f00240574aad9666325c5d149bd8cfe5a9a4dcc6cd217d22961d686669083006460a47998e1e023486d478f832642da316c0fb2a4d153647581008a871b746d0427f96fe2c6c59a8b4f0712019c9a5410182023e3a124c90311f504065a7884117f6015c5bf88151082015cac181012e8e2bd467988ef0492091c478424990862114420827f11de04040f6928b1072150c32f874f17fa006482e851310fe09222a1c8410202205402b958312d65d1a13fc8410202015c13f881517f62dfc5e888fd169e0ff445f427f82562fe2108cfb5114904064718bf90202210402b881516fe2fec5db8211287904064228fb51ca25abc38b81010d8a15fcb54421195b2336c94f8ac08203238c08088451f6a015c7288841102a5abc38b96c12822201c362803d0252084438b86c5001a23ac10991070d1a5cf432a87610a8654141b68bfb17f23cfc5bf8b4f23160ff49a5862d0a91084e32b865d0d12147a108c2110f3206da080c10104fe15f4401854d007a084c3c787b28a9b09fc422941084ff040400488451f6a015cb57827f0a9a204c80d89b900721c649c849b9801a51822a6c87f27fe00f213fc27f03c904064228fb50202003c97293ad0afe07943c7823e8203238c4228fb51ca2040436296c10d8e1c0438b871b100600f4475878f049e4ecc2778bb717f255340e0c60f0cca34cc8df405791c6153438088eb1ca2040c42281c10e2e3ed438d8719007a0a04363857f1006546c42b8ba72a3a0fbc6818bf9169e2edcaa68b671372003c02b807b21a526e6aca866b83721bda0e0cbf9137a210441c88eb0a9a3944421881503822f4447e88be83830704aa681032b9e5b1a0e0c103022a0704ae789b9169d07061f7866b02d20704b968ffa838305a41f787010d96546c01e8ce1038119ae1f783e683832ff447a8ad915ae2b846598d2f15262fd45a78bd116ce2edc4f28e1d080e070462c866a95475c0c4964a65aa4e40ac64249bd90822fea2a6ce5102061534499813b0d891536728810319a22114420961b137a003c94d854c937b586c2be810b8d9204bc085802d257a003a4d6c4df1a3124160ca86970ec123ee01e887f1a490bd63448d4082af237433b863480ab115c4f58a59083a303425284a71e324b0414f802d1a124cec02a800f050e055c42382f50199230e46c88d5124a18943c348bd8b5a129c2528135055600b2335c66b20fe3a5c9438733210a05fc2da89bd147a14123abc37f15be2b5c1a88aa9186634bca188dc3011a236446d9601205e3c1c4c6434f91b6198c27c861114e22a949ce8c990c8e349c3d2870f00920d3c1628e788beb027c2fa422b83ee0dc4115437786ee1d5a1a0d15b068122be35986af022e12cc61e47cf861e07248054757880e0c3c712469f9a2e0ce2329c3ab0d263ef4609869f15fa194a34fc6931826146c7de8169210d199e21584a28ca7530c3298ea88c9b05a43a845b991c604ac2dc810722fe3af401e45e18fc22fd45a787cf16690a260bd8738849b32043da41e7ade6079c0158b74820f04ac3e58107049a1a6c2f4424d82561f2c12685e11a0e0a222f0c20d281d0a26098812b0f96041c144803d0bc2327c47288e11a7a2cfa2f0c7cb077e1a645808719040a29943608f152ae21d5c06e4289820e0efc09587cb00720a2434c8b9b03161c6c47285e11e6a057c9344289820e16e447088e5167d0936083812b11c209345cd88e519020a2459f85b98d26027491d4289877e026ca3f424d820e04ac3e58c9f0d3217a2121cbd91a0908b609587cb15aa0efc4a483072cce3bc436086c523123564bb0803d02c233a2083c12b0f9623844728107045a0eec4a483072312090c12688351de2599c36286c11d8a356425581610079093692687590d3d090e095918909ba0c1c4a483bb249a1f2c345868f1a7a599c00e803d1d1e333439187af2bf21b12116c107025616e4333822d20f2524c3918c80845b04ac47285b909ba041c3e5824d05fa08b4126801d0c9a090c08382fd02620c0c1448667036d093600e866711ca04ac2dc81070f96096c126800d215a0f043918131120a) (ReplayFast.packedGroup 6 0xc6e5d2827f91c628920a0c3b1176e281c6358fd7028213745b395e717de2f4429383b10f3a375c809954706362f0c471810682833f5caf38bd117ea281c1d88c6b1fae32c459a8dd70a7e2fbc48d886510c6404c5c89703020a551c57a8aef15f239a454d8a6714e628b454984c91bce050409885650e16260c4e0858f0bbe1cec08d817f0162239413f458f874a509c585850d13ba59641b1836517da00f22b2c3a50e66177ca138b0b09de27747d08642828339a443188650a4e2f0c7c287950b1e1acc39a85650086045c0a08a368a7f14fc7eb8dd717862d9c5f787030d9e0c3c9cf4cb19fae11bc48d8dd71639311683f96ef14e10c6e3818ed50d9e1e5457a831b063229cc5228640946f262471f8a36877b2edca778b668763281c6228d05077a0e9476983bb0762238c5ee8ba516362d9c5a78cb1166934166228a070ff6217c6828c6b12961a2c4854c6b91c21e4a622c8e3140e2fd442f907d11c24e7c5f78b91174a2fec5128af52aa12c764718b1c9727019c6a1490191c61f52430cd09248652ba3fdc8e1140e1ef443089010ff521865f78bfb140e1ef45c988610f96007c59a959d17862e945ee8c45153e32fc57d93490da618cc31c867d00b22c6c1de90f8988b2fd4722939e972738dc5034b1d8faa4e7a503cbf5130f56045f3486197ea2fbc3e4886117cd24066eb8bf517de56045f387cb0f7a1f2459a8bdd003e1db44c388e5273e24043ea8e4503922a8466790b3215243ac02c8b92930f2fd4ac08be70f7a2c723fdcbf52b022f9c3e48107166a2384098934916fe23947ae479391c6567229fc1312bb114764778a070efa028c5f3822117a2560c5fd8b7f06461b7433b8e1515b22b7c56b8ae11532336c5548a932c6e041437196ed13be20cc4be898107de2e444e7853f033e4dfc28e453f839a30fc268878a8a3b0eb4142802b004e395452a904b00a61b12142c095060e0eb44778f63293e0a1429f851d1196217ca2987a12cfe13bc36485530aee1a8401693d50ccf01c4ab9451d8bbe17fc2fc873b005a00f40b696a90cce01c428e453f90f22032142c307050a505ca458f0d09450f8e5bf8b4f19b639bc5f783e317ea3674b0d84670d7e040c788853e87c7336c7378bef19662a6433b8b7f169e209c47888c3180a2b5c5708635037230cc5498059068e0f8c2e987010d82586c2be8ec92b3200f22e9c36d0cee26044ce8b4f1bf61ccc39a8b1b00d617940ba839d008231145b3446787c6546c36286c70ba600f21f1c10918d50a5e3be934909b2135c26488170eda1fb4446846f11de0fbc48d88e9169e5b1c201840522e60a5c4798de312fa2cd42af8ad915c230ec4f18d790ff632cc4fb89af17a2255c9c08be70cee19e43e68fef16361b2c00c893d0aae16841f1429792361df49a484d909ae205c3b687ed111a11bc47783ef0646100c2029173070e25f459a88f31bc62b6457081c3066e0cac61d8cb313ee26bc7e2879317a2255c33b86791fde2c6c365893d08ce1b043639155052e039476f83a7130e01ec76d479392361a9c39586ed2d5e32bc3c94f7d995e45726bcc72b102e1db43f686a7080a0e1c4be8caf11e6378c4f18ad903860cdc3fd8cb31f8a332431a8be7176e197c64f47fb902e23cc56c8aab2b02542489687fa979719bc5e58d9497b3277401e92cb0416488a5b8c7cd1af50a4e44b889d05260af47744b058f9a341a326c23f2782232a28ec1652ae509164158788814b144c3df87b70c3a06d47af80a520da197488380a902ca07b41f68b7e814b3d7c3df87b70c3a06d46bc905d17b21234122956f0c9a147438f81630cbe07b40528cb307da2c145b84f5fa0021a4404e82450ca91f565fd8b9117ba2fd43ea8b349ebb2fec5ee8b67169e4d0c5fa4f5590d24082791c2dd2c95330641392ea8feb1dac26b8cc11a211b3e36786170f2a1fd49ca4d498da6000a6a3c50b0a1e006432f8d4701be0384584818b1a912f8e00c8be30c061a5c791855d09822c24b1680de9ea31c7c9b14f4b8f4a0b143d04f3b805218042d491169c0f1a4400c8f551c0e06247de8f7f00793cd64a683071e63180c9f04f098db23c22797c6170cde3062458c18d129a22c4300935c9e33232c782c5f900793bc62eb85d10d813bbe1b087b891172324793888a9d7325346409229190200f417f88c88a4b0c6429243e983a60fa2744c6590caa027411d46058b4a1812742c5190a363cc2738c307119539ae2648f5c9cc71a5c944434f99660d3a724c9dd257538c64a68c89094e12940c98e2b860a00b2712c31706fe4f7270dce1b02be002270dd6df02be043a607c665181d380639987350b2636ca6eec97d1496072c3c64591a6d60d8a232c0230b3216442328fd92ed925de26b867b11b24b646cf81c90396070c7e2897712fa16642c9863b0a6e019c0094d298d1a34a26e1c7c100a1365e4788cdd1c2d35c60348375061e23dc56c8cb313ee4b7431d4d698d1a304a6a7c30f06ea103c78285489a8321d487b8aeb203534e63e38307256e232c4a693cc9a6706544a68ce89a530e8c2fa4d27880e47b2613c83313012b76682851315ba309a5a6c513169934963c1917c9a334684319903522b5345e301894d193a386a67ec20f25e20e849b54ced874a46ca670cf072551335e33a9014815705940554c9f8a26)) (q (ReplayFast.packedGroup 6 0xdc447293211fb22d3a1b8cbe7025622b2173cb9517cd05de5c880cb11c22fecb8188e5169e101c0bb8af52dda47b4706417786362d3a049c8e3166a2f7406588e12e062f445d2867501262f9c095876b15f645949cf4093966a032c470970326922f745fd8bd1174a19d4049865316ce05dc5e18afb283a3a0c5348a6711ca318457a8b4f2396443c1b88a7a82ef04c44728b7f169e38bc068ca2515e9024e470939f0646032c0498b67061e238c8d740b996fe560c05c40938126238c9a440b987fa317a049c0cb2e062fec0498b35174a2c6c0088bd10d0602e44d5939f074a0e2403380b70c7601ec5338d0915ea373a05cccb30c76019c9cf409381962f445d28b1b0c7a2cd45c888e117f65c0c05c834911c62f749a480931966487c9cf40b9819623845fd8bd116ce23942a04093871e05f400886831356276c5138a49151e05dc05c80bb29fa14cc7ed87350082024c2e085e7134a26a46258983246e0b0c17340b982fa0e3c05c40cb81a22fd44708bfb128e032c5d28b3507620edc3e188e311ca2f749cf81c907560ef46468aa1199e42cc3298ad50e850ef62c58d3d0ca22f7446c876d0fce2fbc742887521ee4d9c67c86570b02535c85843ab966a03445fa894707620edc9cf88e317ba07243e1890b06da032c9a488e511c22fec5d290132bde376c65e83ab15aa01840348b6717220c3c20393591c1227ec4fe876f0ee2318465f89611fb25d4461343b791c22fec0658be702562f0c36988e5076e40fc3b58b3c876f23945a7812b15f62384a0e8be70762032c59a88e317ba4d243f381c90ed6414454b836f075617d21b7c36f16cd0ec606586990d16239410ec8e31bb5034681f8fd7104e03445bf80cb174a23949cf879515ea4a7a068c0cb01a22e94413813117861b4c4928af511ca1e52068c91b0b1d032e0658be711c6034449f894b128e0ec49cf40d1a73e03443ed88e301962f9c10e88e107632cd45c8838317ea2f745fd87d5104e101c46b8e7c843b238c5ee832301a21f6c5fa80cb0d2a23845fd85e1043a209c63083a515ee04aca0e8bc30da624ac1f783fd07622dfc0c98d091c3652ba10ecb6717ea238c5ee80cb17ce2cd45fd95bd076d03460658be70d2a034491e8ad519da08745a740cb91c6032c34a87c911c22fec9cf83bd19da1f542c7c58f1e7d0ef659a8bdd273e072419180cb0f9223845fd872b16ce0ef418783710c862dfc56a8ed307fa324c7ae901316362edc5b49641167627d431580850da6054c2258d2f24c64bba1dec3bd16cd190e5c88bf517f62cd45ee87d50392209c4698d8126b10ef63e488e117f62cd44718ed301a22f740988ad503922f0c58d897f0da627f465f848281971f2434a80cb0c0659c44718a290036345c286855d1aca59e210ecb1b00362d9c59a879d043a0f2c47083b72062238c27795f317b90ede5fd832311c644c210ecfd70f3a246c10e80cb151108765bf8b67166a08744718bdd236e56f440a8bf51a9a42c49d4421d96ce0dc40fb832317e22dfc1de8a0313ee238c5678bdc81a3032c47080d10262507458e41e987ca357c5be82d90f650356a5e83e481a3560c58e40cb8fb6251c30180d1019600ac2d58f588197034432186950fb6251c485860301961d143af80d5031606447bf9031007a13046a6884d09d5032e06886950fb6251c485864307560edc30188e111c6359457e84c1025640c47a380cb01aa19643b387930076310ca5140d18c861a543ed89471216180c4709369229a03543b487670bae238c36780d1193a528c01e88750e361bf40138a751eb103463ed89470c061a544858643229a03543b486cf11c64da43b385d7019603441d583b711c204aca0a8f470dfa009c0978f5903d229d43c9850b0e3e55cc01e96512a4e0874b6447939ace1ca450a8c208d9f00ac2d68f588c87180c4a387db0d2a006c818855d09823cec47184ea8b1f04c4a0e436f861e271a13fd07f148a1aba0a0c8e111ca2d3c1b78af504fe190c4728b4f06de2bd454d8bef17ea2e940a088350b1e2cd20a0cba511ca2d3c6eb890106de2bd44728b4f17222fec20387911636190c34a879320262fbc5fa8819154e05046eb87e10bd200645e186d311c62f743b686cf09ba2f9c70f84ef1d611e4e3218bef17f623945a7836f15ea2a6c6eb879317862bec3698795174a1fec81f868b17f62fd440c876d1c8a2cd413785f52c922d9a3fdcbf517f62d3c54d8b1b11c62f747228b35106a2e4420387908f2b09fc5a747938d162d3c0958c9f0635190e3c98643166a2f444728b4f17f60dbc57c8a9315ea299c5f78dd711c62f74083876d17862bec8a38b1b0d361c945db9541273213242ef911c8e4b1c94367d6a516cd190e4728b4f17de2fd41b78af51536163e722903e8acb2fd46e98bd086df0dbc7eb453f8cfa2e4a1d8c4ad094e09a4167802b004e1bf43b18769216205a42fb872886df2fbc5fa88191236375c49286d3178604c447295f68283375c5fa83b117de21944318fd70a7e05045c8939f176e2064aa88407061e0dbc57a91d1140a476c60f901312be27220a0c3b1028214fc5f78dd711ca404c5a7830f0aca20d44718de88acb404c4718dfc8a7f05041d88a070ff62d9c29f83a515aa252c472890b11c61a5467e8dda8a7f3f5c5038dd7273e2d9c48d84dd1201) (ReplayFast.packedGroup 6 0x3b544928bc311aa3cfcaa186770c66391c6598ba515b2138c47a975911d655321f1d34f17490bae67992c4824f2e4409385310cc20bac5fd8bf907c62b6466d948d0bd50f8e47a8387291d0bae5fa812705d614c43308bfb17222fe45e8877d11e22b6456f8ad715c22a646598cdb158a30cc4d78a9325d63b545bf8bc30cda1324b8192ed180a499c496915311a62354aa181b9169e0fbc205963709a218d41f1898100b23954b44899d068e174cb938ee50e024b9c141867500d600fc77a89c314d519d61b6898112f6017492e8b35002e0e6ca7e93e516cd19b65fd8bf911e22b6454c878711a65c0c976466197f2194e33b8bd08c8723cc71488d318c514c6175812717f22fd45e886770a6118ae20385488a632fec4138bdd102a2e945c88bf917a25c0c29888f115b2336c299862b03724d4c560462b97221e6c47584c9169e5b1caf145338f7e0142298d70317ba2fec5c8941d1b222b02175c12717f62e445fa82eb17ba14c440a882d15822fe45e8868111e22b6466d8bfb0a6606e4b8193528a672fe45e8868111e22b6466d8bfb080e14ac1c397031c5a4d4c2998fef0992132c3cd90191b862cd2298cbf917a21a0409388f115b2336c5fd8b910a6217ae5a78407154514c6a4682eb97f22f44340812717ea23c456f8ac50bda149c5fd8b910efa209c6e8856526aa0b941759349104e23c456f8a4d15b2336c54c8db90a621e1c9c4878d0b86234c3b88873185207344e98abc81d30c74074412791d2049a2f3c7071371178628185bb0b821aba2dfc771033b0c744e34127824e2fe45e88b4f2ad65b1c5f8819c877b27440e7419d96fe2e441f88bf91fda469c56c8b1b13ee0cec0308fd117222dfc5fc8fed15c625cc7f18ad913ee3f846d38ad718662a6433b822107e22fd43be8bdb038630ecae884cf0d961b6c7e68d7d12fa275c4ad916f0f0e20540ce85e117ce16fc1d383bc8bc33fb4571897315be2aa48198f550f4213f47f845bf95c625cc56b8c3304422e443ce8eab077b2d9c58091fb04050676a009554824f246c5c8895717f22fd45e883bd024e239c5ee88e9169e5b1c33b8fed15b22a6465989f717b6067431984cf03862e8a0cecbd117f22e445a796c70a663fb456c89f717ea2f7454c8bdb0cee3fbc8ac8c3b192e3a7c1f7819c8a673fb456c89f7196601a40ab8fde899f32cc4908efc833b2e445fc96c717a23fb456c89f717ea2d3c5ee8a9917b62b7c4b78cb315ae19dc7f78bef0796234c46a88d71be631f43198f431c0655947a28ba515062c6c0e2897d22b2506c59a8919102a1a9c77284cf06920e9c0ce8532899f2d9c5be825f1dba288c4c881eb03fa095c22ac7cd17cd0a5e46e831322b218ca093cbd112ae0ef45fc8fd117222fd4a76876d102e1fb41c388f324fe378c56c8adf15c22b8c4fb8aab158a25cc09384551b6e0a5c541833a852f0f2c14b4455870e23cc56b876d0796271c30a838724fe1db44798ad7138e12d456f8ac515b22aac4fb88171bc6070c0e5896513ce11547ef85e688ab17ac2c485e0824f070c0e5876d102e0f2c46b830f062a0cbc19581270bce17ac267858910ca259499587fe824f1db440b83cb02f611ec23f8127087e0b94072814b07da115412f8a2116ee1fe42df80348bcf1db44c2898113ce258425992b50bc31ffc432826a8b1f1b7c2c743bd97f22fd436588e717ba0f2c5c888e91afa2d3cb6386770dbe385456c8a9913ee0ef449e8c5517de574497082970b1d0ef65ee8bf917ea0fbc62983bd17de5744970858f8c6243f461d454192ce26044db8961096647220e2c1c907161504122829522de07122a0c985130228644bd8df7082514ce7f788f515c22a4c56b8d2f15b232cc5e194e9176e13445c1452ba83a1becb1743bd8aee211c3789698876f04ec09b88c50afe55ca1d5c09f06d6085c1d5803c87635964b71836487571a347a843a5823a048405d4389add22dfa1c1c9dd24050dde43c880d04ea545a1b8d41d0262560a1a0c5fd09c6157213fce970cc21324399852b20fd024e471809281972e9ca5d4093966a2f744728b4f04fe032c0498fd717a204ac6be8bc317ce072448d858f06822e440bb8bf506e259c41b683a5197505de0bb928286e32f9c5e8812b1afa246c2c7834117222bec5e1876b039259c48e98b1b0cbe1a3c1c4935f00ce451c73a8bb71f0a0c546988a6314d229b453384d909a23a9c2808c8f1a5e31844b789b124be3eda1a0c1c90706101c6c689090d3e2bd44198315062627e41a0929284ff2cd45ee88e5169e0724049852701962f443ce837117220e0c4708bfb080e5c0c2c783770d3e3634ab58b6711ba0c541898af515de04c46878a73145a2f0c3298bb72a8e3e1413f437181263b4c0498b3517ba23945a781c901962f445db83712ce223845fa814117f6551c80997030b1e1fb4413892515ea2bbc54d8a67145a42743c49565206a379c0f6956b22221dbc098896117863e144da8a5310a50dc65db8b3517ba23945a781c901962f4458d83890cda23845fd901326be150c5f8830f14c604c45b38d2f17860e9410ecbbf1a1105de5768af481274e7c0bb8093064608720bbc09301962cd40bb838f12920dc21c7d01317a223845fd97030b1e238c6d14371976e2e945e888e111c62fec5ee93491402298c5348d2f18c2))) (q (q (ReplayFast.packedGroup 6 0x13bc28c8be7217a1e9459a81fd1aea2d9a15ec19f05722fbc1e586a72ade00f42d882bd087e115c5b3835303f244b40fe88710b190af61f383e52aae0a1c72a88b2857304246324297996618cc51a859721690a4e6e3963b007a116c131ca1515cd05fe3e3805082f31794382873282df0db4aa6838b166a1f3410794aa82ab05e45b3803517f22fd44788ad913ee32cc085891b024e03ac5a7954d061e45dc0348067163605fc293815502dd05fe4788adf149a2b646598a990efa2e949a48977196d05e608588e9006a2fe45fa88f115b227dc6598bd1169e05e458d88a1071a019c0ab917682f32d3c5fa803510562fe44788adf149a2b643be8bd1016205e45d293490bda354429b81c90386004c98684ce82f3049c0588b4f17ea00d440b8bef105220ac40a846f17f22f44293815502f2404c14b826311e22b646598bd1176e45ac5708a9315ae34bc850817f05250a5e1d1903c852723c456b8d2f17a22edc5708a931d3a2b64659916b15be2aa481a8cb70e6a13447c2870b1e4a4b345f342638d9648546be417987461a44906956b052221040c4803d1826175c7de416f969e20a44788ad913ee32cc2378b672a9a0c3c0b7869104c644643c281c91ae205e459a4263969e07b47f081798772006484684a082df2d3c5b3830f2a9a02c440b8bef105220ac40a88f115c22a4c56b8d2f15be2aa456c89f7196611bc5e88bb7202627948b59113149626142508f931432016474e8989056a44945f3816f1afa1b3479289f1007a07b40c48bea82df0c3c4788ad9196632dc7a28d190f0a104c0fc826313290556075810b006a2fe448d812717a201ec5a78ba517ea205c5f78829105620544788ad718662b7c5628ad9153211bc0aa86a702de1e2c0dc81c903862cd426786cb11421b7c7e680cd1636292c4c289d707723f14ab38061066a0cbc4ad8a3513e205e45b3932d192a440c1019503089a3ba47aa8eea82f3006403d809f2c5a2edc10391c509fe115412c416f88de2fd4415815500f62d3c5d2881717de20a440a88f115ae34bc6198adf15522b1456c89f719661e14268816f02f218c445086df1f9a2c6c51f809f176e436c38491c50e5a1c2c7f9850510d24c6415c889a82f3132481a8179033e4564ab2806907f6237419f8b7f07de115c764417982f258b4324848282f315fc7908ef482df2d3c4fb8b672a9a0c3c37b8c9522320f347e4415580f62d3c4788ad71a5e2b644fb8cb315322f0c6be8afb228e487481a86332aca2c6c5db82970f0a027c51a954d1f324322075c8e9021500d65fc8bf511e22b6454c810b024e2f443c4878701d600d42ef85ed0dbe53b45d284c917f223c457089af15b232cc5e881c903862cd4268916b150618d481a895d176e2bec4bc801702aa2c6c00c84e282ab05e40aa403597f22fd436f88f115be2b1444b8531057a008456c8a990f1206e45708a93196611bc39d873302f205bc9738b1b006a307c4f782ef22e606f45a7842d075e0d1c80f8c6c81d72fe44788ad915321e1c26c8bf917ea23c456c8a990f0e13243c48ae1135e2b5c6978adf158a32cc571810b1236049c2378bd105d607240e181cb166a0a4c4be89811896177c2f685e5147a25ec5d2801709a22a0c61d8fc50c6a0c54366872d0e6228d42aa8bb70a0603ac5f387cd0a26155c00c8b1b02ab0e3405d40eb93aa2aa41e78e1f0f4a262448c820101d6540c04381548aab190432280890a0a0f3c7f944e38d2215542ae851300a10baea76810a823b06e402c8347075a0ebc59a94a71635042e093846f17f22fd45e88bfb0216209c5e08ad9153232cc66d9703020a19dc45f88c3180a234c4888c7d053218d453f92f8821704745fd84e32bce2fd40938bd117f25c0c2938bfb105e20b45ee88eb169e198408582eb19661e5a175cbfb105e20b45e88bf917ba23ac5a785272e06198458d85eb12fa28f433b868305d65504319935b15221a4446c8afb0c261ccc29985e5111e2b742818cad17cd1a0e2938661163617ac4c08a390cee11bc26d8e150c262b5c5708635186634bc549805921421cd47c88bb702da3e4c3488fc1028a19b664a8b668cc319dc8278067071a2b647018cb30aca3402085c70111d62d3c5e886772e062fec4178819105a205458d85eb12fa26cc52887971966336c51983891c5e19843368675007a15f490a944f255a042a33ac4592d2a15dcbab466d97f62f0ca0e8afb23d61c148e48633096615a2330c70108b6465c5738f848bd719dc3cb85659966336c70b88d52ac904765fd84e32bce2fd408e812682ff259c0a39046823b2fec417882d102a5c0c5e88bf9174a4d3c5708a9315b2336c65985ed0d022f745fd846f1c3a1cec38081470aca24a41f7811d12fa259c54289c102fe02c435288eb169e0e246d09147226e120c7728afb0e2a195c2d880770079159646a814708de18d408d8967138205fc0338ac089c72f745fd812717f22fd45e884e32e0619dc2f58ba50bda3874a1988bf0a622b6456f8ae1052a32cc66d8ac5152624942b292e70e76235415e8147023a5dc22f5cbfb17f2385456c8cb319b63b54492892d1786235479f954307de23ac2a68b4f1dca368458d85d3007a484c2be8c251375174e03b81890212116c50a816a8a6323c4653889c89c75c0c2648bfb024e2fe45e882eb15ea) (ReplayFast.packedGroup 6 0x1e4365823512da2bd2118c8e717f22fec03c86cb046220542a6958b1c4108c65fc88e717f608c45bf958311d62d3c1fe88e717f601e43658548852f0fdc2a442319f6a06fc473810100f2032c1188ac081971bbc7da952104f61af42be80cb07d908c65fd86cb17de562c0868231129a0c1422b841921d108c65fc862b172108a61f78548837f239c5fd810100f21b2c0df87bd0f762fe45fa810b11e63ed437788eb15b2336c71c823507122fbca90827b1e4a461435e803d08c60fb2080c0a5037e04047d441bf80a20a8c04941af8d962d3c1188228821b2fe45fa8cf51c71040648d80a500f21b2c0808bf511d6238c5fc810b1f6a1bbc4798ad919b638e411a838917de548413d86bd0afa2034bb1913282032b044718bf9064604041188bd108de2d9c187891b014a2f9c03c877d0d9619dc8dc8fed1fde2dfc56c8adf15ae2b846598cdb0aca34bc5498235021a58ec6e3803d027e116c57387010d7255bc39987350b6620445db90132a824674058825f155e36540e09085000e3e4c6378529037e06ba086c91b11de0432118c0790d963ed4375894d060a213c46488d11e4e180c3aa8ba50cf623d456c8cdb071222c4bbb803c82032d9c1878323111a246c05280790d962e44203812b17f2475c1188b1b17a23ed442786f703721e6c26494cb176e1c5c346865519f21304059809d2e86562c2a440a580f21b2c08088e317f202945e88127111a239c4758231969e2fec5c88fed15b227dc5e38cdb0cee3722052cb670202238c365877d00f22e445fc8fb5051a1bb45fd88eb169e0a5c59a82bd174a14cc2038231014a2edc33294cb1b2213247d98e9e857b101c187867b11ee364456c8d770dee235465989f700d206ec2698e470996569a14bc10117221bb45fd8b6711c62fe44758b4f061e475c58d86eb1f6a01e436587c103ba08c43cd84c929962edc5a6868d0ca21392118c8eb169e04045b388e30dda2fec7da8bf917221b2c2a6929b054a562c6ab8d911cca19eca83866500f62e947b78bb6820323ac0808b1b16ce2d3c18780790d96239c4718bfb17f219fc033823117ea042c7da947b234e380c56c83ef07fa235466d89f716fe38e44928e1105722fbc40a81b91e4a5b42118c8e317f2239c5fd8b1b169e0c3c03c86cb05de08c47da894d052e0c1442788d1166a23247988eb90e9a0774458879b16fe35bc1fe865116d108c64718bf911ce2fec1878bd1021a46e48d38b7f07de0a4a080cb67169e0c3c03c86cb0462024c59a8bf911ce0af417782972ad6043408088750f521ae4405429797f601e43658fb5129a0a34182884f1192234475c88751162180c5f7958b16fe2e941fe867b28262b646598cdb13ee40d44958c931fc20a5c4118fc6857b239c5fd8bf900f21b2c5fa810b1f6a23cc56c8cdb071238e420c8bef0ba60404af04235902a1534ac5892484631f041dc8b4f0d96238c5fc88e717f608c45fa810b1f6a0c040ee95c31e7a2e94106867b1c7650cc5f78ad902023c9466d879b007a0e246b784c30ba508c647187c1077201e436580a3060e04347da894d032a077442784ab0f362afc22a410dab162fbc5fd8bf917a246e47f68b7f15b20af466d83ef23fd01e647580792a9a3e3a03cc8eb169e10b403c80c32d8e3e3a03cc23111d6043409c836d267204ac76f807917f240acb63916113b908c6086813911d62d3c216836d1f3e4ce4095807917f25b1c4ee88eb169e10b47cf812b17f25b1c1b6810d02724ce403c8235046101e603c800b2c5a0d9211ac8eb169e10b4151810d02721c642e68235109a39c2151c7d700a108d647388e3021508c6086803908ae55c44758b4f085a3e7c09c836d0d920a8c2cf857d0b921744016830103ba3cf41b0865d245a05045fc838d16a257ea086c8eb169e10b41b688e711c62fe46e196c72a9a0e3458d8e93046a043418384550462232c2d286ff027604d409784a313ba17242e686c88463239c47588e317f25b1c5a7842d021a0c1c1b68dc32a9a0e3458d8e93046a1154b338bd128a6562c11884871aea0d9c15e89dd2056175478a423191d62d3c21688e31b8608d41b68bf9071a2c6c47396c72a9a3a4c0868455079a1e6c0ea93650bb617542ec86c918465aa4b6f823106c911561838fb5129a3cf495b8f2726c9043611a88eb169e238c5fc838d16365534b63842d1b86239c1b6810b1f6a0434a95423591d62d3c4718bf9071a2c6cb63842d2a9a370c67e88e7102a1534ac582351f6a433442795c32bf908d65fd86cb17a219dc6c7423191d62d3c216836d03ba08c411a8c571f6a00b406c810b091e598a216c093166a0e2c5fc43fb96ce0f3e1bf8b34821b043426488ef0d960f349059642879b16a42648bfb02161bfc183813b026a128c4ee845716fe43d404f8e070e423f3c6b74335ab1604c4395810b057a2d3c5fd88fd19b62494475972085df1eec02842bd97f604c45fc8677111a385456c856517f604c45fc88fd0cee36445c8832317de32cc66d9035124a24a441282eb052e0af4809836d2a9a0e349068b1a85d70cb40ab42bd82622fe45fd8fed15ae30cc56f8aa917de23f466d8925104a208c4be8ab714a2278c33b8d9117223d5c659903515561cac14b88d92026184c7e2819f057a546c22c81032aae0f9412f82d304e600b42708573098e)) (q (ReplayFast.packedGroup 6 0xc444fb83fd1b15121e18387df24662cda1ebc9f707fa0c4419d82a317ea283c48883d5087e34cc59b433584422a640bf87d30fbe1f1c5e18bdd174a2f9c4ac86711b9630f208cc2a317ea01e45fc8a0f13ee336c48883fd06220c8c49486e30232416c5e883d5071a5b1caa6843f08aa2c6a0a5ccdb12220ff449481ad141e480469181a30d5201360d68cdb253e0a6c48883fd125216644c289e71302273c4b389b7141e0c440e78dbb2d66013407a802f02960cd21e6c911062206b466d83fd12524a7c2cc8235146a27dc313833a85df1b9431382ef13010dd606c80dd0d2e007a19fc19515a60b062fd8f27119e3ca494d88a2835b27dc18883fd067e0a8c5078cdb12224a7c4948599024606b43be83cd0582259c94089b7146a1fcc1e983d70296010c8f680f4858301e45fc89f706220ff466d89111252283c8208d870dba10fc1608e770716369c59a8375163610fca28845517210dd61c58b3506ea2d645a98d3316051156183894d19050f364fb831107fa0cfc66d89110c4e24a20d6c9f706220ff419f8cdb122224a4313831119b64a7c7ab87ed13ee0ff419f8bdd19b624441fe892902464a7c2cc8a0f0622443c8868967130a26dc4f396b30da606b2160cbf5054701e45fc83cd0546336c94f882712220ff449485991a6e3bdc50789f70622385c6c189851366278c4e882c1035a0cec1c581cf0002068cb5e41ad99b6244470b83fd12524a7c50783110c4e018451a80f5029606b2151ccdb12220ff4494929f0b3234dc50789f706220c8c73b833f06da0e2c0918b3512ce26144c089b713ce189c0308a35035a10fcaa68eab24322f9a0d6d2011a460a8c0d643cd99b60ff48f64335a1b24802160c91107fa0c441ea93a105824362177d095146908d614d94a1046901e603c8cdb07fa47b45e142bd8fba041e137890a80f3238c4fb8cdb07fa024c09587cb0bd201e429d8bdc80f3024c0838ebd0f9601e408888751fa62d9c77891e1007a2c6c8338ee30d3615fc97142a3805e03d2131c7c7256d08d63c090d6846712d47fa422985fe25340ca8ad309564a6c9fc400397f61b4c085888d000506fe25b86af20fe162425e85bb09b63eac282415582aa50740498bfb17f21b2c1148afb02aa1b2c0df8bb702621b2c09c8b09005a16a42cf82332b3e2e92119c09317f2504c33d8ad9196631b20dfc09317f2332402c813082ab024c5fc8b3506da0e2c1bf8395169e2d9c58d815507de08c40df852b15ea33cca9c41bf966a024c5fc838b169e0dfc1ca83911722055436581be84634d449048fae837f024c5fc8b67163606bc1f781be83c713bc8e241bfa83a024c5fd8e871251055659a809317f20dfc5b3838b169e0e5458d839117221b2c37c8afb02aa06bc6a58c6c835f19ec3328ba5278a2eda0aacb3501262fe41b6838b169e04c61a388eb03c504360498bf9166a0db41c884ad1721040633b8e1515b232cc81a8cb72aca4562065c07717ba2f9c3b5807917f21b2c0658bd10cee0552065cbe70442032c5db8bf500ee2f743b5807917f201443658fb50dda2fec41381010cfe19ec58d8ba524162d9c0868b4f2a9a57fc1878e291bc6190c56c8adf15ae3cfcaa181b9150613244fb8aa918662acc83d8bc6821b006432f81db0766351c5c2800d26dd040603b8bdd104e0a343b5807917f21b2c47892ed29ea2b6456f88d51e7e550c54c8cb319b63bf4554827b2c6e18d449684c914aa2a0c1f781210201032e5fa807717ba1dac03c8bf90d9618f40658fb50dda0a345fd88270cca5834a1e8de525da132426c8ad915be3cfcaa18cb319b62aa413d915d125a29541f7919902030facb50819f2aad032e03c807717ba1b2c5fe815480f3032c5fa807916ce024c03b8bdd0d9604ac098879d0f962dfc2f483170cbe040458d810d11c22fec1b88827035e2f4466b8925174a2bd43478a6714e62edc80995411bce58e4042939709a2017438486472046453a0d7c093106a1a2c4729349176e23fc5a7410d8202024c09587cb0bd204c45bf80cb17ea01e403b8bdd0d965b7408686ed0d2a1a2c5fd83712c0504365e888e519690406049812b0f9617a406585b90d321a6c1c740cb80f22d9c04980770d9623843ee8bfb11ca04c42f48b4f16fe02e434c869b0d264d2487a40b9969e23845fd813117e22c6c0338373017101e604984dd025501de47188e717f6040403c86cb00ee06fc0658bef2b1606bc08641bf80ee08c47da81dd11ce2fe40df8bfb020201e43be86cb16fe08cc264879b102a08d457a8cf3291e23d4317934a8467532c5db920b163619fc47a8ad919b608ca0d7c1bf046201dc7da81dd109e1e6c2648bf911ce2fec08080790d96532c5db920b163619fc47a8ad919b623ac0d740778462239c5fc81bf020201e43658bd102160a8c5fd86771fda2b6466d8077046723ac1c4407799b632cc5fd807712520fbc131407797f62354aa186332c76371c264803d0f36118c5738077278608cc1b5423191ce2fe45fd810100f21b2c1188bd102163fb456c8cb3057a235479f95432c76371c01e846302122b9ca9387010d7255bca839259176e550470181c10992016427784c72ae50af603c88e717f62fe41188bd11fda2b6466d810b02021b2c49483ef2c7a098e19a963b1b8e00f423182628547239c5e88bf917f6) (ReplayFast.packedGroup 6 0x550ca0e80f101a2046408392ad1d6e04ac7da411992363cfcaa180f101a2507408c88d30282024c5fc854d17ba3c440d18ec908ae11645b3803d0afa5b045618c8517ce032c42f814a83470a0c40a945f253631446f596c126ca541c99195948283024c48d941d2a86153479f8141082e23b20a0c91b283a550c2a68f3f01e20344788811911a605040bb972b275a0a0422c83e482ef15fc0498bf900565cc4917975910be11648158b67007a1b0443f80cb17ce052e6738b348283555c1f582a518f10346a0e86ef01a104ae20c899882331c6c22d8ae6820315fc066944f1f6903c648d8ce3283a550c79f88d511a611bc0498bf917a2042cb81867701e2040470a8cb715b22b7c2648cb3155218d402c8093021650744698107255a03fc75b8be70dfe4ba442f94530f42116c0848ae702ce13bc5639572820f15dca2f802d0cea0ae4799899882033cfc20d954312365074049810b0526246cb81809317f22f4433b88d51c2a2b6465986352a863cfca0e80292eb22d9c20d81031266009c23788d319c6042c078888d17ba04045a795132d6e05cc73f41019c2a2b6454c867711a645443c4891f0ded03c60498bf90cee20542a68f1117ba04546f28cb7117e136414c841103860402068c1030836119a05cc09317f22edc80980b915ea249c1958331235502e667989c9064e46fa049c0d1012602e441a8b9111c22fec9cf84070d2a04640a58bc323da2bd43c88b1b00322bdc5628a9b17ea1f8413788e317ba209c0788be7271233ac26481b9223a463412e40f18172034434a8093106a2e444708bfb273e101c08c814b178647b457a879116361f84369814106e23af426e88fb16ce062c58f80591659034647180b901264d24068836d076a0efc13783bb07522d3c58d868b17222d9c1878bb717564502068c09301e24d2405c88e117f603445fa8b9b11ca04640888b1b169e1d643458b67061e0dcc5c88bb7080e4502068c09301e21f2c08388e501a22d3a083c0b901262bec1ae901281a32e945fd837117ba209c0688b1b0cfa007405c809301e213745b387cb269228941b9806715ea18dc6158a6314d22e446198c6112961e3408381b90d1609645db81eb2b91034604980f10f962e9405c8ad511ca2e445a780d1185103c65ee8ba501722f9c095876b15f603c45db868b02322fd40bb88e1273e2fec1b888271cc214fc54b8b1b0bea0dba0bbcba501260ed41df8b4f16362f1429f4107820e024a08cc0b90126251c15e40f182562bec5e18bdd17ce1dac5d293490172024c33184f9023223845cd87dd11ca2fec1b88b1b003a2d3c36980f1228639d453181b9191e3b5c12c411997ce2e940958bc317ba2fd47eb86d3104e4e8a078c093077e0ea458d8ea516cd02e647080f117ea06b45f380b9012604640bb88e317ba1dac0a58afb17862f445fd837125062bd4392939e82ef06b45f3809302320efc5e880b9029635f45e180f117ea2edcaa38f850346242c1738ba511c22fec4aa8371012a2d3c4718bdd0ed64a0c0bb8d8915ea2a0c89f41ad812602e40a58afb17a235f45e180f117ea1f2c47188e117ba2fec1b892831b462bd457c824314ce29cc5498bb71f0a09fa08cc1191635068e0788bf517a2024c3eb87e10f962f745d2889517cd052e09587cb0bd1046608c939f01e22fd405c8bd1012617a45e188e3228e2f744708a6717f62bd49414119a73e03c45fa8bd101261f5c3f087cb17ba2e940958a2517862bd49418fd681e302e45e8809311c249343ee85e92e062bec078939f0172024c3ee85e915f62384b818371249a2e445fd8d8d15ea04644718bdd144a2e943928243211d046657c8a9315ea299c05c80930fba17a45e188e117f62f445db9541273213242ef911d11c6280206bc04d16fd02e65e880d70d1e1a6c47090132e0602e4078cd0f273d02e606b88e12e060dc45fd869b16361a3c809865f17a2238c5ee88e5169e150c5318cbf01e22d3c04984dd16ce29bc05c8f8481e334bc04983bb20262edc5f3812b0ed634445e1836f043a2dfa06bc8e302961a4c5db809301e20eec5d28bdd071e23844a48307045a2fec1b897031f0a280453b8a6717ce2bd499081191256035c6bf414b91c2007407883712e06238c5fd8ba517a2024c5ee811919ae2fd208cc3bb12920c1c3ee8ccd11ca09740d881e681e34e7c5c8831b15ea23845fd83712e06363203cc689193d01364fb804d085a3f8403c8bf9009a27dc1fe8311085a0cec0d68b3503763f2c4f982a319b6244494f89290b324a0403082ee809b01e45fc83230442046402680f12d8e0f32026c119044206b45078cdb12220ff418883cb17a2329494f8929053616644b38235136e28d40a5804d0002068c77040f185462fd4183811900f22fe40d68a0f12220c44191894d07ae0db41c6954d163611544ee843f067e4804691817f03460a3c5e180f106690f5e4fb83fd06220cec59b82a317ea0f5c5ee87d307fa06b40dc89f706220cec2438ba500b2253418381190442283c6598195077234cc19f8255087e340c900816503460a3c06e81cf0cbe1a344e8901309a626121ebc3fd122206b40dc807917f20a8c5fa89f706220cec1eb804300b2253418381190396070c19a848f163606541dc8d33067e095421f8d0313ba07ac0b28b6701ba0d4c32f8ca2891f)))) (q (q (q (ReplayFast.packedGroup 6 0x56ac0af816105c2024c5fc8b7f17ea04645a788eb17ba33644138b67034e0dfc479415d913249bc96b414b8126246c028810b008e3c9403c8881007a1c6c08688090d810506099803d04ea014a099d67f0a5902b67f3821128c901e6056809317f202e45bf8b3500a22fd408c8b4f008e202c2bb8c89101a3c9448d810b021a033406888eb17ba47043f58079176e404ca1e866515b22b5c9768cdb186634bc2df86e70dca3ee46c1812916ce0c5c1bf8a350ede45bc863803f027e5192094c39913ba33641a38363036a5492056c047101a3c940498bf901722dfc59a8119169e043406687b3047e06d401e82192802028466c4053805a01c4b54952280a32cd405c8b7f01262fe40288119169d0146028804710ea202c2bb880d1e4a0434066809317f2322402983051fce09d401e967f28023b8c380816702ba55bcab984a316120e642d9405380a2011c43a880d021a02e480d80f910ea545c40585771912033409497432d5204c43629573075e0e6405687b880a3014c023810d019a024c5fc80b916fe2cd408c8b4f00a203e409985770afa00b46448129007a5d0ca2982ff2d5204c4464849f027904ce8339743283104a60168c8901fa061409e40f981262fe407c88f115b232cc023810d0172246c02c80cd2b8e15dc2be802d110601c43629743006e04ca029c09317f202e45bf8b3502322d3c0288047021a033448d802b004e0c1464495ab01f223c456c8ae119662a4c09480592b8e014c2be86c50e0204cc43c88c9119625342ef8bd12e061cca099c09317f200f4ab7871b176e5c0c8d04129808e0434066817306ee00f4b3f86c52ae61c6c3919258823301341c590e2821b01dc5ee809317f20344078888d0d96011c05c8b7f123603e44788ad915be2b5c5708a991966336c5548c33152624944948389106220cc1f78401189625f451f8a5d021a2f4472a949f1aca04643bf87852692134426b8c3f033e16fc809860f023a05b48bd8be702562cd41428a8b205604a2095c2e903e2342c2e1850282532dfc18e819f00ee2f740498bf92832203435c825f0a3a26540f88b34823b47d439a411981262fe465b863b0c260474314410d80ee2f743658fb5129a0c14b9a973f1b9a12a459a810d16ce10fc18b8f8322f207bc7e24107875e2b4a07cc09317f2541c33b867b0cfe2f445d29633163503c603b8bdd0d96246c0498bf917ea042c71492ed0cbe541c3328106808f03440498bf9123620542a68bdd008e1b2c49280f115ea33cc07c8bf502164bb432f9507287a041e33d867f176e2e9458d8fbd00f22d9c06583ce81f3024c5fc8f110dde4b12023c54d17ba205405c8b7f01a2024c5fc80f9008e2d3c5f883fd009a4a7c4ff8ad915ea2bbc59a88f11536028c5f3876b271218844e3404781f23c442a68bdd01262fe441f881501722dfc3f686a701a2246c08388030afa011c01e8ee30422541cb818d8e808f10ac0498bf905fe011c70a88f317a20db44a68f2c808f0bfc15a842b022a034448d8ad915ae2a6466d8a0f1866230c49289270b7e1b94b8183ff130a259c4a681932e7e279c4db8dcd095204341368b67087e0c5c0238354820f03e4788842b01262fe440a80d112361b1c83386c102521c04a8388f115b2336c4929703129a5b04b57803d05fe4f4c6e683af0b6503e62a680b916fe0344049891b0216041c08c8b67062e03e4b6086c70d8a31e42bf88070e021c6c38b803d056a2edc1578b6701262fe42d9943d08760ebc5f3942d27562c2207cc0b916fe04645b38317020e024c5fc854d1236042c06896c101f2217410880290aee4b24ab8803d27165abc38082b5176e16cca1e843b075e06545f3819b06e903e605c8b7f02322d9c18b810701262fe42a68bdd17ea246c085881501a2009c15782a501f20db41d788f315b22a6466d812b260a4d3401f88c31b0645bc8d6412b81262fe42a68bdd11e62b5c6198ad919b62a6458d8b67062e20540b192e52cfe06dc0f5835704a2230c6c1807d22de49c207cc2ab085250b4ab8818d01f1046608380931236042c05c83992d8204640958429055650b41c18074825727742a6885d00524e2c66c411987321534b6086c70d8a31e44ee857708520aac7688132820f024c5fc854d17ba246c08580b916fe2d3c1fe804d13fe2b6459a88f311e257fc1b6838d0cbe2c6c0ca920b176e43545d2932700325b0404d94fb17b231e2078c0931c422fe205cc0f10a9a2f7440a80d10126246c083828108b20f941f68857145e0fbc20b93af10f222044938b4f02162f9c57a96af0ed62a6c05c8788820f03c448d8093020e046451797572c3620f49d6810a8233041c078881501a2246c0498bf908b600f42be811910260f6c1f084670d921b2ca83896b020904662be845b01e215345ee8093123610d4815887f02161b245f3972b2aae1dac0bb410781e215345ee809317f2246c1418107190a217c08c803d28a62b0c2ed85cf17ea042c5f3876b0256115c5b38ce7166a032cb60412b81e215345ee881501a2024c5fc8a2f07ca5abc20b938f169e197c05c94f48233116cb894107900615f4b268f7a81e303c4b8392ad0cea116cb0740f1923603c4b81809317f203445e8810b1c2a2b6466d892907de0ae4a29880b0afa5bd2078c12b02023ed4aab8eb72dee119a068c91b1e7e) (ReplayFast.packedGroup 6 0x14434888e9017a031464480cf0556097c1d7800d11d613ac2a9826904fe0a4c14742ab813a1c8c32d42938bf2173c9ec428f8c1200f4ba182ff117212b213fd58304df23cc56c8cdb2e425c0c082426985720a94ab7803d0bf24e12062c0bd018a03aa0aacb0901660372062c02b00a21a441d788ef1ec617fc062841705720a94137956f0aa616a4a2240c580a238d42ff88ef1ec60144348825f012a0ebc0aa80dd04d2154c27780c484d300a49c5859d0b521b1a0aac5ff11de3d8c34888eb02aa13bc2ad80bf0cb102f647488ef00a203ac05e80cf80a2144c277825f012a03164758154817b3d8c0678691017a17fc2ad80c50cb102f60c78691075e322437f802d017a0d1c0eb8659018a4e2c0598f730ab102f634880bd0cb1033e0c4826f019e55bc13440cf882e02541d784592a360f94139828104fa36f40989557019e539a137c4170a16143c01e84592a360f9413e955684d31a4432a41558c1a23ca078c2cb258103463328bb080a305540788b6704be0254058852711d22edc5e888ef17fa11bc085970317f623d4a65888d00a2034456c8ad715c22fbc6598cdb1a5e2a4c8ff81052c8a279414e859718963e4c52e811c82ab03c412f80b111de2ff45e188e90006331a075c8ef01d503c65b3825f0a4e03c447482ab0b0e05544a6832308de23cc13f83cb17f64c4c4798ad919b632cca0e8bfb176e04142a48665051d055647482ab005603c40ca8b6704be02541d7852702aa09a4479841704fd05561d780f111d20aac2fe82b304de0a4c356859f0b5a1a5c0ca94f70ece00ac0aa84990aa6310c133872901ba0ad443a8f5b001a506215ac34328d6301c28687af2c4905561d780f111d20aac2fe86ad032a1a5c3b386cb0056097c04a87c5120e016406e8167015e0552159c3af052623a415585fd032a1a5c3b386ad0b5a1b2c12f8095082e129c22d803d0bb6231c3e882bc85571a5c64480f1032a097c04a83af0546180c944826f0dfa23ac03982b4854723aca0e8bc317f62fd45ee86d31c5109fe56c8bb719b650745e18bfb17ea2dfc36991ed2376532c7dc8e29062e10041198c5a81e31a5c0ca82a304fe23a4b198b6704be0aac159803d0bee1d84168958301e10b460ca82a30d2e0aac04a825f16ce09fcb198c8911d20acc01e85f70ec21b2c1d788eb057b0ad402c8906856b0d1c06e91c12a1a0faa159cc89027e0ae44798ad715b2560c5bf8d2f18660c5c66d8bfb008e2edc8098bf52bce2fbc33291bb23563ee449289270c321dec09290c681e303c45fd42ab854623a45b383af032a1a5c13f8c89054a0254ac18b3517f6011c5db901316fe19945f78e2529190a8e15188e917f50a8e5b3825f05450a9622c83e50596128a151c8ef075e1c6438d803d05261c0404a8b3501a2011cabb9507176e2fd4af38bef15b2434c5788e211532022c0928e3f29190a4e34b81950c0608a4944428fa332512a142c6110d9a19dc701427f8bfa1bac3b0425f84be0dfc5b34275895a0aac134426f8d2e06544a6928927c6129c1368c0102d21ca2136c60327c608a4858425f812a2cd2125c1951cc5090e1d092b8845b3a4c10fcc81292908763e685130d223a2210cc71d168108461d38d4483e33144141843883cf0c64b8e41d18cca2d5a0dbcb9708d20b7416a41b18cca55fa0d7c28304f63be407d8575005906b601b803901aa2df20d3c7df256d068e74785cb119d066e3728f8a802f269c00b41858a263d7a0bfc817225d05ce183817282ef3cd44258851198905ce1dc93f48297003c01641418da637ba099c19507421a5c3ec932700323c74ae1809b068200b409b8139260e00f42fb8f7f120904a63e98d12821b019c33e8d6081f31b2c49e40b99eee23c2056c83910ea203203cc0a72949014ea5287b8808f014c023810d01722dfc0498bf900f22d3c0268ad9015a23ccaff836d242a277499d40ad81722dfc03c8b4f009a2b640498bf9015a0434023921501722dfc03c8b4f009a2b64029809301f22edcaff89dd286d03e605c8b7f00f22d3c0268ad900a6011c08680cd0c7a024c5fc88f12bfe43545fe962d264e2e92056d19311e501e60298047021a033405c809317f2246c03c80ad03b6193c2bb8c89005a01c4b5486c5027a1c04a83816d03262f44b818adb0e6902b6086804700f2485402983ad019a246c04980ad021604cc01e96950aee32241a396cf00e200b2056c10d008e01e490a8053075a0334049817f060e028c12a80ad08525b3c1598129043d02b6023805300f20eb405c94190aee322407c834680f3014c1d68047021a246c04981d300f205fc1838255036a20442bb8c892666074407c407983a6024c08580ad2d8201e2056c0ad08520842056c211060256aa03cc24b2ce5014e023810d019a02e45bf891b01262fe459a8051021604645a78053101620342bb857d015a32240a0405380f2014405c8047021a024c48d810b17f22dfc59a8119169e5b0444482d105ae0334b7c85771912052c1598f6b00a5052e0498bf901722dfc59a8119169e52340dc807900a202e4049891b02162fe45bf8b3517ea04645a7885f17ce1dac4138de329ea339c1ca8b67035e2c6a03cc047021a03340498bf901722dfc59a805102322d3c48d810b1e4a01e442f8881007a1c6c0a588110aee322410881330d8a)) (q (ReplayFast.packedGroup 6 0x2fec023869307de2d3c15981f10e8a04ec5b3866b0e490aceac186fb17f6011c68f843d2c365cb43368ba7007a05a40b382b28cdb024cb96961b169e2e445b3866d005a04dcab9807b02ce00f414083ed087e20045048ae32bfd19b613d82b1101910f65fd8b4f2b061bec02387470d260fbc46b843d25361d0c13d913300b2203c21f95730afa23cc03d951115ae00f46198ba70cd91d1e5fd86930e8e011cb6347478df6560c20b8421a55610842bb81f125d257323a2cc851d02549a392d5832a4e566463446fbab061bec2bb880907da0fac81592ab0e4a1b123a1d6c50d251c96049807711d91bee36480932b061bec46a85db14ca57343658fb520560fb41f382812ade2fe45ff92592ae601645fd80471e722e447018b090e2b0e4c58d46fb84f60fac15888108df3234c56c8adf15322aa43c384c914a91b3e08481030afe015ca909695005a4af401e46b98cfe18cc31a806522b11aa6a5e836a8d3f23cc349469b862e45246ea41b3836636aa34cc1e71301173e2ed85cf0ec1191630b954b0c891a562d6859f101d10f609d843c8d27024c5fc45d59dca20444068b7d0baa03522f6c387230d0a6e46a88d32aca3e346cf84d71aa237cc14d89bd03923f347df89790bda5cda347c86529bd0a263998289292e25f2345c53f183d19069698980857b1ccc32085b51c01034e04f8fbd0cba1464a5f8faf06d63aa406982bd1df24d121fec04507f9141e3b785068d0f23643c195668a7726048ac899d0a7511de287803c845f3ff408e801508ee08ba341cf791f261ce233ec20f1772277497845038f461e9c3ba8502899f135c340876b269e17b46a88ea315b22b7c0e481cb03862934267853711423f34a6c46759c2a2b7c5549125167d198e6198f828cc3202c9e688ca8c9b1b844118e208c8f0e641b146438cf60e1c4798ae312e62b644fb8021080a3f7c0348a2b11ba0c4c18a95671c06135c265811f12b611fc4e582ed039d18be1c388f315be293456c89f719662a645ed867b09ae25dc4de95671c8e01842328cae8c571e246cf91e7213d18a626495668c1b403c37a4609829e054c86d44418c6248fc6574149814e197207ac44107e20c3c56c8ad713ee283c6198fdf1b8a3a2c19d91fd07aa01840a480f5146a26d430989608bff262491285348beb27340e745eb91921d1c46545e987460ec22b8c94d1e260c6a094c307025106be4a68487127a152c67b414b850209ec0d7803d0ae24a640a545e5928a24f43b28193185d174e4188c4a8ba3206c0c145c78bfa1ab22dcc01f21510a2e762828a8b6742c45a04589860e2b4a2bac449183d15569e280028a8719943728387299623d42cb96a315b1125656b8d2f15be2b1481792e7092a44ba29fc08d06aa054c869453b8c6e5a7c03540a58a760294809853e814b02943df905d0a261edc16d956f1922197229fc6a701262fe458d867f2d26239c5fd854319462d9c58d8bb7010a024c5fc9693169e148c24f853e8a8719fc867453f96ce0c3c58d809317f2475c042867f2c72498c0a9898325de287c83884508a77239c5a78afb01262fe458d867f2d26019c0498bf917f64c4c70145338772451406c452d8a261972295cc81280914a611f828683ab07543e093b88a3b21d4465451194f24b6a272c1ff088e0d4a271cae312e62b5c6198449103611ea270c8911eaa051623c814508fd1376855868682b717ec300894d2e96322466a815b0326340c5e644a18d12128225ec0ad10ea193225bc39103ee23cc61a92fa896b312ca3344a3832a0e7420b8457094e253450844a18a261f146ef86512bd5127e187910289330ee4795448f873218042fd89dd1c61121e49886f488ab0c1cb99443b894622ec2534439a5be479c2844435968e019c5894429840a49221fec04106a90f860158d3e87b720349e088cc87af062c04d80e0879f00f42fd871d1f0d002e00580b2879b07244bf43bf8ad24722021c043022e03ca1ddc0671a910ede61f8a5a876b1b34b3543a98e3a4dca1c7c20718ed0e2616991cc8707302c479437d8b52167436041a3860e1f1c0d187b0869b04b4552834d1a150ddea01888f1b3d0dce28a8eba86bf0e2c1af437187722a321b7c5110bf2156a1afc1c90ff9096e12c82a704b50d763ef8be286b32d144be434388b6514a19ac4c50669078654a81e0866b1454b7c432b931a276410040db83164f2406d431da036203c3d59206863733142e342ef90a224f2173c64925610b561d994da85a321fc40942bd86be55ca15ccd3d19024ecc01e42b5a556546a159c109006e44cc1f38be5076e10f2155cbf917ba54245f342a59606334a151c825104625f2149cecf22963432147c279005909fe0ba809084df135c646878705365a82136c08506fa0d62134cf571249097e6048296849323349fc830882ab1a5c95240ab86ce02ac1b140eb8fbe154a01acbe717ba1dac01a40cf96f607045b640bd8f9a0922028cbb92da5000e0288003017a033c99f40bd800601441d780bd018b0654348826d251102f612f88e90545000e05e88e904be23cc56c80b111de2f0c5e88677000502f647780bd1ec603aa05ec3af017a031464480510d2223a406782ab04d2055413f803d054a097c04a80eb05fe128c16e826f005a01cc098426fab065cc4475826e84ff1a44390865484d3) (ReplayFast.packedGroup 6 0x489a471c7230e4200f2470c94304c5236636f8eac918b1b04b3486c6917f13fc2688c4481d328cc51a80e921c922f602e915891773bbc32e45538aa62c6245cc913224d13de3b9886b09ed22ce369861119b628cc97b48b18cca23c43698c1c915b185c5e548a38ee62c9a44ac61122ae47b2295cd030a5522261888b5a91071f142c84871842a1642432c8990b26226a429c28300790b669a882d92575213e0c886ef0ec10cae3d28f4b0656000473c484b95de4a7a423c28101a9088e307901c8203236408040218042088a420c30f167d012e46e804a897b1eec25e483591b634923abc4f90ead1f8622b87e090331e8c5e34729804e5482353c6a70e511bf635386fc80131a9c004410f8d4e043a089c6a70225160635385808d8f1b1c5e146c18d822f0a362c6c517852026b3f8bc2900f555c5e147fdad522f0a2bcc57917851bce3798bc28d7b1af45e146bf8d7e2f0a07ec0fd17851aee35d8bc28207040c5e1410982122f0a2b9c57317851bc63788bc28e471c8c5e1471b8e362f0a38cc71917851c5e38b8bc28ddf1bbc5e146ed8dda2f0a375c6eb178515f62be8bc28e431c845e1456f8ade2f0a2bfc57f178515de2bb8bc28ff7246c02389288ff3246c0238e288b2b246c0238d8c801b003428c861c8203236c08044658b2a11923f9c6d310a504ae002812a8fd70ecc6a347e99e8a32e23f1c91b231d012e46b804a897b20e425e425f9222097a3abc66f0ead1f861d18a108fbb1c94537464d921a193219fc94d067d08b63e2822c8fb72454712478f80521e3a2a9caad08d50e1e1c38bda852f19fc60a413b82762fca082c047020907c60f8954683c319ec0f0423192220a5a0d6c39d0461061e0c381ac82ab05542a9435d873a0d723ebc7df1c0d10be4a2842e85431f64150406d8f9a01b23ead5890d25117622e93bc8bd327742f4436f8f8a0dba3e5c7cd19f91f261cc903c8f874a6c45e47bf8f7e26b20bbc94502ed1ef643d8f608f6f167495f47af8fb2570a3d5c3ad2095025e3df80968f2b1b34741466b805656321d4c3a70f290a0e34483a882970a0c0a541d183a219aa350cbd50d411ea6aa686928f475b1c3494539898214e23c9c4df21f50f5e00c869707ae1e4a3cbcc8124811e4e10780190f251e5604f947e861b00643e6830c8d871b0c5e147938f9a0c3487f8dc08d931b245e1430d841e2dc412d830d1d551e465a090b104160ada28fc65d0b96357428f42b7813e0e9c1b341a983520ada3c1c8cb118e0bfc2a647818166313a03bc0b300ed0aae1b18399074207b2049c0930555049e04981268217024c085474b81261d2a067c093019d00d604980348eb3024c97940a38126028a1a2c093068909460498250846f024c11b42478126091a3aac0931f591d1e04993ea8e8b024c64d4743812657fa392c0932d691bee04995c48df3024ca6846cf812657f2352c09315c91a76049869c878f024c1e343c981260f22351c09312a11a860498b8c8cdb024c35043c381260f0a335c09316c516b6049894e8a9b024c4a944c3812623b2235c09317ed119e04986a2887b024c352442981262c5a210c0930fc50f7604987ea86fb024c3f4437983a65a3a1a6c29108ba41920a6d0391cad012e35786b5029a012a159d1531836401a157cf890c2e012466589e914621aca149c1fd1d9e3a542e1886e83e3024c1238bb50e9d079621487b080e3024c03888ec83c3135c65b41018ede1dc486340cd8ed6185c797866f09f20332073c8f3009a2b62066ca350699032e049946d16c60de45c6405f8f3623ac0f04047808e562a027c1ff03fa235c46a80cb2d3614044b4898914c217bc44b8a4b01ce017c02740cba24a0a4a03bd1452ae5015e46b837b186e585a023d41d2b0607c408480cb2aae0a0c023881310ae4cf49d7857d1f3652f42354047ab0607c406595570506015c35e80471021015e049958303e20424a298bf517f6032caab805717ba042c349810311a60334b608803007a1b047b581b92a0e53d202bc109020601dc02b80cdae524854016803d2c3e3daa023c0930a9a560c0f8810928a6217c065955717f64a6cb058ec9055e1a4c02391df18ee0e3c5c881eb042a2cd41c882aa8197024cac181f10212040c469857f0d9e2f743498bfb019a1b0406588f115b22a640f2885f28a62fd40858101104e0acc3c38be70992220453541e5ae625bea066c0930d26560c0f886cf17ba15fc08186bb019a3c4408593ad050207944098be710be57a4159c8150afe234c56f86f9155200b43d085ab20e9032e049958303e20424159973128a615fca2788150d9e1b045fd869317ba042c023867b0cca2e945db906d01962f9c37c95888567024c2bf958303e20424081802d05661b04b73837d0b5a4ba45fe84c728a60cd628c83348567024ca838bf883e3024c15981f10d2615fc3638cd10e02560c46a88d307da0f9c899828109864a6c7da95072ade131c405810b176e13bc42f88751ca62f9a159c1f10d2615fc36386cb19a2560c46a902b02d2204c1409507007a39ac65b41f197f6011c049958303e20fac13d893308ce3ed45e886cb07ce546c46a869300ee042c5c88bdd111a19dc4788cb715b22b8426b84d91966336c549863522a60164ab98165007a16c42be83dd212507c637d958317f6011c21095830df6))) (q (q (ReplayFast.packedGroup 6 0x9bc5488be714121dac21c882911220ddc23c919f0f3e49f420a4a9197222d9c1bd885f0cf61fb43ce900f11d22a245a78a6b0c860c3c6ee8f07151b2adc439426f97ba50cc56f8a4d0cf6404c5db81e12d3e09bc447cbe7141213e4447940284df0deca198adf149a5d4c42f83cb15c625cc56b8d2f186625bc56c8cb3153219ec3f6891b0f3a2a2c535879924f24aa423c8f07058a0c3c137923708292a2e807895513761c6c38c842702063fea544c6f50e2e28a43628577020600b21d5c88110fe0d9401e83ab0792029c6d24a6d910221fc53f8a6c95032e9c01e4a7f8e3600f253dd13b24f220ac537d09f11351ba663e88d511a6135c6f98d9f2d3e1ba44158a8092ab1bb4536900f12a929b6440887f112700f408486c48a0f224c44894030a0e367a533ca4b14cd29ae30884d92135299e2f78b5e836f5274a4c8165036d26ee61789ba94cb403c4aa871b0e32295601e8a4f8502118442b49558dda25542bb857f18a600b44a88103126509be46d830f0632525c137448991ce122251cc37b1d160c5c176912b159207cc23e85e31c46206c60f4a378e1e24460a190d28f831f047cf8ab505ba2442518cf531457157c51444898d261224a198ba489132b6454c848894531c5c4aa407da692531a02dc05b00fa02d24c9c31328ed03be48b80ef2af11c4e4c9871285870b0c0494a278aee1b1c2d2c5a50212514a186c3a706192016231816a84ef245c5bf4187805a314c13b818707ca1c5c40285830d8113d647c8ad71a5e2e945db84f50e1a3bfa512cb9116ce2c6c5bf8b21176d288e67282d0830f09dc5a48187001128865088732943f514c7b294250af659ba508c703176d044e089813c901f15e44074a0997ba3a8c5f347158e2a2e421c8cb9107222cd2055c207015528165c889ff86f62d9a4feca9b19e627243c4832711e5054e0a9930293f708540554575888e15d24fccb13086a0e3492948d18afa1b0212ac6eb12923224182883f2e6a12b2129c25304aa1f7c00e4887918a0d1a408c577102111ce239888705ae46a2361c417132246147cd803d02120f9a2d2c1030c0a3d9c403416183120c1c4688b7519d216940b481610d85257e69c880a8c0b15fc405433f8f8e0c1c69993f1067e3204791871f12bd15c62b88d32890b250c2428c0108da24f430293f8935706244d549f384f62eec7cd49b997761af24d4c69100324e1c4d445fd928a26e485386ad0bfa331235ec27b289e3e6c35e8f6c8db71b7c36d91c293d31a344cc49e1832a274c7cd89e108324b2a4f0c195129227642bb945f0f1e00b24ecd695007a1c6c36049d38afa1ca44b649cb821205aa4e1d185267a202c2be857f0aee3e6c01e945f1e01264643f8990937726b440540e3832a1a5c07149b9928a5ccc49e83010de926c64058521135b15dc0164999a1622782036c06d034d26564a286ed1279002e4cc800a92b31e1c3c6877105325a822d3c30719ee250c4ca41d5832a1a34158884903a909060ca8945185e3e5c24c89371ae60bec85882408563065442a8945056221642d389588f27184470a86770d9a364a3c7c103126604f48a2857f0d8d075637a894512b21e3c2d3802c81c7006478e8cc303aa5494286879280171a4400c89a91356038c01e800b026e4c1a4d5c09d13531a4466142b186020ac4b9949a78d223c724ccc0190fb217dc34b8f1d1efe3bea4cac431093126462be880a930700b408186c492db25244b5c57d101f1c6436045cf8ec2181c2e485cf101d25962bb86c08ae325346628431083a33dc853860118024fe49fb857092bf1a3432b424181c209043b140c99f8a559a005d339001501b60b987df060e0b6c064887b00d925664a286f50ed121464a18307251a214467b8cc50931137e08186c68543006426f853305410e2e1c58b3492af3e6c1f349558dda1b024a9c6cb234a1bb21b2d6591ada0d924a8c8070d891aae5a08f5129361d8a1b1c603119a231c15487df0611031e4a0860327f20d8c79888cd05b6031a1b1c9410c064fe417e82cd018f180c4a088e906d60d8c1e480c70d55057e0af836a929f00f46409060929700ec2fd887b119a231c15487c706110a9e01d803910f61eeca2e92051f3e232c28b8309054e35bc3cd419d833a30fa15cc7bb0571252637586ef00591cf60c68c80890f253449e86f50e821cf424383050bb627742544129929a04a24a3c6eb0dde38ac4a68f2711a23e6c939493f82121c6c36249218bf61c643b247798ef2248214fc29f05f22df249ac321007924c63018e42925b1f4c4a68307031a344c9ae4929991218047c344c5898a41ca490c77b1881247e3b98a4e825b1dcc27c812c8c3b187412780a70f910ab636486c50b3e0ab2485c03d078208fc48547838e021c8c47187331902177c3c1400d801a35ac39182b88a67063c2994911841e24d2486c7d31116232416e82d707c9241e37989069217201c1f649098abe1b021efc45707ca516c60684a51db20f7a483c6f1005906ce1f5951b0365240601b81b3030d1aee4a188e9083a23bc4f583e70de61bc476e81090d7600b45a5941f060a00f440384a5095214540cc80c70cb923fe069809f2b96238a47dd18908c2085c1e48362870b019c1c28fdf1c22495481d897c91df250c6cc48ed928610744709481127a21ec30248e580f6) (ReplayFast.packedGroup 6 0x16ba1dbc719007905fe017850708821a4cae98b9117de2fd45ee8b7f102e1db41db817f17e22d3c3d183f1298e49dc6f1417f97220c8c2f18bdd17ea2fbc31e8527298e12c4479817f09922b7c2ef8ac51e3e5d7c3e68b34876f2fd45f78b910a4e1cac42f898710c617bc59a839117ba2fd45f7876d102e531c4798de309a2136456f8ad7158a06f41db8e6c8bdf144c32143b7876e17ba321cc030c5f42c48364507805e149c39584410c7a1a4c5f78bf517ba205c3b688e9169e1e8c8b988f3298e2cd456f84d905ae2b14554898717ce225c3d0889f0a0d178e1c8839306f62c6c4878b6689632f9c5fa898717de2f743b688170d2623cc6f194c701262b6456f81a115322b1455480212ebe1e8444f81cd148612c21c2c829105619fc450838511ba3d0a16bc5130d1241b46cd87cd0e3e42c4328865918065b7c32482d723be0fb2283c4b10bde290452f44418e56246c47482df0d262e445f78bf517ba404c5db8b4f0f461db433294c711e6378c26c8a8315b22b7c56b8ae3092a072c0e18cc9196627dc5628d2f12e61a3c26a88b91fbe110226ac4d10cca0c544c99159131a12d6304919a89131c04725444394b6299a017c02f0d250ff63768a2915121c5c36288d10afe109413d8109007a201c1f282dd2ce50f666208caf20190eae37684b4805f239c01742bf93462624223808e805f00bc15f96dd16fe4d245ee8bf5174a50cc56c89f719662a6433d872b0756223c5358611122e422cb4f88e9169e1e8c5f88ddd00c245bc94a43ab96fe2e44221844526922f745fa8ba528662b646598a990cf6404cb4f83ab14d653b419196c71bba13d44c442bf805e2dfc9a48bdd17ea2e94a198adf15522b5c33d8b91057e2f9c504876b1aa20ff4686931909e606841ec943315b232cc54c8ad70cf61cac48d86e911d230fc5a7864314950ff6a198ae312e6224428343d98c22245cb4f819d14950dde3b591dd09f20dda15fc02f16fe4d245ee8bf5174a50cc571897315b2283c4fb8cb3153219ec5c884890fda1cac3ce862f10e60afc5b3888f14d6184448b969f11d22d3c5f8976507e2369c6ee82e529920f4a15fd43315c625cc56b8c3315be2b1456c8cb30cf60dec18b8e8b057e29ac30889171472422cb4f85bf24e20ff43b7916f1b6a292c8c842bfa8662b5c619837b1baa01ec745831715be293456c8a0f19662a6433d872b12361bb437487170d8a197432b80e509de1a341ea83d92806135458d8e23057e178c0408c1e90e71cac244802f0c5e2dfc9a48bdd17ea2e94a198ae312e62b5c6198adf149a2b6450789f719662a6433d8b910fda5d4c4398b67111e29ac308969f11d22d3cbb280ef24f1223e5bf8b910e2e23a45a08b4f17e20fc49364873aea6217c3ce837b062e3a2c6ea8f0703d621cc95487b91572021c277902306ed18be5bf934917ba2fd45d2943315c625cc56c8a0f196619ec5c890132d3e0eac53594ed06465b1cbb280ef09ea49e2283d76529d90eae5ee8bf5174a246c31794ec84070dec18b8f070a7e4aa2017d34917ba2fd45d2943315b232cc33d8b91091200bc283879d111e10fc4cd895514d6184410188e907562d3c42b89bd050216cc58d42038cf65a7c845863d28662b5c6198ad915322e445b388e906f6111c2248b4f061e37744de8061134627548b780911aa20d5c0d081c90405266e447934917ba2e94a198ae312e62b5c6978ad913ee32cc54c867b17221cac8098bb703be0784b4f86090d9612d453588e9169e1e8c1c391431bba018427a896722de49e44e08d5103020cdc23f488fa6922f745d2899b111d141e5ee8bf5174a50cc56f8aa90cf62f9c504876b1a1a4c6441588291aa213cc283897d03423f148458c4129d9266ea198ad919662a6433d895514d61844845969f133623a45a78ddd137a01848b78b1b1aa21e4489a499b8cf65a7c845863d28662b5c6198ad915322e445b3837b07fa23a45a78801061e37744de89a322de02446a8833709c5255638b8954911f00bc9a48bdd174a50cc56f8aa915b227dc6598a990cf62e443959013176e077c0f0969f23ba1b2c5f384b514d623a45a787a3070e450c6ee806112ce45bc4e08d51066e33c451b8180896b29b4545402fa6922f745d2943315ae34bc6198adf149a2b646598a990cf62e443f69753005e10fc163826f096a2f9c504876b105620a41bb84ef0a0e312c2ba8b671ad251bc58d88e915122d3c3cfc611165d141e32194ec896b217c33d8b910fda1e7454888e910e629945a78ab714d6190c6ee426f858e404c5db969f0c124aa44c48a4b271100be5d28bdd28662b7c526975326922b8c4b98ad9153219ec5c8826f005e12d45f38a0910d21dac415882911220ddc2778d6916360e4c8cf847d02e2262a25ac63d28662b7c526975310be2b8c4b98ad919662a6433d8b910f3a2994535861121165a7c4748b4f0f4637740308a3d22de141c6a8833708f100be9a48bdd174a50cc56f8a4d0cf62edc4478ba517ba404c33d943315b232cc9a481df2d3e2edc56f8a4d2ea6217c571897315ae34bc4fb8a9917221fb4395879d151629ac3cf802f05ca23a45a787a3070e450c25a847c8f3f21cc9548ab9156e48e4387899b1bba5ae2137cbdd28662b7c526975307962b8c4b98ad718662b646598a990cf62e4448d8b6706f6)) (q (ReplayFast.packedGroup 6 0x30cc00b8b7f16ce3a2c0f58dd500f62f74344885f204a2f9c3b58057122e1c5c67d405780f62dfc18b8ad9146a1844028c7170cad008e0e680791edd005e017817f009e23cc571897315be2aa45628ad913ee32cc54c8bf50e56046c5ee861100a22f9c3b58057002e024c0f588e9169e008c58d867f070a3d0c0438a6b113e225c44c86d5286a11c43154023813e0bd4354401797ce2f7408d83cb11e62b8c4b98ae1135e2b7c4b78ac515b227dc6598a990a4e1cac48d886710d223a45a7838704de235c7ef8023002e2cd41768585213a051403080670389005e1108791163619fc0b88067017629ac00b426f90d21dac30888f315c625cc56c863d0e5628d464b8315022e021c58d8791166a0bb42c2832d0289021e30889f719662a641c28f430daa3c6a02bcbdd00a22f9c0bf804f023600bc4798ad718662b7c5548ac515b227dc54c8bf50d12149c3958b67224a015c0498d0d004213bc13788d711d22d3c7ef82c50046112404342c591e62b7c5548d0d09de3b3c56b8c33158a2b644fb85b5113e13f444d882918820cec238808786aa01ec32c405797ba00bc0bf804f11e62b7c5548bf500a22f9c5b3912502362b8c4b98ad718662b1456c89f71532149c3958867058a235c16b80230892206c271805706aa11f414a81fd010e22448ac938885af235c7ef94ec858b23cc137c76b0c222b6451a8245861e53b208bc8670c222b7c5628ad9146632cc54c8f550e26008c4ae86d509a21acc08b863880a32f74017817f009e23cc56f896f158a2b644fb8cb317ea144c47482d7169e2cd40e48ba103d61ee442f80511bea31641c28b1a839b144c830862e82372a2442483fc811311f498d847a809f0224027869317ba2fd45db866511e22b8c4b98ad71a5e30cc56f8aa9158a2b644fb8cb320262e440bf802f0e56246c08d81cd00621254931882b105201ec100826f22562cd41228be70ed63282137c5b50b6e0702122c69317ea2e44186949916360e145a7420196fe1a4c3328b912dba2d9c8cd83171642022c0808c4b130246ac4df899d122e4ff46578da900d646820e6c17f17ba013c08d8b7f0d262fd45db866511e22b8c4b98adf15522b1456c8a0f13ee32cc54c8b91005e149c395891b039a04fc222919b04022cd405e8be701261dacb14843911d22fc45a791ab07e203bc8fe8c7d07b1080695082ed0bc5073634986650a4e1cac1628a7b105244ea08dcb7f0d262fd45db866511e22b8c4b98ad71a5e30cc56f8ac515b232cc54c901317221fb401785270e5640bc100824517ce21a40e68b3505da046c011844508fa051c488411b87ea11fc08d811f1991008e4c485070046110a0e6c72b16fe09145f3876b0d262edc33288f115c625cc56c8a0f19662a64809891b039a11148cd843911d22fc45a791ab07e203bc63e8caf0fd10736110872b048a2f9c4348693176e19944788ad71a5e404c8178ae312e62b7c5628ad913ee32cc54c87ed0a4e3d544c481cd04de136422182c59fc253b2122c693176e1994478885f15b227dc5828b3504072b34a76420196fe1a4c3328b912dba2d9c8cd8317040614fc78384390a0d013e027808991d21e8a027c3cb0d262f745fa8bb70cca23c4571897315ae34bc56f8aa9158a2b646598a9920262e440bf87ed005e149c3958089009e2d9c1228be701261dac650802104022cd417681f50b3212d416242018d262edc33288f115be2b1456c8a9900422b5c6978aa90ed6404c6508b6707962b8c4b989f71966149c395891b044223a45a782e5082a0b1463e8bad189625f44eb891904021c3c7e1925521a62c6c02c807b0d2e0e9c9bc42e585ca47ec2028598858b34ac8cd8506848b1a4c5fa866511e22b8c4b98ad71a5e2b7c5628ad919662e4401785270e560eac1228a6b058a29ec2d8870d092a498c0e0881500f616d48c2912b007a2cd42318da4858b1a4c09f85ef017a5b6a027c02f02fe2e445fa8bdd01121a4c5db866511e22b5c6978c3315be2aa45628ad91532404c293872b058a2f9c049876b1a1a4494650861b0b22235c63e853f009e4bba162c3cb0d262fd433288f115ae34bc6198adf158a2b6451989f719662a645c8802f0a4e1cac1d5879914d6091453d870d092a498c0e0882b1496022c2dd84fb11d204044d9895b169e03cc0e192550fca1ac2122c3ab0d261b548d088e900d22d3a044c3cb0d262edc33288f115c625cc56b8d2f15be25bc5628ad91966404c3f68527123640bc1228b67058a2f9ca7688690ed61a4c5db866511e22b5c6979013205e2b8c4b98ad913ee32cc54c8387082a2eb463e850712fa246438785ef21a622440448f1a882b1a4c5db866511e22b8c4b98ad71a5e2b646598a99202646ac88684d51f02077a162c85f07961a4c33287ed12361e741d58b0514d62cd417685ef25520b1c1628ff923363ec491b81c9082917be3048a3708f909166978c3313ee32cc54c86930cca1cac1228be70ed621a42c888d718fa14fc4c48443175a53b22c8c69308f3444ca764245879619943f6891b0f3a0eac3cc8a6b25520b9422382c51e0e11e48cf927d11b6105414c824487e71f341078590839b2734307919b14960fcc01184d90f0e18dc3c68771204601840e645e3905616664328a6e8a0f307c4c48c4b149613649c444b18b2e16646f744418aee) (ReplayFast.packedGroup 6 0x23dc56c8a3313ee32cc54c8b4f172220ec3f68941111a246c1e5811702e22f9c3088a6b032e1dac1268fbf051a17b491f81cb0dea235c646878b127a2e9426484d10c62314c30189930b5e26d42af91c8849b1dac4fb8a990f121e1c78d8af315060c543659341067505160a98d2b058e0b0a077c6ed0e2e1aac49e40c7802e01e441d80c70dea24ec13d85d4818f20ec574865f128224f462984270c02445c3b4875f031642c4a298363036101e64738bef1722005400b8bdd0eda03bc5f380790cbe199433d8bb7174a031cae98b7f11d21e8c5f88b4f07e2093456c8145166a43bc3108ebe849b27dc3118a34840705442ff407997de2f7403c95d311d22dfc3b687a317e22d3c47b8ad9153227dc51a8c97103e22147f08dbe80f32f740778be717de1db447487a3169e23dc56c8a99196627dc40f888500f218444898acb032e325c18a91592e9a1e2a03cc01711d22d3c3d18bdd17220054395891b00f22e949a48c8d03865c7c6578fdf00d23472077cbdd1722005400b811107222cd412488f715b227dc077820316fd03be00b80150492044459a839117ba2fbc07788e904562d3a124c6650cf62edc2508ba48457072448986110eda23dc9ee8ad906260c5454c8cb3110a1e2c0cb9158840323dca658ad90d9627dc85d893c818f3d444a08603050600f423082010ed2031c67b89391d81080637a893b2f010736442897c832f184436a953e82ff1b2c37a89530c660a342688c408177205467b87890f0e045461d40798dda250402b893d18a6180403c80bb0e32031c01e40ef91d2250437680791902490402b893d084a314c4a596050c020f84b7f894f04921eb4ad886f90ae616ba02bc0790dda33dc49c81032a360edc36240158d26005c02b801511d21ea4077818711ce2e445b38be7169e2f74308830f0ed605fc5bf89171d7e28d459a8ad9028905fe5ee876b11d22d3c187883b0fda2504446891b15d242c40cb807b02fe2b6456b8a9913ee30cca218fdf100210fca3786f51e1624f45d28c531b3e161c7df417f91ee504c33f8ba502fe2c6a0cbccfb0cae2e949a4868d165e2c6a0bfc68910762ba4141899881df005c00a88e90f5220ec02b894110ea045c8bd880d11ce2dfc6a087c717ba2cd45c88b4f174a2b346399412802b015c31e8017002a5b74ae9817f030e2e445b38bef16fe2f9c1bd8611062e247c3b98acb138e237c59a8bbd0d362b644fa8a1303fa05143be88e9169e0fc46d380ef218a22241e9909104c217d44d24145802e2504a0988f7174a197c33f86030fbe2c6c82680190a161fac2ae84eb1aca05120bfc0152ba65b7402b801702fe2e445b38bef16fe18447e8831706f61db451a869b177a2b6403d81eb28262e943e285131ede1c7c126417f928223a4376871714521b140a284c502fe19520a2c43305dd005602b80171282239c47487a917222f745b38bef169e1db41878145030e2f9c30889131596271c2d189db15b22a5c4fa8ba5290e510c40f8fdf0c061a24141867f18962c6c4bc8999002a08ac59a87df0032413417e855d0a163454275414597de005c4738bdd0eda23a45a78b6700ae051448985a3252e2e920c3c9410dda1c5c51486c51e164c3c043817f8cba1a348834145802e2504376871700f21b146ec8103100e061c300875f0eca1a340cb405791ce23a43d4872b123605144798ad915ae2b8c54c8cb313ee30cc697897300ae5b742738b9117ba404c5db8b6717ce2d3c8f488010ed6199429f8c7b0401015e00b805711d21ea40a288f315ae34bc6198adf15522b644fb8cb3153205c45c88bdd20262edc5b38be7169e1dac3328799061e13948898c7b19422eb4a21898a82e320ec4a086ed144e5daa0a2c01700ae23a43d4811711e62b644fb8b9101462f745bf8b4f159a2cd208bc875107625048c285210dea24f4629860126ce1f1c1ed405791ce015c00b8b9117ba404c5db8b6717de1db4332837b11ea2b6456f8ad7153232cc4fb8aa9186634bc08d811711d22f9c5a78ca12226476c40f8fe9110a2eb44c5411baba658745bf41178f8a180c4a088e9169e1ef464e9113007a244c03c40bb8ebe1d94aeb86c480f31bb449f405791d21ea40d8872b123623d456c8a99174a2f749a49013176e2d9c5f78b4f03c21db4442881f2d3e444c4898cae809f3d0c58d402fa86e11842d94021a33a427a00bc8e70d262e4400b804f072600841c88791163500864ff8017972200bc0bf804f11e62b7c5548bf50d12149c395801717ba015c0118be700f2024c68684ef0042021e38b8654804307ac56f8ac515b22a640108aa91a1a1dac5bf8ae312e632cc56b89170c2216fc51a8bf1063e4d4458d86b90daa1b44176912b0b6a166203cc02f02fe013c02b802317ce005c5bf8bdd17ea1a24293885f00f2245c30888690ed62dfc4798ad715b218f4395826f0b7e28d45a7831f022e04fc0438b1b25760b642344087888a23cc571897315b232cc54c867f02e229ac21c847d08f6224417683f52d42322a03cc6ed0e2e28a43628f5111a23ef432b857f2b2219243b1892f2ce5008e0e680790045015e00b8b7f17ba00bc0bf804f11e62b5c6198adf15522b643448b67062e3754745807b03d6015c0438be70ed63434277865b27d21c5a043cf6f204a01e644090b080af00bc02788f315ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x510c12291f9192e49c41118f1b203e3f147df85930aea0a242e085c5251d09164f88c7d1309088e1bd830f1e6e2b5c619835303fa31741aa84e510822b6454c89f7288632cc03c876b15c22a4c4d78adf149a47e49388f1b203e25dc7df931d134a19e413f41fb802603bc00a80a311d255ac00980ef107621d440585770c0a16948c2933d1362314c1f38cef0de6254207bc8dd23b1023e1f586f30de2595a021c6111966010a009c8e70d2600545e8867711e200545e8867717ba2fbc3b68b9101de2b6456f8ae115c62a6465989f7146625bc5548a9312e6004c48986110d9a1e545358a350c6618d4268808f2d8e2d3c03c81f8811f01145e88b910cee179c366861112262234191808f24f6384c357826f0e65023e0228ba517ba2f445c8888d14221c1407b8be7011e0e441c9837b16362ed45b3408f80b22e940fd8fb7011e2cd40b6817d16360ecc4d340f797ba2e444468223072207ec07b4223974a2234088821d16ce2c6c0f3817d14be04720fdc17b0242047423f847b14b60aec4c440f7974a2234047817d05ad023e3b6873b207220846d8878880272b845498ad9153200545e8867717ba2fbc3b68b9101de223407b927b11d25b1c5a7801317ce207c4428985189627bc04781f911aa0b9459a81fb1636088c5b38bb5056e2e940f58d9f0fde024a111cb3515c625cc56f8aa90cee22347f482f11b5e307c43584f7195a3b3c5d284ef09fa1f7c3488019188218a42ac41fb95c226bc56c89f7196619dc033908b0cf107e654c8117110a32cc3b68c970585023e56c8a990cee2b84549927b022e268c40f888513022b5c6978adf155227dc659876d111a404c5db90d303824e7455784ff174a40e44c98739146a05d40be8db305ca088c58d886d166a2d9c04780192a121f7c1d3922b175d004e4748b4f002a5b1c5c88bd10cee2b8454980f724f62b645ee8bef01de07ec12281f90cee2f7456c8cb31f1a27dc46b85ed189625e44c289ef15c625cc56f8a4d0eda22341728b3502222d9c15e8b1b002608745d293491be635448458537066e1cc499a42bd95c226bc56c89f70cee05f402d8e11187626f2122c67715c22a4c93d89af15be293456c89f719662a6446e8977174a38d458d817d1c2219e48318fc683f32a645e8867717ba2fbc3b6910d146a09140fc41fb91d22d3c00a96c717222f4407b8bef01de19dc5ee8ad91966404c7c68ae1152649ec4fb8bb703f6235c2f6897d147a0704869879d15ae34bc54c876d111a0b9459a811116ce27948f782bf000a070c92a9533191a3794318850500660af215fcbb701162b644fb85ed189625f48098ae312e62b5c6978c331966431c8ac84fb03be54cc60f82bf066e47ec93e41fb95322f743b6910d146a444c0fcc31516ce04441628b34839b073416c88e281ef2b8c4b98ae1135e2b7c5548ad913ee32cc54c801517a219dc5ee8bef0eda2e44077888d03f22f9c40f82ef122a23a4b638b4f00f2221408b898518960b944f78979166a0b1c5d28679163603dc5db8bb516ce3fa41788daf131221ac2e0928e81ef2b6454c8677196627dc03c81171366221440f898115be2aa4571876d0e160bf407b886d1e965424b14863f03f6263c4b042fd95c22a4c56b8d2f0e162abc4b48c1f1b6629847e6811c85df2f7456c89f719662a6400a8bd10cee2fbc3b68b9111d25b1c5a78c9700f2221408b82c39f8a28d418a91590c6e0cbca99412b8c2a184c56f8aa915b22a644be925d147a3f14646812a83f32b6454c8bdd17de00545e88b9101de223416181f902220e4459a826129da0b9633b8ad9196623547c688d715c22a4c56f896f13ee2a6403c835f039200944c080672a663a7c530897b05dd07e600a8bd10cee2f7456c8cb3058623547c688d715c22a4c56f896f13ee2a645f78b9101de22345b3837b03f223a45a780790bda00944c08a6112f60b941af81c900ce54cc74f82ef8c6208ba172cae1135e2b644fb8cb3058e2e9433c82d79c6a2c6a163c8d515be293456c8cb30cee135c6f989bd0e5a5cda0fccb9116ce0dec00a8bd10cee2f7456c8cb3058623547c688d715c625cc56b8d2f186627dc5db89e50e1223a45a780790bda25f462589890aea3b9c93e847d03f21cbc68c42618eda208413042c38e022fbc5c880ef002a0b0c0888391058e23a40b8956a858f044459a8ad913ee32cc54c8bd10cee2f743b69013146a23a45a78079221a0c54162c88503924564a9942c38e022b844d78adf149a2b644fb8cb3153200545e8867717ba2fbc3b68b9101de2d9c1bd82c3048a28d44748b4f00f225dc5d285131c6a19744728b1a85872f745f7876d16ce11e45db426f8ac617c403589a114c1010e519863500864392130c1c70f11093612390050e9d07369a8809f03d622d432e417181a61d2c47d80a7190200f4813851b087a195208bc81f039903be00a8126818f1bc44b24079a7e6559200bd00f13761bcc21381030d8a546c47140158d26005400b894100f220ec47488e717ba2e445a781170cbe199433f8249018e2edc58d8be716fe03bc3c88611122e3afc59a411780f2005c4738bdd11d22d3c3d18b9110761fb400a8941111a246c47b8ad9196627dc08b8b7f17e20fc47f08acd24da17b459a81110f222f9c5db824d09623efa08bc01700f223a43d188e717ba) (ReplayFast.packedGroup 6 0x441c10942ef89ae422c172cddd00c245ba15bc0130dda28a438b82bd0aee41b43038cc50bc9096e0e58013128a096c5fa8bdd17de1db41728a0711d22d3c16b88f715b20adc55588d50c2228ac95a42d7885a0e3416b8b1a85cb2f745f7876d04b6072c009894511d22d3c17288f715b20adc54c86112ba21c5c836934885cb10b41c683a916350b5e0ca93930b65096e0e5872b12362fd45ee8bef16ce205c12d8be711d21ea45a788f7061e2b6454c89f71556574440f8e41110a2a0c19d82d711aa184451842d799662b2c31a82bf824a32ba12dcbdd17ea2fbc0e588e90f522d3c47b8ad9153257447229349166a1a243e68adc83df004c237891b00c22ebc19d82990825072e0098945039607bc4748bf5176e404c5ee8be7169e1dac15f825b17e20b0c216838d08ba2c6c749803d057a09dc51a89c714922a9454b8377174a17f42fb89370d590b0e3b58013128a23dc56c8a9913ee28d413b86ed05760af401e845d166a072470c82c30f150afe3b58b4f16ce1ea4187948715b22b7c56b8a99196627dc51a8aa9186634bca3e8bad224a3284283808d0c12325215ec6ed12d5096e009841d08ae296402a89eb1d920e8c1d0828104362e220f7c1cb00262514395891b17be2fd45db901317ba2f9c5038bef102e4e945d288e9169e096c15b88f7085a0e340f78b1a856f2fd40098ad915ae2a648148e4516fe2cd41d0805484b72d3c5ee8bf517de205c5b387a9061e521c56c8a99196627dc5658a352ba2207c720947d057907be34b82b10bf9072e009894511d2072c5fa8bb720262d3c12d82b703de0db4216838d041e0fcc9788b1b08be27740ca94a500a6175c2e590b90eca2aec37a41ef96fe004c5ee8b4f11ee2b645708a99196627dc0f78fe114d60afc59a81c9175e0b1a15bc01308ae51bc37a82b6858f27dc5a78b7f17e209dc7e5916d14690ade009894514b2015415b83a324850afe54c8b4f17ba0e8492b83f329622dfc5f88277269201ec15f8a3483df004c5a789450e56246c37683ab05762dfc5f881ef1fc22cd40e4909d1f962ebc657897d299645bc161878884b72fd45ee8b4f002625145f7876d102e0b1447b836d085a0e3402a820f16362dfc5f895d32052445454b8a632692390412d86cb22b90b163b68ad915ae2a648148e4516fe495c59a42bfa14a45bc6ee42b7802652c44a2841d08ae51bc49e95cb0616099e7768c2e84b7004c4a287cd0b8e00642fe825b10b107be10794b125e2117402989dd04ce23420e5c8e9002611bc48d87a903961b2c37686f50c220a345b38bb717ba2d3c18788f71992532c56c806900c213648ac87e9130a443450c89170825072e47487a90026251415b8bf5057e1fb45b38bb720262f745a788f715b22a640f7801511a609dc20e80fb127a02f440a94cf1669005647b8ad71a5e1e6456c8cb3032e29ac6198a3313ee2a641878a35192e1dbc08081cb10560ce419e8baf0f1a0fe43188961002a26d4529870d077d07be47b8adf12de2b644fb8cb31532149c395891b07562dfc7f082bb017a2cd40e4909d1f9625fc65789811a3207bc4bd901685770aec00942c3902a1e146f8893c857f2fd447487a90e56246c5f78b67176e404c5ee8b4f0eda205c18788f715b22a6465989f7146a5744720881f110a244c15ecbad1ef903ee009841d08b624f41f380fb185d0aee38d80c70d8a0c6c07e8c2e856f23a43d48013128a1cac48d88f715b22b7c54c8cb3149a2fd45b38bb720262f745a79349174a0c3c6f786372286048c03084651bba45bc51a8787102a20ac49e8caf083a09da144cbd717d21db4654878684ff185c9ee426f8b3a1602122c611196618d431990351466244c12284cd0a8109164898611196628cc81a863512c215844da91c884471c1c40d87348123269460f8091093d07ee41484d92efa29aa0b8c671242e28d2077ca150e4d01e61bd84471e0e236c315404391b222f2009c0130d25005665990350085004e00a865311d200540fd807901de004c48d88e72d8e23d456c8cb317a22d3c8a38b1b0c221b34319828500c2065c5708a931722179c56f8aa912de27dc54c87ed111a2f749a48a6b150613446d38b7f02e2010c46988d71bca17b47df40439966184431984d1221a3e740214171969e2f44b63828500c21c04508870502e22ed45f38fb7166907ee473807901de004c00a891b11d21a4c3d487ed111a2e445e88bdd16ce194c5a7869f0c220a14366830f15b201a403087e9196e30ec20184d91f7e25f48b78de480f3239c3498b9101de004c03c817b0fda223400a891b17a22f743298b7f03f638545f38ad915be2a6465989f7149a23a4b63956b17e22d3c2f68fdf07e20cec93680611e363efc7c6901312ee2ed45d241fba64a59920bdc83b0b4a05ec3788a2682f72e9c62983e707d6118c13d803d005a15f437984de81eb031c36286f3005901e600a865300261fb4077888d002a246c5c88bd117ba2d9c1bd8f3715b22b5c5718a99196627dc619897303f62f9c3b580792dba2dfc21c831716023a340fe817b044603d41f88da711aa31f43f4858f1f7e3a8a111c2231f1a09120bdc17b07ea11ea122d6a11f7e1422111c76b1f8a45c4558850925b2136441b40798ed63cdc5708a9315b227dc6598a9906f61fb4446891b079623a45a7830f00f2)) (q (ReplayFast.packedGroup 6 0x545a7801308de246c0488b3503da0e2cab581c903f6296490790c90d9a03946908bb681232fd45ee802317a238545708a9315ae34bc56c8cb31532194c009801501920e8c0588b4f08de044c0fd8bf101222e9410983f3176e404c5f38035102a04843658e9308ba00f42be8f4911a1048670a8ad71a5e2abc56c8a9928fa1dac6598f8d22d62b845498adf155240d465b90a109a21c2c96640918fda385456f8a4d15b232cc54c80131236133c0488be722d619f45db4113874602c42378795032e1b345d2821307e62edc5088be728fa4282064c01517ba2d3c0118bd117ea004c58d8685071a413c56c8a9901922fbc03e88171c8a00d459a82c5103a404a064c02317a22d3c58d904f15b232cc8a389f7071a1a1400a8bf517ba004c0fd8b7f2ad62fc46d683a104760b0c1f98034802b2fd45ee8b4f00462f445b387a90e860c3c56c8a99196600545f794c7102e39147208b350226194c03e80c9006a45ac10e8bb682272d3c5ee801517de2fd4011874315b22a6440b8e41038639143d494c715c226bc4fb8cb316ce0c3c5e88b1b0d0a4a448f080c92aca0e9480f927481932a6440f888513ee07e44b38c3b122a285c0f7401597ea2f745a780230e862b7c4b78ad913ee2a645b3830f0f52004c237891b057a02c43298015166a07b40e4835f213a432419c8baf174601a4089401580462f7415e8653002a02c43f68bf5169e1d0c5708a9315ae34bc6198adf1552293456c89f719662a645b3830f0f522f44009846f12360ee40138b7f1fc202445d2801902422edc80989e50cea3e345f387cd206e05b40bc88151056292c4c88f93019200f474e80590312262476d807b220505e656b8c3315be2b1424a8ce1113105b611082e11dce4c441468ee8824300645bf8fe107720c3c5fa8bdd17a21a4410e8be7006a510c89288291496312c06480591e3a037c090816d00f61b2c64a8735220a1cea064cd1b24aa1e14064412180320ee4058846f01be0dc403d938b192a1b1422687010d05024614d897724e23e34177401581622fd45a780230e862b7c4b78ad913ee32cc54c8b67061e1ea45e8891b002a2cd40f681c906be0ce409086530f2a29ac5d781c4802b1fb45fa8b4f00461d0c5708a9315ae30cc56c89f719662a645b3830f0f522f44009846f1236194c3ca81970c221e4c3668ba500c232dc1118179187602445db8015122e4322048c0b10c7a0874048955d17cd0af65ee8b4f0e862b644fb8b6716360af41e68b34857b0af40118bd116361a145fa8bdd169e1d0c56b8d2f18662b644fb8cb315322d9c18787a9004e2dfc6d691e100ce38441fc92550d0e0b0c11d80350f0e02f426884d9176e404c4f290c68477019c4509176817b02f43e685130e4608ea161cadf149a2b646598a9917ba4d245d2897713790af658d8b4f00461d0c56c8cb3228e2f4215bc9dd06c90ac636591d485071af42be872884cf099c13ac9dd0761099e8e08bbb144608f212dc01308ae27aa120c07b03d60da2109c09f042626ac148847684271a4460941fb8026115c52c946f13d60a040a58109020600f4617802d1016176c063417f80b21eaa089d27105de0712013c013083a009a07cc8e301f502f66cd852d017a441c9ea80c18afe1b22013c0c101f23b9407d88e3142a0d6c013900f137503ee468889281eb2dcc6cf8b6a81df15fc19a84c6804f004c20e80270206137c07a857d01dd03e60608013125e30bc39b80fb09be15f401e40c180261bcc3788c2f005a09ec4dc402391ce008c009867f0cca2c6c5db8d29004619945db80130cfe2c6c33d8ba50aaa2d3c0ca8bdd0cbe25145b381fb01f20a0c4cc80c1214e1bd449b82f72b0e12a2060c0130506266401b819502fe2cd44a285c70ec6331418d8717102a30bc13a82770c221f3c3b58be70a264004a528f690182044c3c040f98046197c33f8b1b0cf62e940fd8b350cca2edc0098555169e2d9c1878bdd17ea2fbc40b9175122603e4ae941fb80260ee400c85fd04820ac20eac67b173d072eaf88b3482ff004c4a280f10e3a310c306876281f3004c20e8195128a1bb44ca85c70d5a21642fb8f9b268d03c600989451f3651bc4f586f50579038e00989450dda28a438b80870ebe166c262402391ce008a02ac3b901c5008e00989450396096c4748bdd169e008c5f380f11a520b5c58d88f700ce2b6454c8cb313ee254c03f8055127a2dfc5f888151fc20b0c30a8f1a81e32f740118be70ed6004c12d88e9169e2fd40e5894508de246c3d4821316ce23dc30881fb061e2b6451a8a99196627dc13b891728fa065c20e8985143207bc2098f1b0fd2205407c40238026096c47481cb056e18440788d290cfa008c3f340f18396096c15b801302fe09dc07886f5126e27cca37417f8396096c15b88e9169e1ea447b8ad91966065c5ee8a6b13ee2a645b3830f0c222fd48868a3502fe03c40ea9349106a2d343e69035058e2cd20eac2e50c6d03c60e5825b056e004c4748b4f0f5223dc56c8cb3032e2f745358adf12de27dc54c8b67061e2fd44a2891b0796107407d893d102a03c459a81c9175e25fc19c8feb038903c615b8611002623a45a780bd03aa4d248418b1a80ab004c4a2841d08ae01544f5893d074203c413342bd81f65c22109c013128a1bb45148717057a1b142bb857f2182) (ReplayFast.packedGroup 6 0x243d4801517a201fc3f68027111a246c47b8ad9153232cc4fb8bdd16ce2d3c59a8be7061e065c5358e1928863efa03fc02700472f745f78b4f00462cd2036c61103921db44ba822a801323a44738013006a250c013869300fe02ec048841d08ae296412d920f00da3b1476e824703960c842548305050e3b64a5c9595001204ec4778815116e34f447b8ad915322d3c5ee8b351c322f9a05dc07f006a009c009883b0122107422b8a5904b623bc764814b050204bc8b480ff28a6086ca5c4091804e55aa03fc013006a250c03f8091083a115c52c825b038a0e8c9218ec506d60c8425481b5060a0a1a048c09100fe1a4c01395d317fe2f745db8bef169e10b45f8827e812301fc01a802700da55aa03fc693002600d44a18027107601fc030841d08ae296412d88ef1d92052c097916901fe514c8f1815e80c318445ff802717ba2edc5e88b4f085a2cd45bf8bf10e06072436688f90402245c6648ad915ae135c034806114663f248bc8d2f15e606fa03fc035004e05ecab5406d8026250c20e845714b207140818109074633dc0cc88ef09520c14483402791ce01fc4748bb700da00d401380bb002605dc808809102f102ee03687a9006a004c013817700fe2f740f680570d262e945a7866f2026045a036c0350026009c0bb81a702c22f7c5d281c311d201fc5db8617006a069c5f384f90d2619bc5f780bb2ba60d241108bf1169e2b2c7978b15031204b4552838d10d61c3c195402780fe23a45db807f0d262ffc06387a9006a009c036861717ba2d9c5f78b4f061e244c9ee406d8026250c03f88e9014620ec5a78bdd17a22f9c3668a110fba29dc0368ba4804f031c0098035060e250c03f88e917ba1a4caa38bd116ce1ea45a79013004e2fbc08b873702da07bc0d18be683df2104a438cab1fd1045e5f7876d16ce0c3c34995d31831009e01a88e9169e2f4403f95470d26028c0138be716fe23dc4208ad703fe112c33140c780fe2edc03f8035034e031c5e88a112a8e185c08b8bdf11d2062601a80bb2ba6185c0d38be70d26004c183894317e22d3c51a86451bfe2b6403d84f911ee0a445d2838d0fbe2c6c2d3888a822f004c1838943202223a408b8b4f17a2514c366845f07a2013a063c035034e02ec03f88e917ba2f9c349954716fe2d3c3b59013018e2fbcae9818920522e9454b8ad7191a159c3fa40c780260e841838943022e514c22f93c3094a031c66240578026107402b89948123004c4a18090834721ec3de81a282db004c20e816d1f363c5c01e41ed802620ec376899525fa0aec21894531375070e0098943060e0e84089817700fe1bb422e803d0bf61c643a241a7a95a004a0c4c01308ba0e8418389430fbe34544458cc50b4e354c25689dd1d8a3ca40c3cd590d91045e0b0883b00260c1c4a188cd034e4f348b440bb80260e8420e84571aa502460ca857108a901fe47488e7030e024401a8013060e250c03f85a701762f7c0c48bd10d262f745d2934917ce1d3c08b809f241e0a44ae98bf103da18441da411797de2d3c34980130f522d9c47b830f15b22a646598885191a207c0e1971f0d961b7c47781172ba63f1451a41ed91c619747499437190e00f42e595d48313084c03640bb80fe061c0488035002640440f7874f01762f445a78bdd174a2f9c36687950c221dac8448cb315b223dc3d48327241e09dcb3540bb83de004c1dc85a7060e250c01381ed11c6031c6628c47093212b46a989070312121450f9453013e147caea407f830e024401a801308de246c123807f03de2f7c0fc881519ee04545f78bd10d262d3c5ee8b1b17ce0e3403388f715b22b5c54c89f715e602ec9c488850676189481486da83f3004c18387df1286345466281a7111624f460382dd1f4502ee18a80ba83df004c18387df12863454662883b034e4a34a298d5b1fba357203fc091006a004c4a18693169e2f745d2934916362f9c9e78b2f1a6a0e34033876b15b21854365807e83db20ec00988792d2a4f346334187806a061c00981950b4e0ee4346842f21da0c6a0c3c035002605dc0488943046e061c5ef8693169e2f745d29349163605e4597838d00ce23dc376861515b201fe54c89f7017601fc49e41c5802610741ef4187806a004c0bb8091202205840c38179969e2e949a4879f16350586009883b060e250c1d0845d0226514c01e85fb2ba9044e0c6845f095502460bc80350f8e004c1838943012208742898d15198a044c64088cf18063c12089cd5b1fba1d2a048c1790d26004c01a83070f8e032404889430226169c42888ed11c24f34ae98c8102c22d3c5ee8ba517de2d9c3b685a282271d3c00983070f8e0324048843d038a18445a78bdd174a2fbc5b381131226168a0e2c0910f8e462476388e30a321d2c88382ac82f32f7401a801302ee05e411b8693060e1f1c06487a90e56024448d8b4f174a4d245f78b671636504c0338ad9153232cc4fb881f110a18dc72f91e10c220afa0bcc0130b4e0ee419f416d80261074090cf9b0951044e5a1876d173a135c4fc40c987420ea400e8d7a8123004c4a188751076098a01ac0150d25008e33b822a802b23a44738b4f00462f445fa801317ba005406486531c2a2b6454c809117de574440b8e45269200d459a821320260b12048cbdd00462f4470a8ad9146627dc54c86530192))) (q (q (ReplayFast.packedGroup 6 0x3f147e389ed05e509961328692870b451c6a44265804e1df45f3808f17a20f845a7865320e23fb47f783cd16fe2b6456b8ae1172232cc66d8aab0aca30cc54981050ff60a741f782eb09622fbc3b982a3260247c450d8a511f8a05b4309901302c22d9c0fe8353265a053c228803310da09941c244b1911a1fb494085930b2e1ccc31987010c2212a2256c1212a4e203440589b10c0a0a042be841b1e05058622b920f02c112a609086c90afa255a252c0d715b1125e49f812112d62a02249c93f0416081c01e8be5101e201a243c45707c90bde80482f6890b2ecc22e8d6c82e33c4469c4017802e05c20cec017033911fe00b89fc81d3005c074400980121e0a23dc0171e1111e6004855288ef005c44a4471802e22ca235c017116111a600486fc88cb005c45142af802e0aba038c00900e1033600b80cc889b005c292444b801234b2134c01704d1112600b85be888f005c7104233802e08ca222c0170bc1110e00b85408867005cb224431802e365a217c01725a110b600b8bc8884f005c7974425802e153a20ec0171a9d105600497028827005c457440f802e4f72202c0170ce1100e00b861e820b002408243fd802e49c21fcc0170a910fd60048d3a87e3002440c43eb8012358a1f0c00911f90f6e00b861887b300245b243d580125c821e9c01723750f4600b9112879b005c6c843bf802e41621dbc0170fc50ed600b93ec87630024925439f802e0e7a1d5c009114d0e9600b8f52872700242494387802e4c2a1c2c0170b190dee00b8e1686e30024b784363801258521afc0172b750d5600b94628687005c8e4433f802e46aa19dc01725fd0cde00b9294866b005c97a432f802e4bb2195c01723f10ca600b8d36864f005c578431b802e447a188c01718510c2e00b91828613002453a42fd80122b4217bc01713890bc600b89c885df005c4e342e5802e28d216ec0090d450b2e00b87fe858f005c35742c5802e1ad2161c0170d6d0afe00b83d4857b00242d642bb8012153214dc00908d50a2e0048b8e84ff002458c427780122f3a131c0090dfd096e00b83d28477002442d422b80122172111c00910a9087600b89248403005c3fb41ff802e249a0fdc017125507e641985d283df3c1c0ff809283db483c58d41cb802e20c43708e20839304841f3951b1f36071647181c38afa1b220dfc0171066249c14c878881d7180c8218ded01d5056610781591772529452a41bb802e20b436b8e20835f24fc0d3c9912a59056608480a70e46118c0ac816a834720547ab8875101a202c0d187c5279a22a41ed41a3901a2bac46482cb0611066643a8189901a1f14301817711961d249e040e781ce2dfa0bdc57f102505e60c9806082ef180c3e288c682db005c308817082170024085412d87160e340968b1a82c30a2ca574157802e1b74194832512e2055a0afc94d032a28342d94099802e02620a5c6cb0da61c5c22980fe80d3103c3738069197104b604f82910b65048e00b840f0a92048c86e412182063c442d24117802e0e3433d88f115b227dc6598d9709a63d0c4de927109960c4c18a899312b62604206905715e103fe38b86890c063c2c3b086c5129a5642078c6890c063c2c3b493bf2161038e04888f0818f14fc08040bb91ea02466a48ad8811f00245fd407f8d8215fc4a8406d8e2e41b2030c41b0241015e4a688750f8a180c75a936715d60bfc01689490326152c4908a7e808f253418383a102261e5a01ac109127e44cc4a440278012130a00bc0470013239c4748035004e2cd4808801700122f7200bc02700270e2c5a740098026015c808800900fe2dfc0f6883b128a2d3c0e480610c221b2c85386f500da3d0c1828b1b2e6a12a4ac3846d002e3f745db96330cca4d24100406d80261bd418290a7128a20ecb9a84a900da121c22f874d28a606ba030c01300fe2dfc18881c9202220ec4a2893d00c20fbc32f8cd280ff004c41d88ef01e21bd443b900e80db004c4a284870ece17ec4ee40619076004c4a2893d06361804876875f031a4efc24b8fd480af1a4c0138b350012018403680572ba6009c0098bdd169e2fbc5f8838b22ea01fc40a899480ff002402b8b7f0e56004c48d83ef198a161c6638311196627dc7e58fe106720cec0dd8caf18823f1c7fb406d8dda004c32f80e30e4a092c0d84061804e2f7459a8b4f00c22fbc18780270716244c0364061804e2d3c1c58bef169e0024009822b0cfe199458d8b671a522eda011c18d094d005e0098195128a1a344f490b10bf6310c0d7400991d2002200ac24700061d3a004c69311ce00540138023001255ac41d8013083a169404788ee8013005c5ff80090f52009c009846f12362f445ee8b67169e2cd48098bef061e23dc0e487db153a1db456c8a9913ee01fa00bc653002a008c01380912ad6004c00b834300c1024600487a9004e004c237891b17ba2d9c5a78b3517de0c3c0e488f90eda2b6456b8a9913ee2e8c814881f00ff44643c440618026107435d83e7020633da011cbd100fe18445ff8013002a250c00487a9004e11bc48d8a1117ba2edc5b38b4f166a008c47c830f03921b3441d8ad915ae532c3f48cc900c22a6465989f71a5e136484284d7233241241e59119248e3e5203fc65300fe2f4400a80090f52009c01188f90d9a18448bd8ad92692534a03fcbd10cee) (ReplayFast.packedGroup 6 0x1ec0b58137163505e630b808f0c061f44369866529963d0c47b84c916362b5c0aa96331a5e1222062cbb70c2e023c5f380c5174a19bc47b8ad915ae32cc6978e3d00f61b4c664848300b2065408b8375166a0e8c3ab8b6682d7428c00881f5148e1e9a062cbb70c2e023c369804f011e1b4c3e88603176e58cc08b86a70bae055426494ca801b2d3c0478143000e0024006845b018a2c6c3699194801b009c0048007028600345d28b4f011e25343698611282619ec7a18ad9163632cc4fb920f032a045c1e7819709a640d43198b67166a0c84265830f07de406419c412999660eec8f540c58e3e06344a6868d013a3e1c3b1816b0c0204bc234400d83821f444a6800d025205e400d80c503ba517c248966282f3003434487d10c0625342ad83410a1e11a401e82ff02f107764a69633032a0c848584129801a1a244a68129060e410c2348193188605e2073c0e7169d07060c6894d0c061c7c34487668287050c349414b853610a411b910882872d3c073808e816f023c5bf8bb7009a4cba01acb7f22122c6a006c6890c062534944875f032642c442682ff1261001e3498027000e1eec00480b7001a07040a1871b021200d41a288f5127e1b2456c86cb0dde42e4afa8cb319b60ec43fd884d0f360fbc151403582121c6c01c8027006a180c49f86eb0dde252442686c90296006c0cc80970b05052e3dd830303ba147473d879a828707043dd8c810286052c3778949109a099414f803c8297050c6408283001a1eec38c82008287320401a87bb0c06050c4a4922d05f20c0cb8d87bd0a55050e301814b0036025c0a1414b8296510438c880f041225420e0c035001a1eec0e0871b0212095c49f86c90dde42e4afa884d0f360e4c151cfd31201095e0c581090e3600e43dd86030d2e1efc4278761109a1bac4a4913308c6095c28e85830d9107063dd8c810382099401e82830dde2524426829f85f223243a988ca850732043dd803d001a080414181e509bd0a0e3dd884d118217aa132c035001a1eec2fd871904021bbc4a4884d245a0a9c12bc2a9053d08060f286c08383180c34b87bf02871ef40a1414ba31200f201ac14b08b600d20a5c94d0f7632040a581930381052e4a687bb1902052c0e0c84d118e23243008e2a82972534377841b124224d208bc94d0252517c22a400d8f761c5c69e8117001a050c084893f055a1bbc43a88391361050e3dd852b1215045e3dd8d3d0e2e01b48c4803d021224fc36486ef129257d4426952a816f023c5a78b7f009a2b64175808f169e2dfc0268ad9004e001c3dd800900da02dc5d28e4d163502de346858b1d0a0142003c0070d25018666d8aab043a08043658908800f095c004872b004e2f9c0478b4f000e2e442038061176e404c2a18665237e0f341938ad915be2b5c57186cb0dce2aa46978973016e2fbc3b99301054647c4542899309fe07048e3815119421c4205bc8150efa22343f689d313b22ba494085770afe00f414692df0e3600b421f862d12a1018600490e30e2e023c5a78b91080e336c4fb85950d961b140908bef0ee601845a0814b16362e940338cdf022d01864fb8b4f011e2d9c1f8830f0c4e47c2003c08f17ce1cac3be828317de01843b98b35016e2edc809866511ee2b6456f8ad715c232cc8f88aa91a5e26bc189831527a232840038ba5273a4bbc0a88e3c800f404c5db808f0e56149c1c28b1b0906019c8a186e524be001c9779084816f0a0c5f7808f0e56223413282f3174a08dc58d941300ce004456c8adf15c227dc5268aa9135e258c9e884f7021a02dc0a18535183e2634279901f132647c210dcba7007a1c6c0c5809b100904de22b894d032a0e8c1b48a0d01b2129c10d813726710e164a69633032a092c38c871b129219ac01e42839072274c7cd84ad28a624fc37582831291018609487d300c2517c377884d128d0bce38b894d032a3e1c34687630c0217ec4a4945f1f36439a12bc009004e023c3498b4f16fe01345018ad928262e9430187d105e61bec5c891bf262a1a5c5db8b350e2e114c00c884f16ce0d040168e8b03ba0c0c0f5825685e71a4c047804d15b2504c5d2826505d746fc5db4265929a1c5c78582650dde2132137c71712d61b04987857f0cba029cba0864884cb253438b8f0b12620c144a440d5a8be00b413980d480c30c1c094894d28be243442681931242018205dc94d1242277425540098d262f44004826504de023c1f082f3169d00265e8808f111a002432988f515b232cc1c28b4e8013009c1328009017602b43dd826f11ea2b6466d82eb07c22d3c5f790131c061fec10e8823065a0a743bc82e485d734f40068f9b121600dc39184b484df551c3a78e35048d02b63dd8875015a20e44e1880b152a08143cd8c1704dd02eeab58009804e09943dd888d096223d456c8ad715c232cc66d8c331a5e2a4c1f08b4f014638bc3fd821d0aca10341758bef16fe2054411925723122d9c2618009228e02ea261d013176e27941edc44d07b6431a004c009096b34f47cd803d02121b24362813b0b3e098a258d5470e9e061412342658d2609940478bd107c22d3c32982f3879a2e42132c265004e1df4446846f17ce023c5e883e1169e2cd4ab586531fda10c456c8adf15c2111c1fc8cb312de2aa4549829d07de0bac2588bef0c9a47c49e882a31896)) (q (ReplayFast.packedGroup 6 0x2edc0238b6710fa0c3c1a8808d1d9a58fa023c00b176e003c59a806911e62b6466d832915ae34bc56f8aa9158a32cc07380270efa002422b901306f60f4c062866512fa00944c08a3b008e0ba4b14899312c231047f781df21ba136c491939d225205440ae404790be56047aa9377027e215c01e827b12d9003e03488f315b2336c19489f70016009c3be8221176e003c5b3841d07a60f443ba8032801f0024034802701ce002c5db822111e62b6466d832915be2aa44fb8cb30efa115c1e98665001e58a42198033930a26044e88993067e1ddc62081cf0679003e42f958126ee01dc05686cb0905002e5f3800901ce016c040863d079601a423788f303762b6456f8ad719b62b144b78aa918660ca423d800b166a21f45b381f718960c3c1a98a1d147e053c2288ecd00663b9c82287a7008e140a005c8f315b2336c23d832915ae30cc56f8aa913ee06ec013877d04422d9c4c0830f080a013c58d800b174a19ec007404f861e312c027805e80b72f9c004871701ce02041e580690e5611bc4798ad915be2b5c5708cdb13ee2aa461989af0652018459a8b6710fa07dc187963f083a01ec0a78ecd1c1e0ba43d3877509de0f4c062865b12fa26fc32f868d12b6174402d8b1a80c301a44798ad919b60ca456b8c3315be2aa44fb80090e2e039c04080270efa08845b3830f083a018403b8b1b12fe0f4c0628985009e0ef2030c007140e579c5f7877300c102060408be6812f184404b408181ce483c4798ad91966020458d867f24210206004806901ce02044798ad919b60ca455589f7241e001c38b8b351636019c1e9837b12c625f47e28e050d961b042af80d52bce0e945f740d58e2e1b1408180f912ca25ac06a40c586520f4c1bd8c4a810323cc56c8cdb06522b7c5548cb3241e115c01397691aea117424284af03d642c428a8c4907a60dec32a865f1302264c007808113a610d2056c93f12d600f2040c3a108ae5d9c2428579101e145415884c680ef0ee40ca89e1108a39444a4841b0f1d002e1dc8195001501a60038bf480171f6400589a880bf26144c089d1039e382c4b0404f83fa3b3c1ab80811ea9011e297889a801f1b4c7f7816c8013042c003c0070f461a4c00380090f5252b400940098d262d3c0048007071a0e2cb638b1b129a0c1c00387a91a6611540ca89dd05821f4c01340098d262d3c003838d1636001c0048bff009e001c3d496c70716009c00788390fa60c1c0238660801f001c3d480092d8e009c5ff800f009f023c5f38bd1082a404c5f781570ee60bc41778af514c61fec1998634801f0e2c0b982070fa60c1c91980190f5e0e345ff888d1072023c5e88415176e003c0278129142229c45478fe520fe288403d84ef0bbe0a842ab400f811e081c80d80e3001d013e22b8839095a011e7499452801f2044327802d0afe58b429940098d262d3c00380092d8e1ea44a682d680131a4c5a780070012464a006c50b0a1e2774bb44009969e001c3d496c7241e027c00480b1004e0db4446838b0fae1d3c006800f01c609da007c08f16fe013456c83e2801b084418387d3013e238c32e8faf13ba176428a85cb119621343fe807680135b1c3d48291069a0e2c59c4007800e00340078009011e1a4c5a78b91176e2d9c6938cdd181d00260038611011e1a4c5a786d3009e023c5a78007001a18440078b67061e1a4c5db866500d21b4c02383cb004e03143dd879d0012045c0568bef00be1c04b198ba528260cdc56c877b026a2094122405f811e0c3c349866500d21b4c02f8a7115b23e2477f9413011613bc5d2860302aa13246f783b514c61dec5168a45058d017e369830f14660b9402f81358da6336c22691630489017e3f882c6801f0034003800f00be1c940478693169e05ac5c840978da6381202fc047001e03140068027000e002402f808f0d262d3c5c895ef02d5017e3dd805f0c061a5c25e87bf043e026c2318ea90789017e6838c11074e3a847554047801a00d634980b7169d003e0068027018a1eec0038009129a011c0078135031a117c04b8467006a052c09d8469145e18042d4876700be059c754414b831a2534876875902c6573a04bc02700120314006894d001e04d422f804700361eec3018097006a02b41e28ea910e2490ca5790f12b9d00d60048027018a003c0068725000e023c01a8b4e826b1eec640949527664814233803d0a2e175ca48875f0ece231c09a884c801f011c4a681950746283400780390bd1003e3dd8c81007a1ecc90285fb042a145c463962d109a45141ba400d8d26009c00480c5000e003400781970e3e2d3c8368237111a23d456c8129011d037e231924e801f009c3dd8d3d190200f415c824f0ea20f0482e8df90f664624460823f03d6007c1e180df02960774426800f07d907763dd88cb0a72017a0a5cb4f046e139c0ee881516fe052c8c5828b2bbe09fa0eec4e7169e08dc01387bb119614e43cd8b7f0372052c23c96b10549037e3dd8df90d1a3a1406f8657228a21342f5400d801a1a4a0cbc0370f7634f44f440c5818a1a4a0bccbb70cca05ae36983cc818b03140478b4f1722101c00381438da60fe209bc67b01c503160a1800700121cac013888d17ce2d3c0068bb70c2e031409f892d166a05e45d2801f09f219bc47b8adf15ae1d5c4b78a4d155234bc5b38c991c7a) (ReplayFast.packedGroup 6 0x2b6456f8ad7153232cc66d8a4d15522f9c0858bd116fe2f743298415111a0c1c37194290ed6111c13481bf102a07e455c8027005e184414280e30892010c65b402f8002073447186550cba10f405387df28a63c62013c76b09de00343d08f4b174a5d4c43740098afa1772003c32300031a4c5a7808f0066001c00096c711e62b6466d8311102a27dc20383f90d9600bc013800905ba042c05b817916ce579c18781a7132249b438d818b13b25704ab08764805f009c019840700025b1c47983f915b2336c18888150d96002400380352bce1b4c017403597ea2d9c8358b7e804f009c019840700025b1c0a14027804e00cc20380012d8e002400388f307f22b643658cdb0622205401a810b035e579a01ac0012d8e00d2013c00900660004b63802711e62b6466d804d06222054034955116fe016c02a83c901be069c5f7405b8012001c0ac87c080ab034c47f846111c500ce0008b9080131a4c00480070002023c3d18b4f17ce2fd45c88027085a50fc2038ad915be2b8c1fc8cdb13ee013455489730d960ca41888b7f102a579c41680550da61b9c4e9898113b215fc02d8bb72c5200cc4c982e92b4d016e38b800b01f2254480181d91ed501568b384e1023e312a020c4191e1d0006000869280271bac421857713a62762005c717129225944c14001811e0004009800b0f522d3c5db816f07162e9492b84a521a9005e38c800f8bee2412005c013000e0024395800108de009c3be800b001e2d3c5fa8b1b176e2cd4339918102322b6456b8ae116fe32cc66d8d2f135e0ca48098483012e03148a1806708620f4c36589bf24be0094030818314762e9405a84db014a01ec257908508ae3aa43808950801f2d3c007800b0026001c5fa8bb7166a185c479811915b206ec6598cdb14660ca423d802512ce295c4db86650da647ac8f68e3929960d0c19682330ad21c343f9400f969e00240ca800b0002004c003872b17ea2edc59a88f302322b6456f8ad716fe32cc66d89f712de30cc697800f16ce0c3c20e8041174a19bc809805509a6031429f8c1f150e440c77381f30e22005a020c00717ea002c59a88f315b227dc20e830f19b60ca456b8c3315be2b1408c8b7f00262edc004872b0a4e031429f8055183e3c1c020405580262edc3329013000e2fd44798ad71a5e002400085b124c612547cd807b102a579c0d3871b1395003e1d181951a1217a43f0945b28be0854375880f2c59002e5a7800b0002009c009800717ea2c6c5db918115b22b5c6598cdb13ee01346198d2f06522dfc92b80a516ce148c5d2830f010a018c24f8bb70ce6404c269815324c6262a005cb4f0002004c013800900aa030c11080070f3a2fd45d28b67176e0c3c86a866f02462b6456f8ad719b628cc0268ac5186634bc1948b7f00b6185c0dd84f5084e002c625802512fa28fc52b89b3001e307c78391031dce022c44c96e101e6248c84082c480b732cc02a8ba5176e19bc03b901317de134c29f83da8027016c3d480130002090c013405b969e016c02f808080b72d3c0008009004e017c036823711ea2b844d78ad718662b644fb8cdb00b61c5c034877d0e5611bc026832916362e945b38b7f00ce47844bf830f083a03141e983ef137e26042e88061139e02d40e7807b033e068432e83530a3210fc40383e680bf2d3c0008027030a017c034805b174a2d9c18788f30376048c56c8cdb14660134194802512ce295c4db86110da619ec65b8e391c0608cc1a1808d8b7a1fca02fcb4f001200044798ad900b601345bf8b670d1a021c02885190a36027405989991f3609f4b8583e503724d5a02dcb4f00020024013805b00be020604b8b1a80bf0004004802700b601a4121872b08de01b44798ad915c2336c4d7805f046e2e9421880c5137e2cd4030c06709ba043202fcb1b00b7090c80285b8809f3c1c8d140478da60872017d18501f100060478be7169e01a400087a900120e2c1c6802f008e07b458d8bb70c2e016c5ee804f02662b5c5d28d2f1c7a01ec5d9405b8ed6209c23f8af503fe0c9419882f6808f00041c6838b0f520024096804701ae2b64027cb1b176e04cc86a8ba4808f002403480010f5204b40178bb70c2e2dfc5f88bdd0ed6209c177884a805f00041c6838b0f5200240038047163600bc013807702661b3a023c001071a1ea40048b7f1636013456c842300631c5c5a04001969e00045f3401789e2089c0459018801f185c018870f011a3e24325866f0975002e37b823503fd000600580e7004e1df4034800911e62b6456f8ad719b627dc5548c330652003c0dd847b0002260400b8bb70c2e58a44c982e500662ccc5b34017801e002c0348bb711e62b6466d847b03760ca4625806911e6011c56c400188de1cac1e588f315b2336c23d81bb06522b5c6978adf15522b145198349176e185c625897d130228744f18a5100022cd4023962905d2264c4b0835504e2005c227804f0e1a307c17181f50591013e30b88ad0082326428086730f4e192c1208b1a8083307c1718598802f185c018870f01da15a4161400191e62b6466d847b065206ec013898513a22604625861715ae34bc56f8aa913ee1df411080472c52264c00b8001039e017c19e8b1b008204cc71e8ba4808f217cac08f550e1e11c2007c06911e62b5c619800b01ce0f2c237800f166a)))) (q (q (q (ReplayFast.packedGroup 6 0x23ac01380150046005c12888f515b2336c56b804f15323d5c134835f024a1f2c5bf83ff01a22f7459a8bef202638fc18f840e81a32f5cab18be90512103c045c449063e4562027c06d0215008e02780230001013e00088eb002e009c128801511ea2b5c6198adf158a2b6466d8cb30116149c067872b00da2dfc5db8bdd17ea404c58d8b67104e066c7dc8495052e008418b8c4b009e1a2a067c015021503065fa8bdd0d961fe204dc0010d8a1b0403a80fd0aee1eaa045c001004e005c01b802391d600540118bf4806f00041cc899113ba1f24323965906ca490c10a803d0142059c06040178002009c00183af1d2609d401b80351eae03840008003004e0ebc13a80151eae111c3658017021501de3908452806f00ec01380b1002a4014a5288f328ba2b644c8808b004738cc07040158046005412888f515b200dc01a80d4806f008c013801504a223d456b8c33006e45ec512401580020054011803701a2009c03b8e35019e2054475809b01ad033e40a80e100023c440398191102a1bbc04d832707de0fac09e80c381ca126a04dc6a118ea026c97540778002009c0688023002a0664067825111ea2b6406188eb19b63d5c5bf80770901030e01180270186033e0138015004603440cc80370c061f1471a8697006a3d5c0708f5701ae1a840678c750d9608c206bcf5701ad0386369844681af442c19340cf804e1a840e880cf0ec2062c64088cb05c2397463a40cf8e021c6c38c8c81007a232c16682e10f6a397427780ce81a3005401387c501ae205405980db04a223d456c8cdb01a2087206dc0010c061a5c47583b300323acc2ae85ab0475035e0008023002a009c47580b300ae094447a8ad901ab336c24080d18da6008c01380c384a223d456b8c33006e00540368a2480af000430187c50d2e0ecc00c904d29c60dbc28680571612036a059c0a3004d026e57a8cf30fa9015e6409489007900de00088eb0046009c00a803704a223d456c8cdb0186015c43a809b0da6087440a818881371f1487b8215043e3f4c28680a100ae1c6c40481990d8a55cc09c8f10806f00040138023002a180c3e28697073a087c438803703163b0c04d8e9b01ba1d8458486cb0a1a1efc7e98f57088d015e000820f0736220a011c0350002009c00a80230006094447a8ad919b6015c94b8f5704d20c9c36583ef0166006c06986d301a1034e3e28c811d723ad418482ff060a00b401e85ab1cb503464a6818d0e361d62062c1c7082102ce00090430e7a5cfa02bc94d10ea015c0bb8815008d008e00a8027006a00044a6822d09421c941cc80b30f8a3d5c19383ef043e117c01140158002005406888eb17fe23d456c8cdb004e031439f40d1802a009c8bd80350e7e2bd4679865311e903160518bff11ea2dfc56c8cdb0576009c5c881a325d5030e7ab80a5aafa2dfa00ac001004e029400a80c316fe23ac47a8ad917a22f745b383e1202641ba061c001004e029400a917b11d602de47a80b595b2336c20a8268814b08b412888f515b2336c01a8001016608b4052866d0f8a09a47ab86cb008e33f400d836f0f92490c92c86c4816700043e2839910e23f4c3de821f0a1a02843e440a580021f141cc88710a2620740008d3d0c39025e0ea80e2811703446a4408780020e6c055408191e633741af4077a5d60fd2035c1bf0821019e17a8d0280c356443b24027800223ac013405b892a0082026c001032a0ebc34680e0805300044a683990052064c3778e311242277201ac8eb0001009e0478bdd17ce001c5bf80270ed623cc56c8adf15ae2a646598cdb155234bc0df8bb72026112417796370066199418f897d22b2328429d8a51033a3d3402d856b09fe12fa019c6e708021fea013cbdd004e023c01996dd17ce2dfc5c88b670ed60fdc18b847711e62b6456b8ae3070e2a6466d8a0f065630cc4b981bf1b76096c15f81a91f0500ce5ee80330e56009c5f38b7f16ce1dac01a831711e63d5c413883115b22b7c5fa832b05ca2934308871700c2018c11b8ba526922c6c00e8d51009a019c59a404d800225347ab83ad060e056c12a8b6f009901a600391ed25f247aa033c1bd244230e48fb406380021c5c4a68195075e1a3412a876280c3000438b8f57129a1a2430181c101e21d9c026849d04a900ce0008027002a2f7447a8ad718662b7c5548ad919b62a640138be702162f445bf8b670ed650a444686e303960c5c0df802512fa07bc1728abd05263f12013c08f17ba00cc0138be716fe2e4401a8231102a3d5c41386cb0da62fd401880ff04dd00ce5ee803317cd017e0e0885280b719fc30886d323d6112402e86b8806700041cc80270ed623cc56c8ad7153232cc66d81bf16fe00d44138bf50066057c30886d316361124172831f0d710156000848f129a0e64089804c806b1dac4798ad9153258dc01a404d902a3d5ca2988cc808700043448f512cc2021a019c0011eae0e644a6803304aa03c201ac8f315b22a643b58cdb037e2b5c0ff9389080213444be88c3033900ce000894d073220547ab825504dd009e0478bdd000e009c4798ad91532336c6598ad70c7a2f9c5e88b7f0ca62cd420a90070ed658dc37189670256267c22482e51c0632dc18f804300d500be00083990c0a0b9c405880d0afa06d44ee82aa804f009c5bf841504622e42013c45d11e6) (ReplayFast.packedGroup 6 0xac017cb1b072a2cd2006c0010012194c5bf801106da003405388eb000223c456c8cdb00ee1c8406a88770afa00bc46886c9025e3c42053cb29072a2c3203bc9dd01b2191c169905f05b60b9c0bd80d4801b0004004865305b24d4404f8e49035a01dc47181eb036a197447884ef261e176456c8adf19b62aa440988eb014d0026000865311d600244788ad9196600345ee8bd10f2a2e92015c0b11a910036000865311d6004400488f115be2aa456c8cdb08ba0364183836d11c6003421e86550cae1454bb3864906c2074c129400d8002117447180d926a2027c10881eb0cba13bc28a85d9161255cc3fe87ab0056406c00680a797be0354618400d8d2a2592004c00108ba036447583070fbe084c00486d316362f4400680d704d1003600680a681b300046b687c8814f17e443b88ca801b205406b8ed480130004109800d11d61174471865d014e00f42fc8b1b00122f4406a80d795ea33cc99b40d587c209a2004c87700110346001875a8023004404740cf8a261c8c0a440c7869a238c05940c3882a0872060c701176e404cb1c40b7800e23cc56c8cb307f24be431d4011806a0042059c00107320d9c66c865d08be4d12057cf571532336c0ff8e91015e0fdc5c08b870eda367a057cb730eda03d200ad53528250046008801511e62b6454c80a0814b00044a683af020e065417f83051242129c01e81650e3603643a2807315fd02869a48f4e813752dc45d403fa69205045db40118022005400bc61118fd0046008801716fe23cc56c8cdb17222fd46608bdc806f4e3404d4027836e000200bc011002a23cc56b8d2f18662b6466d8a99004e005c01b881503fe08741f781250d9602841ee81b1014a2dfc1ff8bf517ba4d245db8b6707a600fa052c001073221c411e8347118a200c0f240a1800e004400a88f315b2336c01b8815043a07fc0928a9904422fd45ee934907a6256204dc007043a07fc0928b7916d62dcc1e984d712b100de00b8011002a23cc56b8d2f18662b6466d8a99004e00dc0d88b7f17ea2f749a48bb716ce3ee41e98827006600fe3c38317018d005e0008011002a23cc56f8a4d15b2336c0138017102a112c10e86cb0136028438b896b0d8a00fc9c587c881430044085409b8002205410e86cb03fe0fbc225806f02161c5c362896500c701d43d54017804e004400a88f315be293401b801702161c5c01f80c10d8900fe38b801f007e0944883865d09de033a01fc001075e1a340ca95050099005e0008027002200544798ad919b60eb400b80630d965bb41f7810b0e2e1bac37789490f5600fc18081db2b56549400e94392dae0972031c4e91322018c085871701361b144b294a5015e2032031c99100c61c5c4f4868d032a1b144b28881015e173a031c001057a182c2208c89007e12640c7807305f604f407e803c807f0004644802d0f560c04ad58b08802f03bc3db84ec802300444798ad919b6005c01f80270166005443a880b101a42e40528001004e21d4302803f002a202c85c8577101a264400880b311e62b6466d8063196637844a78b7f015e028438d86c52ae61b2c02c8b092ab208c41d58e5f170100fe0138011016623cc56c8cdb00c621d438b803f016e205478881ff0dde0fac06186c4816f009c4c8880b101a15dc5bf80af0d8a1b2c12f8b90807f009c00880b3002a23cc56c8cdb00c632cc54c803116fe094401f88151e224bac08a8b81170e2c1c591975101a2367a01fc027002202cc00a88f315b2336c031803104a22dfc38b8cb3153221d44c8880b101a18142bb80af0d8a1b2c4a495592dda08741188279106210045c08b23007e3ff40f0861324b902be30280af005a5cec13c8809007902be30280fd2ce61ff2031c2bb03462472008c001002a018c0d880b3003e23dc56c8cb3016e205441e8f11107e322406a80af022a00540d888f715b232cc57089af15ae34bc6198cdb153207fc5bf8bdd174a2cd458d8bb716ce0ffcba88d9f002247bc2f98100815f00041d7818f00e6036421d813102ca02ba06acf110052280205bc063002a009c05988751016203401b90b9014b0e243dc407190ea257a031c015004e01c44798ad915be2a646598a4d014a02dc40a8f11088e04540318bdd174a2cd458d8d9f0dca03468f98feb0ede529a031c063082902de013807110ea202c40686050aee47041c487b909de02dc12880cf974a2cd49a49069163502de0008c89075e0d1c5848073051d029601b88151e22111c0148414806f00041cc8037132209d2038c8750f8e46247278fd31bf2238c7ff93d5101255cc364807102e1005600088eb0029005e40a80a4802b005c00a88f315b2336c052404f80020e6c1f94023904e0dc200ac0151d95005e00b8023102a0382011c017002a008c00088eb0445008e00088eb0002005c40a80150046000c12888f5064e2b6456b8cdb18660874092804f16fe0ffc5db8bf520262c6c5b384950dca021418b8c4b0a7e440c60f404f804e01b406740238002005400b844b004e20541cc87cb11e6111c56c86cb19b607fc1f78023009e27ec11e8347255e2314a92857d0f91008e000839904ce09d41a3857d1189005e00080170046094447a8ad919b602dc36988eb04d102de0008023002e03444758bdd016e2edc5f78b670eda046a05bc02704a201b405b40d18002)) (q (ReplayFast.packedGroup 6 0x2e949a48bf5104e19eca198073065e2b6420086e51532256200ec08f000200e4475803704a21f2c4788ad919662a64107801d274e08e4a4e801106da029c0559417014200fc2be82d0814f0004475867d014100de000800711d60d24014822108de004405880951a520e5c505808f001206c44788ad91966336c54c8037176e2f745d28bf508665d447dc8c4a807300d40008039044200240088b7f0eb602545d2808f28662b6454c8cdb00665e14003943315b2336c54c867b17c22f4c1e984d7104e25640394039800223ac01c407391e233740ff4039805208840048b7f00e62c6c33f8039176e026e04780070c1e23c456c8cdb19662a6456b843317ce2f745fa8ceb0ed6066c0df84492d4100e622e80d90072214c0478b1b0cfe23c456c8a992f0d018e000896b0afa1bbc37580630d9101ce00080951a522edc0d888f115b22b7c54c8a4d155201c65f38bdd174a0ddc5fa40298216002600880290012281202bc0010f8e434402b8f1101b50026004802907f60042004c0a700520024008836d00e21d6c000894d060e1f1c04a8d330b1232243008ef32cc632040b4874480e30044014875b0052029c00480350176023c008836d0d3a01c47ab8bd101362f72038c001060e1f1c0388f1100e6063c45280dd1206399a05dc0010052034400840b38cce0002053c02900220fec00880290eb600040048035005200441b68095014e2f440518bdd07aa026e5f78ba5269231c204cc00104120fa2014c009002200a41b6875d072100a600088eb001200441b68029013252b40478bb7005e404c11682750176092443d803f14c629a46978c610142026c10a8de11ce60d9a04dc00100220db413a887b091e026c03d962d21b6145c2bd87010bb9026e000827510f60654a56848f129a0d9c1ba80731612145c3d88f110af6438418e409980020adc43d851b0e3a3784059809b0c9215b471840298012004401494ad011e2edc017822d174a435456c8cb3006a2802014c009111a0044014824d011e2dfc59a802f072a027c07180c680531f1c40e830701910026008800900522812045c001209a1f7c3f54029801200441c8800900221c54000808b044200a444680b106ba00d45f381b111e22b5c6978adf155229343958bb717ba2e9480984f922521dac6ca8ca11e96080a045c00100220024014890f0e2900a600880090722023c00481f1001223c456c8cdb16fe2e4420a89de8013023c008802907f600a4008802f00020024066802901162534058809911d606c41be8be7176e2f745d2803f069e0e7a04cc0cd01160024308819500522534008836d1aaa00d412587010d962f9c5bf8b35176e2f743b58665117e035406b8587013210041ff80e912fa29c40ce82af152e496a04cc6650ed607ec04c8af515de2a6c5398a2d0892401c9c482af0825035e0008195191211a40398375068e01ec0dc8f89258e1e2206ac00100220db406b866504961b2c0ca894d1aaa1c0434b8035091e20541ea88331062035407494f70b3e29c483f84ef02aa22ac40540d7849606544a68d55141a044c569803d25363a6206ac001191238c423489dd00e62eec8e08346819b00a400880cd07f5029600082ff060a01544a480a529f21d12066c029001200441b6802f01770004247894d032a283402a87650dd625246448305020d015638c8a7e80530044014875b0002015401488eb0116000c5f38b7f16ce2edc5ee8ba5062e033202ac029002201543ad40b996220e045ae4055800200a40458009129a00441b680031a6616240d8842b19121bac30087450e021c6c23693f91e222f9c5bf8b67176e2e94809846517dd00a600088eb060e022c0048055005200ae2358bb6805300044758009060e0154045801106da02ec5db8b1b0ce600a49a48a0880530004008836d001202ec1838029129a1f7c79a802b0dd64a6c3e187ab2e7e277403a8741030d00ae000800901160c1c008836d129a044c821945317de3cd44758055176e02ec58d8673005616840008be717ba00441b68509017206e41f7888680570004014974b00561c644ee40bb80020c1c0ca858901761bac644408b8022022c1fd808b00120044694802e81170024008836d01161d6c053c0010d1a06546998589014e05a42368c890c0208a487640a7800224a42c4408b800223ac1838009129a00441b68d2900aa044c22e8853046e2f9c5ee934916362e943b58787153e32fc04586110da63612045c00108ba03648588d290052022c36586eb02fe397a045c029005615bc360402b80021eac03a86c480130004015800917fe23ac045800311e22b6456f8a9919b62aa45d28be716fe2f445b38bb717ba13e437183170ed61e941fe81bf1b9607f41ac408b8eb60042015c001001200ac4758bd116fe2ffc5f38b3511e22b6466d86e315ae32cc54c8bdd0ed6401c809954101160ff2015cbd1000223ac1a4800917fe00445f38bdd16fe2edc3b588f115b22b5c54c8cb319b61b8c0df802b1636404c20a9541089222f48d0402b8002001c110846f016202541cb8ba51416372c625400980120044015875a80ef2d641c08b0c80572f44000865311d6002400188f115b2336c0588b7f0dc600360038a9919b632cc5f38bdd082a2d9c9a4876b037e0cac31d96370c810026329888d0022002400688f115b2) (ReplayFast.packedGroup 6 0x1eac00040ab800e5a82053cec3000102960038410813f5d24000409dacba000204dd73f0001025ea4c8000812b52740004093a85a0002048d3510001022e955800081074a9c000407b800e265a038c399000101be616800080d70d1c0004069883e0002033c4170001015e0eb8000809b076c000403f83a60002019c3ad000100761cd800080330e74000401787660002008c9490029003601a808f001a000c44680b1001200640088017181623cc56c8a991966336c5ee8b3517222e949a48b671e9e0cec33d80e32ea2005401f86ef17ce3c4443a89b0802f004400b80110032002401881b111e22b6454c8cb32692404c05086330d96125a008c019001a000c44680b100120f2c2938011003a302c5ee87d51722038c56c8adf0c221b4c3328cdb14662aa48a98447067600cc41881f917ce389c4b38a3f0ed626dc22282e50972012a00ec011003222340588009003a2edc33280e2803b00041ce93511f5e027c06f80668023000400c800d0006002400e8011181623d456c8cdb166a2e445b3833b0052048400a86eb12924aacbcb402997ba336c54c8f5717de3d3c461876d04c211341959158802b00a40004011803a002400c800d000600c400888f115b22b7c56b8a991966336c5548d2f17ba2cd45c89013176e2f9c19d819b0ed6401c01289851942295c4f380150242086c38c81c2802b23c456c8a9917ba401c3b58adf15522aac00483cb1eae2fbc7a78de527a246d40de8014803b006434b800d000600746058bdd166a1f545c88b6715b22b7c3328a9919b62aa45db833b1c6a1c5c5f38e2703ee1dac80384ef012658dc32d85c3189601ec2ba84b6806720540cc8f5680530484019401d803200c404140118022000200cc00d000622340588bdd166a1f545c8839115b22b7c5708a991966336c4b78a9317a2072c20a8653020a454c1fc833b03f225f44bc8a5d045e1e140de8fc5196d00463e28010802b09ac1654011843e118c761400d811e003444680b1002204dc5d240118022003444680b100321f7c34b86030aba132436980e32c1a022c5db4011801a2234058801117a22e9434080e280230034001888d016200443298a0501221a7a006c08f00060024006801d005200dc9a48a05002a2e9201dc0070dca01cc09289591186151c26b84d10c621a1c14c8b550d320ff201bc0012bda04844a480338d8e02b42bb82b48053000400e8009001a0ecc00180190fbe015c34b8603209a3acc2ae84ef0982252421b80271eb625440e9825903d62f745028e9517cd009e38b86c0803b0004004800d00620d740d888f115b22a6405080012bda04844b6821a801b000c058801d004e1d3c9a4841517222f44502869f15b20d8c71680a308160032013c001003a1d3c4788ad915be32cc5548bdd022228040e68be6803f00040e9838e803b0024001888d0162149c0088bdd082a2d9c5c8865317a2281434f8ad915ae2b846598cdb18662a4c082833b22a61fec134883103f226041f78121134a297407b83e7023a0c2c21f81750c1e1854861401180062ed40f88007016223c456c8cb319b62edc5ee84152026041421988330616379c0cd8981008a4b4a001c00111d6023c0008011004e002405880290946000c00e80970da600dc33d80330ff22e6200ecbdd0002004401380090052128c001803b11e22b645d2800719662a64ba884d719b611bc00483cb003e1b9c00e8f5706be01342a3401f865e007a00ec00719662a64ba884d708de00241e5801d104e01cc7f5804d818a256200ec001000e32cc54c975108de00241e58b31003a2d8401f8be10d86205403980c51fd500fe26b8a9903ee1dac8288e95065613cc92e403b8002002401384a300065e4a00fc01d003d009e013808e807332cc66d8068804f000400880950162009c04b9793006f1b4c1978bdc804f000404a803711e22b6454c80a1000202540088009005200dc4788adf1552293456c8a99004e108401c8071176d00e600083af082e1a3438b800b03b60c0416a825d017e195a01bc001012a5e4a014c0110215009e000841700de1b0a00fc3f9088e0a7400483cb1062135c05b4011811e00040048037111a0ebc20b80b1004e007c0148011032a25340838321094e116c1e780e30149009e0008007001200dc446841708de02c41e58003241e08b42518bff11e22b6454c8cdb01c652bc09083d504d22f7c0138072806f023c0008009082e0ebc2c48095016200463a788f115b232cc54c888d00220282014c0010012105c3a781b1032a25340268321013a0f3a013d537292e0494035401181c60024500800f8002105c0e440098022003c1c8800f00221c540078011140a003c004802907520c34047800111d606c44788ad9001e009c0574029800223ac000822100122dfc014890f176e199404d4033964a0dfc5aa401d96c20dfc598400f806a0074008802f003a00441fd801106da00cc01480091a5209d401d808f176e2f745fa88270cca50f4235832f15b2015401b86cb1532003c050403792da21fc2be8aba806700a4395801d001200445bf8033176e34a41fd4033a87a183c3328ad915be2b5c54c8cb319b629345548d2f011e2f9c59a8bdd17ea00cc1bb8ceb0ed6401c413822519420084298401d802200743ad808f000223ac0008007012a08840048b7f17ba))) (q (q (ReplayFast.packedGroup 6 0x5e0028bdf1eae005c11080030196568c2238ad9153232cc66d81ff17ba015c09288c3033606fc018cde501220ff200fc0051eae000c004801d01be01049bd803d11e201cc56c83ef19b609a436586d311c61b04362857900ea201c01f806a800b005c110800300621c944788ad915ae2a646598cdb186634bc0028b1b176e1c543078433006e1b4c372801f16ce02143aa926317223b2c0398409130225f44e7912103ce29f427f8bd2806f23c456c8cdb0099007e004801f003a1b2c36e807f17a21c0405690d308c2082c7574005802e00c43f6888d006e000c39288f115b22b7c5548a3319b632cc00483cb1722184436991eb23da2f9c071833b081218cc10e805d0b2e110c940802512ce0014201830b14ae26dc3f985c1009500de00b800300621c944788ad9111a2b845498ad71a5e2b7c5548cdb1966002401b901317ba2f9c58d8bb70e2a2e4420a8bd12a82380c14b91530336078445e877119420532018c017000600c438a88f315b2336c02c8017000600c438a88f315b2336c0048ecb043a1b2c36e80f917a20a0438b80c500fd0166369804d9d960872018c63d0fda005c001888d00620134ad18ad915be32cc66d8a3315521b4c30891ed043a0a7402b8d49003247ac84b833b00ba165c94086b913020784185877f09a206ac5208319088a1e945ae405780060d2a026c031111a1fb4004801d01be4dec01e85b1008223c456c8a3319b632cc00483cb0da6011c212829d0c22006484b833b0b2e00944b3928114ae26dc18584d1009715a40254041801200749bd80df0006091c42982368063223400480170442000c0908037048e23c456c8ad715c62a646598cdb186625cc01880cb17ba2f9c58d8b91082a2f445b391530ed658dc19d842502fa26044c283ef01ee27bc1f384e5087e0222018c01d01be2e9c0e2803c802f000c23780170e4a00c401ccbdf1eae00241e588f100e62b6454c8cdb04d21b9c372802a806300240108003002e1c9423788f115ae34bc00c802d021602b402a894900c63e6c020401991e22b6466d86d300320872016c00900061c940338121095252bc060401780263d5c00180170da6087457a8cf3069623c200bc46f0012004c016803300ce000c00b8b1b0eb619fc22b83b707be02fc36584930579005e0048bdf1eae000c00b9609017200c410e8af515362a9c679878711e2132432f824701d608da018c0090066019c00186cb0dba01dc4a6809b0e2e009c49f8c0d03261b1401e80750ade02ba016cbdf1eae00241e588f3088e2b6437386e51532336c0ff802b814a06fc5ee40178066019c22b848702c24dec99d809f050d004e00480130006005c01586d30eb6111a015c0090042000c07c875b0d96111a010c459050202ea00bc46f0006005c1a580198c221b4c00483cb11e2109465b8ad9053a165c01c40178012003c76540138066019c06f809d090a115c0419769295e4dec1b9810f0b5203e2006c6cb0439000e047804d000600b40154003802e0324016872b000602c400c8c0b07062b6456f8ad715c6336c5628d2f12e600c4006844703fe04941e98b91166a2d9c5db9013081237d4176866512ce312c81789c10aea11f40c093fd028e436a006c03100ae03240068003002e00641c18ad915c625cc66d8c0b0012008439580b1102a20b44178b91166a579c19d82ed0026069c4b3808b027e04244e083e70302396202bc02d0192000c00b801907062b64571897315ae34bc6198adf158a336c54c80210f3a1cac018805701aa07fc1e98bdd17222cd45b38bb720261b9c20492a11cda00a4332897d205e01e43f68a8c803300d40048021014e006400b80c9005a1cac001800d01a200c45ee8b91166a0e445db90130faa0bb43328ad90a6201cc24a8a991966336c18d83ef0a4e47cc1ee807d00b221c40d38093016d005e00b8035044200b4001804d00622f745c88a0516ce2edc809943d088e199456c8adf15ae1b943738073066a125454c8ac51866001c4c093e509a2079c29f40178042002400b8035019200b4001800d07ae02540d8846108c623c40688ad91532336c10e86cb015a0282010c0350042013401680c90e56000c5db943d15b22b7c54c8cdb158a2934554803117ba2e445f38b3506ee0332010c035005a000c0108031176e2e441df8be6804300c40648221009a00b43958003176e1994a1e807315b22b7c54c8cb3158a2934554919901562f745c88be706ee227c204847500422272055c003005a2edca1e8ad919b60f4c026866500e632cc8cc8ae312e62b5c6978a990c1e00241e5849517ba2e445f381450ed633ac21c833f01230694055404d806a015a016c035005900c60068bf4805b00b4018805700061b4c0264057801a3b2a018c0c9001200640488faf01be0864681402d8012000c00680c901ae00c4016804d940a111a016c00d019200c45b3800305ba1c5c004868d0d961b9c013893f0ec61d7c0c895610b361724045802d007a09cc1f2950f059e2e44b0b8ad9009a015c0148b3480af01fc02b8c76809b005c02693ee81af205416f800b04f601a42ea40d58006302c2234023804654da068c815034e0b7a053c463014d033644f842e819300340854007800e2562000c4730001031e3618000818b0de400040bf8c8e000205dd1a9000102de0988000815f) (ReplayFast.packedGroup 6 0x3e444082812a36204c0f491070d7e15141ee4013800a000c128800901ae03440098023084a042428983ef0cd20f9a007c009000a000c12888f115b2336c006800f043a1b2c07c8881149d003e002800901a2033c009400d8042031c07c88150019001e001800504a223c456c8cdb0016007c1af8269024a0064007801d15ae2f747ab80cb04422b844d78d2f18662b7c5628a990dca230c003863116362edc5fa8b671722497c24a840927c9007e00182510fda005c0048005003e002c001825111e22b6466d802900e608741f786cb00fe00ae50a94a5021602b4140951b0d7e204a014c009000a007c00c8003001609444788ad919b6003c00e80cb102a03448c28109004a0fe41f78b7d142a0f9c13d807f0d9205944a485770afe02cc13140258d9602b4011401f807e082463b401d8006002400e8097012a021c9218463280e549400f835f07de06cc035401f841e0024001801d012e0254231937b007a490c0278053294a5c3c85c936d008e1b2200cc00f0016000c002825111e22b6454c8ad71a5e336c00483cb08de495c00c801106be09a4092801b8dca029414c8bdd002b4b545f740118012000c01080c7102a087436586dd01f602b45d487012a620f647a08b0c801f0884001825111e22b6466d800f002209a45ee86d30006001412888f115b2336c1348f5715321054036803a8023003c0018011001609443f68017000a0024001825111e22b6466d80bd002601cc10e83ef0d9603e4440820d05020314a8d94b3100d004e002800304a2002406b80d1004610f40848723084a195c1f7816507cd0046001800504a223c456c8a9919b611bc00c801304d2009420a400f800a000c12888f115b22a64004801d041e4dec06f803d1772013c050400b8006004412888f115b2336c13486d30022000c12888f115b22a64050802b00223d5c001800504a223c456c8a9919b609a4039801f0dca049400483cb001e0054005840912fa144400d8b3517ba2edc5f78f4f202600a420792d50992069403d92650092078a015c0110006001412888f115b22a6400f802580da028200fc0030022007a00ac011000609444788ad9153202840088003000a09444788ad919b609a47ab807304421054372812500da00542048bdd17de1db4018400b96462e1c0058b8a802b003c5c8401180061fb41288017002a000c002825111e22b6466d800910ea148400780110576068c061401581460012007c00308de094400c8003001e005400d800504a23d5c03988f115b2336c13481250d962a6456f896f08de00241e58025127e1b9405282950532034c2a38b0f16563dc45cc4025801e000c00fc251016a23c200ac003000a09447ab807311e22b6466d8269024a0024033846f07961f1c019809900321b94052828d091604244038c810f6214a43d985171a0602ea007c7ed000609444788ad71a5e002400b800f0059002e13080a4800b001400483cb00163d5c5ef801517ba007c040844711e6049456c8adf1532336c56281bf292e029459a8be717ea57745f7401f800600ba00ac00b1eae00140018015003e29e4070401f80ae00540058bdf1eae00241e588f100e62b6454c8cdb04d21b5c36c802a802b002c5ef8f57000a000c00f80250a22005447b844700e6102456f8ad715c204945548d2f135e00dc59a8be7163628245f79013176e1b949e886311942312c92f8c1e806f00140058f57000600942888447082a002c0028f57003e000c012851111ee2b645ee8a99088e1b2c5ef80ff1b3e2e92012c00500163d5c00f846f0071007e0018247046e1c9407f86cb088e14440218f74802b00140018511170e23dc56c8a9919b62f7c7ab80090796111c03981bf292e0494052400b80061fb458d800b0cfe005a005c003002a2c6c002800b176e19cc4788ad915be2a646598cdb158a29343078433003e14445c881270e562cd45ee8be71d962fd4803923500b639b200fc003002a2c6c0058bb70ce600144788ad91966336c219860f153200241e5846f166a2f745f38ecb200e066c05281fe8017000c00a8009000a007c288812700161c5c06b806904f6111c36585d501f2009c626807e803f00540018b1b0cfe23c456c8cdb0012008407c86cb0099005600f801500061c940028b3517ba2f9c58d802f176e1b4ca658cc911f21dac26c84d100ca017456c8adf15ae497454c896f155234bc3c492611f8632640fc8c1e802b00240908037002a00944a44037806e0014001851111e62b6454c8ae115262b5c6978adf155225bc66d8cb3003e1c9459a8bdd17ce2c6c5e88b91176e1054aa08cc906761dac557913d2cee0cfc26880451f6d00de00481210006007c0028067295e01bc7ba843f11e62b5c5b38b3517ce2c6c5db8c3303ee09b200fc7ed003e015c00b401f8012048400f800b004b01a4bcb401f803e0014001851111e62b645708a9319b618f44468247166a2f745f38b1b17a22e4420a82b30ed633fc0be9677067604ac39d81e10b6e40e200fc0090fda003c00f802100be1fb40018237002d007e0018247002f18443698009079623c400c8425196e2b6420584091966336c51991eb043a165c012896714ae26dc1a184b3011900160028bdf1eae08840018017003e1c94478807315b2336c134812500721b94204803180061c94809803117b9)) (q (ReplayFast.packedGroup 4 0x23c456c8cdb001a09a4365800b06be0fbc0038a9900120004007810b078e2f74008807500d606e400a400f88de000c005825111e22b640068cdb04d20d7c0928a9900120f2c00d40018002002400786cb0006042c49f80112486004c02a821708c20daa009d59105ba1b0400987632ac2166c2e485510a7a160a008d51b00aa1b12000c0090d96000c085806d0e2e009c49f83dd2ac21b1429e8013100e004405482050ea201440008ed90d49004e16e80608023000c00494af090e01c403a91c100d5003600182510fda005c0038003000a09444788ad919b6002c006801100260f1c00c8073043a0fbc36580090056002400186c501f61b0403a91850aee024c1154019800e0044001800b001a004c1e38511000a002440a80d1230a042401283f907de2df450a893304f601fc05b86c9027226b2009c0090006001412888f115b2336c0098073043a0fbc365801d003225ac42380ac8033002450a872700320f74246401d80fe2344a5e8ec8803300240018a150e4e0d6c0d3857d0b9a175c17e85ab0e8d004e0048003000a094440a80d1230a042423183e707de00942124011801a000c002825111e22b5c6978ad919b60044007c00900ce000c0388860801b00140048007000609444788ad919b6002c006800f002601cc10e83ef0d96) (ReplayFast.packedGroup 0 0x693006a023c001825111e22b6466d800d04d21b4c001800504a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446676 : (runProg 6 (evenMask 217) (s2446676,get4 s2446676 0) p2446676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h42 h52 h58 h59 h63 h64 h122 h127
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have good : Claims4 f s2446676 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2726,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z919 u3 3),Z3572,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1491,Z2051⟩,⟨⟨Z480,Z2845,Z480,Z480⟩,⟨Z1045,Z3746,Z1045,Z1045⟩,Z1614,Z2240⟩,⟨⟨Z613,(R u122 Z3092 122),Z613,Z613⟩,⟨Z1200,Z4016,Z1200,Z1200⟩,Z1763,Z2382⟩,⟨⟨(R Z761 u8 8),Z3375,(R Z761 u8 8),(R Z761 u8 8)⟩,⟨Z1385,Z4090,Z1385,Z1385⟩,(R Z1900 u69 69),Z2548⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2760,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z951,Z3611,Z951,Z951⟩,Z1513,(R u42 Z2119 42)⟩,⟨⟨Z512,Z2887,Z512,Z512⟩,⟨(R u70 Z1089 70),Z3783,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1633,(R Z2272 u106 106)⟩,⟨⟨(R u6 Z650 6),Z3168,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1237,Z4034,Z1237,Z1237⟩,(R Z1796 u67 67),Z2419⟩,⟨⟨(R u1 Z795 1),Z3420,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1406,Z4110,Z1406,Z1406⟩,(R u70 Z1941 70),(R (R Z2615 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2784,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z987,Z3645,Z987,Z987⟩,Z1535,(R Z2191 u59 59)⟩,⟨⟨Z556,Z2903,Z556,Z556⟩,⟨(R u7 Z1124 7),Z3827,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1670 65),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 Z688 7),Z3304,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1295 u58 58),Z4055,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1831,Z2465⟩,⟨⟨Z852,Z3472,Z852,Z852⟩,⟨Z1422,Z4138,Z1422,Z1422⟩,(R u7 Z1976 7),Z2677⟩⟩,⟨⟨⟨(R u42 Z431 42),Z2807,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨Z1013,Z3696,Z1013,Z1013⟩,Z1571,(R u42 Z2224 42)⟩,⟨⟨Z578,(R u122 (R u121 Z2973 121) 122),Z578,Z578⟩,⟨Z1163,Z3863,Z1163,Z1163⟩,Z1725,Z2343⟩,⟨⟨(R u71 Z726 71),Z3321,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1365,Z4073,Z1365,Z1365⟩,Z1860,Z2483⟩,⟨⟨(R Z892 u66 66),Z3515,(R Z892 u66 66),(R Z892 u66 66)⟩,⟨Z1468,Z4154,Z1468,Z1468⟩,Z2016,Z2693⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2742,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,Z3579,Z928,Z928⟩,Z1496,(R Z2061 u72 72)⟩,⟨⟨Z487,(R Z2857 u127 127),Z487,Z487⟩,⟨(R Z1054 u69 69),Z3756,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1618,Z2254⟩,⟨⟨Z622,Z3098,Z622,Z622⟩,⟨(R Z1210 u72 72),Z4020,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1773,Z2387⟩,⟨⟨Z771,Z3382,Z771,Z771⟩,⟨Z1389,Z4096,Z1389,Z1389⟩,(R u6 Z1912 6),(R (R Z2563 u52 52) u58 58)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2765,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z974 u52 52),Z3616,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1518,(R u42 Z2126 42)⟩,⟨⟨(R Z521 u67 67),Z2891,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u70 Z1097 70),Z3789,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1637,Z2283⟩,⟨⟨(R u70 Z661 70),(R (R Z3181 u58 58) u64 64),(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1272,Z4040,Z1272,Z1272⟩,Z1800,(R Z2434 u127 127)⟩,⟨⟨(R u1 Z804 1),Z3427,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1410,Z4124,Z1410,Z1410⟩,(R u70 Z1949 70),Z2626⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2788,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z991,Z3653,Z991,Z991⟩,Z1540,(R Z2195 u59 59)⟩,⟨⟨Z560,Z2907,Z560,Z560⟩,⟨Z1132,Z3833,Z1132,Z1132⟩,Z1693,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u7 Z697 7),Z3308,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1322,Z4059,Z1322,Z1322⟩,Z1835,Z2470⟩,⟨⟨Z860,Z3483,Z860,Z860⟩,⟨Z1427,Z4142,Z1427,Z1427⟩,(R u71 Z1988 71),Z2681⟩⟩,⟨⟨⟨(R u42 Z440 42),Z2813,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨Z1022,Z3712,Z1022,Z1022⟩,(R Z1584 u127 127),Z2228⟩,⟨⟨Z590,(R u122 (R u121 Z2979 121) 122),Z590,Z590⟩,⟨Z1176,Z3868,Z1176,Z1176⟩,(R (R Z1743 u66 66) u106 106),Z2353⟩,⟨⟨(R u71 Z732 71),Z3328,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1373 u123 123),Z4077,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R Z1875 u5 5),Z2487⟩,⟨⟨(R Z897 u66 66),Z3540,(R Z897 u66 66),(R Z897 u66 66)⟩,⟨(R Z1478 u125 125),Z4158,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2023,Z2697⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z2751 u113 113) u125 125),Z161,Z161⟩,⟨Z935,Z3593,Z935,Z935⟩,Z1502,(R u57 (R u42 Z2070 42) 57)⟩,⟨⟨(R Z496 u3 3),Z2863,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u6 Z1067 6),Z3760,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1624,Z2258⟩,⟨⟨(R Z630 u69 69),(R u57 Z3112 57),(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u57 Z1223 57),Z4026,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1778,(R Z2406 u63 63)⟩,⟨⟨Z778,Z3388,Z778,Z778⟩,⟨Z1393,(R (R Z4101 u63 63) u127 127),Z1393,Z1393⟩,(R u6 Z1920 6),Z2579⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2770,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z978,Z3623,Z978,Z978⟩,Z1523,(R u42 Z2135 42)⟩,⟨⟨Z527,Z2895,Z527,Z527⟩,⟨(R u70 Z1103 70),Z3810,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1644 1),Z2298⟩,⟨⟨(R u70 Z670 70),(R u122 Z3196 122),(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1280,Z4044,Z1280,Z1280⟩,(R Z1820 u52 52),Z2450⟩,⟨⟨(R u65 Z821 65),Z3439,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1414,Z4128,Z1414,Z1414⟩,Z1958,(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2793,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z996,Z3661,Z996,Z996⟩,(R Z1558 u63 63),Z2205⟩,⟨⟨Z567,Z2911,Z567,Z567⟩,⟨(R u71 Z1146 71),Z3840,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u42 Z1701 42),(R u42 Z2334 42)⟩,⟨⟨(R u7 Z704 7),(R Z3312 u127 127),(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1339,Z4063,Z1339,Z1339⟩,Z1842,Z2474⟩,⟨⟨Z872,Z3495,Z872,Z872⟩,⟨Z1438,(R (R Z4146 u63 63) u127 127),Z1438,Z1438⟩,(R u71 Z1997 71),Z2685⟩⟩,⟨⟨⟨Z453,(R Z2831 u63 63),Z453,Z453⟩,⟨(R Z1029 u5 5),Z3718,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1589,Z2232⟩,⟨⟨Z599,(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64),Z599,Z599⟩,⟨(R Z1186 u8 8),Z3874,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1748,Z2363⟩,⟨⟨Z745,Z3337,Z745,Z745⟩,⟨Z1377,Z4082,Z1377,Z1377⟩,Z1881,(R u57 Z2497 57)⟩,⟨⟨Z902,Z3553,Z902,Z902⟩,⟨Z1482,Z4162,Z1482,Z1482⟩,(R Z2034 u8 8),Z2706⟩⟩⟩,⟨⟨⟨⟨Z187,Z2755,Z187,Z187⟩,⟨(R Z945 u67 67),Z3603,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1509,(R u57 Z2078 57)⟩,⟨⟨Z504,(R (R Z2881 u52 52) u64 64),Z504,Z504⟩,⟨(R u6 Z1074 6),Z3776,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1628,Z2268⟩,⟨⟨(R u6 Z642 6),(R Z3129 u63 63),(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u57 Z1231 57),Z4030,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1786,Z2410⟩,⟨⟨(R Z787 u72 72),Z3410,(R Z787 u72 72),(R Z787 u72 72)⟩,⟨Z1402,Z4106,Z1402,Z1402⟩,(R u6 Z1925 6),(R u122 Z2585 122)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2780,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z982,Z3635,Z982,Z982⟩,Z1531,(R (R u42 Z2142 42) u58 58)⟩,⟨⟨Z552,Z2899,Z552,Z552⟩,⟨(R u7 Z1116 7),Z3820,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u1 Z1653 1),Z2304⟩,⟨⟨(R u70 Z677 70),(R u122 Z3202 122),(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1291 u58 58),Z4049,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1826,(R Z2460 u64 64)⟩,⟨⟨Z845,Z3456,Z845,Z845⟩,⟨Z1418,Z4132,Z1418,Z1418⟩,(R u7 Z1968 7),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨Z421,Z2802,Z421,Z421⟩,⟨Z1001,Z3682,Z1001,Z1001⟩,Z1562,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z574,(R u57 Z2926 57),Z574,Z574⟩,⟨(R u71 Z1153 71),Z3859,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u42 Z1710 42),Z2339⟩,⟨⟨(R u71 Z717 71),Z3317,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1347 u59 59),Z4069,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1849,Z2479⟩,⟨⟨Z878,Z3501,Z878,Z878⟩,⟨Z1454,Z4150,Z1454,Z1454⟩,(R u71 Z2003 71),Z2689⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),Z2836,(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,⟨Z1037,Z3724,Z1037,Z1037⟩,(R Z1609 u64 64),(R u42 Z2236 42)⟩,⟨⟨Z607,(R (R (R Z3078 u52 52) u58 58) u64 64),Z607,Z607⟩,⟨Z1193,Z3878,Z1193,Z1193⟩,Z1754,(R Z2376 u106 106)⟩,⟨⟨Z752,Z3352,Z752,Z752⟩,⟨Z1381,Z4086,Z1381,Z1381⟩,Z1889,(R u57 Z2505 57)⟩,⟨⟨Z909,Z3566,Z909,Z909⟩,⟨Z1486,(R (R Z4166 u63 63) u127 127),Z1486,Z1486⟩,Z2043,Z2722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2729,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z921 u3 3),Z3574,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1492,Z2054⟩,⟨⟨Z481,(R Z2853 u127 127),Z481,Z481⟩,⟨Z1048,Z3749,Z1048,Z1048⟩,Z1615,Z2241⟩,⟨⟨Z616,(R u122 Z3093 122),Z616,Z616⟩,⟨Z1202,Z4017,Z1202,Z1202⟩,(R Z1768 u3 3),Z2383⟩,⟨⟨(R Z763 u8 8),Z3376,(R Z763 u8 8),(R Z763 u8 8)⟩,⟨Z1386,Z4092,Z1386,Z1386⟩,(R Z1901 u69 69),Z2551⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2761,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z952,Z3613,Z952,Z952⟩,Z1514,(R u42 Z2121 42)⟩,⟨⟨Z513,Z2888,Z513,Z513⟩,⟨(R u70 Z1091 70),Z3784,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1634,(R Z2273 u106 106)⟩,⟨⟨(R u6 Z651 6),Z3178,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1269,Z4035,Z1269,Z1269⟩,(R Z1797 u67 67),Z2421⟩,⟨⟨(R u1 Z798 1),Z3422,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1407,Z4111,Z1407,Z1407⟩,(R u70 Z1944 70),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2785,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z988,Z3649,Z988,Z988⟩,Z1536,Z2192⟩,⟨⟨Z557,Z2904,Z557,Z557⟩,⟨(R u7 Z1127 7),Z3828,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1673 65),(R Z2324 u105 105)⟩,⟨⟨(R u7 Z691 7),Z3305,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1312,Z4056,Z1312,Z1312⟩,Z1832,Z2467⟩,⟨⟨Z854,Z3473,Z854,Z854⟩,⟨Z1423,(R (R Z4139 u63 63) u127 127),Z1423,Z1423⟩,(R u7 Z1977 7),Z2678⟩⟩,⟨⟨⟨Z433,Z2809,Z433,Z433⟩,⟨Z1015,Z3707,Z1015,Z1015⟩,Z1572,(R u42 Z2225 42)⟩,⟨⟨Z579,(R u122 (R u121 Z2974 121) 122),Z579,Z579⟩,⟨Z1170,Z3864,Z1170,Z1170⟩,Z1731,Z2345⟩,⟨⟨(R u71 Z727 71),Z3323,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4074,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1866,Z2484⟩,⟨⟨(R Z894 u66 66),Z3517,(R Z894 u66 66),(R Z894 u66 66)⟩,⟨(R Z1475 u89 89),Z4155,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2017,Z2694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z2747 u113 113) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z929,Z3582,Z929,Z929⟩,Z1497,(R Z2062 u72 72)⟩,⟨⟨Z490,(R Z2858 u127 127),Z490,Z490⟩,⟨(R Z1055 u69 69),Z3757,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1620,Z2255⟩,⟨⟨Z625,(R Z3103 u123 123),Z625,Z625⟩,⟨(R Z1212 u72 72),Z4022,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1774,Z2389⟩,⟨⟨Z772,Z3384,Z772,Z772⟩,⟨Z1390,Z4097,Z1390,Z1390⟩,(R u6 Z1914 6),(R (R Z2565 u52 52) u58 58)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2766,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z975 u52 52),Z3619,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1519,(R u42 Z2128 42)⟩,⟨⟨(R Z522 u67 67),Z2892,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u70 Z1099 70),Z3803,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1638,Z2289⟩,⟨⟨(R u70 Z664 70),(R Z3183 u58 58),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1274,Z4041,Z1274,Z1274⟩,Z1803,Z2435⟩,⟨⟨(R u1 Z806 1),Z3433,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1411,Z4125,Z1411,Z1411⟩,(R u70 Z1950 70),Z2627⟩⟩,⟨⟨⟨(R u1 Z385 1),Z2790,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z992,Z3654,Z992,Z992⟩,Z1545,(R Z2196 u59 59)⟩,⟨⟨Z561,Z2908,Z561,Z561⟩,⟨(R u71 Z1139 71),Z3835,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u42 Z1695 42),Z2329⟩,⟨⟨(R u7 Z700 7),Z3309,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1324,Z4060,Z1324,Z1324⟩,Z1837,Z2471⟩,⟨⟨Z863,Z3488,Z863,Z863⟩,⟨Z1428,Z4143,Z1428,Z1428⟩,(R u71 Z1991 71),Z2682⟩⟩,⟨⟨⟨(R Z442 u2 2),Z2818,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R Z1025 u5 5),Z3713,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1585 u127 127),Z2229⟩,⟨⟨Z592,(R u122 (R u121 Z2981 121) 122),Z592,Z592⟩,⟨Z1178,Z3871,Z1178,Z1178⟩,(R (R Z1744 u66 66) u106 106),Z2357⟩,⟨⟨Z735,Z3331,Z735,Z735⟩,⟨(R (R Z1374 u89 89) u123 123),Z4078,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R Z1876 u5 5),(R u57 Z2490 57)⟩,⟨⟨Z898,Z3545,Z898,Z898⟩,⟨(R (R Z1479 u89 89) u125 125),Z4159,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2025,Z2699⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R Z2752 u113 113) u125 125),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z937,Z3596,Z937,Z937⟩,Z1505,(R u57 (R u42 Z2072 42) 57)⟩,⟨⟨(R Z500 u3 3),Z2869,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u6 Z1069 6),Z3762,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1625,Z2259⟩,⟨⟨(R Z632 u69 69),(R u57 Z3122 57),(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u57 Z1225 57),Z4027,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1780,(R Z2407 u63 63)⟩,⟨⟨Z781,Z3390,Z781,Z781⟩,⟨Z1394,Z4103,Z1394,Z1394⟩,(R u6 Z1921 6),(R u122 Z2581 122)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2771,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z979,Z3627,Z979,Z979⟩,Z1528,(R (R u42 Z2138 42) u58 58)⟩,⟨⟨Z528,Z2896,Z528,Z528⟩,⟨Z1105,Z3816,Z1105,Z1105⟩,(R u1 Z1647 1),Z2299⟩,⟨⟨(R u70 Z673 70),(R u122 Z3197 122),(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1281,Z4046,Z1281,Z1281⟩,(R Z1823 u52 52),(R Z2456 u64 64)⟩,⟨⟨(R u65 Z824 65),Z3441,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1415,Z4129,Z1415,Z1415⟩,(R u7 Z1962 7),(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2794,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z998,Z3665,Z998,Z998⟩,(R Z1559 u63 63),Z2214⟩,⟨⟨Z569,(R u57 Z2923 57),Z569,Z569⟩,⟨(R u71 Z1148 71),Z3841,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u42 Z1704 42),(R u42 Z2335 42)⟩,⟨⟨(R u7 Z706 7),(R Z3313 u127 127),(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1344 u59 59),Z4064,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1846,Z2475⟩,⟨⟨Z873,Z3496,Z873,Z873⟩,⟨Z1450,Z4147,Z1450,Z1450⟩,(R u71 Z1999 71),Z2686⟩⟩,⟨⟨⟨Z459,(R Z2832 u63 63),Z459,Z459⟩,⟨Z1032,Z3719,Z1032,Z1032⟩,Z1595,Z2233⟩,⟨⟨(R Z601 u5 5),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1187 u8 8),Z3875,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1749,Z2365⟩,⟨⟨Z746,Z3339,Z746,Z746⟩,⟨Z1378,Z4083,Z1378,Z1378⟩,Z1883,(R u57 Z2499 57)⟩,⟨⟨Z903,Z3559,Z903,Z903⟩,⟨Z1483,Z4163,Z1483,Z1483⟩,(R Z2035 u8 8),Z2707⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2757,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R Z947 u67 67),Z3606,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1510,(R u57 Z2080 57)⟩,⟨⟨Z506,(R (R Z2884 u52 52) u64 64),Z506,Z506⟩,⟨(R u6 Z1076 6),Z3778,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1629,Z2269⟩,⟨⟨(R u6 Z644 6),Z3158,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u57 Z1232 57),(R (R Z4031 u63 63) u127 127),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1789,Z2412⟩,⟨⟨(R Z789 u72 72),Z3413,(R Z789 u72 72),(R Z789 u72 72)⟩,⟨Z1403,Z4107,Z1403,Z1403⟩,(R u70 Z1935 70),(R Z2590 u113 113)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2781,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z983,Z3641,Z983,Z983⟩,Z1532,(R (R u42 Z2143 42) u58 58)⟩,⟨⟨Z553,Z2900,Z553,Z553⟩,⟨(R u7 Z1118 7),Z3823,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u1 Z1656 1),Z2306⟩,⟨⟨(R u70 Z679 70),(R u122 Z3203 122),(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1292 u58 58),Z4050,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1828,(R Z2461 u64 64)⟩,⟨⟨Z847,Z3467,Z847,Z847⟩,⟨Z1419,Z4133,Z1419,Z1419⟩,(R u7 Z1971 7),Z2674⟩⟩,⟨⟨⟨Z424,Z2804,Z424,Z424⟩,⟨Z1002,Z3689,Z1002,Z1002⟩,Z1563,(R Z2221 u123 123)⟩,⟨⟨Z575,(R u57 Z2927 57),Z575,Z575⟩,⟨(R u71 Z1155 71),Z3860,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1716 u2 2),(R u42 Z2340 42)⟩,⟨⟨(R u71 Z720 71),Z3318,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1353,Z4070,Z1353,Z1353⟩,Z1850,Z2480⟩,⟨⟨Z882,Z3509,Z882,Z882⟩,⟨Z1456,Z4151,Z1456,Z1456⟩,(R u71 Z2004 71),Z2690⟩⟩,⟨⟨⟨Z474,Z2838,Z474,Z474⟩,⟨Z1039,Z3733,Z1039,Z1039⟩,(R Z1610 u64 64),(R u42 Z2237 42)⟩,⟨⟨Z609,(R u122 Z3089 122),Z609,Z609⟩,⟨Z1194,Z3879,Z1194,Z1194⟩,Z1757,(R Z2378 u106 106)⟩,⟨⟨Z755,Z3353,Z755,Z755⟩,⟨Z1382,Z4087,Z1382,Z1382⟩,Z1890,(R u57 Z2506 57)⟩,⟨⟨Z911,Z3568,Z911,Z911⟩,⟨Z1487,(R (R Z4167 u63 63) u127 127),Z1487,Z1487⟩,Z2045,Z2723⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2730,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z925,Z3575,Z925,Z925⟩,Z1493,(R Z2059 u72 72)⟩,⟨⟨Z484,(R Z2854 u127 127),Z484,Z484⟩,⟨(R Z1051 u69 69),Z3750,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1616,Z2242⟩,⟨⟨Z618,(R u122 Z3094 122),Z618,Z618⟩,⟨Z1204,Z4018,Z1204,Z1204⟩,(R Z1769 u3 3),Z2384⟩,⟨⟨Z768,Z3378,Z768,Z768⟩,⟨Z1387,Z4094,Z1387,Z1387⟩,(R Z1902 u69 69),Z2560⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2762,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z962,Z3614,Z962,Z962⟩,Z1516,(R u42 Z2122 42)⟩,⟨⟨Z516,Z2889,Z516,Z516⟩,⟨(R u70 Z1093 70),Z3786,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1635,(R Z2275 u106 106)⟩,⟨⟨(R u6 Z653 6),(R (R Z3179 u58 58) u64 64),(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1270,Z4036,Z1270,Z1270⟩,(R Z1798 u67 67),(R Z2432 u127 127)⟩,⟨⟨(R u1 Z800 1),Z3424,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1408,(R (R Z4112 u63 63) u127 127),Z1408,Z1408⟩,(R u70 Z1946 70),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2786,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z989,Z3651,Z989,Z989⟩,Z1537,(R Z2193 u59 59)⟩,⟨⟨Z558,Z2905,Z558,Z558⟩,⟨(R u7 Z1129 7),Z3829,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1679 65),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 Z694 7),Z3306,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u122 Z1315 122),Z4057,(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1833,Z2468⟩,⟨⟨Z856,Z3477,Z856,Z856⟩,⟨Z1425,Z4140,Z1425,Z1425⟩,(R u7 Z1978 7),Z2679⟩⟩,⟨⟨⟨(R u42 Z434 42),Z2810,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨Z1017,Z3708,Z1017,Z1017⟩,(R Z1582 u127 127),(R u42 Z2226 42)⟩,⟨⟨Z580,(R u122 (R u121 Z2976 121) 122),Z580,Z580⟩,⟨Z1172,Z3865,Z1172,Z1172⟩,(R (R Z1741 u66 66) u106 106),(R u42 Z2346 42)⟩,⟨⟨(R u71 Z729 71),Z3325,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4075,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1869,Z2485⟩,⟨⟨(R Z895 u66 66),Z3522,(R Z895 u66 66),(R Z895 u66 66)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4156,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2019,Z2695⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z2748 u113 113) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z931,Z3589,Z931,Z931⟩,Z1499,(R Z2063 u72 72)⟩,⟨⟨Z493,Z2859,Z493,Z493⟩,⟨Z1057,Z3758,Z1057,Z1057⟩,Z1621,Z2256⟩,⟨⟨(R Z627 u69 69),(R u57 Z3110 57),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1213 u72 72),Z4024,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1775,Z2393⟩,⟨⟨Z775,Z3385,Z775,Z775⟩,⟨Z1391,Z4099,Z1391,Z1391⟩,(R u6 Z1915 6),(R (R Z2567 u52 52) u58 58)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2767,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z976 u52 52),Z3620,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1520,(R u42 Z2130 42)⟩,⟨⟨(R Z525 u67 67),Z2893,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨(R u70 Z1100 70),Z3805,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1639,Z2294⟩,⟨⟨(R u70 Z667 70),(R (R Z3184 u58 58) u64 64),(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1275,Z4042,Z1275,Z1275⟩,Z1804,Z2437⟩,⟨⟨(R u1 Z811 1),Z3434,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1412,Z4126,Z1412,Z1412⟩,(R u70 Z1951 70),Z2630⟩⟩,⟨⟨⟨(R u1 Z386 1),Z2791,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z994,Z3656,Z994,Z994⟩,Z1546,Z2201⟩,⟨⟨Z563,Z2909,Z563,Z563⟩,⟨(R u71 Z1142 71),Z3837,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u42 Z1698 42),(R u42 Z2330 42)⟩,⟨⟨(R u7 Z701 7),Z3310,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1330,Z4061,Z1330,Z1330⟩,Z1839,Z2472⟩,⟨⟨(R Z866 u2 2),Z3489,(R Z866 u2 2),(R Z866 u2 2)⟩,⟨Z1432,Z4144,Z1432,Z1432⟩,(R u71 Z1993 71),Z2683⟩⟩,⟨⟨⟨Z448,Z2819,Z448,Z448⟩,⟨(R Z1027 u5 5),Z3715,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1586 u127 127),Z2230⟩,⟨⟨Z593,(R u122 (R Z2998 u106 106) 122),Z593,Z593⟩,⟨Z1181,Z3872,Z1181,Z1181⟩,(R (R Z1745 u66 66) u106 106),Z2358⟩,⟨⟨Z739,Z3333,Z739,Z739⟩,⟨Z1375,Z4080,Z1375,Z1375⟩,Z1879,(R u57 Z2493 57)⟩,⟨⟨Z899,Z3546,Z899,Z899⟩,⟨(R (R Z1480 u89 89) u125 125),Z4160,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2028,Z2700⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2753,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z939,Z3598,Z939,Z939⟩,Z1506,(R u57 (R u42 Z2074 42) 57)⟩,⟨⟨Z501,Z2875,Z501,Z501⟩,⟨(R u6 Z1071 6),Z3763,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1626,Z2266⟩,⟨⟨Z633,(R u57 Z3123 57),Z633,Z633⟩,⟨(R u57 Z1226 57),Z4028,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1783,(R Z2408 u63 63)⟩,⟨⟨Z784,Z3403,Z784,Z784⟩,⟨Z1395,Z4104,Z1395,Z1395⟩,(R u6 Z1923 6),(R u122 Z2582 122)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2776,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z980,Z3629,Z980,Z980⟩,Z1529,(R (R u42 Z2140 42) u58 58)⟩,⟨⟨Z550,Z2897,Z550,Z550⟩,⟨Z1110,Z3817,Z1110,Z1110⟩,(R u1 Z1649 1),Z2301⟩,⟨⟨(R u70 Z674 70),Z3200,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1283,(R (R Z4047 u63 63) u127 127),Z1283,Z1283⟩,(R Z1824 u52 52),(R Z2458 u64 64)⟩,⟨⟨(R u65 Z830 65),Z3445,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1416,Z4130,Z1416,Z1416⟩,(R u7 Z1965 7),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2800,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z999,Z3666,Z999,Z999⟩,(R Z1560 u63 63),(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z570,(R u57 Z2924 57),Z570,Z570⟩,⟨(R u71 Z1150 71),Z3854,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1705,(R u42 Z2336 42)⟩,⟨⟨Z709,(R Z3314 u127 127),Z709,Z709⟩,⟨(R Z1345 u59 59),Z4065,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1847,Z2476⟩,⟨⟨Z875,Z3498,Z875,Z875⟩,⟨Z1451,Z4148,Z1451,Z1451⟩,(R u71 Z2000 71),Z2687⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z2833,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,⟨Z1034,Z3721,Z1034,Z1034⟩,Z1598,(R u42 Z2234 42)⟩,⟨⟨(R Z602 u5 5),(R (R (R Z3075 u58 58) u59 59) u64 64),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1190,Z3876,Z1190,Z1190⟩,Z1751,Z2369⟩,⟨⟨Z749,Z3341,Z749,Z749⟩,⟨Z1379,Z4084,Z1379,Z1379⟩,Z1884,(R u57 Z2502 57)⟩,⟨⟨Z905,Z3563,Z905,Z905⟩,⟨Z1484,(R (R Z4164 u63 63) u127 127),Z1484,Z1484⟩,Z2038,Z2712⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2758,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R Z949 u67 67),Z3608,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1511,(R u57 Z2081 57)⟩,⟨⟨Z507,(R (R Z2885 u52 52) u64 64),Z507,Z507⟩,⟨(R u6 Z1077 6),Z3780,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1630,(R Z2270 u106 106)⟩,⟨⟨(R u6 Z647 6),Z3166,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u57 Z1234 57),Z4032,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1794 u67 67),Z2413⟩,⟨⟨(R Z790 u72 72),Z3415,(R Z790 u72 72),(R Z790 u72 72)⟩,⟨Z1404,Z4108,Z1404,Z1404⟩,(R u70 Z1938 70),Z2594⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2782,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z984,Z3642,Z984,Z984⟩,Z1533,Z2170⟩,⟨⟨Z554,Z2901,Z554,Z554⟩,⟨(R u7 Z1120 7),Z3825,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u1 Z1659 1),Z2311⟩,⟨⟨Z682,(R Z3208 u125 125),Z682,Z682⟩,⟨(R Z1293 u58 58),Z4051,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1829,Z2463⟩,⟨⟨Z849,Z3469,Z849,Z849⟩,⟨Z1420,Z4136,Z1420,Z1420⟩,(R u7 Z1973 7),Z2675⟩⟩,⟨⟨⟨(R u42 Z425 42),Z2805,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨Z1003,Z3690,Z1003,Z1003⟩,Z1565,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z576,(R u57 Z2928 57),Z576,Z576⟩,⟨(R u71 Z1156 71),Z3861,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1720,(R u42 Z2341 42)⟩,⟨⟨(R u71 Z721 71),Z3319,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1354,Z4071,Z1354,Z1354⟩,Z1851,Z2481⟩,⟨⟨Z884,Z3510,Z884,Z884⟩,⟨Z1457,(R (R Z4152 u63 63) u127 127),Z1457,Z1457⟩,Z2005,Z2691⟩⟩,⟨⟨⟨Z477,Z2839,Z477,Z477⟩,⟨Z1041,Z3735,Z1041,Z1041⟩,(R Z1612 u64 64),(R u42 Z2238 42)⟩,⟨⟨Z610,(R u122 Z3090 122),Z610,Z610⟩,⟨Z1196,Z3881,Z1196,Z1196⟩,Z1758,(R Z2380 u106 106)⟩,⟨⟨Z758,Z3372,Z758,Z758⟩,⟨Z1383,Z4088,Z1383,Z1383⟩,Z1892,Z2541⟩,⟨⟨Z913,Z3569,Z913,Z913⟩,Z1488,Z2048,Z2724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2736,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z926,Z3577,Z926,Z926⟩,Z1494,(R Z2060 u72 72)⟩,⟨⟨Z486,(R Z2856 u127 127),Z486,Z486⟩,⟨(R Z1053 u69 69),Z3752,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1617,Z2243⟩,⟨⟨Z619,Z3096,Z619,Z619⟩,⟨Z1207,Z4019,Z1207,Z1207⟩,(R Z1772 u3 3),Z2386⟩,⟨⟨Z769,Z3380,Z769,Z769⟩,⟨Z1388,Z4095,Z1388,Z1388⟩,Z1905,(R (R Z2562 u52 52) u58 58)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2764,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z973 u52 52),Z3615,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1517,(R u42 Z2124 42)⟩,⟨⟨Z519,Z2890,Z519,Z519⟩,⟨(R u70 Z1095 70),Z3787,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1636,Z2276⟩,⟨⟨Z656,(R (R Z3180 u58 58) u64 64),Z656,Z656⟩,⟨Z1271,Z4038,Z1271,Z1271⟩,Z1799,(R Z2433 u127 127)⟩,⟨⟨(R u1 Z802 1),Z3425,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1409,Z4123,Z1409,Z1409⟩,(R u70 Z1947 70),(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2787,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z990,Z3652,Z990,Z990⟩,Z1539,(R Z2194 u59 59)⟩,⟨⟨Z559,Z2906,Z559,Z559⟩,⟨(R u7 Z1130 7),Z3830,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u7 Z695 7),Z3307,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1316 u89 89),Z4058,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1834,Z2469⟩,⟨⟨Z858,Z3479,Z858,Z858⟩,⟨Z1426,Z4141,Z1426,Z1426⟩,Z1979,Z2680⟩⟩,⟨⟨⟨(R u42 Z437 42),Z2812,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨Z1019,Z3710,Z1019,Z1019⟩,(R Z1583 u127 127),(R u42 Z2227 42)⟩,⟨⟨Z587,(R u122 (R u121 Z2977 121) 122),Z587,Z587⟩,⟨Z1174,Z3866,Z1174,Z1174⟩,(R Z1742 u66 66),(R u42 Z2348 42)⟩,⟨⟨(R u71 Z730 71),Z3327,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R (R Z1372 u89 89) u123 123),(R (R Z4076 u63 63) u127 127),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R Z1874 u5 5),Z2486⟩,⟨⟨(R Z896 u66 66),Z3524,(R Z896 u66 66),(R Z896 u66 66)⟩,⟨(R (R Z1477 u89 89) u125 125),(R (R Z4157 u63 63) u127 127),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2022,Z2696⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z2750 u125 125),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z933,Z3591,Z933,Z933⟩,Z1500,(R u57 (R u42 Z2067 42) 57)⟩,⟨⟨(R Z495 u3 3),Z2862,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u6 Z1063 6),Z3759,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1623,Z2257⟩,⟨⟨(R Z628 u69 69),(R u57 Z3111 57),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u57 Z1220 57),Z4025,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1777,Z2395⟩,⟨⟨Z777,Z3386,Z777,Z777⟩,⟨Z1392,Z4100,Z1392,Z1392⟩,(R u6 Z1918 6),(R u122 Z2578 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2768,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z977 u52 52),Z3621,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1522,(R u42 Z2132 42)⟩,⟨⟨(R Z526 u67 67),Z2894,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u70 Z1102 70),Z3806,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1640,Z2297⟩,⟨⟨(R u70 Z668 70),(R u122 Z3195 122),(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1277,Z4043,Z1277,Z1277⟩,Z1806,Z2439⟩,⟨⟨Z814,Z3437,Z814,Z814⟩,⟨Z1413,Z4127,Z1413,Z1413⟩,Z1952,Z2639⟩⟩,⟨⟨⟨Z391,Z2792,Z391,Z391⟩,⟨Z995,Z3658,Z995,Z995⟩,(R Z1557 u63 63),Z2203⟩,⟨⟨Z564,Z2910,Z564,Z564⟩,⟨(R u71 Z1144 71),Z3839,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1699,Z2332⟩,⟨⟨(R u7 Z703 7),(R Z3311 u127 127),(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1336,(R (R Z4062 u63 63) u127 127),Z1336,Z1336⟩,Z1841,Z2473⟩,⟨⟨(R Z868 u2 2),Z3491,(R Z868 u2 2),(R Z868 u2 2)⟩,⟨Z1437,Z4145,Z1437,Z1437⟩,(R u71 Z1994 71),Z2684⟩⟩,⟨⟨⟨Z450,(R Z2830 u63 63),Z450,Z450⟩,⟨(R Z1028 u5 5),Z3716,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1587,Z2231⟩,⟨⟨Z596,Z3052,Z596,Z596⟩,⟨(R Z1184 u8 8),Z3873,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1746,Z2359⟩,⟨⟨Z743,Z3335,Z743,Z743⟩,⟨Z1376,Z4081,Z1376,Z1376⟩,Z1880,(R u57 Z2496 57)⟩,⟨⟨Z900,Z3550,Z900,Z900⟩,⟨Z1481,(R (R Z4161 u63 63) u127 127),Z1481,Z1481⟩,(R Z2033 u8 8),Z2702⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2754,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z942,Z3602,Z942,Z942⟩,Z1508,(R u57 Z2076 57)⟩,⟨⟨Z503,(R (R Z2880 u52 52) u64 64),Z503,Z503⟩,⟨(R u6 Z1073 6),Z3775,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1627,Z2267⟩,⟨⟨(R u6 Z638 6),(R u57 Z3124 57),(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u57 Z1229 57),Z4029,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1784,Z2409⟩,⟨⟨(R Z786 u72 72),Z3408,(R Z786 u72 72),(R Z786 u72 72)⟩,⟨Z1396,Z4105,Z1396,Z1396⟩,(R u6 Z1924 6),Z2583⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2777,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z981,Z3632,Z981,Z981⟩,Z1530,(R (R u42 Z2141 42) u58 58)⟩,⟨⟨Z551,Z2898,Z551,Z551⟩,⟨(R u7 Z1113 7),Z3818,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1650 1),Z2302⟩,⟨⟨(R u70 Z676 70),(R u122 Z3201 122),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1286,Z4048,Z1286,Z1286⟩,(R Z1825 u52 52),(R Z2459 u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3446,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1417,(R (R Z4131 u63 63) u127 127),Z1417,Z1417⟩,(R u7 Z1967 7),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z2801,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1000,Z3670,Z1000,Z1000⟩,Z1561,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z571,(R u57 Z2925 57),Z571,Z571⟩,⟨(R u71 Z1152 71),Z3858,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u42 Z1707 42),Z2337⟩,⟨⟨(R u71 Z714 71),(R Z3315 u127 127),(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1346 u59 59),Z4067,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1848,Z2477⟩,⟨⟨Z876,Z3500,Z876,Z876⟩,⟨Z1453,Z4149,Z1453,Z1453⟩,(R u71 Z2002 71),Z2688⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z2835,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,⟨Z1035,Z3722,Z1035,Z1035⟩,Z1601,(R u42 Z2235 42)⟩,⟨⟨(R Z604 u5 5),(R (R (R Z3076 u52 52) u58 58) u59 59),(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1191,Z3877,Z1191,Z1191⟩,Z1752,Z2371⟩,⟨⟨Z751,Z3351,Z751,Z751⟩,⟨Z1380,Z4085,Z1380,Z1380⟩,Z1886,(R u57 Z2503 57)⟩,⟨⟨Z907,Z3564,Z907,Z907⟩,⟨Z1485,Z4165,Z1485,Z1485⟩,Z2042,Z2721⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2759,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z950 u67 67),Z3610,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1512,(R u57 Z2083 57)⟩,⟨⟨Z510,Z2886,Z510,Z510⟩,⟨(R u70 Z1086 70),Z3782,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1632,(R Z2271 u106 106)⟩,⟨⟨(R u6 Z648 6),Z3167,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u57 Z1235 57),Z4033,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1795 u67 67),Z2415⟩,⟨⟨Z792,Z3417,Z792,Z792⟩,⟨Z1405,Z4109,Z1405,Z1405⟩,(R u70 Z1940 70),Z2613⟩⟩,⟨⟨⟨Z368,Z2783,Z368,Z368⟩,⟨Z986,Z3644,Z986,Z986⟩,Z1534,Z2188⟩,⟨⟨Z555,Z2902,Z555,Z555⟩,⟨(R u7 Z1122 7),Z3826,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1661,Z2317⟩,⟨⟨Z686,Z3302,Z686,Z686⟩,⟨(R Z1294 u58 58),Z4053,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1830,Z2464⟩,⟨⟨Z850,Z3470,Z850,Z850⟩,⟨Z1421,Z4137,Z1421,Z1421⟩,(R u7 Z1974 7),Z2676⟩⟩,⟨⟨⟨(R u42 Z428 42),Z2806,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨Z1004,Z3691,Z1004,Z1004⟩,Z1566,Z2223⟩,⟨⟨Z577,(R (R (R u57 Z2929 57) u58 58) u59 59),Z577,Z577⟩,⟨Z1158,Z3862,Z1158,Z1158⟩,Z1722,(R u42 Z2342 42)⟩,⟨⟨(R u71 Z723 71),Z3320,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1356,Z4072,Z1356,Z1356⟩,Z1852,Z2482⟩,⟨⟨Z886,Z3512,Z886,Z886⟩,⟨Z1462,Z4153,Z1462,Z1462⟩,Z2011,Z2692⟩⟩,⟨⟨⟨Z478,Z2844,Z478,Z478⟩,⟨Z1043,Z3739,Z1043,Z1043⟩,(R Z1613 u64 64),(R u42 Z2239 42)⟩,⟨⟨Z612,(R u122 Z3091 122),Z612,Z612⟩,⟨Z1198,Z4015,Z1198,Z1198⟩,Z1760,(R Z2381 u106 106)⟩,⟨⟨(R Z760 u8 8),Z3373,(R Z760 u8 8),(R Z760 u8 8)⟩,⟨Z1384,(R (R Z4089 u63 63) u127 127),Z1384,Z1384⟩,Z1895,Z2547⟩,⟨⟨Z916,Z3570,Z916,Z916⟩,Z1490,Z2049,Z2725⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446676 ok2446676)
