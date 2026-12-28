import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2398605 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3539327) (lf 286739) (lf 286739)) (lf 16040583343) (lf 53332287234073) (lf 62129856897103)) (node (node (lf 1319057) (lf 16107233392) (lf 1319057) (lf 1319057)) (lf 33539064504349) (lf 1826911) (lf 141303956054201)) (node (node (lf 10404368998033204142098) (lf 16107044904) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 127008023109831) (lf 15772442787) (lf 3195139)) (node (node (lf 55528894308389) (lf 136354072559706) (lf 55528894308389) (lf 55528894308389)) (lf 14966989007) (lf 1117020816129425608) (lf 3506497))) (node (node (node (lf 565253) (lf 13422862408) (lf 565253) (lf 565253)) (lf 1387139475112755220) (lf 14564270233) (lf 140203773485263)) (node (node (lf 10268876947) (lf 12483436602) (lf 10268876947) (lf 10268876947)) (lf 8523341879) (lf 140202833862871) (lf 9372081034554964132026)) (node (node (lf 6241624093) (lf 139650057355316) (lf 6241624093) (lf 6241624093)) (lf 128107132035269) (lf 129757943210180) (lf 3162383)) (node (node (lf 89464347826477860678582280) (lf 128658296356966) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 101553310987325458780586000) (lf 129207851638955) (lf 3277149))) (node (node (node (lf 900799099506311300) (lf 16644087928) (lf 900799099506311300) (lf 900799099506311300)) (lf 31339772715033) (lf 122610379350171) (lf 13577312604388730732592)) (node (node (lf 711652314142883974) (lf 16107315312) (lf 711652314142883974) (lf 711652314142883974)) (lf 1441184869865881632) (lf 1843297) (lf 8523735135)) (node (node (lf 12819112095) (lf 123157785346106) (lf 12819112095) (lf 12819112095)) (lf 120410282221763) (lf 62129454243941) (lf 3359007)) (node (lf 837765199746654370) (lf 14698569875) (lf 68727060930637) (lf 3457387))) (node (node (node (lf 1302673) (lf 12482723847) (lf 1302673) (lf 1302673)) (lf 34638710399003) (lf 68725987057693) (lf 1859795)) (node (node (lf 101715631349911) (lf 126454038577176) (lf 101715631349911) (lf 101715631349911)) (lf 13758931139) (lf 141302345474257) (lf 141304359002361)) (node (node (lf 6509830169) (lf 138551887888456) (lf 6509830169) (lf 6509830169)) (lf 15906480331) (lf 66528037642313) (lf 3506485)) (node (lf 129754184655018) (lf 52232641372183) (lf 139104396091597) (lf 3539321)))) (node (node (node (node (lf 1597573) (lf 1089553) (lf 1597573) (lf 1597573)) (lf 3288703017) (lf 14564384969) (lf 132507192090855)) (node (node (lf 1543675923) (lf 16912539772) (lf 1543675923) (lf 1543675923)) (lf 8389107765) (lf 53332690034719) (lf 140754200232120)) (node (node (lf 102815008776339) (lf 12080037940) (lf 102815008776339) (lf 102815008776339)) (lf 1646665) (lf 59930162274341) (lf 3416479)) (node (node (lf 30239724216359) (lf 126458870415456) (lf 30239724216359) (lf 30239724216359)) (lf 16040714443) (lf 61030211084331) (lf 3195205))) (node (node (node (lf 1105927) (lf 14630821978) (lf 1105927) (lf 1105927)) (lf 12349513876) (lf 136903761928345) (lf 8855513644349823500462)) (node (node (lf 12147957909) (lf 14362484822) (lf 12147957909) (lf 12147957909)) (lf 96114251522628260181950494) (lf 122610245099727) (lf 208915598639164)) (node (node (lf 10805813397) (lf 14630469686) (lf 10805813397) (lf 10805813397)) (lf 7969930299079227113608) (lf 128108608643271) (lf 3293455)) (node (node (lf 58827831894059) (lf 139653412798566) (lf 58827831894059) (lf 58827831894059)) (lf 132506252353737) (lf 9224444023324234301610) (lf 3440993))) (node (node (node (lf 9887797121271134814212) (lf 17046741118) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3825639449) (lf 8191345281055680184474) (lf 141303419363537)) (node (node (lf 1253401) (lf 16912621692) (lf 1253401) (lf 1253401)) (lf 15235326147) (lf 53332555800657) (lf 141304358985951)) (node (node (lf 14966579355) (lf 131953878499386) (lf 14966579355) (lf 14966579355)) (lf 129207314768067) (lf 66528037642343) (lf 3309863)) (node (lf 1053944579064422562) (lf 14161584277) (lf 110016382146554406048989228) (lf 3408241))) (node (node (node (lf 1433735) (lf 14362402902) (lf 1433735) (lf 1433735)) (lf 1414163272302936090) (lf 16980353243) (lf 991319)) (node (node (lf 101715094446217) (lf 138548666662936) (lf 101715094446217) (lf 101715094446217)) (lf 15369609413) (lf 9445746397716005191840) (lf 141304358969569)) (node (node (lf 1008894837821505680) (lf 125358687682646) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 14832738501) (lf 132506789404901) (lf 3473719)) (node (lf 4228243499) (lf 999917878962176198) (lf 9298240007368016167116) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 327685) (lf 1335443) (lf 1335443)) (lf 132503030849709) (lf 136904298930391) (lf 140203907735783)) (node (node (lf 10403111059) (lf 10201735192) (lf 10403111059) (lf 10403111059)) (lf 95509714816837451367415836) (lf 69825498701903) (lf 16980599003)) (node (node (lf 837756402579759250) (lf 119858847760436) (lf 837756402579759250) (lf 837756402579759250)) (lf 99135754527527676485877828) (lf 1603338648727093284) (lf 3547567)) (node (node (lf 88859811120685952352403462) (lf 138553498501216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8781650092566125297862) (lf 1630362445917274154) (lf 3490121))) (node (node (node (lf 581639) (lf 15301910628) (lf 581639) (lf 581639)) (lf 11437260579666835849238) (lf 52232909840411) (lf 1974385)) (node (node (lf 30238650343447) (lf 15033573472) (lf 30238650343447) (lf 30238650343447)) (lf 139650796044462) (lf 140202699612319) (lf 141304224768221)) (node (node (lf 2214846491) (lf 15704342582) (lf 2214846491) (lf 2214846491)) (lf 8560262142083443753096) (lf 127008828350631) (lf 3162391)) (node (node (lf 129204361732267) (lf 139653681234026) (lf 129204361732267) (lf 129204361732267)) (lf 1761491) (lf 62129722712165) (lf 3539297))) (node (node (node (lf 1417373) (lf 10200743943) (lf 1417373) (lf 1417373)) (lf 8120639529) (lf 9224371956382669815962) (lf 9445818464107210014928)) (node (node (lf 48930482233353) (lf 98966247473176) (lf 48930482233353) (lf 48930482233353)) (lf 15235375299) (lf 12986944728738600452128) (lf 141304358756543)) (node (node (lf 8191210140627843104918) (lf 117661166649416) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5436448837) (lf 66527500754985) (lf 3506473)) (node (lf 4094042157) (lf 14832672917) (lf 139104127639781) (lf 3506545))) (node (node (node (lf 1695919) (lf 15033491552) (lf 1695919) (lf 1695919)) (lf 137451705688218) (lf 15101305037) (lf 1040439)) (node (node (lf 7969822186296669536392) (lf 12482723880) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 113812943986883) (lf 15504023779) (lf 141304224686305)) (node (node (lf 2885984291) (lf 136353804124246) (lf 2885984291) (lf 2885984291)) (lf 6376005711) (lf 132506789404873) (lf 3522875)) (node (lf 11879702695) (lf 999917328870719638) (lf 9298226494919463764140) (lf 3506557)))) (node (node (node (node (lf 1089541) (lf 442373) (lf 1089541) (lf 1089541)) (lf 1482805) (lf 136903762043033) (lf 140203907735727)) (node (node (lf 29139004497941) (lf 12080783412) (lf 29139004497941) (lf 29139004497941)) (lf 4228341791) (lf 123710025195735) (lf 17114816699)) (node (node (lf 4093911069) (lf 128654940913716) (lf 4093911069) (lf 4093911069)) (lf 128106595147973) (lf 1062977070778040516) (lf 3195149)) (node (node (lf 31339370061861) (lf 131956697071716) (lf 31339370061861) (lf 31339370061861)) (lf 53331750395977) (lf 131407546245291) (lf 3211601))) (node (node (node (lf 1630343) (lf 15704563818) (lf 1630343) (lf 1630343)) (lf 66524279136309) (lf 1558296054712582170) (lf 13577312605488510992432)) (node (node (lf 87421443301523) (lf 15436226662) (lf 87421443301523) (lf 87421443301523)) (lf 4094107697) (lf 8265145767599913156766) (lf 140754468946140)) (node (node (lf 6375858207) (lf 17046683702) (lf 6375858207) (lf 6375858207)) (lf 58829979607107) (lf 1044962122311188646) (lf 3473689)) (node (node (lf 102816082649251) (lf 138555109113976) (lf 102816082649251) (lf 102816082649251)) (lf 14698602707) (lf 68726792478821) (lf 3539301))) (node (node (node (lf 253969) (lf 12080021511) (lf 253969) (lf 253969)) (lf 12416614552) (lf 53332555816989) (lf 9445818464106941382832)) (node (node (lf 84628054252200188107210760) (lf 117657945423896) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 55530236715075) (lf 141302345490653) (lf 1153061709118554302)) (node (node (lf 6509830175) (lf 126457259802696) (lf 6509830175) (lf 6509830175)) (lf 100344827939109294114947140) (lf 62129454227497) (lf 3375413)) (node (lf 90673421238059478307651620) (lf 118761350267028) (lf 139104127639725) (lf 3424633))) (node (node (node (lf 270353) (lf 15436144742) (lf 270353) (lf 270353)) (lf 4094124085) (lf 139103322218653) (lf 2039929)) (node (node (lf 50031738724379) (lf 15033172008) (lf 50031738724379) (lf 50031738724379)) (lf 127007486189767) (lf 15772475619) (lf 1157564758855909600)) (node (node (lf 124256223805603) (lf 125358956118106) (lf 124256223805603) (lf 124256223805603)) (lf 6375989319) (lf 136904835899593) (lf 3375425)) (node (lf 12819226795) (lf 53332287348761) (lf 69826572574827) (lf 3408255))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1105925) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8781505959783715651750) (lf 66526963769369) (lf 62129856897071)) (node (node (lf 1450129) (lf 16643981319) (lf 1450129) (lf 1450129)) (lf 68723570860085) (lf 53332690034775) (lf 136904835801273)) (node (node (lf 120407194837147) (lf 16643981352) (lf 120407194837147) (lf 120407194837147)) (lf 7896134315035445444742) (lf 8634112179769926238370) (lf 3219847)) (node (node (lf 55528894341157) (lf 138553095848026) (lf 55528894341157) (lf 55528894341157)) (lf 16040730831) (lf 1117024664621465800) (lf 3522881))) (node (node (node (lf 1122437) (lf 14362001413) (lf 1122437) (lf 1122437)) (lf 1387141674136010772) (lf 16711884953) (lf 140203773485231)) (node (node (lf 10537312403) (lf 13422362641) (lf 10537312403) (lf 10537312403)) (lf 8523341855) (lf 123710025162911) (lf 2072701)) (node (node (lf 10805813403) (lf 12482723894) (lf 10805813403) (lf 10805813403)) (lf 128107668906181) (lf 1892455) (lf 3211535)) (node (node (lf 89464347826477860678565896) (lf 131956831289446) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 123709085573321) (lf 9224444023324234498250) (lf 3318163))) (node (node (node (lf 237585) (lf 16912449541) (lf 237585) (lf 237585)) (lf 66524279136297) (lf 121510733373595) (lf 132507192107241)) (node (node (lf 963853893275631750) (lf 16643981329) (lf 963853893275631750) (lf 963853893275631750)) (lf 5033730115) (lf 53332690051161) (lf 69826438225983)) (node (node (lf 14966595743) (lf 125356808634426) (lf 14966595743) (lf 14966595743)) (lf 129207314784459) (lf 66527500755045) (lf 3178789)) (node (lf 1053937981860438178) (lf 14564352197) (lf 68727060930605) (lf 3309933))) (node (node (node (lf 1433745) (lf 13422362631) (lf 1433745) (lf 1433745)) (lf 34638576050203) (lf 12839366271999406604316) (lf 16779067602)) (node (node (lf 101715094462601) (lf 128653061865496) (lf 101715094462601) (lf 101715094462601)) (lf 15369543875) (lf 141302345474209) (lf 141304359002353)) (node (node (lf 88521357631641) (lf 139651399532616) (lf 88521357631641) (lf 88521357631641)) (lf 14027432133) (lf 66528037642281) (lf 3522869)) (node (lf 1433647) (lf 122610110881991) (lf 139104396091565) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 1187973) (lf 1204359) (lf 1204359)) (lf 62125695672361) (lf 16711885015) (lf 140203907735787)) (node (node (lf 1812111379) (lf 17046683655) (lf 1812111379) (lf 1812111379)) (lf 8389107757) (lf 53332690001999) (lf 136904768684216)) (node (node (lf 120407194820755) (lf 102266661453876) (lf 120407194820755) (lf 120407194820755)) (lf 48933703852101) (lf 1603340847951945796) (lf 3449251)) (node (node (lf 56628003282983) (lf 128657893703776) (lf 56628003282983) (lf 56628003282983)) (lf 14966972615) (lf 61030076604459) (lf 3408201))) (node (node (node (lf 73735) (lf 15033171973) (lf 73735) (lf 73735)) (lf 1482900) (lf 9150593986187843141784) (lf 9372026984762365821102)) (node (node (lf 12147990677) (lf 14630469649) (lf 12147990677) (lf 12147990677)) (lf 140200551866543) (lf 140202699612375) (lf 1711436585126035516)) (node (node (lf 14832378013) (lf 15033172022) (lf 14832378013) (lf 14832378013)) (lf 8560226109437932765320) (lf 128108608643239) (lf 3326223)) (node (node (lf 58827831861283) (lf 131957099724906) (lf 58827831861283) (lf 58827831861283)) (lf 8265082710607389065360) (lf 9224435015574619766954) (lf 3473761))) (node (node (node (lf 1286289) (lf 1187847) (lf 1286289) (lf 1286289)) (lf 8120639541) (lf 9224371956933029675162) (lf 141303419347177)) (node (node (lf 48930482233367) (lf 17046683665) (lf 48930482233367) (lf 48930482233367)) (lf 13624729795) (lf 53332287299617) (lf 141304358985919)) (node (node (lf 12819095703) (lf 136351925076026) (lf 12819095703) (lf 12819095703)) (lf 981897982156300482) (lf 62129454243913) (lf 3408169)) (node (lf 1417261) (lf 14832836805) (lf 132507057873125) (lf 3441009))) (node (node (node (lf 1695879) (lf 14630469639) (lf 1695879) (lf 1695879)) (lf 105015911211163) (lf 14832853149) (lf 991287)) (node (node (lf 6789122479188201341064) (lf 139648178307096) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8412634141899923931268) (lf 9445746397716005126304) (lf 141304358904033)) (node (node (lf 1008894837687255184) (lf 126458199326806) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 15906480325) (lf 136904835916005) (lf 3359035)) (node (lf 4228243495) (lf 999917878962176150) (lf 9298240007368016167084) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 1089576) (lf 1597587) (lf 1597587)) (lf 97318457409680) (lf 123709622509721) (lf 132507192058063)) (node (node (lf 14161240211) (lf 327697) (lf 14161240211) (lf 14161240211)) (lf 1564735) (lf 69825364451415) (lf 16980598971)) (node (node (lf 981871590655615122) (lf 123157382692916) (lf 981871590655615122) (lf 981871590655615122)) (lf 99135754527523827993837576) (lf 128108474425541) (lf 3383707)) (node (node (lf 127005338427555) (lf 139653010145376) (lf 127005338427555) (lf 127005338427555)) (lf 1712209) (lf 1630363545428901930) (lf 3539273))) (node (node (node (lf 1122439) (lf 15435874309) (lf 1122439) (lf 1122439)) (lf 1515577) (lf 1558297154291458122) (lf 62129856946225)) (node (node (lf 47832447000599) (lf 15301640209) (lf 47832447000599) (lf 47832447000599)) (lf 139650796044446) (lf 140202699579599) (lf 141304224653533)) (node (node (lf 4228128799) (lf 16107044918) (lf 4228128799) (lf 4228128799)) (lf 1663051) (lf 131407143297191) (lf 3227927)) (node (node (lf 102815948431523) (lf 136355548954736) (lf 102815948431523) (lf 102815948431523)) (lf 1794259) (lf 68727060930667) (lf 3391845))) (node (node (node (lf 1679517) (lf 10201653272) (lf 1679517) (lf 1679517)) (lf 8120639513) (lf 1810525) (lf 9445818464107210014896)) (node (node (lf 84626873552489231146975240) (lf 10200989720) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 8338874188302428700867) (lf 12986944728738332016672) (lf 140204578824415)) (node (node (lf 1318945) (lf 119860189937736) (lf 1318945) (lf 1318945)) (lf 6241755205) (lf 57731273269289) (lf 3522857)) (node (lf 7315267629) (lf 120960776290500) (lf 130307900350669) (lf 3539313))) (node (node (node (lf 927837191354318982) (lf 15301640199) (lf 927837191354318982) (lf 927837191354318982)) (lf 1126004372998013082) (lf 16980386013) (lf 843863)) (node (node (lf 7969822190145161576584) (lf 13422362664) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 118210990497987) (lf 15772459235) (lf 141303956250849)) (node (node (lf 11476983971) (lf 138552827412566) (lf 11476983971) (lf 11476983971)) (lf 7449747535) (lf 136904835915977) (lf 3277117)) (node (lf 12819243183) (lf 1777753) (lf 9298240007367613317292) (lf 3539325)))) (node (node (node (node (lf 73733) (lf 1089590) (lf 73733) (lf 73733)) (lf 11363464596172608667668) (lf 15101272265) (lf 140203773485287)) (node (node (lf 10182728842672787832836) (lf 442385) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 8523341883) (lf 123710025195727) (lf 16846250203)) (node (node (lf 6241394717) (lf 131953475846196) (lf 6241394717) (lf 6241394717)) (lf 119311039013063) (lf 129757943210210) (lf 3244301)) (node (node (lf 89462576903014139050622984) (lf 136354743648356) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 62127843418185) (lf 130307900137643) (lf 3359067))) (node (node (node (lf 40134926082057) (lf 16107044869) (lf 40134926082057) (lf 40134926082057)) (lf 3825655849) (lf 122610379350227) (lf 111225344864161882050265136)) (node (node (lf 118207768879251) (lf 15704342545) (lf 118207768879251) (lf 118207768879251)) (lf 1441185969646010416) (lf 9371954918371161194654) (lf 139105000063196)) (node (node (lf 86441664369572614550798358) (lf 109963645616186) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12175256455500821782594) (lf 1071984270166769830) (lf 3490073)) (node (node (lf 129204361715875) (lf 139654620758136) (lf 129204361715875) (lf 129204361715875)) (lf 14430134467) (lf 59930565189677) (lf 3359083))) (node (node (node (lf 385041) (lf 12080701492) (lf 385041) (lf 385041)) (lf 16644513972) (lf 68725718605901) (lf 9445818463007429755056)) (node (node (lf 84628054252200188107194376) (lf 119856968712216) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 55530505183301) (lf 123710025179345) (lf 1153061709118423230)) (node (node (lf 2214830105) (lf 128656283091016) (lf 2214830105) (lf 2214830105)) (lf 14027432139) (lf 66527500738633) (lf 3391797)) (node (lf 11879686315) (lf 120960373522580) (lf 139104396091621) (lf 3449251))) (node (node (node (lf 401425) (lf 15704342535) (lf 401425) (lf 401425)) (lf 4094124077) (lf 16980353229) (lf 1693419987324829752)) (node (node (lf 50031738740763) (lf 15301640232) (lf 50031738740763) (lf 50031738740763)) (lf 127008023060679) (lf 15504007363) (lf 1157563659344281824)) (node (node (lf 29139809902627) (lf 126458467762266) (lf 29139809902627) (lf 29139809902627)) (lf 7449862223) (lf 136905372803273) (lf 3408193)) (node (lf 16040452267) (lf 48934106505241) (lf 62129856929871) (lf 3441023))))) (node (node (node (node (node (lf 1204357) (lf 1089543) (lf 1204357) (lf 1204357)) (lf 3288719401) (lf 66526426767385) (lf 69826438324327)) (node (node (lf 1712273) (lf 16644104312) (lf 1712273) (lf 1712273)) (lf 68723570860077) (lf 53332690034767) (lf 140754200363224)) (node (node (lf 102814874558611) (lf 16912449576) (lf 102814874558611) (lf 102814874558611)) (lf 8486430125394151096454) (lf 1876069) (lf 3227907)) (node (node (lf 88255274378863047984037892) (lf 139652607492186) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13893198023) (lf 1117024664621449416) (lf 3547567))) (node (node (node (lf 1220741) (lf 14362386518) (lf 1220741) (lf 1220741)) (lf 1507509) (lf 136904298930377) (lf 140203773452495)) (node (node (lf 12147925139) (lf 13422960712) (lf 12147925139) (lf 12147925139)) (lf 34638576148527) (lf 140202833862863) (lf 208915598770268)) (node (node (lf 10537361557) (lf 13422362678) (lf 10537361557) (lf 10537361557)) (lf 128106595131529) (lf 61029808136231) (lf 3244303)) (node (node (lf 1400875) (lf 136354877866086) (lf 1400875) (lf 1400875)) (lf 132505178595529) (lf 9224444023324234498218) (lf 3342687))) (node (node (node (lf 368657) (lf 16912523388) (lf 368657) (lf 368657)) (lf 66524279136281) (lf 122610245001371) (lf 141303419363561)) (node (node (lf 963857191877664902) (lf 16644186232) (lf 963857191877664902) (lf 963857191877664902)) (lf 13356277955) (lf 53332690051153) (lf 1720444884026638398)) (node (node (lf 10671579287) (lf 126456320278586) (lf 10671579287) (lf 10671579287)) (lf 120410416439491) (lf 57731273498697) (lf 3309861)) (node (lf 1053944579064430763) (lf 14832787653) (lf 68726792429645) (lf 3285391))) (node (node (node (lf 1695889) (lf 13422878792) (lf 1695889) (lf 1695889)) (lf 1414164371881812010) (lf 15101305051) (lf 1040505)) (node (node (lf 88520954912905) (lf 131951596797976) (lf 88520954912905) (lf 88520954912905)) (lf 13758963909) (lf 9445746397716005191888) (lf 141304359002337)) (node (node (lf 123705863954585) (lf 119861129461846) (lf 123705863954585) (lf 123705863954585)) (lf 14832771277) (lf 62129453998121) (lf 3408183)) (node (lf 7449485359) (lf 122609976631495) (lf 139104127590605) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 10200743941) (lf 1335431) (lf 1335431)) (lf 7583703085) (lf 14564384921) (lf 132507192090831)) (node (node (lf 10134659219) (lf 17046757502) (lf 10134659219) (lf 10134659219)) (lf 8389107741) (lf 69825498701911) (lf 17114833147)) (node (node (lf 120409073901723) (lf 109963242962996) (lf 120409073901723) (lf 120409073901723)) (lf 48933166948361) (lf 1603340847951945764) (lf 3482023)) (node (node (lf 56628540153895) (lf 131956428636256) (lf 56628540153895) (lf 56628540153895)) (lf 16040714439) (lf 1630363545496281162) (lf 3424585))) (node (node (node (lf 188423) (lf 15033475168) (lf 188423) (lf 188423)) (lf 34638307581975) (lf 1794139) (lf 9372026984762097385646)) (node (node (lf 6641530511650192507012) (lf 14630920282) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 140200551866527) (lf 122610245099679) (lf 1711436585126035516)) (node (node (lf 14832345237) (lf 15301640246) (lf 14832345237) (lf 14832345237)) (lf 8560262138234951729288) (lf 131407277777095) (lf 3227925)) (node (node (lf 10994736874783114616866) (lf 136355146301546) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8855378520966094717072) (lf 9224444022773874507946) (lf 3490145))) (node (node (node (lf 1417361) (lf 1105937) (lf 1417361) (lf 1417361)) (lf 31339638497305) (lf 9224371956933029609626) (lf 141303419347153)) (node (node (lf 48932092846103) (lf 17046839422) (lf 48932092846103) (lf 48932092846103)) (lf 14161600707) (lf 12986944728738600517712) (lf 141304358887647)) (node (node (lf 14966579351) (lf 138550948364346) (lf 14966579351) (lf 14966579351)) (lf 1053955576194228418) (lf 62129454243881) (lf 3424553)) (node (lf 3020251173) (lf 14832836757) (lf 132507057873101) (lf 3457393))) (node (node (node (lf 1433759) (lf 14630838362) (lf 1433759) (lf 1433759)) (lf 104466155389082) (lf 139103053766861) (lf 1040487)) (node (node (lf 7969714099905612644488) (lf 12080021544) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1630279) (lf 9445746397715736690848) (lf 141304224751857)) (node (node (lf 1335331) (lf 128657222615126) (lf 1335331) (lf 1335331)) (lf 15906611405) (lf 128108608659657) (lf 3391803)) (node (lf 7449600047) (lf 972895731106496662) (lf 8855504637150434525356) (lf 3441021)))) (node (node (node (node (lf 1597603) (lf 12080021509) (lf 1597603) (lf 1597603)) (lf 131953275027600) (lf 136903762043081) (lf 132507192058031)) (node (node (lf 945840594210685075) (lf 1187880) (lf 945840594210685075) (lf 945840594210685075)) (lf 4228341815) (lf 69825364451359) (lf 17114816747)) (node (node (lf 1286173) (lf 125356405981236) (lf 1286173) (lf 1286173)) (lf 99135754527527676485877768) (lf 130307497681093) (lf 3178761)) (node (node (lf 95668720124038) (lf 126459138850916) (lf 95668720124038) (lf 95668720124038)) (lf 53331750412361) (lf 138004750246123) (lf 3162443))) (node (node (node (lf 1237127) (lf 15436128358) (lf 1237127) (lf 1237127)) (lf 3825655861) (lf 1558297154291458074) (lf 62129856716849)) (node (node (lf 84023517438318590189256710) (lf 15302008932) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 139650795946142) (lf 140202699579551) (lf 1153060609606910172)) (node (node (lf 4228112411) (lf 16643981366) (lf 4228112411) (lf 4228112411)) (lf 58829979623499) (lf 1071984270166999238) (lf 3408153)) (node (node (lf 129204227498147) (lf 138554572243056) (lf 129204227498147) (lf 129204227498147)) (lf 1728707) (lf 62129722712141) (lf 3424613))) (node (node (node (lf 1679533) (lf 327687) (lf 1679533) (lf 1679533)) (lf 66524279021593) (lf 53332555817037) (lf 8892402629997261095088)) (node (node (lf 84628054252200188107210772) (lf 102264782405656) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1613893) (lf 12986944727638820388896) (lf 140203773386943)) (node (node (lf 2214846489) (lf 123158724870216) (lf 2214846489) (lf 2214846489)) (lf 7315497029) (lf 66528037642341) (lf 3309867)) (node (lf 4094009381) (lf 990910679371776148) (lf 130307900350637) (lf 3252619))) (node (node (node (lf 1187857) (lf 15301927012) (lf 1187857) (lf 1187857)) (lf 137451504222362) (lf 15101304989) (lf 843831)) (node (node (lf 7969822190145161560200) (lf 14362001448) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 127007083520195) (lf 15369789635) (lf 1157564759124410592)) (node (node (lf 15235080355) (lf 139652339056726) (lf 15235080355) (lf 15235080355)) (lf 6375989323) (lf 136905372803301) (lf 3277119)) (node (lf 16040468655) (lf 53332287348809) (lf 1957999) (lf 3359103)))) (node (node (node (node (lf 172037) (lf 12482723845) (lf 172037) (lf 172037)) (lf 1387141674337476644) (lf 16711950553) (lf 131407411994831)) (node (node (lf 10182836931262867980292) (lf 1187894) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4228309039) (lf 140202833862875) (lf 16846250171)) (node (node (lf 4093878293) (lf 136351522422836) (lf 4093878293) (lf 4093878293)) (lf 128107132035271) (lf 127558718603460) (lf 3260685)) (node (node (lf 89464347826477860678582308) (lf 138553766936676) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 62128917192781) (lf 131407411962059) (lf 3391835))) (node (node (node (lf 79791760533807327459983364) (lf 16107217008) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3825655833) (lf 122610379350219) (lf 13577312605488510795824)) (node (node (lf 118208171548823) (lf 15704662122) (lf 118208171548823) (lf 118208171548823)) (lf 1441185969646010400) (lf 9371954918371161129118) (lf 140754468831452)) (node (node (lf 10805829787) (lf 117660227125306) (lf 10805829787) (lf 10805829787)) (lf 120410416455883) (lf 1071983720075411622) (lf 3522841)) (node (node (lf 129205167055019) (lf 139654889193596) (lf 129205167055019) (lf 129205167055019)) (lf 14430134419) (lf 68726792478765) (lf 3391851))) (node (node (node (lf 647185) (lf 442375) (lf 647185) (lf 647185)) (lf 16644513944) (lf 68725718605853) (lf 2056419)) (node (node (lf 88520954929301) (lf 123155503644696) (lf 88520954929301) (lf 88520954929301)) (lf 11953832472922519257092) (lf 141302345490649) (lf 1153061708313116862)) (node (node (lf 53328528777241) (lf 131954818023496) (lf 53328528777241) (lf 53328528777241)) (lf 13758980293) (lf 66527500738601) (lf 3424565)) (node (lf 15906218155) (lf 120960776175764) (lf 132507057823949) (lf 3473785))) (node (node (node (lf 663569) (lf 15704580202) (lf 663569) (lf 663569)) (lf 4094124061) (lf 16980353181) (lf 141303956185305)) (node (node (lf 50031738707987) (lf 15435874344) (lf 50031738707987) (lf 50031738707987)) (lf 127007486173379) (lf 15504007331) (lf 3162371)) (node (node (lf 29140078370853) (lf 128657491050586) (lf 29140078370853) (lf 29140078370853)) (lf 14027448523) (lf 1117024664621465828) (lf 3440961)) (node (lf 12819226791) (lf 66526426882073) (lf 62129856929839) (lf 3473791))))) (node (node (node (node (node (lf 1335429) (lf 1187845) (lf 1335429) (lf 1335429)) (lf 7583703087) (lf 15101272279) (lf 61030076833871)) (node (node (lf 1204243) (lf 16912449543) (lf 1204243) (lf 1204243)) (lf 4094074925) (lf 69825498701915) (lf 140754200363192)) (node (node (lf 120409073885339) (lf 17046683688) (lf 120409073885339) (lf 120409073885339)) (lf 8486466157489704943750) (lf 57731139018789) (lf 3350935)) (node (node (lf 1368103) (lf 125359358771296) (lf 1368103) (lf 1368103)) (lf 14966972619) (lf 1925227) (lf 3178821))) (node (node (node (lf 1613957) (lf 14630469637) (lf 1613957) (lf 1613957)) (lf 12349513876) (lf 136904298930329) (lf 140203773452463)) (node (node (lf 10537345173) (lf 14362001425) (lf 10537345173) (lf 10537345173)) (lf 34638576148511) (lf 140202833862815) (lf 208915598770236)) (node (node (lf 14832345243) (lf 14362001462) (lf 14832345243) (lf 14832345243)) (lf 8560262142083443769540) (lf 131407277777123) (lf 3260687)) (node (node (lf 58827831877675) (lf 138553901154406) (lf 58827831877675) (lf 58827831877675)) (lf 132505178579145) (lf 8781713157805590528170) (lf 3408225))) (node (node (node (lf 630801) (lf 17046683653) (lf 630801) (lf 630801)) (lf 3825639465) (lf 9224371956933029675210) (lf 132507192074449)) (node (node (lf 963857191810515078) (lf 16912449553) (lf 963857191810515078) (lf 963857191810515078)) (lf 13624713411) (lf 53332689952801) (lf 141304358985967)) (node (node (lf 12819095707) (lf 128655343566906) (lf 12819095707) (lf 12819095707)) (lf 129207314800843) (lf 57731273498665) (lf 3162407)) (node (lf 1053944578930204834) (lf 14832787605) (lf 68726792429613) (lf 3375473))) (node (node (node (lf 1302663) (lf 14362001415) (lf 1302663) (lf 1302663)) (lf 1414164371881811994) (lf 14832853197) (lf 991335)) (node (node (lf 101715631349909) (lf 136349643374616) (lf 101715631349909) (lf 101715631349909)) (lf 15369576645) (lf 8302034753247350751392) (lf 141304358969585)) (node (node (lf 725166411895472272) (lf 123159664394326) (lf 725166411895472272) (lf 725166411895472272)) (lf 15906513101) (lf 66527500509225) (lf 3424567)) (node (lf 3154468903) (lf 122609976533143) (lf 139104127590573) (lf 3375485)))) (node (node (node (node (lf 1597575) (lf 10201636888) (lf 1597575) (lf 1597575)) (lf 7583703081) (lf 123709622509769) (lf 132507192090799)) (node (node (lf 10403094675) (lf 10200743953) (lf 10403094675) (lf 10403094675)) (lf 68723570810925) (lf 53332690001951) (lf 16980599019)) (node (node (lf 120409073868947) (lf 117659824472116) (lf 120409073868947) (lf 120409073868947)) (lf 48933703852041) (lf 13134568226422339960868) (lf 3514795)) (node (node (lf 88859811084653856798556166) (lf 136354475212896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 16040845519) (lf 1630363545496281130) (lf 3457353))) (node (node (node (lf 319495) (lf 15301640197) (lf 319495) (lf 319495)) (lf 4228309015) (lf 52233044189259) (lf 9372022478413690945710)) (node (node (lf 1237015) (lf 15033171985) (lf 1237015) (lf 1237015)) (lf 105015844126878) (lf 140202699612367) (lf 141304224768237)) (node (node (lf 1302559) (lf 15435874358) (lf 1302559) (lf 1302559)) (lf 8560262142083443769480) (lf 128108608413863) (lf 3277077)) (node (node (lf 102816082665643) (lf 138554169589866) (lf 102816082665643) (lf 102816082665643)) (lf 8855446076609906966672) (lf 1941613) (lf 3514795))) (node (node (node (lf 1679505) (lf 1187975) (lf 1679505) (lf 1679505)) (lf 3825541145) (lf 9224362949183415074970) (lf 141303419314353)) (node (node (lf 31338296188937) (lf 10200875032) (lf 31338296188937) (lf 31338296188937)) (lf 15235342531) (lf 12986944728738600517664) (lf 141304358887615)) (node (node (lf 14966841503) (lf 139650460008506) (lf 14966841503) (lf 14966841503)) (lf 5167996997) (lf 66527500755017) (lf 3457321)) (node (lf 7315234859) (lf 14564237461) (lf 132507057873069) (lf 3482023))) (node (node (node (lf 1695903) (lf 15033171975) (lf 1695903) (lf 1695903)) (lf 137451705688234) (lf 139103053766813) (lf 1040471)) (node (node (lf 7969822190145161576596) (lf 442408) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 56630687899719) (lf 9445746396616225063072) (lf 141304224751841)) (node (node (lf 2617548835) (lf 131955757547606) (lf 2617548835) (lf 2617548835)) (lf 8707854109071898132676) (lf 136905372803303) (lf 3440955)) (node (lf 11879702699) (lf 999917878962077846) (lf 9298240007368015970476) (lf 3473789)))) (node (node (node (node (lf 873787397950718084) (lf 12080685108) (lf 873787397950718084) (lf 873787397950718084)) (lf 131953275011216) (lf 119311441666201) (lf 140203907735759)) (node (node (lf 1220629) (lf 12080021521) (lf 1220629) (lf 1220629)) (lf 4228341807) (lf 105785658223678075989245982) (lf 17114816731)) (node (node (lf 6241361947) (lf 126455917625396) (lf 6241361947) (lf 6241361947)) (lf 99135754527527676485861384) (lf 130307766132933) (lf 3178765)) (node (node (lf 126455515504774) (lf 128658162139236) (lf 126455515504774) (lf 126455515504774)) (lf 62128917192783) (lf 131407546245323) (lf 3457357))) (node (node (node (lf 1368199) (lf 15704342533) (lf 1368199) (lf 1368199)) (lf 31339772813353) (lf 12765570287955624935450) (lf 13577312605488510992464)) (node (node (lf 84023517546408279781031942) (lf 15435874321) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1144019321196232862) (lf 9371954918371161194702) (lf 140754468946156)) (node (node (lf 6375596055) (lf 16912449590) (lf 6375596055) (lf 6375596055)) (lf 58829979639883) (lf 1071984270166999206) (lf 3424537)) (node (node (lf 129205167038635) (lf 139654083887216) (lf 129205167038635) (lf 129205167038635)) (lf 1728659) (lf 62129722712109) (lf 3457381))) (node (node (node (lf 918828892453732484) (lf 1105960) (lf 918828892453732484) (lf 918828892453732484)) (lf 136901614280857) (lf 68725987057755) (lf 9445818464107209818288)) (node (node (lf 84628054252196339615170568) (lf 109961363914776) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 42336097181763) (lf 123710025212121) (lf 1153061709118554334)) (node (node (lf 53328528793625) (lf 125357748158536) (lf 53328528793625) (lf 53328528793625)) (lf 7315628109) (lf 62129454227529) (lf 3457325)) (node (lf 7315365933) (lf 120960776290452) (lf 139104127639757) (lf 3408249))) (node (node (node (lf 139273) (lf 15435874311) (lf 139273) (lf 139273)) (lf 1126004372998013082) (lf 139103322218701) (lf 712759)) (node (node (lf 1269787) (lf 14630469672) (lf 1269787) (lf 1269787)) (lf 118211393167559) (lf 15369789603) (lf 1157564759124345056)) (node (node (lf 15235113123) (lf 123159932829786) (lf 15235113123) (lf 15235113123)) (lf 7449731147) (lf 132506789388489) (lf 3309887)) (node (lf 11745452199) (lf 66526963769431) (lf 62129856929895) (lf 3383707)))) (node (node (node (node (lf 303109) (lf 13422362629) (lf 303109) (lf 303109)) (lf 1387141674337476628) (lf 16711885001) (lf 131407411994799)) (node (node (lf 99516071190675) (lf 12482723857) (lf 99516071190675) (lf 99516071190675)) (lf 4228309023) (lf 123710025162959) (lf 16846119099)) (node (node (lf 6241361941) (lf 138550545711156) (lf 6241361941) (lf 6241361941)) (lf 128107668906183) (lf 129757741859012) (lf 3293453)) (node (node (lf 89464347826474012186542088) (lf 139653278580836) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 62128917192777) (lf 131407411962027) (lf 3440987))) (node (node (node (lf 684626317392527492) (lf 16643981317) (lf 684626317392527492) (lf 684626317392527492)) (lf 8120639543) (lf 138003676373211) (lf 13577312605488242360368)) (node (node (lf 118208171532435) (lf 16107044881) (lf 118208171532435) (lf 118208171532435)) (lf 1441185969377509408) (lf 9371954918370892693662) (lf 2089087)) (node (node (lf 10805829783) (lf 119859250413626) (lf 10805829783) (lf 10805829783)) (lf 129206509478091) (lf 1908841) (lf 3277083)) (node (lf 129205167022243) (lf 14698569923) (lf 68727060930661) (lf 3441003))) (node (node (node (lf 9961593105864873607174) (lf 1105974) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1531963) (lf 68725987057741) (lf 2056403)) (node (node (lf 101715094462613) (lf 125354526933016) (lf 101715094462613) (lf 101715094462613)) (lf 13490495683) (lf 141302345490641) (lf 1148555359906676926)) (node (node (lf 6509830173) (lf 136352864600136) (lf 6509830173) (lf 6509830173)) (lf 14832738507) (lf 57731139051561) (lf 3473717)) (node (lf 15906250925) (lf 1761367) (lf 132507057823917) (lf 3506553))) (node (node (node (lf 1187977) (lf 16107044871) (lf 1187977) (lf 1187977)) (lf 8389107771) (lf 9298167940976811278492) (lf 141303956185273)) (node (node (lf 10404224882845128286226) (lf 15704342568) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 127008023044291) (lf 15772442819) (lf 3187075)) (node (node (lf 55528357437477) (lf 131956025983066) (lf 55528357437477) (lf 55528357437477)) (lf 14027448519) (lf 1080992019110461640) (lf 3473729)) (node (lf 16040452263) (lf 66526963769417) (lf 69826572574823) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p2398605 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23244608ad3119a2ba4578c6ed15db19944624aeb869a1142574c5af117a16e446483cd0d792b4e34686e30d6d1e0e34686b48e231c443c145078a0e2b4a573c4231121141e56d88c50a0e1c24573889904ae224444e889504661cd457588a901662ba45764aef8d321b62576c3f301ae035401d8161114a10944584aeb8a0e1c2456d88c515ce226412b8891112a08cc39a83f30822105445888a502c200ec06d8ae9812e08aa573c181112927364e687b495cb0e7c31b4ae3883a22c2570c39f0c8108fe11f889c95bf157444a4adb8cd62272548ca911121141e28388c50cd22b6a56ec2db0a152b6e454840d15a6141c12e4ad98a16278622989e095af16bc35d4ad58b721a9a569c8950302089444c4507912a060444c87b30a0e089445e86810d062ae4285855f159d2b4620588a89573021404185af0b622ae2283c507159f107c4524507881622a42828507159b2304562c66f0ce6233445c856f15892b2e23086a48a0f2254211889100761074458840b11521424283818111320fcc1cf822502c208cc44e80b3041e03643208a27944e1cda564c5b10aaa142a380c7e50e012b1e0b082c08e331c6402f49db8092276c3a34ac5810a020c027804d0c22284c2f886549587056414f82be958309e415e4a13810a020c3718a12957f1c5c0244abd880e22a255dc7090fd2274a55cc65b11812ade0d381ab086a10cc07c80fd06720cd437e4ab5945a14323cac7e30f292ace1d9844a95631ae435b847d0bc12abe1b383630a312ab630a81930a6d2a561808a949557005417f85350a7218540ca446f88de2aa4479855912ad2aa62b2855711f52a9e30a8658954b184445c4aa392c6157c4cf446f88de2662550c24d0076036a54fc40b12e911be4ae855f120111b6237846c953b19841ec4a9b900e200c313862500e52a663088534952f15c429b478f8f9e1e3a54ac6130a692a4e278851c952302a41154a8f85ce0f72546c4f114c12a2e21186889513095c3444a8784661a22542c60b13e52a0e28c86b307a5086e516821a9503108c3454a7f841e068a3bac7270f8a1dd253ec4730d7129ee279866294cb11a435d40cb819620623b5c3d10455032e065866b107d1cae11682be8e0f017c383872a81971dac0654a598506099a52bc39f09a5294e087845094a30ee4532474f82c2036a065c74f0195283e3c583168ea729ac3c6474f847a2062065c82308161d4c41180cb015e007400d874f0e1a1ce406d8161105628cc52888468e9f1a1429f83b107da0bb4010801b0e9e1e3c189881f14a6283c40c483b858a0c123a9c823019602bc00e801b0ea6211c37486e11056210c0b080db0e6e1c2c3d48a05090212ac2678457104d1d4e3a9883a94ab1a6c331483b8196007400d8a51108e1ba4373882b1076058406d87370e161df452a82be94a319c440c40cb8ed6032a50bc5dd00ad032e065883f104602bc52c8665108d1d4e1508818845f1c443a940cb81962062066c7db0e99032e4118a17045e033406580af0ce2211c52b8a50942f208c0578a1694f329dc35445e385ce14622f0c5e10bc529de4e6875c94eb12cc539c6250dad29c600f801d044129be17d853494db07f40394a6b8e161ea2534c56f0d09299e3ad877a94a7007c00d853f14a51d6e3f5875a94cb12641f5478b8f16298e3f587b28bc7178c02b473b8f5e1cea528ca59107e0fcc00f801b14661a14415853f0802207c2bd883b1022067c107874f14a20afa530c2e70a39285e33a866b0ce220cc41f88470dd220ac2008a1694af283c40f840114ad283e0c38a0e94bf1c2c3ec4a5d87620faa52dc7d90fb61df2507ca0f106606344084a598806295e519882a94ab083c4084a53833e2042528c70d0efd293e13f86a8949b1c343a74a4b88e61a3437286b89493179c02b4a478c221b62522c7d714871fac3f44a4188161a2a51fc40b0d1128f620a868494771a442254a3989420faa51bc4ad07e128d62fa8536946712841d8840707d528c61d9846508951d8e3888762945f1bbc3444a2d8f6e1d7a515c68d0d6d1fd63fb87f494531f64513c7db0f95289625583f09447115c354476b81662062389c7130ed528861738330943f1e443a84a1d8ad61a123c8c70f0f21286e2e8868f0d6d286620f8684942f207c50ac2fb076210241f64a138c221962508c6f30d09283e17d8573082a14e433083ec941b0a0c10e4a0b8152095c1134a098dd2109c3444a07814a0f5a502c3b108160faa3c3c7950fc61e1a501c51d0a360dac2ef805693eb0e344fa4a018c4e0e3403949ff837e16b24fec5b10b1d27ee30485ac93f316e42c649f78fce1eee3fb87ba93eb080403949f38dce1b5a4f8c4fd002d27be2fb898893db07ec13749eb835e09ca4f4c4f70cc5279e3d987eb0fad279615684b50dbd278e04b82208f6f1c343db49e185aa0f6a4efc47b00ad1c8e27c866288db11b402b47198e461c0e02487030e31277627f8501002d1bf600180490dfa276e3f1871693b317642eb805693af0d1c257844693ab16fc4e9c2890d4d274617d83e885e30bc4169c34505a5273e391805e939b1c2c3f649cb85920b1c2d149c9814a08aa4e3c0a907b1271605482289387094447749c1846608944dfc23f049624222a1c543133626942a089b28a87150c4ca85491331150e2a185551345) (ReplayFast.packedGroup 6 0x33c32188c50cca2334346880b009e0ec41f483eb16fa22e459e82ff05d60f6404689f10cc52df63218b7b8cce23125bcc6e30c222d6a5bbcb4111892dc6042807f109e0194197833105be0c1a321c04b019e10ac1868b7115ea2334346868516b62ddc32186b696ef2d6c588868d009a013c30d85ed0d6d2dd6578877e96e72adc2c74b6984662da25b8c04b0dc22c6257dc3f515f52dbe45e820f0b622b825b6c085010616bc2dc86550c1222f2025c30d010a10ac040804b009e11fc2768b6b95b623143748b1896d31c5c15d4b5f948a19ea067c42b0096013c0678b5f08fd2d9e3f587e916092d962798b638d3a198a5b0c56b0a6d2d7e58c830d010a020427686e9162d2d76202867a96b315e45094b0585121aa22a4c08500fe14fc2a48b05065d033e0678b1694430a8444e4a13810a01fc51047d98fb61f64128867a819f033c1868a130ad622e45ac8b5516b71a3436b4b598dc22d5633688cc95e31f3c3e64a1388561a1437086b3119a2d3c11cc4f10a35033e215806300ca2bc45aa80cf118a08e45098b530c5a2d5e2b5851a96a71a3c37086b69427018c032862b0c521b8450e423980c6019435985d1143a18a2067caf116aa23042fa842b115a0c34042808100fe018c032845316a616bc35985d109da18ac31488b1019e08e4452856d066108e650983ff073e18dc3e587cd0fb61f3c3ec87ab0cf61d3411c84831151033e040807f08a60b5417383d1114a284c1ff839f0c6e1f2c3e687db0f9e1e343ec87ab062e19ec26a80cf046603d44484b5580c6019427984f10c512d4e579842b061a199c45c8b530a3214b456986fe96a71a341e28662847f08fc33d4b518762198a578caf10c1618244668b4f8cda22e22bbc5770bc52d362ed808501061bb42ba865a95e3176c0428083169a15a4308865b15e223325a6c06300ca2af43174ad387620fa255ec5db15a510ae2158abd085619a420e88c49697184430d88c1117a141c2ab8b2e969309e410f47258e4a017a5a3c5690a311c5e10788948857012c027847f0e2e10aa3d7c669118910ae21587af11892d0e18a803b11291ebe2058b3e8857199446688911162114c5a188c10f5e10ac5a2c4090dfd1ebe1f987d90f5e1f6c45487a9081222941cf816109a92d0e33288cd0d1a0c3437186d70c222d0633388b8885719e41f988a50856284c11c867a95db2bb44664a6b82c2133c535867a847308e444e4a138a7e153c2b088b91426230259fc8a90f5f19dc44e47ad8f5e1eb24eec89d009e012c4ee847f0dd22ce259ec3b113a12cee2d986a493bb1a641d98663113a1a644ee4b398cd623124eec3b3061a213c4058b3913ba043c22885a104e92ce61d9830d00ca013c59a8b378026043c5754b3593e219d445c4b3386522292598c26f0b3e198a597c5b10a192c6e040807f04ae108c58d4b2d8b7e22d2595c5af0a352ca614186a8964f0ed43314b258766198a186c89d061a2c8e33b88a8964322f43058656963f1aa40c08b1d8fe61d8c10e4239810201fc1198239048a2264448840d163702a407a430d861a2c6657a88cc962b133c3548acf94861e9a186c453009e012c25084ab08fe2c5444e866b0cea231445c830d11291ece28086628e9b0e7c1ff84cc8e1b032412c470b8b5e1ada186c6e108161a1446084a111621204581856b06191c2604b8b0e861b22941cf88b50dc21a1429f868d041e2b3c3e487cb0f9a1c24385870d0f661d343d584cd041e22d445286850a7e1a241198b1911222a2444c818103460c3435b85af0a1d2b3e37086410b5e16c45674b19914a0e7c0b084010d6e13542d7870f8e1e1eb2567cacf11792c5658a8b1795b6231212ec25b0152097258ac04b009e1284255847f16271b8c20586850ade2c4645c867511392c3e16a83d895d32ba43314b0d83021432585c41915112c262b78658960f16bc2854b0585f622e2581c08500fe2c0617d8573082a0cba57fc4150d152bf60b084ce95f70e7c26647678fb61d9a57bc4f90b451c3e570870f0fa12ba600880130a052b1629f8ac493e3213c40584fb13e129ae53587d895c7083c0d04acf8d2a1ada566c2271131279e2d889e711812b2e1078638958b2be45678ac50cfa22f428388c90b7214343da870b0fda1ecc38487c90f4e0fcc211841d112222c45658ad50d4a117c22b8afb11592b1628388bd0a0a2b1428685b115992b162828ac515c61a3433e804d0a0a013c2f686b508a623043d987090f4e0fcc20f8469114a22b41cf848309992ae623486b893cf16e455c86ed119107960f288910e2f108c20688c50dff19a445441e5812e2ba44f38adb118a079420588a9083e22942ab82b995ee23020f2c8bd0a0e107445888c90a0a0fcc28687b30f6a1c2438587350f4e1f243f68ad50d4a048422f841f081622944548acd1096201c03a839f15c218dc0f281d10bf6012438b86ff0e42058415c805f01aa04dc2694afb917a212c403807515ee23041cf8ae10c6e07940e885f50bf617e402488cd0e2e1a5c37f86d70e42120402f815709a52bde2828ac493cf2ba428383f315f62bf44628af70dc6230412985550cf6279c2864af795f61a3457b4afd8d1a1b8457b4afb919a2be4454840b15d92be633788cc95ef0f3435c4a5782c2295a57ac67111392bce33288cc95d322f42d785b90b62)) (q (ReplayFast.packedGroup 6 0x205e2bc868a9027168c0ee85ac901f058412782c0901705fc28647cd89a21f3432048098a8e2c32402c4fb1555200e34f8b36802f20f400b47f7904a213a3f5c81b10991f8e42288028fab20b43fb47cf90821faa3e2c8490fc51e8e41c87d48f3b20843e7479b902e1f123cbc80f0f451e1641a879c8ee320c43cd476d90261e5a3abc8290f0901ce4058770806720243b64023804600ca014c8050051006600c87568083008c020403f804600fa01ec077005600f2007c00f00e5003600680728017002c03940179102005a427c869002d213642f80169007222400b47f790e2005a3f5c885002d1f8e44680168fab21f400b47cf90ca005a3e2c85b002d1e8e42980168f3b21e400b479b90ea005a3cbc857002d1e1643680168ee3213c00b476d909a005a034c069002d019e0338016807300e400b4037806e005a019c033002d00a601480168eaf200c00b406b80d6005a01ac035002d017e3d1805e8e371f1438d47058f8a1c12001c7d500051cce3ea87328e5b1f5439647478fc61d1a398c7e30e611d063f5879c8e7b1fac3b6413b8fee04ea394c7f70f351c9e3c287708e3b1e1439e43598f9e0d620ecc7cf03b10d663cb835883b31d5c0ec413b8e8204ea02fc72900bd1c6e393805e80931c6c02447058e3a0122001c705000527fe280869d13fd2dfe2df8b7e9557003c5554b3787822cda5f8c69d04dd2d0e20f8b4297df1a4c1374bed8d2a10aa556c4fd1559280601c8a00816b00b405a49fb89f227ea04dc01d0135027600e809c830b007c0c240b7805a02da0c7c02f031d0646017819085bb008416e43a180fa0e824ebc69b13ad00f600d803c97d71a543914be98af22bfa5d1c08517452a1634a8a84907700e441d430780720c1a181c03906050c1601c8304808300cc02049e58d3227921d5c08507550ebe04283ae875b02141d640ad804a02b2109c083042508560418214842f020c10b41678102059a01fc033007d05ae040816a93eb00e44fa40c1806a0302062c0350189030e01a80c2832f00dc0cb4195806e0652063c035018d05a6040816885d7009c1754b9786ba2e5a5d5cbad17552f9e0b0824905792f961a3844697c70d1c2d54be1868e13e430e85a287230d1c1c847c18f9e1f023edc18705da14e22cdc59b089d1d763ed875c8f7b1fac3de4bdf829209c25eec5cd0b9e015a5edc1b704dd1c86390805e97b307740e14bd789421b6a5eac11f043d1c7e02487a30e3d2f1e2d986a68f9b1f343e787aa8f1b1f6c3c683148fcb2f1c31b47758eea017a380c70100051e263f2878897a705cc1374bd188ae1a925e7c65f07d52f360df826e979712ac36f4bc98c722f1e3538bc594861f2250bc6950b4917ae2ef8a168bd317a402a85ea95d3024c5744bc38d3616925e0c55915952efe5dd8671177b19dc4ba4bbb924e2ee63378938976f248c33b893c976b19a43358926976726a4337896a9763014c02885ec8567052c0a78a0485630acc03682b093bf11f44ef447788ee11e402b4baf873e17dc2a585b30c6d2eb634b869f129d2eae4c28699127d2ea613f894697470d9c1d54a6d806e29b2589c6e716261a342058ba2974f18645d2c2ab0db12e8e1d88ab1004a009c1ec4ba18aea14825cfc3b108160f5a586c18117322c325cec88500e52e6e0a583f08e431f8c3904b99945a08725cbc2c706992e564c0841f12a52e4e34686b8972318444604b898df61b5a5b8c04b16d323143348ada95bf2b7c4624b598dc22d6a5a5c6e70d092d0e2bd8b70966716e43524ac5841e1902177c08500fe0bb41778b3293cf147445a404b95b6012c4eec67311711fa63ed878d16851ed62d7851e8e6f1a6c36b43e1837e09d20ccc41f16b1012e0cc84f900960ae634d8b248333012c45e82b913ba15ac2b78573116a225446088a508d216c4464853f15b6012c22986a50fda1fbc3f487db0f9e1fac3da87370f1a1f343d3850b0a1a0b540c0889908ca0ecc58d88b107b222441fa839f15f62b8404b803b0332035c1f0831493bb0ae456d868513ba1b9c57c49dd917a0ae406788c9118216cc025845308ca1a2c37b89dd114209fc35587e90fd61dec5b4829511390ae60258469158a2d2c56d845309e222d446488bd13ce141c20f88a505722dfe2ab8b890d492b165a584f1116a2b1456d4b4b95b62d2c2b58ac511692d2e5a58b7f0dce2c625bfc04f019e2d2c20f88a50796232445e804d08a623042f78b7f0b6614644ee88b51142141c2ab8a4f171327342864b4b819e22f4025830d009a013c5c488c10bde2dfc34b86d71192114c1e5841f0a32229445a8b3b139a2d2a5c7c7db0f692e2604280830cb218445bfc8cd0cde2b6e025846915b52cd63ed873695b72cd456d8ad111892cd60258adb118a227418688a907720fac5c48b8f16fe02ec59a8662971f19c434b88cc96ff22741dc83eb00c2202c4278065009e030404683d916fe2e3633888cc96ff0ee41f5801307d21a5c3318b7f09e60bac18c8b8b84b21a2a5c4c04b15b6231418688a907720fac0318061109e01940278b1b0182024457a88cd0d2e198c5bf84510b3a1b7c36b89dd055d2e1e18a87ed170b1f6c3c64b3d88122cf25c1c4f10cc52e06052822696ff004c0488aea96fb1a5c321c3b90cc510ae30d86d6819f11a4025c643118a1bfc025830d0856) (ReplayFast.packedGroup 6 0x353e3c887809a9b14d429c86150329352e275867d09cd352610788249a8f06042ac820f1a4a1df415d4cc3865a330c1984d458ad614726a1c387089d350667082bc9a7f050c0b44cfb880e33ea0c1c1830a1934f62ea85d300ad34ee2bd83309a730b341bf83069a6f0b141834d3583ba09d2699c289101134c6138827503f22f62697c20f0ac618fa696c1811a49344e3308d130a1534ae2ac85f91a53142c405cbc10f33298c3e443a18742202c3cc4d27851a056c1604d25971e1432691c14302cd0b761a782dc98c322c4006800b0fa90de627c8c60806300c438183789a4305140604d1f89f613f43d1437986f204e609c89ce9a3b0a24124875d0439346e006800f0069346630485369a2f0fb41c5883a9a2b0e3441d4d1385aa0f4a5a3c2e9168d344603e8077062e228a687c08d015934362df86408e4f1c9c3f94d0b8632342616282ea9a0f0ecc23283d698bf317c6334d058ab22cba681c2cb070a0c0a680c4790d712cbe0c08b2e833f00ac01788730302067a524c07d00f618fa2f2c5e5149133fe63d8181116533e609484ee861b33e40408085061a13ba67ec47319f70ec41eb4cf9810202142764cf785ce33d62b68a92995713c465546fd883611941d986fc93a3103c4e84cf38ade1a2a678c24f195133be2e186a699db093c0b082be99d70b1c674c35d05d5202e405870299cf32c41ed4c9b8ada326a672c5750ded338e56784d4953b107c2bc82e7153a1472670c7110f6129963488a6499bf0ec420483d2816b022405a4cdd881a0f5a66dc3b308d20f5a5eac68f17a9205e214881699b30e7c4794cd794ee2ca266aca77043d334e17383d899a3115c5948acf0999333e22b8b2884ab01f412a4ccd8816332e2b5868a999315cc537482d885220b2663c41513a1331614d8c3b84f230ea627c4d3189e055c38c4cc386fe0eba660c04101e932fe20f86fc996732cc2234cbd8b96146265bc459196d32ee13c8be682370fd41cf8afb0236134a65cc39b0b6a18da65bc0f9086932d6658844e996705242274cb1824a023c0564caf8e7a1dea656c27904cd309e018802b184e218a655c56d14dd2f562e886ba85030a045ea42858ba2147a0e7c2850d4e073c1324ca985363292653c35b0755329613f81610579328e44c800b001e00343cd4ca18d3629ea64fc3d7193b198428d4c9b89e2178a64cc3b107b11e8629f851a88c7118c38287a0992f00343b64c95801a1f3a649cc29013532463f887ad099d313622f8c4c991f0e542694c8d812e2e7a065c40b0846236200dc01d0036032c06b4c8b85ce148237ec2e707a505ee0bd86fc99130b8c1e94c8788a61ae2642c57114dd320e4c685f913153206279851a98ff05cc0e0419d8e96067263ac42918e931f620b82fb07d931ee03b807b034531e620a8c2298ef26642fc899698eb15e43424c7382fa0872638c429184531be20a833098db299c10f4c6b8a0206d45e14c69801e002c01b4c6780760c5a629c4f118a531960c0850e95731a4455c4c63870e2e5a630c6090a69317e3c7873898bb0e7c20084cc98b70e7c2fc863698b3102c3424c57916e21dc38c4c5594c61d6c28887090441314e2b4851a989715a46254c51881a0f4a625c4f11895313e22a8c4d87321332625c5db0a35312610782ba8323068c0d0816f0321311e107880e988b26ac1cf895a988715ac2ba8c39073e268a3b7c76f0f3e2adc1324c4185aa2a4a61fc4f30ba2146a61ec5750a3530ee1078247057530e62b5857912b130de1c68302986b13c42b585349867083c5704c318ade1a1a0ecc17f04f608240d381d8985f03f437e4c2d8d1e276435b4c2b8d1e1ae2614c72d0091309e1cf8314984b0a5449c4c238ae61a12610c07d00f2134a456c98712d2120c4bc4757915a003c005800d0ead2dce39487bb16e5307e4cf8c1d8cde25a20ecc5bb03b1306e4888483121d30664b6861b12d5305e13c88288927305c60c89770926259a60cc487091a259260bc99312ea120c4c24c15836216a2609c98f08ae2602608c38107160cba607c29504fe0aea606c1bf17e109561ce83970e3109163e7866b0fd5090e12188ef04aa234a121c2450486233a605c9310b7224b2604c99308ae2612603c5eb00ae0ba428f4c0583f607fc0bc4c03832614f2600cbdd0b452ffe01c803507d92ff60a680c497f705842684bf987160c1a5fbc98b08ae25f25fac67117e719b44974aab95562cde4d885b9133d2c360a481109557142c4cf49ef83ca22d2446c5b90a1522263388922910b142c3b8485b90b626ac2dc899891030e7c01d831490fb26a433a8938896f12dc1c784bd00da0534316852d07d912ee03684be896f12ec03784b690f301ac03384be90eb191432585a290e30ed427f866290db21b443883ff080a2372438c9550806235a436c98f11ce10044af484585ca0ca21fbc3f7108921a627d853490cb27bc4c5404180fe010242fc85f11de08f4467485f849e08ec469485b8b6616fc4cb4857925a20e448443fd91b602cc49443f787ee259c1fe88dc90a713fc2808016909f0f6409683d2909b0edc33143f787ee100c46c4849858e0b8441e4845931e25c41fc88e6908300e401b853c907b168c40985f29073060450648358a8223f2418c41f105b15cc3454829848e060410e4825852a08ec15d4821883e))) (q (q (ReplayFast.packedGroup 6 0x16e428686670f6e22e43ee87ef0cf62b541198aed159917c645a821b15bd152610d88c515e6152435185f116f622e22f8c04d009e13e427885f08a93086c46285490f5e2304510853f15a22cbc5aa88b107fe2dec45c84f909e222f445a88950b7209445af86a496f7086c5bd4b55810a020c25086eb1152195c30889dc965f086c59788c4965b0a2410f4ad18a921ebc4608a210436231456888a48f5f086c46287af114a2cb4597c6ff00c6018403284ab09421d5c22b88b0965b086c4628481165a1fc43d6874d0cd222c425088a8965b2cec45e84f3165a1a923d7c21b118a337c37f454980c6018403287af095612843ab88b1165e23045aa84090a912d5610d88c5009e37ac509c4f11681152622b82d5043623142a48b43116a144c5094b438b7e37b42854b2f8f5e1284458806100c60194255875708ae0b2416a8661009e288429f8513116a0bac204831907ae0fb404680730a0222f42dc8ded11192b462b88b408f5f1ebc4544a21810a020c32a86cd0cb51ebe10d87ae8c5f19cc568421b84362b4431788b509e22772317cb110a0a086c025804f09f227bc330841f1bd60f6a10dc04b0cc2018c0308065009e0f4c1eb82c9012e18bc4608a21116a0bac5a184f913e220c445e80a50466328c57688950ab22cbc0c0821a9687198402583d30592288445a862f11820f5c04b82d51bc6018c0308065117215045a1850100e60284052889119462d5437088c9049216fc144850b0f721d8c10f4b43944222d431788c111721504330804b07a60b546f188bd0b6217dc33688cd0dc223244468a630f922f0444a4a218cc2012c1e982c907ae019427884f7197e22e41828073011a0fb433988a88c5f198402583d31bc60214041806300ca1b9c51088b509e213cc28985150c5d28866f186f311621b9c46686ed1192198402583d305920f5c027850505d615ec3458233168627c45b68a209687013c330804b07a60b2428282eb0af61a2c1198de30de622c437388cd0dda23241eb80850106018c0268065168637c451080730a0217c4317c62f0ca92886464806300c2019405080a51122328c0b0828913a6288415ecd77057937c6330865d010a020c03080650b5e16e432a88bd0b3a1404039808f011a113c25e83ea9bdf043c2274de38d0a012c330804f1bc623042ba857b1bd60f4a590c085010616bc2dc8b209bdb1edc3f786a49bc71a1402586611bc6144c1e94de39bc6232418688b10d1208cc3428ded1132095c44a8891041e05846f78573162137be44a88b50b7e14fc452840100762b843e5822b166a025c06d4ded916a378c46486850a7e37a444a4deb85920baa6f4c5bf1bcf06042868de58f6e1fbc4e94de38096197435c4de1859236b2576c04d09e213e45b8865d009e0a2446486b90d7617b437686e315d9377e2d988bc99130ed46444ddd8d221aea6edc0a907ad376607a80f30142031a69bc32f1a6e0cc26ebc27f12452ad62af8181156a305a6c9c6951b2537562d8858c99d3272c6744dd38e220aea6e8c295104a32bc1324dcf8d3a06fc2d54dcd8556188c36f4dcb84ae00fa6e3c3b11b8d37261e084ad0216112a6e3c40b07a5371634a807103ee07f42d686df06c212ac1a54dc385f62854642853b10d202ec27e80369b83111c224869f027a048c0884c4d8d261ae256ec3a9083613922e2c5c515b9046662684cd099e0e5408c87189b7f2274006800b001e1faa6decb3d142a0534060450f8042007c2874dbb814a02ac0894d438766350c5594db991220034007800b0f2d34e61988d39065936de2fb89189b6b19dc6d74db3922e36c633a89089b5f19d44b54d1b841a1c62002c0051a35179600285e49a7b001469e4c2d800a30b2634c00518d1301e0028c0680d300140344879800a21e2600c0051801019e0028066806b001401a406b800a01aa01bc005006d2ffe0028bfe8073001401c4841800a21024efc00513bd17ae00285ea88ef001423b4bdd800a2f72558c0051561178600285e088db00142364a03800a280a02bc00500ad276600289d884e7049c1394d33846e34ca6d6c36b05d536ae21080ac9b5310840764da786ba0d2a6d2c5f50a79368e093811282730dc409c4da189f214f26cfc0ab0455367637287828d5b0a243564d9b816603526ccc57b1b2f10943424d95884a308a66bccd71419354e34e84f90c3e354a6c9c61b0db1364637186d89b1f15646964d8d8aaa19ea6c5c30507e11dd63ba82a89b1309e44044d8782b21c626c2c41d0dd21a226c1c447071e168a6c0c621095e1b7a6bfc6df0c8a1b6a6bec20f05122f226bdc2bb1af31a9c6bbca430ef50a1627982849aeb1b9c5344d7388a613926b8c6f314d135be1078d6d873e18fa639c42301d90a1e1438c729933103464c4d6b96ce1dea6b4c2010569359e0de82ab04ed2b06347872282f705f40bd481b8d261aea012c15301d9002611a82951581001e09f80c6800b00240038005004a1f3c335881a8917122c64740258012001c0028d670fee102c0124d678cee206a013c2590d11009601380251931359666a86a699df065429e428f851e33ba6b1c4691ac30ecc1ed47738e0a1dca1bbc37706770b0c19d4d5f8cbe1b5a6aec29309021b7a6adc2bf02320aea6acc6e516b5355e24e86da9aab120c57d4d53837a16926a8c6091909) (ReplayFast.packedGroup 6 0xf24454875706961aec11584831b9e23246518cd11141033e1d98bea80eb012c460807511921a34026c0cf0d75012e46085af009623142b0830d11620ffc3ec889480971c5c026804f0bde012c37088b90762227245cc04d009e1c5c2f7804b0d5e2bb2025c04b009a013c38b85ef1726047445a86430a2e316444ecaf9115101d62d9807491331a4c35b46ff945219ea321c64303ca04744f346438dfe231432188a9023a22d42b589dc90971b845c947d990961f643e546ff8c861bfa425c30d186622c238bc11d116a16bc2e887168c87190c4254891802202b2425c11d116a230440381e50a3d201e08e88b50b5e176c38b464387be2b6c3218dc71189190e29f864314be0c3445883ff047d1c5e03a88c88c872bcc38b88070b5e0f7c56d86bb061a22c41cf83ff0e2e201c3e587a90cf218c41ef8adb11921bec2e086430e9a134c588816118a22242321c53f03ca018c030806509021b5c2fa863f0c860c344588457090a122426a815f1095201e33288cd0d1a1a546ef88c88c87190c3ab47178f960c34458839f0a7e1c5c320478d8aca316a317c2831ac9165613f8d488aa30a2458e42ef85061a9a0ccc6990cc501d608e88b5112a01d429f82ef117206644628567114a2b3417d86fe8333227444a807505de22e408e88b5033222942b288c116122e32177c11d116a15442a988c50332229203ac075162d01fe1d98b6480eb047445a86a303ca01340278075081622a431788b90ad601fc17685350f1a0f0c331851b0b2a0bbc2f7478d823a22d403a862f117215ac0f2851c80ff01d431788b9081622a403f88c105df2c2457c41eb830e28d203fc895023a22d418688b10332229403f8891080200ec1cf878d03d501d608e88b5112a01d466588b905de23042ba868a85df0c34458811d116a0664452807f1122100401d804b073e07ac5c28c67062a0b541778dc7115107ae18688b1073e068e3e58ac480eb225403f8891023a22d40cc88a5046607ac2ba88c1061a22c41cf8401007601d440381a283d708cc18688b1023a22d40cc88a5112a01fc4488401007601d4403889911820e7c0d1c161041e2b143e587d10fa603345c287ad0e2206840d18c67062a135426982c1057e349c0f581d506a600c244ccb4b163101fe025806300c2019458d84231946274c14482470fda1d7444c807e8be32aec3e4411d80c601840328af5119a04744488b170be22a4437388c11636328c5908ae70fd92c86032806300c204744488b171636328c57a88cd15221b8446485f113a52b9e6c788949523019403180611522328c59c88c90be22c5c025811d11222b9c344807f0466025c1448d6495cf2c5c08e8ae68f072bc456245f1962e012c57a88cd0b5e17c459087828be32c5c57a88cd0dc21b9c2f888c88ee709fc56f8d771a910a4611b818117323192040c773052101fe040807f00c20f5c5b780ec972310841eb4a91823a2a42512c3b914492dc63f686a696df0edc1d880c696db28a46c64b3995ea23340678b9296432bd446685bf16422302588c30d1162018c030806508ae346a581c69515d90476588811d16062292591c5a50fd305cc0ca41ed8d2e2c9208ec7e916462ce44608895061a22c40b0839f080201d4403824f0076083c6f181a10ea22934066873b0f221dfc3e580db18ce0c544078ced0c8218fc08e82db03ae07b40184b5385161a9a59ccaf5119a2c2458b4b2395ea23342ad8557118a2304584c6e716111fa657a88cd03ca061c58188a50fd214fc2ab8b910a6d1fa644e818703ca2c8c29b87e90ade2ce23f4c18703ca2c8c29b8b030a0a161446087e90f962c0c452889516de2dc457a88cd0b5e2db45a988c896e3225418688b1186622925b7c30d11622dbc46047e9861a22c458188a5073e061c0f28b230a7a0bb420087e896472bd4466889d047a2c0c4528b71061a22c42fa86110c36230445e839f0b6218dc3e58b2311291e0e3c188c896470c34458839f08022e1452f8c671bea0b544628dc716452c0e581889c9beb100c6c64b038cee19ac4548b0311892a5e3088a969be70b542854df187ba0f5c1da82ea9bdb004c0564de38abe00ec1278161041e0e7c26987a90f5603345c28af10346319c2848ae0991f108c67944918922323a68dc3b30ead2db62df88c10ade2db25bdc2cb06092dae20683ea9133025c10f80a911310c365b5830c96d310bc2c64b55821e2aca424c1e516a11ebe1718848861b1ebc186484b909601d44038b45840e346a584c085010618445844b418ad61a1a59fc3bf0cc52cbe1e0810f0d3e112a53fc5650076093c53f4aed83ca198a56fc27f0d4d2b4614582ba86e30dc41bd863694270d2422349f1841e0b02283c5850a690c1e167830484370b3c18341d383a60aea0f2c6610a0e232450980cf15a20f5c02781e51bd6086c46286670cd222e445489f1011a2852568c04f142607946f5821b168a23123d7c407167d079628388c91426033c33083db116a0f4c3d781e4959b021403f82e70655141e283821b16d1152608782748a0f013c330850707a6086c4628549142637ac33388b90cd22cf44544a138436284c4624a218cc20f5a4f7c5b90a19141e10d88c51426141a3d7c21b0f5e2312283c21b118a141c3d7c4f9168117c62df88c08a0f17c445a83f30436231445e89ef0a0e)) (q (ReplayFast.packedGroup 6 0x184429b8cab124a217444d88190ace058c24084a1096a12ac495807300c624a41ff81e31b2219ec49b87d70fbe115c52187ad099e1a94354815903ae04620b1c56717322ed42788569152a199433589390c2214dc655892516f224dc0b180630dbe2f2c36e869912521bac491892b04fe0ffc12941638cd619e40b18d891211058e5da86650cd624e45cc8611195613c42b4804113ca248c5bc89370ace249433c821904b6146c50185af13a618bc3f6809714be2d7446980bd02c603aa2b3cbb51732199433589390c2232ac492856711dd202e68285b1101538ce6bb8c3a9c632414440c8e9136a22044c84e2f85060bbc716c72704cd364634686191b212c0e2048b029c570f6442780ac9c53137426c83d2961f360433d850b07e62c3a713c68d0cc534ae3128d2a9c4b0bfc01c4e23914214e2710c7ad09a52916005800f0f89194630f861d0009077e32c865103be084a129c67b148a288a068c2530cce19ac5e385b3041e1fb43f98bc9019a297c38885fb0cf60b0402f80d10e9206426e9cdd30fe5387e13f85b31c3b083c5e44e1b85fe0c0400580389c33003c005800d0fed385e69080730a5219841f840b7811202da70ac27d04a92f2e34b8bca9c271bec36d41cd8806158c0e68de09c2309fc652877b1486288a707c4fd09f600d2706c6250c4e001252dc2d51685079e17b83ee839b296c33d418f9256101c5da416f82de079c0e6818e9c1708542f481e09c130ecc3a3cab3088e041c1a18056831f063c3a381849c0f0efc1e087849c0b0aec533821c9c07102c5694e018d3a2f6a6ffc68d0dca2f5a691c4ef1a4613926fec41f0af62d2a6fdc6930cc537e66828a2d1071174e2e9856b186a14dc59081730b5937de50588d89bc3083c6764c378a6e30dc29c4ddf801a018c0fc8178837706ec0064d9d88e636726e7c1a502f1372e31386d89b6f179435d4da19b3e17946d04da384ea051c0894da18cbe198428f83c50d75363e19a87189b1b1b8c5584d89844a09741154d8187622ed20e9c1d703a5359e0d9826e93a319844e84d4781422e42025c04b1b95179602585e49a7b012c69e4c2d809630b2603c04b180d30060258c00801b012c006400b8096002a007c04b001d277e02589de8bd7012c2f54477809611da5eec04b17b92ac60258ab08bc3012c2f0446d809611b2500c04b1401280e0258a0293eb012c4fa40578096015a4ecc04b13b134ce13a826f028e368a695c2f90a753486025804d0016003c00680390a75347e025846b08ce015a68dc4fd09f61f3a64ac04b001e325267ec69b0b452e7602584af09622e72668c04b13be17ba64bc66106d60db41ed4c7f841e0684066877d0b2931a627484ed06ca0eb2632c4a117ae1b5c10082af145205041f7831d09d9316e02584a10d322f5c36b82ad13ea0fa41f78c57877a0302628cca9180735dc56f4be189f613f43b64bdf809627642d24ba78096003c64b4b998cce19ac4974b93978a18da5c6c38907721144512844716f7049c4664a5d94ba2dde04680c096df053c5ef4b4f83fe065251cc41114712d36025847108ea015a5a3c467089d07062d185a90a0207e40e04b39809630ac23e8c2c96430e14165834a963b189c36f48cd828a233206ec0dd163704a40b34b198b662462588c14f16212c5e13f890a9623051c51d4b09820e09d2581c2f707d12be60378071056926fe4df891c8e8f1d1c3a14af58516083415d4af3894a2bb630b86d695cf02fc033403f809600fa56dc37d194d2b361d684e49577076c1094aa588220fa2548c35f069929b64a4894311e2251444e892294d7250c0c088f090af215c4774a35846a091c4774a2982960aba4f3c451088e049c08849dd929216fc4a148cd81220442452c04b0db6229436b48c99212234448588c5847a0a5465245458a8a15044ae40058096002c00248c1923636dc48b48bd837209ba45cc37d06b60eba45ac4b30c421b5a458c2010c5122a6025800d001e002c3f148a5829627d2450c1ff009b012c026489d8b7e34ca3abc5b11a5516ee2018756830716ec0c148958096049402b43a180fa0e82424c2471a8d201e2df8bc88f5f0b243d747d99066315a3abc25314d51c5e1238d8889170fd42454287848e0a1a2eec5dd168d196e34d8d808c871a746b3413980fa04e22b6c4fd1805153e34c8ba68a2b14046e743c98d362f82186c61b1b410b762038cfc85870b0c16e423f83ee31fa0f2c38516f5047628a8de0810b0244690408389f2347a03ac04b001a002c007878480e7012c005800f001a2102032c0a10129018e0258a6c809b0034634404b8096229408e88b5009a15e42b68b76809b012c452811d116a0794530404b823a22d40f2804b100e013461e88c480c30a24027c23504390136026804b100e0c3404280830cf2018429f804f0dea196a030c66911520c3445883ff047e1f5c5218af310920c34458804d1192018c03080650d2e1a643ab88a108ae293a027c04b100e0214041853f0a9e2a9432a404d809e012c403804c809f047445a804b169a23143468af28097013c4668073118a2d3c08e88b5009607945ab407395e6013e025811d116a01d445e8695061a22c4460839f0c860b8c1e483b1076e22a403983f5009d0f2603a8b031179013e00a830d11620794031806100ca013c1d883b3078a) (ReplayFast.packedGroup 6 0x2ed45e5892903c6217444d88190b6203443be879f0f521f2c562839d04c219ec3eb8a630a1a34140bf805f02b20a6416084cf0242020202fc39704aa017c65b81cc84c319ac0268933007a24ac1cb88ef041e094404f866512722ed45cc862701ba2f2c49481e310ba226c26484cb086a0b0409a82610ee907363bb82a881a319ac02689330b62158c5da8b8f14be142c6828df505aa24242aa88d2807b027c335804d126623bc2b180dd0cca24e45cc862703c6217444d8bb50cce12846ff86df126e1a6434a892312620944107827f053216cc5e486a701a217ec3f687ef0e42017c0668a5f15e21c543a4867b158a0644187803c83071a5436f409f8cca19ac49c8b99176a013449988ef06aa0734372892b03061a341bd892d1b02027c56c8e268aab02a464c437b925a189c49985af0b6224c427c85a51aa607dc491853d05f6156a0e6c66b06aa060c496804d126624dc2df81cc86ab19ac026893301ba199449c8b990c4e1b645778d930d1a248c498893704fe15545e341838cd62ed433289391732189c6558925009a24cc10782510ac603740c181cd0dca24ac0e9c3ff0dfe2b820e6c66b009a24cc06e866512722e643138bb50cf21bec49b84a10dbe1a64491827f0aaa2b7a0c1c9330cf2060c37d8937094216cc36f86951261060e12885630d1a1b9436f892b09020ffc33d87df0f5a1d342298ad681bb199433589391732189c0f1804d1266217444d8819176a19e414981fd055607e449180dd0da21b2c47782510ac6083c0e6892508060bb42ad84f1030624dc6ac892b073e0ffc33d87dd0fbe1f84578878f0f5a1c445628d2f06220afc6ad81d306aa2b5c0ac8abf08a61c841bd874c830719ac026893304fe060c3bd8a4315be2f1c2d785a51261156e47789330cf224b42c285370cc213e456c89310b62027c49586e5126e09fc56a85559aee060a201c53d0a7613c42c241cd85f632ac29e830d125a198456c89d1126224ac2d8809e823303e461740dd8cd60134499866512720aac49181fd05262e643138bb501ba14dc29e8119125612845ad8bed126e24c413f8bc70fe61c44477818384a2312208cc66b138619ac5cc8bb505f624941ff804d12660e7c29f8665127219ec3ee87e115e21c44477820f158a0aec2d7827f145624da06ec66b0cca24e41498b990c4e01344998bb50cba198427c84f115b21b5c498892d094216c449588ef013f1554128820f039a234c05d8c7d124a0ffc5b68ae0809b19943358939173218445da8119138203740c1855b0902128425a84b3095601344958063125207dc6c888ef126e027c6428403124a15745e8409f88ae19ac4968b9909f22b644988c0b1666379c3f389090e52027a2adc0dd0cca19ac49c8b990c22156c32e84fd0dbe16ee0fe81948ab719ac5cc866512722de449b818301ba270408c8bb50c223214492855b032a07f40fb86df0dba100c34c86eb124624ac56f855d87fe2d7a2adc66b176a199449c8b990c22156c5bc8937030603744e08119032605cc0068403060215743f68adf1246159e34c8b508abb2ed452f867b07e62b4a2adc66b11de2e64332893916f224dc0c180dd138204644968bb50c2201b44f28195124613f40b98c85124a100c6f38adf12121fb45c78a5f16ba234c0548b0e880716bc50b8c0a830719ac08c892d0aba23ba026c4b50099058e59e8a15096a12cc00240dd8cd60464496866512722e643088bb501ba14fc2ad853b05f6249206ec66b01ba2424332893902c619745cc86110ace24dc37186d915b22ed45bc84b3096a002c1558923052612ac49484a11256120404384f91262270408c892d030619ec1ff8403124a234c2b88dc2830709e4335885d113620643eb87e114be298c3ad87110ede060c10f82811976115464945679732058c27c866b01ba242408c892d18160a244e987ed0eba20a447741638cd6037448489c1023224b45cc8bb50cca24e43088c850a6e2494477853f0302058c49583ff0cf61f5c3ad821d1b020a24713893682c724b425086eb16f22fb449b8c0b1bcd0376332866b12722e643088bb502c616ec22985671256128437586dd031e28cc67d84e9029603722ddcb99176a058c332866b1272184456c853d1c4a270408c892d0b7624ac25086eb16f21b5c5f686dd126e1a64498829312462ccc13f87e70e26373c13245bb973219ac56c853d0b76281c4944ad989fa13ec3f54a078cd624b43328939176a2e6417d8e25124a13f42ad83ff0cf61f5c5218d811c4e2fac49b8c0b17a116ee332866b12722ed42dd8b988acf18442b389290b771a5c2dd8e2509fa2d422ddc53d1c1e28922b3c457126e075e3468d8c82c727043358b99176a199449c861103ae14f429d865d0a7e15c4492816309021284255892b12520ffc33d87d70e82027c22b8d8d126d027e5da83bd0cd616ec21a88d301ee027c129c0bb0129075e5da83bd138219ac08c892d1732199449c82fb124a156c0b18481094212ac1f383e3125624a41ff867b0fae1d040eb85bb086a234c07b809f0129075e2298a0682c719ac08c892d0ab627045cc866512722de449b816311a62d743eb8a6314862ed41de866b125a199449c8b99014a2fac4988c0b15b22cca0b1cbb5077a02ec5b5404d8966013208cc66b13862e645da84f10ad22a54332866b1272)))) (q (q (q (ReplayFast.packedGroup 6 0x142c1cf8774889b25d44c9896311d626dc483844d073e0fd43c5c78b18cd2c3e1d984490d960f5a201c40305612b5e18c8a988faf01bc3eb4a99858a0c0a2b1c76f0ac5100e1d9830f0d2e017c0a386cb1532120425786d50da212740318aab0806003c005811100a60bac564c32307ad100e0a386cb052607cc32b840315770b24331440381ee0b5429f806908060f5c1f9832308461a0c1148ac90cd62aec4a6899d135e24144b085b115692aee42d8abb128623c4424c28910912b2648d8915121a23b44898de311a1100e42683d715d214a419184029577216c7174aab86420d8c1d54a998d2e017c0a383b3088e2e5c03882ae94bf193c0f0424b849608d449a4a45895e111c515c3bf078201aa50bc03d142e26ea365c08f0d95285e337897094271fbc56f4a0f8d221a5c5d68a07937a2cdc22689cd15bd113655589bc861f113418787d7001a0aac34f83b3080a270a4e8c2891229270e5fa887c938319fc11245a7807a169a3f0c1e100ad113618787d7001a07e4031844d09ee05e23efc9330cee25ba3eec3e306051f5e0a781471566112434d8b96889b1134280869b0e2911360fc81fd00da113419183b300221e9402f86cb07ad1e9632e8178889b0c3c5cb806d002a004417580530222017c32e844c8f3f16cc177472190b61c844ce477794c61f243388925126224ac499878d11dd1dd62008a0e8edf00f433889348e9b06e40bc474985560ab40064721935e16c44da4715840207e42d24707920e26f44cf89a9129e26c44db820f0bee09fc40345a78b4e26ea37fc7111bc111366ef814f028e1126224865f08991b2e0928110861f0c3c33dc07100de0aba335c9ab129226644da8901126616e4148c283052118fe4c48945122e32ec470433d807a0cf44b845b787720fa22d4c32306320fa219ec03d0ce62692106c69704190c3e038869f061e350c135833d09ee15a40cb433d8d3e0c3c00a833d0af60bac1ae820d15f10c46188835512e90cf6187833d15f1169e33689a4867b1a7c6a18107076601bc00a84af041a0cf41c2837d05d60c8c19283e90b4e1bac27245a782d20f5c12e8dd9044a32c2106c4af0419158e01e89ba8ac3084c37a8656861f1a7c0388d43076609ac202830f09ee065a187c69f076610146a1810704d615fc172830e8abb15741aa899312c626c44d48aab0f322eba2aec355136d156e4d385078cea24da265c66d09910aa6154896889932624246896a892f241c4cf89a91242227449c4463936e25bc246898c880b13f433143ff86e225d21bdc9730ce6269a1b8c6731351065e0cb817886ab19b45d943118ce62eca187c05700e208540f042a9891a261a153cde1054b1c443dc42619b6a249c339892e84a324944998931125e2ebc4954243807a24d433b8970841b0ecc22341d18c7218dc35386a5073604840e8846283df0ad413841d383fa0ad20e6c1450122031a0c7c65d0ade2a6209bc5a90cba169a06ec69b077e284a05fc2a5054e273a04fc4a3093e02060068a4480bf0ecc6a18b97089d00f6335803c809b195c0f78aba807b017c01e8bb50cca24e406e804d1266027c49b808117322cf449285611b0224ac0c78a3301a202fc0a588d315b21014121867b0fae290c09b85b31262060e30d8182826f2b7c0cc8922813f02045da86651272027c02f814b146624aa040cbb5007a2e646df830100be020206ec4b3096a36fa04fc66512722ed46ff805f125502065da86650cd624e449584a1031e2b4a02fc66b007a199449c8bb51732017c0b1892480bf2ed41d8866b010224b40268933098200f43328939176a2e6433c805f060236fc25a809f126e1bec5f689310b6623bc2b08251041e074a04fc4f11c4d017e1ff8933073e1584260885d1136206433c809f1b7e04bc25a83f1015e02f40a2814b11a6090c02f81610cf617d430d87dd0fbe24c4578873b0f5a32e431f863701aa1354269820d040e16cc08f84530e0624dc51d89cf090a24a204fc4f10c4a12cc02f853d07e228a434c89e90329020633589c307fe19ac0268933073e158401e8665176a2e64334867b0fba1f7c578873b0f5a020416a82db1b02027c3a684d509020584469840d01a30fa41f58301017a001204fc39f1272114c04f8ae1041a081c229885d113620641e983db081a025c469816101aa134c09b83710e421c1c55f87a508b2125a04fc5af0b7e24dc34686ba810319ac02689330ac20ffc33d87dd0f1e1f5c5318505073e0c243328939173219e4564831112620bb427c861b0a0d017e36e86df0d1a1bea01ec66b009a24cc01e892b11de158c06e866512722e643138bb504a2083c02f86d915de364c3468923126224dc13f85b30d4e074c3f6892501a232ac496405f8cd6013449988ef041e094401e892b0ac6199449c8bb51732189c06e8bcb0cf21bec346805f126213e404085af0d66074c49282fb061a07dc6e285ad058e337a040c4f90d1a189c2d285a303ee14dc29e82fb164216141af8bd480bf199433589391732189c06e868d0dbe1204026893311de083c128803d1256158c5da8bcb1252078c42e889b1032017c4968cab124a0e7c1ff81d30cf616d42db87dd0fbe2bc43d68d2f0e9a134c2fd84591b0d017e332866b12722e6431380dd0d1a1b7c24086a3009a24cc477820f04a200f4495809f0ac6) (ReplayFast.packedGroup 6 0x210271bc5011c6b023401a40f594ca0ecc07a46518b4607ec2d541c780ea19b404040f581ea071c03f85850afa0c8c18c8651142e38c6718818294ab13e452a4e3189f20f246c984b10d9a0c345e181f700e5194627c83c907d2285425680050ca22f0c29e81b1047d03d61d980f49bdf273417746058dbe37d422345a989322b4a201c2ef122503d60e382d50a7e16141918def0b52100c302805f01ea0f5a2d4c65d0b0a0c64191857d142e16a41f684ad095210fc00283d71b0230142b64df587122e5a6f7c1c70b0a0c8c16a853f1b8a100e22984029b8b1a5c302805f07ae12c43654da98542248a0e3c3b3038d36061f6808d17fd297e28081bb178521d628081b50b551686081810b14be015a0e3c1c710ea15c42d085a69ab3111c07a844e90eb33ac2c0860909f233f22d0c1c70b420da4685807f0d3621d41e585b706792f8e14a893494bf31ac03345a180fe071c34d8d7f0962182c36c8d5910ea0c8c331850117c60b941eb80570d96297c2d0844e97c70f5c0518be30f09356603f81c70d36160443ac57109f2364c675887499731a4402f8cdb01eb052436540f18932285a003c0f51702001c0784ba98ce224da529c6711259112622484e7027a2c3a528c40714a1232667582eb06d2111a327c3cf045509761eb825d0449071e2b183b3038d14ae0c0891e838f14ac19183190b6e01fc0e3462d801604420e3c1c7067918162238ac900de2e5a295c07f0b02071e34b85710c2233ac17586d90dbe014c02a8b470c9e12c425781110022002c0e382030a56198a2ffcd590d522ccc5d443259192244a15cc2b90bfe17e44d042b9934618144d541c185920efc6c8407f83821a7c03f82a7877e2aea03fc1c10d3e2c946e2807f06d236046ef81c10d3e0b5429f8d0b05d60ecc232846b07a211a468f8325064215cc0db82a70c5a140415c844304e90ae634f8137040232e41c78a5300d50a9e14982ab055a0e440b482b90016318400288a9174e005c3b88da90b7e142c1538db89b8b37bc1d98dc49bdf01fc1b48d811bbe070417583b31a3e15cc6f789c28e6f1ab439b4def8556085434f86630a0606cc0f04ddf8aea15ec1754dcf855612bc0074dc58a2636440e047d7829e1f5a6c0cd810ac5370e1d98d918d3e198a6c3c4ab0b6e27d436b4d8183821a7c6c0851316a2090a6c0c07f07960da468585b704850e46257862107212f8e33387ce8b6f12ac2db462d8d3e1c540db8bc30b560d1c3164b29926216cc499443d8bee35f20e0c43d0d362c940e0472784fe1c9c5944b9992962ca448e430f877e1a6c0098349061d10f603f81c1087a10fc21d8a298a26198a4e5c9cb17321a924e5cb290e6f246c59d8918825b04b4115443d887a0ac22c1c2e70b051b5649e80b311a9167610086d6887b01fc68f83b30d2e1f5c15bcc15055d070636a869b00fe0adc21e81c1029e0aba15bc2b705610ae634d81b5001a14045f142b780fe1b5434d82b905be0f441928323056e272c1d9869b0e6e167468f846b08ca0ecc34d8c6b0dae19fc514814b1b0d1c9e393826494531a6c0b482af01ea070403480c50886025239bc46908ca0ecc34d86fb0e6e167610082af028e11442ce884d0f66019a4e5c07f0daa1a6c15c83210c16272c1d983d11a3e31ac6c082af1452361e0a3809500cd360630581f903e6297c32b4d59949e250a15cc36919d60bac1d9846b08a2004c15c42b780fe0da468582b7095634ba15bc6d50d3601fc6ac814f087a070415b4d5980fe0da46858d2f87720f2c1f44403807a100a36ac2b100fe11a468f836908a60b5429f86d5029e12bc5aa8c15001e002c454800d05d61dc42bd8b43002d30560fc81f303c12d56255824295d300f45ce46d58d2e0ecc03f86d500260b1c18746d587661a5c3eb807f06d20bac36a82ae861f0c3c22847d780de051c5cb84508dab01fc34b846908d611941d9807100da08045cb845102221b5c57485730ae21bea201c99b13722d0c4d9430f824e0ae60a3811080ff100c15c807f061e1f5c60a82b4861f1f5c15c8b55182a32dc201869b061e1b5425584af1b7e272c33b87f6982b0ae4201869b061e07e42a48c1499d319c44994b5587660ae4201869b061e03745aa8447006a00e4675832307de1fdc674866f0f8933a618784030d360ae45aa80dd007200d419183ef006e0c341304cb98af615cc3164c158402272c0344be580161f8601e8c948573100c3f0851305712db634d83c117ca002a3f0c7d70fc20aba564c3b3088e112c67586cb15911f86187840307661a6c10081c1139633a41a1806906460f5c0f981f90fc107061008c150381100e2018b6d0d3e2c962898b2496bf1a7c5aa8b5f088d32de005838719271a7c1e08dee985f2e7c205808d07d91e7e4a589ad137226cc3cf891c97ab16241324b7992422de41774bc9919a11225dacdaf124d2db65b682b09767099c4a547e181461f8200dc01b10192eb671889609733251c2d9894896f326c42d989b696db100c0f6c51303d9100e201869f061e017c0878b5f020e09ac3eb8b6d056a07cc03482e10fc12db61d9869f088e0aac52284ab16d736fc33b8e1896bf2e5c163806a880737742014b5d8ce2142c4964a6b9bb60f5c5bb80a51c4a0fb23baca6b12151136226866f12a225a447a897312de259c46c803b10b6)) (q (ReplayFast.packedGroup 6 0x396c27342918ade0b1c1df84470d2e0b14701831084d3108c6ed41c184d2020416382c9041a03c41df807f03820a4425784b1001e0b8c16f86971b8a19f46e5857e852307041348081058e0b2410680f1054e01b403883bf002a0b5417182df093612fc205806d0a7e15fc53587210eee0a4224dc499177d0a9e16482c5002a0b8c16f837b054d11163908c1f0a161edc3f78b790cde24f4177890e86f70e3c31542a799de15fa134c0f1054e1a4413442a780fe0204078856f054e102c33e83110d2e12bc25886d90c32003a153c0f101020efc16382c9041a07042b7857505aa14fc6e28bf5088909a637686b4841b1a6c10641c183820202108c21103c103c604080f1058e0efc22386970ac503c66ee808104d203c404082a70d2e1bd42d38a1705920b1425484ad15560dec00740f1854e1a5c07842a7854e0202222ca07129d0dee30a865703e214f2134c2e305be161212ec671126108361df8cb304d2194400741d18dce153a040c081041a0ecc07a869f04ba01fc35d81d10cca2d7a0e8c69f05aa318c6498cb303a212bc2558df90a7e1e8c3cd87e30fee0dec00b85b3088a379444244458f46005c2d9853f0ad61e1421e876c86f715bc339878483a31a7c631844f020e32cc16a853f088a07445e9826f036606e40bb8057001a0e2c1c784a9093614f428982e506f5144e174805683a3318c64982d50a7e10b43d1801900661f8c00b87c50bf216cc72a81c7110a15cc3db8a630f3a1db43f787c90f1a0742222c69f18c6395c2b78c93038d0c665ff887881030ecc07a869f00fe1aec0408bdb0e8d0206040807f01ea1a7c5e683b304ba111418c85610f0a005c3cd87e316ca1dc43f5889d0ed9111603f80f50d3e2f341d9844519261c8c0e3408180fe03d434f8bcd041a0204373860b15dd0206106857501ea15ec6758c9300d601a41d9869f19660202222c69f08890836289820d0b4e12ac19e45618962043c3218cb68a2703d4289869f07661d1c0db807f04dd144e28980f50d3e0ecc2c18c63089e041c106856100fe37bc2c0458381ea15841d9869f00fe1992289c5130ac2160c07a869f076601fc5328c63089e359c0838c0694cb1a7c332cd670cc9160e10685828ccb1a7c223844b06ba041c02b41978366065a2b0c3b301ea2d7c6318c9304890f26086827686330f2403f8e310c360c645e58302888b11141384081810219c46df420d876608345f58562841b03d434f86bb0766355c07a869f0cca15c44648ceb1966324c106824505d60154532849b0c2601c41b18560841b15c46758c93041a18442558ad715d215b403446659aae0ecc07a869f00fe017c086810f1cbe39843324e6587160e3c29e4e618d3e017c08385851bdf0b946f74e5f8c0a12ac2578ad7048a13f40068627108139460c9800c8ccb1f3c33287c49aaf0ecc07a869f14512d1e0d981788a5714ac482478b802e1db43d185f51015193e1448bc6871b06fc13b425d8ed60974728864f01ea1a7c1d9825d14521aec16a853f07ae376c052838d0ae615bc20280170eda1e743b887e30faa1e5c2df839f08021e2c442438d87660f5c0528ddb0c9e03d434f8a2900fe355c67582eb11922d1c1c68e611cbe21e2730c4a9060a02141f64e5f81ea1a7c1d9807f1caf395c331438d871a098272bc17704dd355e0558a2905ca015c1378663036606dc281464f81ea1a7c1d9825d145201fc16a841d1a0e355c052864f0ade198c202876d01061dc400b87570f89193e12e841d1a0e0294055807f1aae0ecc07a869f1452193c67588c91966126c0e38df9917a0032327c2e500ae359c0e345618ac2161212ec64f076609726f7cd6700ad299627e800d032615723a6c88d139a2b52335c671124d15763a6800c81eb299472b832301ea0b5429f8e611cbe15cc2b78ceb05d60da42ae866b16bb102c5df47778ce22d7449b89091bde248a335c3b307ae356434d86f7141e1a2411986710cd623bc49b892d1212248c6fc89308abb15cc67582eb06d215bc16a853f1ca20ecc1eb8d590d361c84507877716b912ee03884ba86f715741bd41c780d201ac03381c69cc303d472b832308ca107472f857319d60bac1b18e61177d19ae335891a941f1a6c5074291933e253c4de89b7120e248414889389cc724cc61d88ee9cc312642244e5f8646270a72ec3b31ab2017c5cb806f0d95396e1d6806f07022c3a72cc9310cea268272bc0f5064639562b589c29ca30f3c341822897932f241f5432381ea01fc34b83230ad615cc67582eb06d20ecc6ac866307ae149c7284e538dc22ae2536ca6d12150a462df82909ca319f436c432381ea01fc0f683228b6f265447e8c17122d0c8e19183b30d2e15ec6ef86e71afe33ac0298b470db212c425786190c590c8e2bf8319064616dc13047738b7e1dca727c6751259393633a8dbe9c970a544974e49841e201a6abc6970dd2355a723c6a904fe2c14485438d8b6e2f2c1c683049c8b09fc144890a9c870e2c1824b1b8b6618e2274cb1b09d13906048803496332c6448d4b7996f2253a612cc25129d28de1dc8a369b071e3c63340f581ea158a134c69b04d127c605383d684d30d1c6c141e993e223f20d6c26904ce07a40d640f583da03d2075c25b01d538fe61088ae9c7b269433a89349c770a544994e39841e23ea420c0730ada) (ReplayFast.packedGroup 6 0x370604581ac9b0f1aec1b085ec9a9f10643454ca9949e35dc6544ab3956632ce33a892295672b7c3f987110cea398a536c3b91941154e53685530a962402536c95d0a9a23ca533c257102d271633d86de91030a544694875827e059a126c24d11d51e564c987858ce224aa07ac39101ea1a441d98ab908d219f41eb8ab307a6049403f89d91cb9112653385b6878325a448788f5101625b20f6c9150b6224620e3c915178223b209ec0130782301c22840f5827a0e440e381ed1ace262462189a71966268c47e89c30d2e251429f8449134216cc07a892e88930ecc4f484f30f0904f60e389a71966268c4a289950b7e04f448b82ef0fda1d742db413d838e269c6598391027a26244e18945134626542df86970a7e23f443a8adf0bea1fcc36b86df0e2219fc1498de1138a238209ec465083a359c09e8ceb00fe0dac72d8448838f0e446c381c6864326d4107899111d222046a7880e859319b449041c78ab6393c65981c70722371420f83b3064216fc5368db315be09fc3f68b8f05920f6404b8a351ac90c864a48901123606041d982470e2e370466b413d88ca113403f83210bd2352c34d8a31027a1e526e2ccb30afd370622985af00fe0f4a6c5c36d0be5071e0e383911b0f15e44e186971a5e098218fc06700d601a457541c7838e0c7c13048138db61b5c33d88b08e0f00e40358812838f32cc29f81c70cda1c1a6bfc2b90bee26c20e3ccb30afe0ecc34d8d7f05be27243d981c69aff32cc1c8857f083e0ecc1ec80a50d361ecc43881c69acf0ecc232841d07a5355e33a892a863f1a5c1dc8391196615fc20a831f07d22704452412180160482003c0a904ae108c0034d2f881632de1dc8cb707d532ce65989c299fb0c140a58ce78026030265bc3e903ca2dea659c3910dce149c1304b7b888e2dec2284ca784fe2b2c5e286aa8f771eec3e34c9584fe2b7c14a8e2c98c3179c28f4c1f92922b2c4784c0787120d325edc67712d92ec64c5816111c502060408662972311a41bb4b8d9282248c49e8b9111a92d4e5d886ba939b27343074ac980de01b431445618d2e1b6c10086970772158418f89f5171a0012079c141029603ca55fc6a50d5209fc4ee488d8c521b7a3cacac906ed0f5636583d48e8f1a5c156844500cd177e2ef87470bd51b8e0a082ae8caf0d7c2284591956635840a386ca86ef2d4c559402194c6290c3de802086a70d1c32b41d58dc61a5c5584121801a003c3b840219666223456a85b913de00841a9812103aa09bc55f81a50f2a163c1bb8590979b004c1a64ba780de01c430b82af0db92bae316800f15d5149e1d9869709562cfc3328d7f0c3215846c384090a4d158625586970296051c2b08450972305846cd4561863e15825bcc2ab181a01a25a9c6cb1ac11836028860c967f1a5c25586d6964b02ec01a4b0f949e2502584c0a715552c1e0db854895d3043c0354abb88420f4a555c3b31721166e083859b1575204e1d783288caf204c55542538766043c12945138cae329c09b451197ba144a027c511145a013a56ec1f904e12b5e0078c6084a70284129460f87660f4a289c5010a2600343078a5e95a313fc1a4881295571a6c5554abb9612015a555cd1f1c1129ae2e68343074e0b94233836e94cb01e403d82be942f002c5d34a0f8d3609c41378107141d171e2e38b5281ab02bc06a4a0f836e015a503c20915a111361d9841b08990b2629f82d5160e0b22378c6f10d7927366b084211961271e2328adc913b06044f745838f7a290c599858313f122160528d6090f326ac4c58c450c6d21d613f8e1c90a7108442943f787e60fdc429c3b3138d0c7e1f8831f07d51ed652187b505dd1e3637a8d1f19cd1e1670386628c1b0ecc055860c8eef0a0c132415b82b61c623b6c7bd0b191d1e08386f59a3e2aca333c2ad0556002c15582ad0ccd0d161a28a448ccf01d43338c948ccb12bc576460d9a3e0f6a2c1c4530666111a178c2f100d516060058c948ac307941f84527801e00146c54513868e183467e444d88ca0f4a222c10f04e10d161a2806a85c30d1400741c184e209d40fc81c2810313d427b803480ff14fc16a808106d20704164807f0ad615cc2b78d0b079611a42328e0305c21a5c34f869b141e113422284a98cde25ca226c6f715121132170c08106d20b2403f856b0ae60ecc17040f58b2a2dd4562407f80fe0b240e084a903061a5c36f8df50a4e189458e80810a262cfc07a451386d2200c1d98451021a1f821dfc3bf001e043422844a983820204254869f01ea0b146978a1689530ecc0e0808106d22c9468583cb07d2285a24dc2891239110e09f8c68887f0a6c61240eb808203aa1c8c03d1c790b261d989c30d2e0b240e0808106d207b468589c30d2e01fc6bf84691a3e0f441d9822b05c20c8416f827108860e443318d670a050e46086810f0d2e37341c8866310ea2e9c45480751946214c3b8889d0fd507b60f689c2887706bc1374323807200d41f742e19bd6198a164cabb06450a9e25784b11b96003a0e0c08103820b2421f843b0cc50a464e689ee841b34b43f641c1810201fc07a80f1888210fc138408181020b1c16480f1041a37740e08291058e0efc2238697002a2d7c0098dc105920b1416a82e305be0b841538e030afe126c037806d0c5633ba24dc53f161e108c22642a7883a))) (q (q (ReplayFast.packedGroup 6 0x2322247c48f123534be3f78af11346154c56288fc9a273354356470987661a5c3844ae985160952559ca631486344c2298b328e1312bc310834706a6114427f8ae88a8b002c0078022825305a4094812b07ad123e14489a3126626644d582350a8a1d343848d6489170e7c3d387c90916134c26a8ae1091e395a3f2c5f70fc9297e3398926834724ac4928909125a23bc1cf85bf1a5a068a2a0c0750dce1b841d986971d8a03d474a842314161a2c6d9855b04c228147018d2f017a02ec06f8b7b05962c0c0028035155632641ae834d0c46297c22982d505ce1b7c2d78293156615044d14e959d8a03d403a86e70dc21ba41d9869704c2102c5028d2f010a2dec1dc844b08a63b5474a855a9dab13cc5304ed39aae2622763c5bf12593a5645c803f18de0b5472f85418a8223f44ca8e4f8ab22d0a2a0ce4f0a822d0a72fc9a31c9b19d44994dbf876636fa705c0a107b136fe6ac83d6996f259c59fc6771255204e33b88ee8cb724dc33b89728c5318a42b0c7ed0fe61d743888b2d064901d603a8561071a2c1c409865b1c9a397a409c69710263b1436b48138c4236fa2b0c2610d2e316425586d70816158465b452799d6149c09b462995be1ab4485452799d604742d6407587661a5c03a8071095e199436d86d70712111c2288d1f0a4e3a541358ab91c15149e03a84af0cca1a5c40940758d2e3b1c29386290dae2cfc03a45279da6149c62c4075896201d2769cec707661a5c03a84b10db6051c2288a9105a2198a03ac0750ce63862768c67712d13b3e764896a9d9b16dc4a24ecb823a01fa763cec7167e0982764c677125d3b1e34b82010db63b1625582609d871a5c2578a72943315e450c4ec18bd201fa75bc56f1d6d3afe37786849d7b24ec4a4856511e13aee74c82cb1141137634384dd0d153ae630f85ac9d6f18446904eb589f614da759c90512c226446f188e89d63005400683030c4e15b2757c25710590f2627e800d0e92189c1e44ead8556372a755c62700d20bd44344ea985562c72753cbc515890c86482832112c13a6e74d82fd02d62c7400742fd8c4a0bf429a4ea581c600fa751caad00193a861c5838f0a693a7e4db899f0aae258a4e8c6a90b7e27420fac1f503e214da26dc4db09be1a120fdc1f703f614da26bc4d709b21a1274ece3d12d13116622899c87830f044b74c7786022a92624c9b7120e2f044cf480398ee267a32bc69f021e2cbc32b880293eb3124483416b9142018c4fa853682a307f429e40c3818605ac0a84e9b806e00e429c4e238d3e111c225810d11420b2c01c42d385fa0b4a315c4fb09fa39b20ffc5390a6a07fc31548419c462102641cc8313250f2634f8537032605cc1e48d20914314e445085349d330e241c285349b7f0ab41558dbf0cea01d274bc7cb0fda2b2c59d88fe9413095c5044e9588a2043c74386629d270dfc2764e91870a0c9a747c14109d90dbe2a68aca86830d041b74e8d841e23ba745c69f15b93a260e3891a9d0f13d427b806a9177393c4ca487b846a39721a4c06f13ca0ab41a48ac885930b2448b483780a601442f94719906e21ec45d87189d0b20bc43988b30e3139ee1b685ee9cdb00e401a83f095bb2b7413a43b987720fa41f58e6d05ee39ea735c3b907d20fac0f28e6a9d0717ac28c4e81865e0cb41b183ae9cff095c6a74e7d927623c46f188d48aa7154c4d188fd0aca256273dc08515231144548844a988b26bc48f89b5101624125d8c98b176231142694e79931626ac4ad88e31bc623fa73bc9a311fa39d62d88bc09ce708d411d88ec9ce307b448d4e6f925a24c42d889329cdb0ee41f483eb059639ae04284509cd30ee41f481e5088d397666a86a8960f1a7c72e480f9aee203a2cdc59b160e380403480670569166e236881b0bae166a733c05300a217ba730c051140535b62a58d6c9cbf0e3432d834900e90a761448c46840f0a7410382be9cbb12c472dc2ad0db5395e230845f1689338e67186ac898b0a24160877b0efe290c57886ad098a18f25bcc63916ea0b02321c2ad06910e365bc810f0c850d26086838d00da12c43a38349077d2de634f8623037a2de427f83490b5939561498c0c997b13cc65e4e3d8cee24b2648c161192138c64cf85d11361196632c8ba39746194a716cc910d493876005800f001a1e7270bc367075d382614c8cac8b371a6c2cd4de38802378a703c6ef14f932e62348cb89bf31a7c2224d7f8c6235fa039c61b167e13e434a8d9314ea1b5c25a80728e2b186c34a86e90dae127427c84a50db2053c039c0630a7a01cc0fc85ad0e2a0d8459043a18a1e0e82632c40f18c9166e2cd80568ba713f42e9470780461c1a6f7c69f04e12f261dc8bc898ff08ec63f4de58d322e224e6c469139932e665c860e9983001470b4a2b902e3302178ca2b05e10efe34f83be854f1a5c1534ddd87a23972584c46b16112c1e34e8b069aff148c6bf46658d2e19921a2c697068927ae34989ea985f0edc6174a458d2e29122d4c4070b510c3e18780dc9b9f053c6e74d47876e351a6d3c3b1160533461b68cd0916b1a5445a4065876e01925efc68f17bd10fe12f843e98c313dc630460f88d2183a2a4c69f0a910e3634e838c8fbb0e2c3ee409f8942027a19dc34f0675177627885dc86ab1afc1aa42c7858e369a6e6c07900f60b026e2c601139d) (ReplayFast.packedGroup 6 0x1cdc68985f51d6a1e6a00bc3b31ace071c09083d307b2114c3078721003601d434b840504b211bc33180a509f6020c3cb8771002e00cc00c80290faa1e743fb87e3166605841fc8a430915048603a86971d520ecc202801b07e6108c34086831d862c1c55c86d70cae3a6c090800f1c322b5c70e8db90e4222a42fa8a9b0106005c019802902c2160c2ab848a838f1a5c1d98075080a006c11981c70c1e0f4c1ec872108a6025c1068a0b01421b3c1538dcf079e1f8a153c697054e1b643b8878b0f350f3e6e78d130f3508361d983d308820f6434b8075080a359c34b8259014a2b7404041c7896212bc34b83b300ea10146b384230d021a0c0d18627001602020d1cba51a41006e03a83b30d2e2e0c00d80750f1a36141d9869719d6083421183cb079e017c07b81c7088e068c343822795723b020d1c78d08de120437087210fbe15841148cb70346325473e8942838f0ecc00d8ceb0d2e01d43c6820d0796108c6c2840516be291454c81c6841b1a2434586e11d81071e34b83b300ea101467583cb1926020431382ab00d20a9c33e8868803701d400d84f11a8905462ff87ef0fe21fcc57887ad0e2232dc0a8839f0c6e13542ab816111bd054649288d7118a24ea079c6970dbe051c548845101670b2c434401b80ea1e3400d80f301660ecc0e3860f07a6213c1ec87210fbe114c23380970cb617fc3f787f315e21c4403a878d08de1a5c45e8d850766217c65b820d064a2e040a88a1700da1a5c36f81471522114400a84fb059633ba0a8c6971d622bac4f3831f0c4e2c7427d82cb02a1071e03a878d003603cc0598d8507661a5c1f981c707b6111c2c8809706661b6c36f86e10bea1c843ef865b10be3a7411383cd97b624c2113c5831baa1cd43e08a131719071e05980750f1a006c3ee806d08de1a5c45e80f31b0a0ecc2298469079a1c843ef81c70cfa1b6c36b81470bea11441998227120a26bc4ce8acb0f763752113c46f0bfe1fbc57887c1159621e44fc88fa838f196c3ef85ff044e071a50bc5f5039318dc5658cd8838f1fbc57887ed171e17a439082150392071c00a84fd0bea271618185348fbb1a5c03a88bd07660ddc23584670fb922f631289c48fbb1a5c5758627163a1b5c0fe867d0a7605ac27d83028f1b1b9c618401b81e612040598d85076611bc00d860f07a61c8422987df056f15842ff8cb70fde1fc43f98af10f5a1c443c6820f15c224942ca893a803701d407984af09623ac424080b31b0a0adc3068b81161a02040348e5300ea13ec31381e307e60ecc34b87dd0cfa372c0fe853d0596006a3eec4fb07663aec00dc44f08a6347c0e5846f0fbe217c00d85619d66267200dc5ff196e1fb43f88b35170a1eb400d8c27099e13340ac815f04a90ade03a84af09623ac424083b30d2e1f74009800b060622f455c8dcb0bd20adc2b048bd80ea189c1d986e10cfa17a429d81f703e207842b0cd1f07b6025c3ef872110be3a747598e790ac22b7c327890a8fbb1a5c04080690f4713ec33140b380ea0ecc34b8b8300ea02cc25784b10f46074475b47a381e602cc3d180750d2e0ecc2028d850fba198c5c084fb00d202023eec4b1095e1a5c3ee810f15ba002a3eec697076601d420284b101020aac6e580690dc219f427d8ebb03f607d43ee8cb507b51f762f481e11a3d020625884af090202040908db915ae285c45e8e1c8f470ecc34483d30d9f1b4407842a58a7613ec3ee40b380ea1a5c05980c38c2227ca059c0f3054a0fcc34b83b300ea10146c2846f0186198c5c084fb01062f8456c82270faa005c3ce87f70f2e1dc4107823b012e0e7c01d80b30b62190451380d681871a5c1d98075080a094c3a380510cfa031405680c308a63582079cd850766108c079884f0962010469f8dd881871b8402886971d52030c15686cf0332348427d806a81871c8434b8ea90dbe17d43128c450186003c39b80168e8f01d434b8ea907663b0c58386db0dae1d2432b8121001e285c65185f50f46202c00b40c58766004c0878747018a2cbc1e6809495670ab4061c10d01850a960798d8500ea33cc11283b307b2025c1e9845308de183c3908e2b1bf2066414982a519aa26d2152cab3132224144d7899d11d2247c6f082a51a092ace42f8d131226243c42c8815112e2344486891902c210042458ab31229344e1448d1281e7361403a83b30d2e108c5058cf30c1e0f4c1ec87210082114c04b8e5701e61b7c2fa8c4519aa1cde2378e97171e071c3e48a430e6d395e0948dd8917b378c00b41c984a607240f041c788de21e431b8639038e38e46828cd911f11f96123820c8f1b23e447a8afb11e51506482899d129a247c247c20f03020d2613c8e04841b18bc3568943041a23c2191c247119d094e1d9878c810312bc258800e80eb01d4370855b0a8201d437383b30d2e0984255840b140a380c1a487e501020ee458182f304a6001419182ab117902062a082610956281403a86e10dce0d243f2840b0dd20ecc34b8e6b1cd2282c12984530102123a66ac933175e246a247ce03140a102c1d98e571932025c06f848f0a7e353a3f2c3b30d2e0e343d987090009123e39083b3091e1f944978917175f0a2443d47e58fca2ebc14486ad046a33525d7c913122a230448689190b061f245d747e5925624944848931073e0a243f24e57858a)) (q (ReplayFast.packedGroup 6 0x252c240801b07661a5c65c8d6307e6108404b8d5911ce0ccc13c824902c2087c3af87610eb61f043d6877b0b1a134c31a82c086a7005c01e8b9d0d2e0aac1f889ed002e2e741558352880f02043e743f1802e2e74155801b07661a5c4e6844f13d6361a19dc2c30f0e0cea1eacddd04550f261e482cb17f10f262be83bf807e0caa1bec4fb09fa01a21bbc3b307a636ac6b043538df62bba1a2cd3d0a350d0e4e4806682070374223844b0686040c5ee85a0861f199c36f42fd8c420d1c4ff870885a70ecc2258cb11ac10abe4ec86ba83b704dc0ed8654848b24745d98caf17cd006e00d820d802e0e4209ec10f0cae04f4228837d0caa076c2a441c78bbe14820e2c67b0c0905e62f5815189ee146a090c00d0489042e2f585208123245c14189a6810300340dc874904dd006e1a2801b14da0d1400d809109f20ecc255818301020c3c30d86971192042c2358d1f17ba31ac4268e6c82170bf40c14091868a006c04084ab0122042c23281508217060c27c83b30d2e275c2258591028e0f2c0b5409180360d14255818301020c3c1d98697119215042328a511462101c0a583d48103186c27c84ab0d2e3aa41a989e5198101d634b807480371a5c03a83450956006c04081d5002e0ecc5be862b13920aba00dc081068a184400b81d509560ecc34b8ea913ca330418083f107d210340428b770896114c115801a81030d1425583b30d2e042c04086250c4e0484235846715d602440a3814b027a2a4451b80151c4902460908469002e0d1404884ab0d2e384a090c0810c4e042c1a284ab07661a5c223844b19d60ddc6e481450c5628dc17f80390a66301c02a81c502f1020608583450122071c25583b30d2e03cc090808111922e442204121876612ac0798091002e1a5c66082d308d20efa085c3450122071c255801707661a5c75481210216189432b862b079211a42b08625041a280442043c98d2e112c711810d0791042e25586971d52005c1d989e51bca3484234810a812312ac1d9869714a228c42d48091028a0c0417f8a01007200a43a48bca8ac31bec583454183061a5c2c881518d2e186c36b801702a1122e64a893481e701bc07944418d2e1b5c00b86fa880713ec27e8066879f19dc49b43cb8a2e01fa1dfc3b3088e01c40368b9706ed0d1600b824285fb1a5c2c842d38c4e2e2215bc6e515710abe01e895f1336240c011894b156a2472153cb751a910a964928d4911e5089e2018940803700f400d420d89f60b4c00741c7802e16120d1c91312362b84486415188d21bea090c6971d522324675812082171a5c2238b2f0065006e4af89ad133626e448180231666157c00d87ec810313ec17e407587662e0a019ce9909fa0d12011c9ad133616e44dc401b971e143401e8181123900663348e18802f01d400b801909562cf200cc07507662fac00c80750d2e00cc45e8033002e01d41d9841f19ee15cc34286e11bfa1c8400c86e910621a5c00d82df1bba2a441eb8d1f0046042c0058b1d0bd23052011c41f076615cc20280228067005c03a83b3083e33dc2b986850dc237f439080190dd220c434b84af09621b34690801b05be00cc20280688067107c1d98573106233dc390801b1bba0f5c2208032806f305c5168d048067107c1eb845319ee20c4119809517fa3abc01989b5126e253414a85408067272c3f6875d0066215c49140338cee2edc4b4890f182e23d200dc233083e0ecc1e983d908a6119c04b83af0662012c07486290cb5006600b841f00ea15cc34286e91bfa0ecc34b84050032006c7548033032a34aa019c3b30cae008e01982df004600e4740403387660f4c2338707075e0bd4193401b80321a5c1d98075080a005c20f85730d0a12bc25886d10d9a3484755810f01e2017c1e9401780ea0ecc34b801709562814701830105fe006c5f5802996f60d3454880531199006e03a84ab1c060bfc180840b07661a5c20280190cae2ffa00bc0170033033c03a401780ea0ecc34b8b8300ea0064019801700ea0ecc34b801b0f46232200dc01b002e020c00c8ceb00ea1a5c25784b1153222840408deb00be36fc02986810c5a189c014401980ea00646ba801719d6006c03a83b30d2e020c01b8ea91192048627d82fd077d00de00d80170106006434b83b300ea101467584af09622a640408c93006d020e33f8226806f1a1445086cd09f600dc29d408188ce11a46f585e900fe228200cc697076601d4202801719d6006c2118681083a1a0c1e58ec3160e324c5af81a30c4e1844040401780ea005c00c80338dce15bc30880291695006600b807507661a5c00c860f07a60f643908453012e00cc50580a108de101433184fb17c21f8c3f2879a80670ecc00c83d308ce0f64427801700ea1a5c01988bd010638ac65880131521020e1d980a50cc6101427d831e80670ecc00c83d308a6183c00b8d6709021f7c390846f056d006600b8d67003601d434b83f308461a043418ec315721c843ef80290bea189c00c845316d612c42c886da80533b0c34b86d70db212c415781fd054a05aa00cc1510cb5005e03a8697002e1b9c332856f0c222c1c0d140178d2e0ecc03a84051ace006c11981c71d52048430783d307b21c842298097002e282c050846f0e8e065433f8019136a26444b08905133a247c295839f158a31543e4401999aa) (ReplayFast.packedGroup 6 0x84014860b08d62f74635869715a2114c01982f1002e006c18f8a6b03aa00e400c80670b4200f44a58065126a0a5408840198052005c00d8021063e0bc401980050c16347c2358bdd018a31ac34b8ad1076616040058e6d003103161d2834703b500e6010860b002e1a5c17e8643018900161d9802913ae00cc34b82f10042182c081800516da03740068039144a386400b86690b010316690830e80670084014803308d6347c5ee81b1042100ce34b82f100520e3403683b308961b2c115803d07661a5c178844b01ee00a406e8021071a01b400d81d5002e252c4dc8935052a03bc6a38b090a2201a2014c0171b12008400b80cf02160314063846b0d2e00cc6ee801b05be0bc400b83b30dbe1f5c1d9867b00520832077c0ef131d031e17883b3018a1a5c2238b97038a00ce00d80c505be0bc4010801707661a5c0198df50c32185c2288657021a0482019c01b018a0b9400b802105e20c7c019846b1a3e0f440b480c7041a03ca063c02100360ecc34b81af0556001458181cd018e34d409e41af8d2e11145e580c680670bc400d80c5002e008418f83b30d2e111c5978b9700660e42062c0c5021504464c7891d129626e44738b991aee32ea085c01705e203ce1998242818b005c01080c5019f18441c840c580360cbc233846b018a042c178801700420c7c1d980cf01e60e42067c01b084200841d9869715d6044406789e681df126c12288e6818b0bc406280170042006c18f8697038d031608582f1002e006c010831f01de092c2358333018a06bc30b8ab30fc106be00b801b00420c7c17880c501de042c0ea816904b50316010801b07661a5c06281ae84b70c7c3f083a5007e0cac17c803d10be24744cd89b90046126c4d288091205092e00d86970042005c18f82f102160ecc225810d165e111c07787e1074a0e141df40ef85e2005c00d8021063e0ecc34b8421035e03bc08682ad02d2114436d83970c920c9a0d7c657021e044422840ef85e2008434b801b002e0c7c0858421035e11ac22981d5076603ba0b4c697055a1b7a077c42102d21f841258b0304b6025c06380ee849700f412541af8766111c2258b2f021a0b84088800d069a00e42a283a7108904461d28e908217005c01081d505e2006c18f83b30d2e01c4197846b035e04440098a9101ee042c15b433380361a5c20483b8841b05a4210820c8223005c00d8021063e1864038832f08ce01b41788697076606bc4f3834d08d604441cb8869072106be0d7832e849724744dc80230496344a197c2f106a50c7e2b8839085e3005c5aa42b7807a252c4dc80230915083612d80ee8173225c67f889280cb02e4032412380c605ac685853c81cb250456388d4819f10847054075849626fa010c20d019e006c1d986970042119424e841b14621bf415b84470bd201d45cb807f00de0e8c1c284e7065e048c0b380e51a0d01d6010844d003500861788017007a006c18f82e7133624744d689b300ea113c00b8075007a252c48e898f0d2e0c7c6ee802100360ecc2348a3b155603dc203431f80ea008400d801707661a5c1bb833b08d6119c2348cf501ea147427b84f5063e00f44d289ad136626e43cf85f70b661fbc3e0858d0666114404783d908120cf21bbc017007a266c48e89ad13660ddc2348075089d0e5e1c282cb15210dde010835380361a5c19d43419592051c36f433b87662aec16942f1802e36220cbc2ab087501d600b8d8900420cec03a869700360b9c1e48d1f07660bc41ec8341032e043c050845111720e1401f832885e3008419d80750d2e006c17383c91a3e03140cb8340818b006c2048421002203120cbc07100360b9c743819705e10d0600d802106761a5c17383c9002e11a403a8de51162384a19dc02100360c2400b83b30d2e10b401e89ad1366263c4cd85b1068226e41a98543134a17dc2c187c90c6e0e5c19d8453088e112c5978333020e27e43df8b8f1be60dda19dcb3b16861fbc3e0833b13f10f261d9844b165e041c1bb4353802e26e44d983b30d2e3aa46f285f50c4a1604086844b08a2114c1998b3b13ee27e21a0c01700360ecc34b8469147627342238b971606090a0d7cd1f035e0aac34b826e837319d44ca4021802e0084255801b19ee0cf20aec161047a366a0abc4f10331024604889448043005c01e89b31336008416a84af0042318c00d82df06a6005c01e869707e20f52010c353002e00f45ce81e31336263c4d989ad110620fc255848100360fdc42988e70042114c68f8469039626e459987f10f5a1334267815d02ae0952010c3530036214c01e801709560fdc4c783b30d2e22146b084410042356445c83c88043005c4d689b3134a17dc2a18d61012e006c429888511ce18344cd85b1173a230c34b842d055612c44dc85e900421f2431b839304de06bc0dc805706821f3a258c017173a0aac255897117de06940b08935047a366c39a87bd0b1d110668d866286a7005c01e899b13660d4c16a8441095f114c23489b91c9e240a220c017007a0d4c00d82df18c60fc44c7801712961a5c6ee805f01ee247400d8aab080f239c13c8be304890fc625884af0d2e324c2034353802e00f44cd891d135a26cc1a9845308d226e42208b3286a7005c01e899b123a26b44d985b1131e0d4c1f8844f8f3e11063f68b8f1a0a240a1f8c017135a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16a64ec85d7015637c22d3c1f702e62f6411580ab13b1168609685918d0208920e9c12d03ba0f1c40d86ed0dc21bbc3498bef03a608921bec8e11346262452b895883a709d40a3804b0cfe1a041d382b503a601c470b837d0cc20ed41d883b30a6e34dc6dd8dad07b90df61e983d706d622520eec3c7103604b4370869300a207745f782750b0a04341d982b51bf60df44e143c7825a1b8434984691a66277c0d9822b0b220f1c6fd84fb138504b634986b9025a11a42d0412d8d261adc35c8011025a30b4698808f0455168634986b70d7234cc0ee89de83df044c0f7459180d601a4033800a8b0b1a4c6d18bee8b07102c17d8573167a14e66088e80859b30dc16685388b0316fc5e8457d82c2100426a4561894203ba2a4c5f706dd15160058be4841b083444c45438d2a1b5a299c6b908fa30b2007c18118a900363768ab08017002c006800f16d6102c299454188e60f5a299c3b117fd149602881b717bd14461ec8369173d0eae32c83ab03bd00d605e80bb1d4600d225cc33b03ea18545d144b187ce053445044af85f62c04664838303fd12b66018c0e895713c461a8b4f0a71127627284ed089f04ac0b3444d866e181c2c6444191560014465443b891a120c49c800512510fde1d88b9f07b20ba423f43d5841e152c1cf803b02c213543d487ab019a2e145788ae3062a14946b643cb8796359a19ecd2516e10c6e2df884881e3089412b83f707920d1c2b780f10876261c4c9892b07aa1b9c5a5831b0fe20fcc24087ad0cee0cf221dc0f10876120418d89390cee110218dc3c90ade1b9c5a5861101861b7432e818f0d3219ec0b5806d03be0c6c32c83ab875601541094441889a10ec24080f1044a08cc1fb8347133e241c4ba83b102c22cf45028963015e100401d80d9093a1cd221dc0f1044a012c1fb834708761134220899f12ea0ec40b0844f0f4e12765218a4f1666253c245c49b1361113e26784d108020e4c5808962888310ec112825707ee0f241a3856f000a1b9c227844112ca25e40398b3312f911062b7834707920fdc11282570876113c30886e717a216bc3298441150a13e40398d931d4207d40a78e1888831a8c62c844112d911de34a8af6889f2d2c1f986e70fe21eb419ecc5906791136078822504ae15bc47588d908971b9c62c443b844a095c21d867711a510ee1fc83df01e20fdc1e4856f02c2133c3d38a43149e19dc49c89230dce184434c81d108762bba078c6bf01e22efa1d2c05108fd03c622682250d7e112c20f8a690096095c11983c90ade0ec45808b3d05f628546de83a50c9214ec0a68c2f00c612f4078844e889b0f243c2444b87921e142b7834707ee0894225847704ae0f2424e848b155a12ac34e844c895713f400a86bf0cc60ec461b8173095601bc18183a70a6912ae15a8bd2893b0edc226849b89f22d8a226c44d0ce20c3c4928c0b02c21004716448b8ade1afc2458d4d1c4a2efa245c67115b111de33883b30d3e198c27d840513921faa225c22504ae08cc1e4844b07661e14227c477089e222223bc3f7068e29542ff444f8fe61c4422686bf072e3292225c22504ae08cc1fb83c90f0a112c226c67111a5112e22684010896121c654893e889b32a449d444b99221a8c35486710771111635f8bbe84fb06a4132401b84fa006a220c969166625ca201cbbd127102ce05984031d322712201c4fd08060df40358d20883730244de43fd92ce25cc22b896487ef114c1e4856f07fa106c3738c590cb60fdc65b443f8cee259a21dc9f303be0ab41c081c487ef001422b83f68837114c1fe841b084324dc33889bc88372efc2298b5d0836115c67982570ade0d1c4028b9f0762371c05280ab17fe36f427e840519d62a547518421125219c44c244218d3e12b45e4441b87921e52203c66f12cd0ff637686bd1b3e17821fbc92907e319dc4b243d5961e1a9459985af131613e4304869d1aa62c8c29b43c98ade0efe379841d0d090ee66eb8936874f09d413781471ad10e5e612843f1b510e36605893686ef2cdc4de435392f2260c2dc897c869b0ff44b2434789e215bc73085dd0687367c02b433d91b22bf44b3433b83ea2a9a199c27f0d550cbe251841107d50cae15b883b00de2dda004c27900110c7e0fd87e8861f24ac2438928848b0ec41f683e9029a091217ec25b16ed07be56e81ee801331b400442f180fe183a170c4531b8d0ade20583b11a2e281212dc06f029a092e41d8e02848b2ddc06083d7002611ec175408d87620f64715808d0026281472183ec8423267c4de875d046a0a2410e8181120d083635c85d908ed082620e8ebe83cf32fc0edc6610a3907560c085590b7e349204ccaa10412026438141cd86ca198465f41c7893e079a0e2c4b9000a12fa0d8c0050b4d06be102829719d905a61c1838f09d904f61da83b70f890486144820f1ad60aea088c2191c8d042e49f82ef1221040e49182ef121103ce3488ddc81df16745eb40dd8c4e1b5a067c295046a08c2063cb751bc103160868a9080cb13c42b48534807325646b788fc8043273c6ad80208067251c14a89308053250414a892a804329945a2870304f60aea00dc27b0e0500663cc8ae0802f24b4484803711dd001600d8021000a127437589c6800b001468f80210052182c2358bdd18d61a5c56880170686006200bc0051a3e) (ReplayFast.packedGroup 6 0x1c3c20f867d08161e8c377846907660034002805f020e043c0868db719d6111c25d81c506f60e2c1aa840510d2019a387c69108d20ecc1e9805f020e36dc09687a30bf21f94476870f12291f963f287eb8ce223ba3f2c5f91016294a3d1c69115721bbc09684690766001449089930f460f4c02f8107021e36dc4cf89070032202c4b18d7f05be26a420280668f4700143488ab90dde11a41d9840b153e19cc4d484050fc61e8c03347e3876600140878b2f1a8612fc58882708fc3107c61140dd8db629cc06e87dd855a151200cc565041e16c400c8d048fb731344ef85e70d6d1f5e4ad86e311fd009604b80248b5315d45a540ef8dde11e400685a901de15fa3eac4a10dad1f3e0708c68889f1b8403941d593aa07543f6416782ce05a41c1844e8f8b059c3dfc14118d11e763bd8cc48f37246c58b88ed1c922452191c79b064623423cdc249049e23b20b3cc690256059a3cbc30506fe01bc24e478b89662bb23c3c9b511d2264432b8960850b1884311854483cb1744279868f03ca0a1468a85a2896f0fa41f6814d096e12f41c385a28dcb0ec437247858d261b843324771866e363a3b4c96f11b2259c6f188f48e8f364c215814f06ce071239bc8d508022502376c66d12711b36205824482330464656424587d20fb4122814d16ee0f62006c00d0ade1b3458989c28d9b00342b78260801b003434686ed16ba1a122c2c099139d025604a80668a1f1b640a78b5a892b15140e2861913e510b6487871711e90e3e0a786d886eb10542b982fb198e0e3c258434f882a31e42b982fb0dee1b3434583ef1c1a02f412c41a3841e18c448685650345099e2d8855915961f2c5c787c90f7a37543ab834f0ce21f1c3fa86c506ea27f4287873d148610b424a842f08622ccc2c281a904ce226c42e801b139d16162d88559159619c43e487bd13fa0694387893712461a4c1158275011e04942c2470f90161c2633889088a5b28e437484a11abe14b41f7412b98d2014c0958acc8de311cc378427b852e0a6413d8e14855f1a3c15745b58e1e195a1b7c161047a0dba010c2950ed21d9c578877d15c22b0c2da802081df1b8423c84110af203ba383c90f1836123400289208dfb1b8463a46fb8822129a372c68f14f514e629c8e8107d20fbc0378c56894b10542bc8b0105f632ac1c18e80849b129412645a98d1a36546ff8411094215843328a750b511b8e2b28d6e8c8b095c2138cca8bab1a3437086db0db22b241c781c48a2b195c0b0842f09a5129e3748684873713cc2e58c3c86df350432b424d894e151209ec13d129e14142c38685120e32042d78e310b9634f42ea89bd05060bbc3f6875d049a0f5c5a686f6849b025c053824d043d04f64a784f3187e26f4640851d1a7a04542e589b70b5e0a0c48383b3027a197c465888b108e0b9c1e189630d16159411989d30fda1fbc3f9820f1afa1d7457887110c8217d414382c113ea0e6c2e98133052e1c0c1b789a88933161c4cf8b65076604f404284991c6226f224ccb65076604f40428233093102160df84f30a320214163851489330a242d785cb136e274c3f987111caa27d204ec68b0d1215ec37b408981b2036c044809c8687191c32284ef0286139218cc415077a0faa042c65f0cc216941c485aa80d71a74042806b09f22d42042c085045507be2d285ad06c20d2a042c69d15ba06f41378085055601b4047812503de0ec42058871140a12643d9831880d7089434e86e3037e08ac1de866309fe019c71a808f04e21b942a2814f068601aa372c06f056a12cc45a868107d51b8e34e826f04ea1a5c0a380850a8a12cc31088b50d020fac1f78661070a16b21dec3bd0776019a367c6d70db2153c0a785448d970c047508e028d7b1bbc6cb469784ea09bc0a382b48cd30d7c590466594ea1994333c2ad05561512332ca750db6372c25a85448cb3264c4db8657873e15f232ac0a300cd0f8634e83e08c3f2f0c5908136864f1bac32f8af284070b7c19341bb8a8a064c0dd861f0405194e27e8193180a14da324c4fb05fe190e1f4849f096106ce0d9826c89630fb425883e88c6b15142518bcf027e139a315c0ab08ea0f5a30ac8eb0bf2238a309c545032a39922cbc4f906c22c842cb45cd8a1e20ba035c14f173501a62fc89b280cf019c03580690a89165e2cb853486b7182402980550b9a19541ad862b026e08fc31642278c2a184c2a2410b8e42272c0858457044d18b627c8d188c5713e434e8c00853b2c146bb829c8c5325e42ac88f68c1b197454a865f15a60fac05d80bd1d463892303c6111909181637584a10db917fe23986bc8bc333e4691444f889e13922efc6791b11177625a84b30a890dbe4e7860106dd175e10c86e90822009a2d3c65d0a3503be2d3868d1bfe1284077867b0b531b8c63445a78d26226468085e489c31594526878f15c61f6c18941e78af220841738a1900960cc427081e68b431a5436c459b8c660b0223cc4111d7d0f1e34786b908f230b21b3c67b0db20e3c36d434387d6105418341d39392074a096c1d30026004409686e1076611a45978c93110a166c63141dd8cee24c20e9c3c71036074c6cf85e483a707741e3881b03a616842d385a9068604b4505836b06ce00fc112867f066116a6096881b0dda1b842d485ed06d6371c1e98661076a089433f8c370621)) (q (ReplayFast.packedGroup 6 0x252475e85af18650d4613389411276273447884230312242c00689491112253c3708a1d128600644a380730c25099e49188f1084606244858267129a292c4e4426781ae27343d186711286253c3748a1c8313282c0c489cd0f4a0f244a4841d11e211cc4f386ef157230ac4a78397143a24fc4a38267128506264e687a5079210741128233124625340c4856b094e27220c4c8f11292083c26088d51246035c40e889f10c2250c4ee8559157e1fb43f787f3171e03345788711183e2b1469383730f52212c503835107421c0c01d89cf03122b8a1a8c0d706a2393a425c5f505260e5c37486dd09422eda3d4c29f02aa0afa3d2c225009608cc49189cd0e56252400680f112991cae46a894102c223c406b89cd0c62083c33b893d0b0624ec75e87370076195c3d487b1166a033438880d90e562b8a3a9c75318b91b566b38b4d0d4206d43d243fb849e2b8a06bc84b1246035c37489c881df1ecc03340d792462734425841d1ae225242298d950d0a2874344893b0a7e08cc47880ef1416235401d8a11127a1b541fd8a1307a60f7432f80970156381c06b8d23129a1ce41c989dd0f05284e16a8a13076a0bac02983631a45284e01d862b07ae348c04b839318be035a508c41d0762371c3158d23138f0d8c4e340ef939a212c20e8a1d128636546b8894908a62edc6e382d501dd2726338894e909727244a08453000a24fc22b884b129913862b28ac4878f093c01d84f118821382077c8f1121607544a686ef01de253c3ab83c7128d28060da81e10f4a07c410a49ff8aea28421d7c2e71c2e14820e6c331065a0dfc70b83af039a178a4fcc4f500cd27de2c08acf0cad27ae32b893a914b229470149e78d1a381a4ebc2b707b1273665989449397120450249c99112253a274c3ad00de0e0427447018d1a29f228cc6ef078d137e20a803f18f22c042b982fb0a72137c1d88aa4860f13ec27e8e3484fb14a418340bf8cba029c2f2851905c62722001c0030e021c9405f827c9393054405049c7875a0dfc24f8ad2938b361420581c4937f1b8434686d891cb0294331481b93220e7c4da46498ad6310c4c445d5801a1752133c5f904cd04861238120801308d4004434182920d0221ec54d087905761fc815c821304241384477877a360220bc3b310350ede1dd86488227186c23b40a5876a044a033c0a500cd041608280668213042403340a18142019a087c10f00cd024e049806682270edc033408f811e019a043c08700cd004e00981128023004408940c1802203021eac24f07a90fbe17b841707dd23360538475151d23264c18991090625ca192cd77064922f6241839f1aaa134c22b8884827b126409e48b99052239243dc87b138522a649788fd1a922512356c579122e310c69786ac914323bc61989249133177472d800a912b2f14570488593220584474487b8d2a13cc5a8826090d319dc4924853814e31ca426c2951c2121264da898d1292239471d8e1112fd210610784ac854b0a9449d46238dd21a5436d86d90c460932275c84d1081139e273868109d521162a68ac4908321c403344a9895226f239bc737127520be1d98ca0881f367c69e413d827a24820e3c40f038d20261ef84c1090620242314829926619f433a89a29037029c23583d6901300144bf480599d61ebc6d685a2801f08dc2a3800e8fef0014374897f08ae26323d1c23b0f451fd604b8a9c8fcb1a4c29942af8846028c2348cdb014e0aba309c68d09f2186c6c9871508561d1c28782ab0c2607141c389fe8fc7108c50e467d8cfa1f7a3d1c289163d19f620c83b1025a00144bf867d0ad602cc4cc89010f4626d43f186e9131a115c0cc8949157e1fb43ae8c171416246a3f1c7a3136a19f4480856b133214fc096893308322a24039891b135608dc0c0889d0f721d8c50689490ccb1a6433247a38cfa10641d880b31c4e04b233ec12d083219f4387c6e10d0919f662c8e7f123624cc4da83b1025a00144bf82350dd2263422b82890c1e21ec04b867d083224040c089990a360fdc5f58e668cfb39fc48d812d000a25fc20c84f10d161a142538999120208cc370898d030226d422b84ba817715cc63e82d30176383a307ca79043902ce059852901760fb22c8c14f04e1154661f80a2897f114c64644ab802a0bfc25544bb8aa22c121a7c57318f229bc25386e1069d111e0a7816a86eb04b41ba8e5e8877115c1e5c289160a0dee53b882886eb00f44d98573083e20c425387df0b063a9450a43718d16028c002868907963392148c9b1133e26f474f829115a90d86495843b124d0d56490837713a5031634f80c485a70dd4537425387d634fc076411d9326241c619896281e712046f140b389f613f403340ad85fe21a2051c691001a00141d98469015a2ae437780f30c1e371c6b184230cfa107c6ac86bb023a17942f380ab0146094c25d837b01660d541b88a9e823b11a41d980ad0d2203cc6b18d590d760d843078423001a0b4c658811d0f450b4e079860f0b222ae208ecd43179903ce05680f319b6107c234869107661aec08e8662815b02b4002825d136102b6056800d000a04b667489b6815b1a4455c86ef025a11a41d9800d000a1c3c2058423088e358c1698cb10976350c25f8b110fc602b43d1805104da27a40e147e388d21a443f147a396a602b2223c6911572) (ReplayFast.packedGroup 6 0x10743748c2304c10396048841d0dd21284344814101ca01bc1d181c7032205a2072c14109421bec20e86e901ca2f3c18c86db0e923192072c1410df615cc374841d0122039434484a1031615142b0865f154a0c74276819181c212720c5cac90296188a0a0c6e9083a024437d80e50942050431386250a5a110c2a241418dd2107404886fb0afe039625086190c2e191c2a284ed028204fc5e78bd68123107437487350122282410e80e509421b7436b8d5f154a141c5d38bcf079233f2072c21d01221ba420e86890466129c29f8a090e6a02640c580e5124a226c40c88ef11a600ec4f389370a1a24c40ad857f0a0e24cc291824d041e06240f187ed0fde1fcc5c780cd03b21c442e281911a4e276a286c71504c10396072867713ce25ca072c6e9083a1cd4344823304c20f2438a809901ca19dc47a884112dd0876048841d094e15cc504821d04c11136115850100cd08763748735083a128463286dd1abe2a945e7831d029612720c4c5bf15bd024622686e90e6a02640c58091043a245c4ac850d12d612845ac86d7134e1a540c48ab511f914362268ec9043b08746d845078dba19ec3e2421d83160244374841d094e113439a80990afe003413084a1150a141c09c8717043902463748701089a024437486950dae12841304091883a129c2bd86e90d1208cc29f844d0e6a02640c587210a1a02442dc450d91fa087633a88ee81231cd40c0850d0f721d8c10e8a0d0a0e02422dcc5d7123d10b64b5896d12e616e421647358d322bbc36b82ab0499175e460879a889b10742268d71077e026438a8931002e24ca226c44d11da175c376c67711e911360c5841d0dd219dc543844d077e026438a841d1ae2175c4b6803712dd175e3748d95083a35c434484a70a5a12841d88c770f9e175a226c3bf01321c5420e890f1ae212847388b59089a247a326ce330c9d062e0c5892d083a35c40dc418b8316279c4ce418b9332062c48a892d046a193404c88bb0e2a039471c84ac8c9b1934496418b925a062c326c3bf0371062e20e818b0c9a1ba44968a090cf619d44ca8d950cee1f142508968831710745048d71132a19cc0c589688c9b279c4ce86e9083a129c29f892d0c4604e432686db0dba1a642fa80990dda26646b888ba8ddb23ec71c859516ea18e2326c92d09423b422decaaf075916163748dcb049a1b6a226c91b108224221dfc6e90d320374756824c85931afc164890b0762371c16a849b0eae24621a1c915123616fc56f87f30e22246c47685951211056e496893106f6234c09c85850b7a08cc12c88ef02b624ac0b080f1125e0d0c4928dfd0dd90d0e495803b08020d0c39a87a701b202bc3368939000a24a422b8673099e272c493438d8cde249a1a1c2e114bd056e0ad88ee864f1f7436d418b883a2d2c6fe83c90de60e6451984a1174e380c1828ce7056604fc302864709d9056e1e4892f083a1bcc11988d310ba206444d86a3077e15ec492803b04c20ec40c582e10e6a19b449c8005073228cc250892901322e9c1dc80af1c060e3456f83050e9a0f643f78ce705b6025c3e081d9025e034c226815a85c3298c521850b0d4a081616a82e08317062c10281a10e961bb43518a631486142c35286a705aa114c1dc83d30d32099c0528327068602022dec585125a04e42de88ee8b0b24b42c288ef0abe151c4928831125d1616496837b04b223bc2a380f1125d0dee09c892d0b0a193412b88ef12120a241bd89d28c9b323c497854711dd16f66f38225121115f612b857c8b0b282c2bec8ef1bce2422248c95711e6379c4864253964a094a101c2f304050e861b48dea857b0af435443998dce074434c878b113104e609c8188871b380c1628796845f01fc6b34189845e039635180e503110dde2118a688547096461840e590b61a8c01e80230dce03920a2c6e70d3203741c086ce81cb216c351803d004615bc0a280e484cf1bac34c854f049a1b5a113c22700c7018c29d40e598b20392117c9950b7226820c4c3770ce20e320a2c00d0cee0e3209cc6a30cea0e3201ac2ff060200d2088c5bd0b723a12072c96d0b7225a2009c013028a0042009ce41028a004a06bc6ef1b29026606b89cd103a227c43081891216099c46a824911e20e84006894d1c8a0f244a0816102221fb43f887f3166a1eb438880e517ce081411783f3083e1354267893b0732026409c422f91e2099c46a8189121609244e683a107922504006894d1c8a035c08887f30e2203941028be70fe21eb43f68b3502c200fc117856b103a227c4308b4b129e0a8c326893b0e6e15f424883990b09193653482e71936193469d43a1939a08bc1d0894104ce062420e872b84b2332a1d0c94904ce00fc47889cd045e15ac46a80d709820dcc49d873706a3195c1e387aa845f099c46a818912160924478803f0eea248c12c8351001a08bc4a487b1074228bc395435184ce23540c4890b129a0d4468e87ec8743099c46a80d7083a107c4f5894086a3062448580d702222532117c22f04ce23544e6800d129229fc1a8893a86e715ac20f82e7065a0cc417c83ae84cf23c40c4890b01ae248c1338373129a1e8c5d787f512850dce4e6826706a31f8449186e11391099e49d89cd11e2062448589230846035c133894106a225343d18671160a250c4a787ef0ad613c45a5851b15e2))) (q (q (ReplayFast.packedGroup 6 0x235c2c082b9873e2f142704217851a14fc15c84431cbe127425584d7000a02444328217134223f44bd85b308ae083c2da86ad1416238210bc5f711fe2fdc26e88e3042e282c48c421791fe083c5828289048e1fbc3f98af10e220b040af8159042d137620083d489af35fc4d444ab851a15fa24ec9590bee256a24bc99717ee27dc4be428d86ea0a342b98e5888e319d4498428d8af21c842b98443057214fc2fb85fd1352265447e8005012225ec43285810fda1fbc3f98b8f15e21c444f7817f125e23f443b88330476083c5628ac304aa057c14681e88887269c4da85f7135d10f621e8005014617a403f8dc7177d10f600289b71afe26a42b988031362028c4de853f0e4217a4229822f16661fbc578811c841b1a3c377820c880b10441dd8aa507da128c67343bf8ad612aa1dbc65912c50ebe30485a481ef03dc21c4251825a001409680910d4620a4119884882cb102c1d886a304a205946448e3507ad0946205825105ce1cac15b42518762102c1f583d3109e094426b847f06da1482128c40b0ad615e40464165876205941ec884f1bda38d20b2c45317160a442b582e7160a1fbc5788e5f02ca094433a83ae83831a640e043af9312238448b89a112b210041cf81610b66338a1d1c3230455000604d80011b810dae1738579083e0cc4196837f075d0d0e2b98a6f0cc202ea191c4f713f10c7611589df08fa17941e8851f18c227e218dc8ef0dc6249218cc69904ed0b7620c8a1d07d61b245c140e1883235c407042c98ad6214c0bcc17901410ac636b86d905561772148c27d007a2472126c24d064d09f612c8db311da09f448782910e122482148c8d1106224343c6891b041e1594205878d1236024448980051222332c34489150dc2247c2df84570b6909f633b89088443102c679421791fe1534107895b0fae2b8430086030b82170c38c4215818201bc395883a84030ec40ec84110366080410a84d908e211d45028e031a1e34241ec42159b8e08841628cfb03b206cc1758053112238d415b83b1065e386c10086ef012236b42378215043a248210acdc705aa1bbc10a891b122a23b448f83430eae02646a98918842b0c8c5028cfb012e1bbc048825909ba14a410b82150841085e67d80971b8e0b541d8825f16c6085a10ac099042a18ba110c1d919f60ec42088aa507da128c5bb421d937a267c4db81d5120d085e39087eb14a6142c3dc8763042e0b2448d42178302088210acce90ce23b1a100c4110d1206cc0ec825883670ec40ec8411012206cc62c8a1108e22d34239857f0402342c29482ff0a5e0f640338663168e1b52100c3b108222a941f684a303c32ddc67382eb07b106ce20883b103b206cc55283ed094613645bb8cfa836702444e1841103c20ec41db83010366371c67d82eb00ce0d8c3298635080906ce20883b70d1608cc37783b10c560764048846509b211c45a68a0505d6004c1ec806714ba101415981b301320e5c3508a010b5e080467482150ce23a3210ac671126e0ee46e98ade8403071c4db41e188220ec40ec81e11c520f641e98d6708220ec43158a050026297403782b304fa15fc5a686ef0762024417f852f00ce198c0d986d483c31bbc1d881d90122342c162805508e20d8c1b58cfb045e019c0f0849f094609f418286630a5e085c2ae82b103761a820f0c411076218ac50288751a95076620881671512095c73f83b11bb6155405484e309b211c45158d0b1c05071e4de899f032324e43b9890682d335dc2ca41678822059c37786890dde104416e847301ce13bc4e38dc682cf059c070853f105202440b4839708420644338899f12420c6c48341698122059c070853f105210840b48671032324b44778de9121105a60488411076203840b3857f016610844cf8921120e0a240c08b630521059e04884790842024420883b101c211e4345882902ce06440b4846f038e19c42be41c79242241c24b82890302126c14841918e42062e24d89c282cf08cc4148099072e1084722816715be16fc0b4ca53133d059e3f687f30eba1c4442b867113e903861d8841102ca1a140a084f10c860edc18085bd01c213641f580bd02ce2c92070c4110d1613c41db83b10c860c045cf80e10142128c0b3c6530a89038620883eb01c2139a0b2c56b0283270c048c6e9083a02444ff84a70d1215e40b28141076228e407084a107d23a4c6344165812210743748a1d10f6024420e84a70af21ba450e89ff028212840b285071592059a0b2c41d0dd2316a0a0c091083a1ba450e8260825716cc21e40e58c063712048c41d0dd202442fa80e50282059450484a70a7e05a438a83bf0792189c3128099042a09343e286db0cbe1a3439085e9032204ac0e3805503160eb46b941918dd202440b48627049a05945048141083a18941e487c50db61a34072865a8317062c0c841c780ae2d34272836307a506464998ca711dd062e19987ef0f8207840d2858f17b50596048841d0dd2062c36984a70322186430b86470a8a13b40b2802683230644374841d03161a2404886d302821844313862518d215140b2825883170504048841d0dd2062c30886270c4a1614126854500de1efa0c5c091083a1ba4253818b0db608040c886170c8e3a3c2a24191883a129c0a0857e8317107425381410122093430c857e82d30394130414181ca) (ReplayFast.packedGroup 6 0x244002820b018224bc04c82178b2a35dc1994175800e2902060c01b0112135c2fa865d056227942fb88e1049e083c3308681125e05d41f483eb059e030408e850282eb022400d84d7012221940b085f710ee20cc2fe8005041612040ba87f10fe61eb43888bfb05822b0c6938ae882eb02242d9801b09ae0244002820b02ea1aaa105c86517ee115c2fb897a83db2c143278bf682eb17d434c82b10da21b8422189e5000a0a2413888c11b7608aa065c1ed0bea279400380ad0416085c29d853502ea032c2ee8e0281971a641ef82ab03ee09dc72080cb07d9085e2fa800713ca082c05680910d320c0417d85451d520f8c1f3866309fa1a2c12c804104f9082e33083bd0a6a14dc1808e5083db001c3868a4082770964520411d8d320e8c5a840ff8e361dc439f80ff08710226499867712de0ec445c801b136e00144bf8091131a001c4d5811d136a115c499813b12921a6433183750cea268c27887210111078e34c817f87622e0a09dc9331c7609fc462877b14861cf45ea86aa823b1f7c3708c58823300fc2c140b1913a240200dc01b19d100de27d84fd00cd00c62b2820b0b862b8200dc5f904b9001e003817f04ba001a00bc6ef0d2629f2003c00704c2005c0588e4c802f001c00d8579002e00c408e85f5137e2d64370868d0562026414984810122268c4d089890c9224bc47e803711822c2c470840102c2085c6f04037841e09e461d8dd10efe162457884e08037001c08e80310bea1b8434682b10132055400d88291616230472c8123006e23f200dc007023a00c42fa89bf16b217740f186e10d1a0ac404c829309020244051853f02321adc2d786b908a6006c1ba80b18bee11c200dc9a3134220cc45b887712f62624470892f11fa17ec0b0820f1bc21f343bd8779073a1d040f6801b139e03ec058813a83db2adc6e841238bee396208cc0070afd02ce1be85f71761005e24e895c800f00c42fa811d16b21b84346856b0ae6001c15885dd0132005c4ae895b11e6255c01b80b31219005e01885f5023a2d6400385dd0dc21a342b9856b002e02ce58580b30ada0ef436640b387ca14a43314017806217d408e89bf16b2001c2ee81fd03c61b8434682b1013212cc2b980410ad612042878091014614fc35c8453048a0ec420589df08f61a240e5823304b202cc29e812305fe0f9c1ec827d012e05b400b8119102a24644768913122207b444b8859041e0e7c27087cd0f92057c0ac87410ee210ca08cc0310d1a1b8435c89df039602642fa89bf05260244051853f051a09e46368c3b057623dc3198118802f005c498428d91f2262c01b898682330a345a4875f0eb21edc5788a4d0e26173428580b905b20b6c619885502310a3647d8e3904f22b845ba8824848b20a412c89c50d11001e2b9822f000e1f7a117c86912a1001e1178a0b00620474048856b0bea2d642408573000e2cfc122893111de24b400c890884fb108c09480a101d90916018811d0bea2d64240856b0ae619dc003422f806204742fa86e10d1a143c5ac84810ad615cc04881c5000e08bc59f83cd1d3a204c00c827c845f1b8434681d306cd001e020809112a225b44b487690122259c4b488f5000e006448742179c421e020aac995132e17dc4cc411d823a26dc26b856b0ae6055208ec9b1136e135c2b588030ae600c429f8c83177e01fe4b185b1120e01fc00c892080ff102c1d88963073e241c50588eb048a00ec20082ed062a2e143e5811c8063085c2b58031087a01fc0bfc5f919d101fe10b856b006217a403f822f131501fe01880051362085c2b58803135e0a344ad85e900fe1c84260817f08a6371c1d9896d07a612342118e7882ff26ac00289b10d4a1fc43d6817f0c2a1b0462e417f935623fc505891903022dfa08dc4010906046c6274031842e15ac018828d012205561008bbe8063085c2b58721051a14fc01889ab135e265c4ad88ff12fa262c2c0839f1d4d00c610b856b0e420a3429f8089006205544c888f9130e0754489415582aa241447b88f311f623b422b8bd116861fbc3f882d515e21eb432b8d55119e23d464c88a1012e2eba0aac15502fe124422b8979003224420aac20f02aa05fe4ce89610032247a0aac491112a2cea044c8b9136a2574480897f131a093c0b0803b08022f4422b87ed0fe22cd43d680d9099e02bc2408809140a25ba018c2170ad61c84146853f0bf617f4018899112aa022450588dc811323e4107856b130e25dc437882b115e086429f824f0076117c22e845b02fe2b5414587050e061cbc4e7815506161df43bf80890f050c2e47c824f0f5224aa044cb8f166a142c185808882ff00ec12787ed0fde2e3c59a8af113de142c0bf8ac488bf00ec127820f1c9e2ccc16d87ed0fde1fcc5c78b3515e21c444f78ac51a4e05fe0bf830b0e0a1c0c39789cf02aa0222018c031120a23dc47988fb08ae16043f88a0b0f5a195c46740318e42117c42188c7130626744b0839f09c21f2c3e887d3141603345c287ad0e223acc4748a7f0f0e3784261817f08b211540188bac88bf0864255845708c2117c50588ab104e254c4bc88db073e13841278161007610043e587c9166a290c2e38c29011112ae1078a0b0956093c2da886312a6207c4ab85810fda1fbc3f98b8f15e21c444f78ac51bc2349c0bf8255053e2282255c8df11b6)) (q (ReplayFast.packedGroup 6 0x2cc4b940818066000c49380030066259c00d8975000a259422b808912da16cc2fd85fd00fe020400385f511ea085c04c869901fa032c29b8d2b09fa13ec2a282ad0211032e0ca80cb09fa14d2065c2f911ea08ec107800512ca115c4b685b310ce229c18481950a8a05cc09789cf0f1233dc4b480af095a393c3f3809905861ca434c874901ee09da019c813019600cc04486a300fe02044188cf70e4238f42ac86770af9032e065800500662cfc07c845701c103e6044803300062cfc33b88d307f203e207ec69900e201b40e28ea881f324c41b088d319222cea065c0330d4601fc04080c18dee1f82019c00700fe0f3c01980b3883e1c3a03fc5f5000e02240408003006602cc00280c10bea001c0408003006602cc1e7807f000632da03fc869011200cc002807f0196115c6aa87a70cee290c5948bd080ff00cc00185f5000e020405983cf0066001443480f900fe25da07cc5f5000e02240408003006602cc43480f9167e115c59d81dc81f300143f887ad01c22cfc1fa88bc81c319dc494407f91b601fc47b40cb92fa16cc4bb8953073e282c47b891109c22f140f640c192da25444b3897307fa0e7c2d98b3b0fde2bc427088f481672d644df814f038a01c41c58ea10a7613f40ca40af8b662f4203fc08908020e7c04080070bea083c01d824f00fe018c33080870fa21e042708ced0e420a4c4df4087849e00ec2b2816108020e7c39d87910f5a036c6338657012e2782031c56500c614d203fc56509e230d4031c53705da061c043403380062efa010c4fd09f6019c1144003800e2904031807f0122001400182330102001c2fa80ad18b2008432e84f109fa00cc29d82fb013e025c0478e3500ce28143688271013202bc442891f001224da057c7210c5e0c94085409f8762102c5cf83a107b100ce27e84f10762102c048853108ee2e7c1ec8369007e160c1754021800e316403f8021140a1b245a8402180fe0ec404080070bea066404c8537030e33240318091000a000c04480330bf617f411980af0042027c48288f711e623e4477827f08ae0a541b7409f841e024c49b8929165224ac49284570aca16d2049c20f052a08c43b3877d181e37844c8402191ba223c406885111ae234c4678881041e1594010823080ff018c0018081000e17d4056801b137a01fc2088c590762024c10084f1186a14dc36585bd013e28140598d07018208ac0b240c187b208ac10a40b396ee04fc54983d109cd027e26c809f19f6064c0338258812729bc50a8b3d060e136467d407f8dee3162031c003006608cc04080890036001c2fa84790166018c4758c8312c6024c554807f1005018e387868d0dc22d644df850f14ea0f8c03140b388f20462049c4f1195630d4483853712c60bb40c384010aca00ec1cf8087862a287c57140038066020400385f50112006c1a182570832000c23c870f0d0a320c4908963120e0ec400c899f09e2198c357851a8007106412b85f501020d0c00d80031242087407086f71439000e04885f501020d0c12b8033000e02b404480031322258448f8905003226742788c350a6e0c041d882dd017a394459240038122095c0408033046602242d9800312560ec448988f903aa083c4c384ad09e2066404c4003806602242d98091000a095c2fa8081068617ec11980930132391404380b31022224c42a88f711e623bc4768457073e193c3938e2f057a12b43f787e70b1606ac09880fd01f22d14389800305ae0d62059c5b3041e193415d8b750345024e12b80cb0101021e04c829511de040c15c892480670204044801b000e26c40028091010e095c20c88ff12321c3c4d78bf7019600cc090408791c6022400d89b10122262c00280810bea23fc107808719da0a4c01989bf03c626bc26f849712b5021e471801b136202444c5800512fa020404485f50ef61e0452187ad010e26bc5fb85810cae265c655895a810f006c4d880910102001c2fa86e116b21a1463c848107e62ec2040c0890036001c26b808108861b8462c8089010e17dc4b68673010f006c04484d70102110c00386e10d0a108c00d808909ae020400384430dc21a141f985f5137e0a4c5ac84810d1a143c048886511c2021c0e9836711fa07146f084150f021eb41be40878036022426b85f50102110c370868d010e0ac476740878036022426b80910bea001c04084430dc21a141f989bf05262d64240863f0f021eb420f80b28103020409180888103268404380811d9d021e04380071182095c540408791fa02244d085fd0036135c0488865000a082c2fa8289160a048412387ed0fce1fcc149875d0e521c440f4815f02b223f443b88b7106600144bd88a90d320a1c36f8771090210ca040c0870036022426b80050bee16cc048820b11fa00fc0408333076206644a24081925e022400d84d701222194002820b11c2093c1078161000e17d43f887f30f5a1c4432b8595057e12744a28293082a14e434c89e504e20bcc17b86630102024a043c6610cba02242fb8877116e20cc00d84d7000a25ec2d985fb0bfa0244432820b000e23f410780c11cfe353c4608233125e0a2458281d5024212b43f387f302aa0a7c30787290e2227a427a817d0582021c0af80fe818302242fb88fd0036135c0488865000a082c470817501820a7446040c1811216cc2fb801b09ae) (ReplayFast.packedGroup 6 0x24e411b841902160604073809901db0e5c1a440e789f2013e1d88b62804b270c02080fd1416248449c8907046e02bc14480ed004a267c5518181079608140274025872e1a8c1d88419199a15ac50e84f1077e1bdc36584b1006a00942298b9f01ce0b22012c2890212009415e40ed93861a8c49c804101fa282c49083b1083202bc097856b143a13c437b86cb1b22198c258841b0c1a00d45d784bd012e050c076412f85121a8c49c899f04221fb456a848a81bf037c15b411b987e15ac27985d10d1e00340f283b1096d042604c82831cb903660b0824f01b103f61d8840b021204f408d83d9109e023419180fd0aea3a0a08dc13d025e046c1958b9e827b042420580af143a04c400b86e50ded04c6665834704b1046e08482e905c604bc1768907081602bc08d8ddf0d1609641a389c28237114c16a896311d600ec4c98401136e159408d8312825f04241d8840b015e264c4b188eb0802241c70183ed090205345bb8b9f07b2114c16a812f136e15941cf875318cd04be1d8840b07da380c0a68b7707b20ba45cf8ce71bbe1a2c3b5825882130ec42058109025e380c1f6814d16ee1442097c109120e2a8c4cf88eb127209044b1803b015e264c20082ed026204bc6e3847b08ce26f44c2813d136e1e8c49080f110f904f61cf8b870b0104be176899312c623ac20082d506d20c4c5cf8793012e04ba098c2ed1326258c475840108a6371c5cf82d5012e0c4c3c9812f8e3a1d3a084c1230212114c6848dc682470ec42058e0307da05340f04109920e2a8c4758963007602bc4c9840105da04244db839f062a046e3c787ab076d04260848259081633cc5208d0b0119042600689bd01e2270a057c0af136e0f2443e40af883a18c400b80af133e042443d810b9242267c2b5813d199504260848631002e02bc4cf84f30216270428d410b8c62005c057840f133d0426057899f083a287443e40af8c62005c0578519137902be0578191013102be3188505002e042c05784f9002e1a7435185051ace0424275887100a601440df85f301f102be057863104020ffa085c631021621f400b81bf014a126a085c0af002e1414100897519d61a7433989a909f216ac5938dac821313ac07fcc0d01fe040e0a3801081ff0f8427540af815e21f207ec87b002d02be07e80af136e10942b98ebf002e13e40e380990d3a13ac0df80ca81fb109407e81e7124103f621285731d7e26f46658233120e02bc4db820f002e13e449c80fd01322cac25640fd815e005c21285731d7e08742828499199503e62d285ab07120d2a071c98311ee16fc6be40cb84de0e9c34b81fd0a6d02be3798d9881030204229841b076632fa040c7f5175d012e00b8ba901ee005c12e88210852079c4148579010223bc484812b125e13c40258bbe810319c400b404b85f612bc0ff80e31d420fba00bc0af0102248400b87ed171e26c44db89071a0a267c43e856b00960824057c9b1136e26f42d98081002e1fbc5788003015e258c4838565019502be49089bd136e241c10e812b19ee26a2040c0170fde2bc44d889b70006241c040899f0b6215640654081936e241c04089630aca005c3f78af11362000c05789bd0b66032e56589b6815f367c02585e50dde17fa040c41f03ce012c07b4017802e26f44db80af1362267c2d88003120e31242ac87c905c22efa00bc9b1136e02bc4cf85b10102032c490841d0dde1a1429f84730d12005c70382330132197c2a083d3012e0b5428587b90ec62d22065c0810dde10745448081083a1bbc05784731d7e381c32e865f138618ac1e980d71a460d8c1d68d0b05d601c41c1801519dd02be040841d015e1bbc50e89c2815f26c44db89bd015e193c49040af936226dc4de85b30102107400181e712c6241c43e8565159615ac2788ccb0c8a1f2c3e9851b046623ac0668711127200ec2ca8a9315c6026417182e9030e17bc1158b4700cd02064c9804b015e23ac04080f712c626dc4838565073e00ec2008003136226f42d98ae50f962e1418b82d5019615ac43e40cb952621f2040c0af11d626c44db804b137a16cc4c98003133e1604599898508a60ecc48385590102258c20f83d305aa34a2040c3b3010102be4d889b7009626f42d989930006241c06589630aca2b943e58b8f015e267c2c08b331a0a26142298921076609a2057c003136e012c4de89b10b66241c06589630aca02bc12b8d7d124102be21189b1136e012c4de899306e202bc4c240cb8096032c07bc6f71431032e4d889b7009626f44c9899f0b022ccc4c28453076609a41aa40b381d22a72044c57905ce29040748c988097270c4c989b7009615cc4b1839f0ad6267c02089070a7e028c4c288cb108e222c4d880031ade00643e487d112421ef43d681d3141627f46ea809911d6069c0d483370112046c4ba404b814626c4001804a8113264c4db83b10b06258c040c5651ade01fe04387d08097241c4c989b700fe2efc52083b10102074c73f804b072e23ac2c18de112c6021c3c040818762290420589071242096440580bb133e010427883bf15061b2c0408b2501be0f5c35981508103102c50284bd028603b442980bf07a236da03fcc590805006e033822a8007006c019809100062ef40198091003624e2003c01b006602440038209137900ce001801b000e01fc01989750102)))) (q (q (q (ReplayFast.packedGroup 6 0x8cc127868b084e223a096c3c9117e0244465814b02aa2992083c0b9118e01ec02e805b00b2011c021807d008a041c45f812d1d0a16fc2ac86410172231c44b8107117e0114023805900b60174021812d1d0a15642df8d2d0f9504b609680af020e22fc05c88c7112e045c27c807b00fa04bc28d85f50b5e17c431e412f820e22fc44b80b9118e045c27c807b00fa146c2d7882f0b2e16b434a869d1196227c00e87c90cde190445385651992228a096c11709f207ec09687e90a6d04b608b84f90b32146a083c107022e13e418f862c820f0114023805900b601740218117025a3a1430488970172231c27c812f030e05943a5814d113e1a7413a89fb0b4a2f74083859682cb060403d8077048e066a097c1170c5904b62e58cbd09f218245e1813706ba2c841bc40b9822e02e461f88b2817304b401e88c3025e22fc2ac868f00f601e405c81d30a32227c457814b057e0a6c0b284408297045c27c807b00ee1df43bf80cd15e2052a0b2c1d3113e01ec03c807d02ca16bc32087d30e220afc0b6c295113505960e9889f00f201f435d86b708a61b840078487053613446708a648173045c09788bf0ab2141434784f900f601f444b80b90e9603343ad87cb182e1904524889f0b5e17d429286bb0a6a168c2368668829729240f581a0825f00340574117822e04b611d889a822f0114023805900b6017402181171d0a14fc03d807900fa00f4461856f0ae622fc451812d025e052c46385bf026a024400786410fa61c4415f81558542226a0a5c519026b22bc2008a0b111d04be096803d118615cc451856f117e0114023805900b6017402181171d0a14fc44b80b90e9603343ad87cb026a231c28c88af07ea229c0738c17113d04b601e88c30ade22fc022804700b2016c02e8043022e3a1429f807b00f204b444b80b90e961d4452680cd0eb61eb43bf87cb026a231c60b889f0fca0834370812e826b01ec03e8d0c825b00f4461856f117e0114023805900b6017402181171d0a14fc03d807700fa04b40c381a10ea2293406687ad0efe1f2c09a8d0d118d04d603d807916721b84377812f857e292471f86c3001d04b601e88c30ae6228c2b788bf0a7e13e403b807d025e1d4406687910f960c54176812c825f00f446185730ade22fc022804700b2016c02e8043022e3a1429f8c7b0456228c27c807b00ee01e403e8097025e344418a850905da14f450585f5111e18ec51380da825f025c03b80790f261c7406d80a9111d04b66d28a48822f15ac057c03d1185007600e8563007a00745f18a43015e1a8c00e800505de26cc2df899b0432097c3cf84f30d2a16bc39e8777034a16942d58621058e1ed2057ca4305de16bc0578139003a314c1c840af815e1bac34a860b0faa045a08fc14b1465045e00e8242815f001400e8a4305061aa401e8c12803f00f44c0401d803e024405780010e7a290c14182ef0d5216bc09c8453021600742df8987199e25e2085c69501221b9c6fe8a850c161b64149814f0eee069409b8527070e371c24a401f803e003a057c01f025d000600f812f14862c140578929003e000400780910d46102c33b83fc82033a8422340af803e0004007809116ce115c2058cb6809319d44c4401d931a333c4bf40018eb6290c14180010d1608cc17786a9043e16bc2298097193d000600f814d0e7a1d6c52182830aea15ac007813d05de1aa404885af06ae00043fb8bc7051e2fdc34a801d146a087a00ec6a917ee13cc2298c8904be007404b811f07ba0f5c38f870505d202943aa873f01f205b40d681a501160994014813514460402000ca43050615d435482ef06ae053439e875b0432097c3448027046609440648a71043e0a045e3828f0e3e1c143aa872f0001007e52189d30b5e1cf414d8777034a007c0248505027202bc282875b0432097c3368ecc815f15bc27c86090c5a0de430f805506b607c4109409b8d3613e41d740499486274c00f86310e7a0a6c0e78b0506ae053452c81170eb628d4538871f0f8617242c381390b5e314c141821f012e114c35f8b9f0621007e52189d3160a0d5c39e829b14b2045c0e7814d05061d6c3bb801f003a0124396871f0e8a022c04b84530b5e1afc351821904be2e7c04d8249141a05c40858c17015e307418884f316ad042e0c285bf0259007e10f8223048e092400f817111721c7c4ea810a829b1d6c5218283007a230c0aa8b0508a6053404b821f048e224a0aac8cb0882024466788ae829b2e7c33788a6827b001400781b0825f0014007411b801e26ea012c0a50812155466f83d9109e00fc033805705e60092085c7450309042605083d881ef005428080f8815f003c04c84a919d20a6c337890f11ea19344b640818af228f200bc5790d79003e057800f0212020400b84f30af203dc2e885e28103003c084808112420b9c6cf85eb17410206084800f015e00344de80811271042643e80fd81fa2484084800d137a241c4cf818102160d543f6875d00c224e2085c00f021213e46a88bbe8213003c00b84f9177e15cc1d882d281fb003c4e184031d5e137c00680f1137900961b28328801f2efc49c80fd141624841d8841912c602bc4838025137a00344db80170aca083c2c381091352003c4cf8e31187e0bc408d400f831a08dc0c0800f03390426483800d136e083c00b8a0b1242) (ReplayFast.packedGroup 6 0x79400780910dce024c48880d912a615e4533803f172a0b9c0e640d98126244450588db11ee00ec0f181e5001e1b9c4bf80d912f6152c3708983125219cc0c6896518fe047404c40d983ca003c04889770126244450588db0802078c373897f073e13c42b588f70076093c1e380630e721b1c06c817f069902162798b65014a0ed404281bf10f6165c0c8861b03dd024e0f181e5001e1b844c182890dce25fc0488929046a024c46d80e112ca23dc10781ed01121fb43f787f312a61d74578871102022cb41608695012e054c20c83b1011232641fb89e900820b8c592885283ff3034052409392520fc40f2800f012225dc0f186e1130624a411a86e712fe0ec420580930f5a07b43f6875d165a025c1eb8a9d08a6195c4a941ed812207b40fdc69503e313cc5a84093846a0a243f8876101261aa20f5cde11416236a0f4c671001d079e00781e58ce224a20f1c1e11252287433b840b12c907860d4892881b713cc34a856b01b610aa0d4c67512f504064be897712fe000c2b285b315c9036e0808d92816f058412780d9016e036a0d3c1a9034e04b20eec65d0af229820edc2fd056d073e173832d06620dfc10d8a60838f096c15b41358af204d206acb9f1b8e025c06a82b6838b1b840d285dd05620aac4f640fd81fa1f1a0a6c2e7104232fc2bc8d39029a0f720d8c6610bc5023625e824a802f005c20583b1011a28a409d4017801a005c1b58089007d06b61b380910baa1b84006816d1162143a0d5c31b126506964528a0483470e7c28a41a18966369a0cfc3b119b9067602a83a483372bc4371419592ae35245ba86e282eb05d449541918c3a16b20bec6b313e227620bdc80912dd05d6496893311a623bc1b08de3124905b60e285450b3a1b6a044c08906d505960b28559106905964808547134505564a8856512dd053e3ef8565045d0536074803e8297255447c8565131904d620f82e703b60f641918a60821b0b9466f4069800601a2057c10d0d3e164434f810d015e00541d9845105a22392062c1390d4902be086869f000a031409a86f5036e02ba09ac14f026903161d9869f00de2dbc062406980d226b209ac10d1bdd017e1d9869f16ca017a097c3b30d3e2e0a072cb2507d5010e32b88d8805700ac02180e4825b010c0158770822f00ac13d4111808600ac0bd41098056010c5a240fd8056010c5b940cd80560952030c02b00861c92017c0430e0500b62d6838703dd00ae015803d110500ae01588670cee2172015c06110a22154127810910ee033463c8863005a21cc2af802f0056102c1d88a6910fe0804571886f010e1d42030c0cd16162164084887710ba08d463c8863005a21cc42a855f033e06043a5875b0ce2018460b80fd110e1e1404c40cd8222033443f86e7022d033642a802d10e6156444385bf0c6204b4437810910ee00bc015820f0dee00144358bd10fda1fbc0668af115c62b2c570824f0bea218c1a18850825b024408bc88b0ce22172016c10910ee15ac62c802d110e044642e86e1025900b642e802d0259024e25f8b2c805b042443b856b0896044442e809310b2045c0848877005e00b458287ed019a1d9c06780990cca1a0442a887f022e08cc084887709e200bc0158ae3069e159443140938d46045c119810910ee00bc016834704ae21fc42888550ce2222c04881e301262182096c6711115045e0848ccd10ed006e3d9866309fe006a088c005012221ac22b886e821319d442e41078cc213dc27a810881a715c419d8aa70cba07cc52340d18e0e244a05cc9df0d7502be036869680ef2c8441e405d93a21a9202dc5dd01a1010e021889280b3198416640478d321bac133854f0c2e0932022c6e10d1a14ca021c05900b6011402e8043008e01dc3ec8675113502a62d78c81000501f616f83d280f70bfc2024077815e011402e804700b6010c02c80b90e3202a4463800d117e01dc2d785b100f222ca03bc0b90152231c0068003117e01dc44b807b01a60824457407b808a0174023805b0086016405c871900f601f429f856b0c76044474240d38152231c00688bf0172028c4558077112e011402e804700b6010c02c8719020e1f2c3e88b8f170a1eb468288b309e215ac549851b01a6229c3378483119630841f9870e81a715ac27882e705aa003445f88a3076215943318d110d5e0fcc34240a9817201dc44b804500ba011c02d804300b21c6405480d282231e6468240d38512091c6bc8dcc8153017402d8059008e010c2d7811100f313c45ab40778456177c46180970152223c01f81170172231c07888bf020e1f4c38887cb019a2cd403d807700f2093c0698a6511360a8411688cb0342024409741178bbe230c05c800d03a622fc44f8107049e1f4c388816d14c9041e022805d008e016c02180590e3218c4001807b00fa18f452485af0b6214fc11c88b2817302bc05c8107118e13e403d805d00b60164023804300fa011409688af01e222fc0a681171d0a16fc32087c9148606242c0889f1b8622aa08bc12d029a02e44638107022e03c445f88af09f233dc4518135068a282c029888f049e0d440a58dcd14ca115c13f82931156283c44f414d8172231c08380f1117e15642b288b319ee228a097c6310ab2159445988a3094a19dc453412d820e045c1e488bf025e04b42ac85651166228c21281e6825f)) (q (ReplayFast.packedGroup 6 0x155c048899111d2100440d8005008a02f44d780030e4218dc3e487d10f7a1eb40d18dd4817b02f422989a700ee036c4ce89b50122001427c861b0d2a3acc4028dc7119102f64d389b512c201dc06d899d0aae02444c880bd00061c840668af115c903360488077019902f603b80db11d2258404880bd019b1eac3c340bd920a00ec4da899d0aae02444c88401103629343c7831505da0c340c383fa80ef01dc2ad405580aa027c27f85010141015634a8055100a071c14240558d2a024400280e11b8e01541af8d8b0b46194431085dd0a8a02f45024077812226444da8961103600140668423120a26745548a0b123e14ac00c89af09f2186c34a880501c62b142d781130b4a01dc6e380f480ef1a5430d84f9012200141af847f00ee213c29e8173014903d627c83d307ba02941da80a702e606d402b853d067e0c0a071c9b5132200644d784f9048e206c3e587d10eba1eb45a888c912e60fd4266845313c60f7206dc905012223a444280cd01b3093c048899112c210044da85651036269c1ea867308a625cc06a8dc70e720b546c140cd8cb6033448f856b09e2024420583b10d9612c417682ff0332026413c80d905ba016c59281930c4e2d8206cc90512c226d42b2899111d2100419040cd8ad613c44828961012226441a389b51036282c474803b0802093c32d806318b21b1c0bf40c38d3227a205bc4f507760662010c0b70926120406180d90042010c33980dc808713cc34a856b0c36060c5b085bb0ba608e2010c0c3016e124c010858701c63062010c021016e124c37380cd01b61a8c1fe80c30d2a120436f8293024203444b380d9008637846fb40438f021eb409a8a0b0086254206cc0b70926030c34a80db00421b9c066820f090222b42df855901ea1a943f787f315e21c445e08ac50bea1b7c14980d912ce131c08582be81eb02dc35183fd01b319dc1b040c3804202dc24986e7019a036c022800301b216cc06188ad17821f2452187bd16d21a92066c17b1319030e05b80450186115c2178021016e124c37380db019a14fc2a6814b151a0372066c0db016e03642d9802109261b9c0018acb0eda1f22061c0d90b66036c1078021016e124c3738003008a2cec3f787f315e21c4431e8b1b0186018424484c71046055407a80d114ce23641278c471a4e0a2c066820706c103d610782470989030e05b802109261b9c0a580db0b662cec3f78af10a920374278864914c102de0028bbe804302dc010848106c203d424980f7174e1a1c061865d01fe1b7433a80dd01e214dc12c81fd18e20eaa07fc4930c220982061c481016e03d424980c304c103d605b8005001e03d406880f1099503d6002800f016e008410c866d09921a1c1bb8258816f02dc5df40dd931201844b540db91f2018447a40b7800a011406e85870006036c04c80b706c22b7c64a87ef08621f042c640dd8902036407a80dd17da124a06ec0d901ba01840bd80db01320084002800f105e0aa414d827f0d0e08cc0c688f481eb036406e8061176903762408407001e1a5421580e31311036e06d8005001e19c41b040db8902124c06e836101b603fc4b340db80c236ba06cc98b00c225b205bc0210b5e02dc4c685b30b7e262c6408986816f16bc010817b0b6616fc030896d190225a2030c48d0906003c0028044804301840078021091a19aa030c0210d46120400280450906115c244848501ea026406c856f0af615d4542896b12a223d44b480c5085a1fb43f98b350e22282c33a88d9080200ec0d78061016d036601080f5013200140228457090614fc240817b02ba25441cf80d902da16cc2df896d115a036c5da416d97260cca0aec573176903d600280450906120406e8bb48043120407a80210f2a03de34c86db0dae0ab430b816c8043259c4c680ff090215ac47c898703aa244c010849301bb1a6406e40218ae6370c1d98ecb006e008434183d881eb120404c827f01ee124c00780f5053615bc2b5846311f2261c0c6810b84760d8207bc09904fe259c07b80ff8ce6262207bc0050a7e12042b7856b131a23e4456820f01b2201a071c67506c1034e23d89df08d21a3c0da80f680c31ccc03040938ae2184406981de808b038c4c1804512fa042c4bf809312f223dc0f3809112ee001c405891103a602640c885b1041e18e43e9871112520a540f5404583ce038c022898281c723dc0498979021625fc0ea8911141623dc0498979021625fc0ea8911041e079c07186950b7e02444bb88db01fe09fc055809881ff203c35340ab90e208ac22680ab01fe019a071c10b12fe024c4bc85bf03ce02440c8897711ee000c071891115961f2c3e48b35044a095c17088db125208ac4b2809702b9038e085800312fe024c4bc86a30322038a085c19111ee024c4bc800d130606fc488810b06a6379a085c8f7037e244412381cd012625e4006898303ce1b9c0c8860b150a042c04c854f0d9e0e0449481df0ade06a2085c247030220e466b8de70eb2114c2d78713021507360df8911001a260c0c881e70d7e23dc04989790d2a2eac4be8839145a22720dfc1e1001a03c44c14191812618a44bf81e711ee25e42af8dfd12a506362df820f1af5054e6e38b9f056e20143d78e36823b17d42d080028203371c0ed8b9e81c30ec42058dc7109e11fa06cc5f50a86000a049c1e30cf2) (ReplayFast.packedGroup 6 0x2ac04e80c0805f0004006856f126e03c412c8a410057249c00082590f1a2ee2000ca0b12120004019867f0846012c4108575199624bc0a0802b0dc2270a015c933124a24ac1cf8a3511de206449b86f7051200144948457160a1fbc3f98af10e2206ac01888450b3600ac2e0815f005d012e4778033000224b4025893703aa24cc373856f138500ce21180330d15012e4778001001a24b402f8219146a24cc10786e10302012c49c804f0afe039c1c6404f800219fc370882d138500062118a890d0a23bc4848001124a15ec63a8933125a017c0ea89370fca013a02fc9331262000c405404f884600044928c71125e31d44968a89121223bc0c086850af624cc10786890466248c02587170d1a1c2a000c08b1256108c544890911de1a241198685000224dc0068ab9126624a4027856b125a006459c8930809f23bc0068933041e0c2440c892f0afe286c498800306361f243e987410f7a1c4433989c3124e1a343ed81a5124612047318279052e0a64160815f009e371c28b86b4809f114c4ef81cb025a164c131843680030c24045892b08462a2448488ef0d0a017c497809b0aea24cc095893109e6029c3398001124e013c04c40a78aea24cc4778939027a078c22b8b0502421fbc1498af1023a06aa04dc08b1256108c544890911de24b404d8939000a10ec494409b97ea017e2118a89121223bc02f86848117108c544890911de1a1406b814100bf15bc33e856b03aa24b2025c90901da248a019c8ef04ae24242118685014e24dc025800500be1bdc04d8453011624b401981328117001449c8423082e17ac6298bf480bf001449c86f312660754496800100be0262025c0a7126e108c47782571212022c49981d5125a02a425380b3020e012c4668d3c8167095c04584230152129c0b38bbe815323bc12b8909014e24dc045893303aa24b449482891256115c35487ef15e202a4059836a815323bc499820f124a0c6c2b280a915c1029e15780a708461a14006867904ae2424477870f127224b408a811108461c3c49c867904ae2424477800d125a045434786bb01a602940b680e90d1e1aec06980a50e4505b6211870f127219e412b890911de003449681150d1e1c8c1304115926624c4034880a8223108c387817d07622efa053c4230e1e24e404581110ba2179c2f28cd1014e2e7c1c64111993a108c38789390d0a02fc3588b8317e902fe1eb80a7017e36da04dc4230d0a00141d9841707ae0abc49b86f7013632240bc409b800a0dec5ee809a820f178c173810681d3106438789c28117003449b88ef084624a45408685169608cc12b86f312722424495830f08ae03a43f387290976022c0c0892c8117003449b828910320e6c4988bf509e2314c50185af022a359421a843301160ce419a81108267003449b84231502095c48482890d0a1bcc495823311de0604099892908ae183a099c00d126e108c5a58a8104ae2424144892511de157c0c0833d0b5e14140ad809b938618b406d809a815724942ab85bf015601141d9813311a623bc0aec39f010e1f445624133941623bc0ea890881570e7c2df85810fde2bc427088ee813b24b446988ef010b00144948091125637f449985810fe61c443f78af10b7e1a8c0ea8bc1188e242400183b90d2a02aa019c92d11de00cc6fe893303aa282c48440338d46107c477892d013a095c1e58908805718cc01582bb02660b02010c9a30122262401988e100421a8c3708a1b1432001c4ac80850cae1eac57886e311f90216370868d190d00860488989000a25ec4d38457004100ce01988fd1416245c4d1809113121a8c34686fd0dc21f6c50d8553128a001c4978279054e00e2019ca0b122e23f44d18091131200144bd89a708ae2c143f787f115e21eb404289590dc6355401981fb12d502160488989000a25ec4d384571416245c58287f30e220a244d185790112077404288a8804302444c48005134e00841fc840112d6256461c83b1197e3b540ce8e7b19150086048898902c2268c0ae84cf09aa195c2408021072619244ac840b076228141018cd314c213dc71a415d93461e9c521887b167626820aac99515160dec12b88fd0f46245a0a6cbf5001d0006000879c80bf10742328d670d3e0ecc02f8c8913d2043a09ac49f18ed0466081827482171b9c1b3838f092903fe42688ce81ef153c3c585dd064d03962b98c79082a0bec3738538818b1a5432f865d0c62106402d80c50c4e1a1429b80ad0d92064c07240c58ad6000c0628bc50a7e15ac09c81c881d32c1448440d780ee003437780d701d2381c239841d0cbe0f4c1eb85e106c613a207ac091177d03a6048800d03b22efa06bc0770122035c4e140e38dee31e206cc583167a2c042b984da80ef01dc2104085902e10a4048800505ce073c06c808501d206741ec8cd10361036620f814c819b0d2c09b40778ab601dc06c80cd000a13e430d86950a6e14d417c82f503de036e0fb87e8819b01dc0718eaf01b61b9c67b80cc81c7036c373807709be196a070c6e70122046206dc7e100ed036603b85730ab503360018c4480ef196c03b855b017b1b9c048856f0c2229a405e80cd0cba27cc3c584b507c6089a066ca9509720eaa05ec6e70c2229a452386dd07c6063a03bc09100ee23a405e88850a46036448240bd936a258403b80db133a))) (q (q (ReplayFast.packedGroup 6 0x2c94029813b14521a4c0a083f680b3004c5928e35081600b41b8822b04b1004e008840b0762014c50283ed012a0e2c050802f0609004620583b100a600440478e41009e275a008c07b076227a434f801300220524502405380a616bc03c805880bb1b2c159816a80b3014c2d7802d000204e403b86930d6e1b840f440538002014c34c81e880a701742b58b8309e233dc1d880590a3a0f0c34280db014a08e40978053005a032c3708e6700c5014e029805d19ee01042b584f1012601ac1d8840b17061b2c09884b1006a183425e814310a6280a035c053177d0176000805d00a607a2033c3770545017602e8085005a000c000867707810176016800301260214035801f000a028c071846f00ce1bdc02e8a3f14c609643e481c910510176035801f000a024c01680a301c6021403b80030dee027451f8c590f9209640418a431052371c229805c80d70ec401680030126021404387850cca01dc03587ed0fde2e3c578809d014f02ec070409d80ce11bc0e48879123602c44cc409b8ce20002049c093000102160008085012702440f44085810a021e0f48000810b282c0e98077000a007c34c8053010e024c042802d000600043ef809b0b660f3204dc7df00de1f24376814f0391024e04381d300a600b40018005003e01dc505800119ee137c09c806f0f923a743768bc10fbd021e02986991416000404384df087d021e5058001087e02160bf8b51006e01fe20583b101160f6417582c50245015e3f182591681014e2b786110dce07440a281de808713e434e81bd1aa6165c75c402d805a07fc021802d0d3a2cc2018c69d0061010e016869d04e2010c34e802d181a239427c80a510e206dc082808f00ae022c1304043805a303434e804310e2023c13b404380a6010c1b6835f026d010e016869d00a609cc0214053805a3034052869d07ae0f6c20f8b650a4d010e0168e0100ad00b634e807f04d6051c438802d014a043c04788e5020a2d940428053008602744ec847b15f20332021c69d00fe09ac01680a510e2023c4728b65028e02140298105021e010c57c809108fe0cfc64b813680a728841ed841f0a4d010e34e802d11ca13e400589c2805b01fc135869d0f660ecc43885010206014c07c8147010a07bc0168af9150a0274021407f87c201fa021c837008621ea03fc69d10e201fa005c2ad0556002a03fc093014a2d8c27c8b65010e01fc00f869d0136024415682ab0a8a027403b80a70dce1b44054845308ae32dc0d08152815301dc00080a9012e38d45d78a050cee243a054c2610342027a053c09b012602945b184f90d3a0ac4130409d8dc21f9204dc0a50315024e0528b630d3a167c13a408b88161442043c08707c20292043c69d003502161428d6880ff02bc0028e8b056901f647a89510dc625ba03dc125024e2e7a037ca4317a101ae5e886a70512244a033c98d130e244c4c5880b11f1018e08c826e80bf02644a5400793be001a026c5cb09e616942bb85a315b60132027c40919a5012e27880459b42198a019c4f10d76147c1e2815680631aec5f881b713bd001e052807d000d00ae1d486eb0125009e002801f808a007a00bc9a9000a25ea003c0a507a60f5c172865500ad0006015800108160982000c0331272001449480911256001c49b8457002e00ac49788ef125a0004469808501560584492893308021b9c0ad8673004e2a14493806b09020ee458a4007806624e4048892b005624bc4778017125a151c00088d310321a8c006868d0dc224cc018841f0d1208cc02581a509020964107816103a614cc49180071cde2f045bc86b90fa21f4c22987ad0e222fec08b8de0809700cc49c86e10062107c344802b00021b84346825903a614cc0d64031801a00cc49c86e1002e00ac497857f006100ce0158bf2802f00ac00b89c2805f00fc2bc882103ba107c0e782590762198c1918cd2802f00ac000803f0122005c4928579083e0b9c6fe81cf18de330c1b28dc6802f005c015892f005e15d4373803198b2297a017c8ef005624bc49b80911256001449484570002234c26e8932802f00ac4978001007e00c4017868d0ce6249c080831d002d00c635180d7001a0daa017c9c3005700cc2b5805f124a23bc01789330aca00ac00088d307620804495803102ba013c49b4033805e017c015804b00de018c03383b1006624ac25181b3065e13c42de813f0456139c1e8851c806700ac1d8840b00c6017c49288ef005e24cc2b2800111a61304043815d006200cc3c08e6f126e3784035870f072d019e520802a80c7000409d802a80bf00ac000857315fe096402f800d01e224da02fc00109be00ae07a8001005618c45df8031126e1b843f0803302e900ae499800d126e03c4015404b805e0004025841d00be03d403d83b1040204d42b58ccb0a8a0964115865300cd017e0488939000200fc06c838c809700bc000803f006224dc025857301b2107c3878bba809700bc49988ef009624b42ac8031126e24ac00088d3124a05d41d8815d009f2b04737404b805e00ce2b58031126e30fc0018933000200fc1b9856b0002234c495816111de249418d8401073e0f1c3e887ab010e134c1d88360806324ac000885f126623bc46980310ad613c45308925007610041cf835100c6115c2fa804506360ecc03f40318d4624ac4998001125a) (ReplayFast.packedGroup 6 0x5403b86e10d1a184c00186b908a6006a010c0130012002c04c87df000209e40108d490dd9008600b800b0132004c00680090fbe003c3bd8781003a1eb403b86e10d1a184c3f0800307821ae4030845315f608ba00bc01100260034004800b01321f7c48b8e4b11fa30ec01084488013000433a8029004a005c00485050762102c01483df001a024c50e856b09e21b2c25882ff005a007c017807702762a0c05f804107a211f4359815104a500be0058099000208d413c82950026003c00e8457109a0af43b2877b175e183c39388b902b2352457a817102de061406787430e6202d2016c013012600142a886f6802f00242058013001a024c48b8a1d00721bdc013800d0ad623b4148840b076213c436584b105fe017450e80131236024c000800f0016026403b86f708ae016c16e821700da07d459281bb163100260068009122e003448a8029121a004c48d80010016026414a83b1001e39cc14888ed041e005403b802d1586356c157801f1582002c04c800d0026246c40a800f0006246473880170dc500b60008013001e19e43bf8af10dc619c401640158002002c04c8295001a39140c640098052002c0008013013209e411a8009005e009423788fb006e087c04b801500fd00de00780290002004c00580990cf21d7c3ae8af10fda19c40c4811b00ee1b84039800311fe16c40e44015801e0ec42058029000219e41eb809f01160f6422982eb002a2394338811b0d1a031403b402f80262402004c0290002004c007800b013200940178829117201fc0b08097001100be000800b013209e414a80290026003c33c8c3b0efa1dec3ae801d182e01dc3388195005b046c227800280530034005800100260264043802d052a39cc0148a3f010209644148011122e265424788fc805300340008087005a39cc0058099052a0ec4002801f082a004c00780930dc201dc0148db31c8a115c72e88290112048404b88fb07b2059452d402d8762029c3f0401b922a246473880fd1ce9004e00980870dce00340334013938637f4009400d9416003200bc7bb00750036006802d002e004e009803e802f021c006802d0126004401280dd006d0036006802d005d003600d802d001e002c04c8011132a23840008e4b047a23f4024800d00ee04e4628884d002d01264d080031346031c73a401b805a006c01fcdb50001006e00d8695010d006e1d8801a80731b840434037801e23f44ac89a300722382016c03f005a00dc2b5804b18b21abc2d34037807e00b40068a0b09be0ec4000807f006e389c0f4403f805a0034029800f0126002c04c867912de23d4222811b0dc21a34028800314161f8446c807d00021f4c14a86fe8077163c0d3858c805b021c5058005003e018c014c077001e115c42f80010126002c04c884901fe05a4527400f812632dc014804d019209640008093009219e404d811b0002024c007898d009a032401f88f9001602640728955029600ec205802d009e15ac0c3870f18fe01da027c0e5081600b42b584f102fe28743638536805b0ec403f803717d6389c0278076801f024c02a802d001e0164014804d01920964006806381e201da016cdfd017a004a014c0930052003c203802d199a024c0148059001d00b60498029001e00b402cc66d131100b6049898700160264014800f0536013447c824f044a244c13c81811c0a083c110898c8053013404988f9049e002c04c8055147e1b9c370898d00ee09fc0168029130d00b602a8a410ad62fa401640558126259c029c6770001013e4c6800b0132262c0018e1e805300a40c6404d812623745058093009e01344c4404f8016024c46e8423000200a404988f9009e003445c8053130e15ac38781e880a7024c48982470016123c04c405180e61d1a027c09311ba01dc027804d0ef6262400088f90846002c04c8595131a15bc5a581e8809f024c46e800b013200745058912809b024c6ab40398c62378c0108994805b0044012c9590126004c4d188fd1312154c00580990cf2392c04d811b004215fc4ca80250efa1dec3bf875d14862bc42db8189007239fc03b85f511c203cc5ac4025841e002c04c8c3b19da245c73f88e08027004c20585a9010d004e00680770126002c04c8013141600444c488fd11c225641278401004a005c4268000804b0584127800b013233c4654877d08a62cd406a4013802628fc373814c8027003403b867900020964012867108a6046c33a86e700260552012c40b07620f5c6e380df0201004e34a81f108160ec400986950afe1c3c520805500fe096443880ee80271a54048800b150a1b9c305810b116a013436c83b1081617740fc81f30a4e144c4278bdc802319d4000400b80a60984029800b0732270a005c0531386002c03b86930389002e027801100a60004009800b0371004e0298ed2801700b4029801102ca04e417087c900a2001400f86a3009e102c1d880030002115c5e887ed171e142c16a8dc707b2067404b8baf00b206840058e890d3200145a8802502ee004a02cc165027221e433a8e7680a3014c4e1404f80a60502009c319068236ea008c01100a602dc0a640118762004402980c313850046008840b0762014c01680131c6a2b9c02783d907ae0164028846b08ea0704046807103860ad41364059802638d411583b1002638d402c840b07b2)) (q (ReplayFast.packedGroup 5 0x270a00fc061000e007c50d802f1896270a00fc9c3007a012c02f811b0006001c0308bbf003e000401c848709e20a6c00a801b005a312c019802500d21b143fe8af10f422b92016c039090e0a6c13c85e70bb6277c01280690d8a1fec3fc87ff10021d7439e87ad0e22087c0168097033e00da00fc061000e014c00f8c4b0089012e01e811b00c2001c02a802f00962fd2026c68d02fe13cc30d85a50226340c02b404b9896001a01bc0390022058401b801b007e01740b08657009e0b02016c0fb1c11001e020868d1b1a001a00ccab50035001e01e8025007a000c018800700be00643bd82790052352401d4019800600c401e800700be019c0054007800e005e1d8800c801f005c339800e800f0104006801908120684003804a8033010400c8beb0025006601e801b0082013401280610072002c0018031005a006401d404b80960134346805100b10186525804080bb0e5424284d280a3068402886670bba058c44640598bda02e2022c02f0d7100ce2d780230066314c00940338b5e016401080331b3a0102011c0330b5e008c378805c8067004c030800b0b5e314c030800b19ee011401d80290086046c02c80210d1a009400a8061001600b401c85af003601ac019805e80d7083c14a8279187637443bf858903350116030800b0b5e314c021811b00c2002c278805900421a340224063801e19d4014406180c2018a033c75b182e00ea031c04302350186282805d03ae008a02ec02d004a16c40054059805a16cc012405781b60c32027c45500ad00c601e8014800f013c33380070bb200c202bc4590211015634987da803f11a400f40538d22007a028c699032d013e34e87b2809b1a646c6404b88f60432000c00100e9008e000802280930004075404380021dba020c0010ac500fe000886c8077000448140398002263a01bc001107d00be00086f8805b00044d64029800224d2012c0011365008600089b8803700044af4017800225c200ac0011239004600088e6801f00044d2400b8002266a002c00107220014305869509f2169406d8005022613e434a8a97061a0b2c1c28b51060500160058695000a173c0088013001e192c2cb862d047e27ea009c0010721004600082430002182c34a800513ca03dc325839109f22a540218d20801f1a54028400d8002090a005c0010c161a5437587d50485002614482bd1aba2c52001cd89000300245df800900260034007800b000a007c3ef8011002e00042828cf70ad6015c37080771c8a115c11c85af00de1dec3d382a51aaa00bc4874001802e004c00680090016026404980050fbe007c0008e7300422054068891511da) (q (ReplayFast.packedGroup 3 0x58458280090fe61a64388805f118a00a200bc0050026010430880650ad200d400b86eb0942104c6af83ea802f005c00940198c0a047c0b54017800a010430880650ad200d405684f10c0e0ec4206805b00da2ab409480a10091001600b803d002a002c0208005008e008c02f8013007600ac00c4017807a00e40038041004e0054005843b0075003e0ea803a800f0084003803d001e33dc031400f800e007c346801709e62d4401e8007003e005c00785d10099005e001803d002e00cc0308007003e2af4012801500be09e401c801b073e00ec27087d30e22352401440178026001c00f801702ad007e003801f19ee) (ReplayFast.packedGroup 2 0x60004009800509e200f4021811b0ace0032000c03d005200040128015000e017c00e82950ef630ec01d4005807a00540008025000e003c00540018002003400280130ad213c40208611152a006401e80170022001400984f10082181c30880070062009c01c803f08ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398605 : (runProg 6 (evenMask 217) (s2398605,get4 s2398605 0) p2398605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1341 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  intro h32 h59 h64 h82 h84 h89 h91 h94 h96 h106 h122
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398605 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3886,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1156 71),Z2241,Z2812⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3972,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1487,Z2382,Z3097⟩,⟨⟨(R Z602 u5 5),(R Z4044 u84 84),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1789,(R u121 Z2532 121),Z3319⟩,⟨⟨Z860,Z4137,Z860,Z860⟩,(R u71 Z1993 71),(R Z2697 u84 84),Z3618⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3916,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z1293 u25 25) u58 58),(R u106 Z2264 106),Z2846⟩,⟨⟨(R u106 Z451 106),Z3988,(R u106 Z451 106),(R u106 Z451 106)⟩,(R u32 Z1541 32),Z2414,Z3155⟩,⟨⟨(R u6 Z653 6),Z4062,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1837,(R (R Z2593 u82 82) u122 122),Z3382⟩,⟨⟨Z976,Z4153,Z976,Z976⟩,Z2033,Z2745,Z3746⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3934,(R Z190 u84 84),(R Z190 u84 84)⟩,Z1383,Z2306,(R Z2885 u64 64)⟩,⟨⟨(R Z521 u91 91),Z4008,(R Z521 u91 91),(R Z521 u91 91)⟩,(R (R u32 Z1613 32) u64 64),Z2435,(R u59 Z3228 59)⟩,⟨⟨(R u71 Z720 71),Z4082,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1883,Z2648,Z3460⟩,⟨(R Z1051 u69 69),(R u121 Z2109 121),Z2767,Z3806⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3951,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1431,Z2345,(R u121 Z2942 121)⟩,⟨⟨Z559,Z4026,Z559,Z559⟩,(R u106 Z1724 106),Z2475,Z3291⟩,⟨⟨(R u32 Z758 32),Z4111,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u70 Z1941 70),Z2664,Z3569⟩,⟨(R (R Z1105 u82 82) u94 94),Z2188,Z2793,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3901,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u32 Z1174 32),(R u106 Z2251 106),Z2833⟩,⟨⟨(R u1 Z370 1),Z3976,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 Z1494 32),Z2386,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z618,(R Z4048 u91 91),Z618,Z618⟩,Z1799,Z2560,Z3331⟩,⟨⟨Z903,Z4141,Z903,Z903⟩,(R u71 Z2000 71),Z2704,Z3633⟩⟩,⟨⟨⟨Z88,Z3922,Z88,Z88⟩,(R (R (R Z1319 u82 82) u89 89) u122 122),Z2269,Z2855⟩,⟨⟨(R u106 Z463 106),Z3996,(R u106 Z463 106),(R u106 Z463 106)⟩,Z1560,Z2419,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z670 70),(R Z4068 u91 91),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1847,Z2623,Z3388⟩,⟨⟨Z1019,Z4157,Z1019,Z1019⟩,Z2054,Z2750,Z3760⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3938,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u32 Z1387 32),Z2324,Z2893⟩,⟨⟨Z527,Z4012,Z527,Z527⟩,(R u65 Z1676 65),Z2446,Z3240⟩,⟨⟨(R u71 Z727 71),Z4086,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1895,Z2652,Z3505⟩,⟨(R Z1056 u69 69),(R u106 Z2152 106),Z2776,Z3827⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3960,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1453 u25 25) u61 61),(R u106 Z2361 106),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z567,Z4030,Z567,Z567⟩,(R u106 Z1736 106),Z2484,Z3296⟩,⟨⟨(R Z789 u96 96),Z4125,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u70 Z1949 70),Z2674,Z3577⟩,⟨(R u7 Z1124 7),(R Z2217 u123 123),Z2800,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3905 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1193,Z2255,Z2837⟩,⟨⟨(R u65 Z405 65),Z3980,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1506,Z2390,(R u121 Z3137 121)⟩,⟨⟨(R Z627 u69 69),Z4054,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1820,(R (R Z2565 u49 49) u58 58),Z3339⟩,⟨⟨Z924,Z4145,Z924,Z924⟩,Z2005,(R (R Z2725 u49 49) u61 61),Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3926,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1343 u25 25),Z2291,Z2859⟩,⟨⟨Z480,Z4000,Z480,Z480⟩,(R (R Z1582 u91 91) u96 96),Z2424,Z3187⟩,⟨⟨(R u7 Z688 7),(R Z4072 u91 91),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1851,Z2636,Z3422⟩,⟨⟨Z1034,Z4161,Z1034,Z1034⟩,(R u121 (R u106 Z2093 106) 121),Z2754,Z3764⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3943,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u32 Z1393 32),Z2328,Z2906⟩,⟨⟨Z545,Z4016,Z545,Z545⟩,(R u65 Z1685 65),(R Z2459 u64 64),Z3247⟩,⟨⟨Z735,Z4103,Z735,Z735⟩,(R u6 Z1918 6),Z2656,Z3514⟩,⟨(R u6 Z1071 6),(R u106 Z2161 106),Z2784,Z3831⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3964,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1477 u89 89) u94 94),(R u106 Z2366 106),(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z577,(R Z4034 u84 84),Z577,Z577⟩,Z1773,(R u121 Z2516 121),Z3304⟩,⟨⟨(R u1 Z798 1),Z4129,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u7 Z1967 7),Z2679,Z3596⟩,⟨(R u71 Z1142 71),(R Z2222 u123 123),Z2804,Z3878⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3909 u91 91),Z35,Z35⟩,Z1269,Z2259,Z2841⟩,⟨⟨Z433,Z3984,Z433,Z433⟩,(R u32 Z1537 32),Z2409,(R u121 Z3144 121)⟩,⟨⟨(R u6 Z647 6),Z4058,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1828,(R Z2588 u122 122),Z3373⟩,⟨⟨Z962,Z4149,Z962,Z962⟩,Z2022,Z2730,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3930,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1379,(R (R Z2301 u41 41) u61 61),(R Z2881 u64 64)⟩,⟨⟨Z501,Z4004,Z501,Z501⟩,(R u32 Z1598 32),Z2430,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R u7 Z706 7),(R Z4076 u91 91),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1869,(R Z2644 u123 123),Z3436⟩,⟨⟨Z1041,Z4165,Z1041,Z1041⟩,(R u121 Z2102 121),Z2758,Z3783⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3947,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R (R Z1422 u84 84) u91 91) u96 96),Z2333,Z2910⟩,⟨⟨Z552,Z4022,Z552,Z552⟩,Z1696,Z2464,(R Z3259 u123 123)⟩,⟨⟨(R u32 Z749 32),Z4107,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1926,Z2660,Z3563⟩,⟨Z1079,(R (R u106 Z2167 106) u122 122),Z2788,Z3860⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3968,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u32 Z1482 32),Z2371,Z3052⟩,⟨⟨Z590,(R Z4040 u84 84),Z590,Z590⟩,Z1778,(R u121 Z2525 121),(R Z3315 u96 96)⟩,⟨⟨(R (R Z840 u82 82) u89 89),Z4133,(R (R Z840 u82 82) u89 89),(R (R Z840 u82 82) u89 89)⟩,(R u7 Z1976 7),Z2687,Z3614⟩,⟨(R u71 Z1150 71),Z2230,Z2808,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3896,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1158,Z2242,Z2813⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3973,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1488,Z2383,Z3098⟩,⟨⟨Z610,(R Z4045 u84 84),Z610,Z610⟩,Z1794,Z2537,Z3320⟩,⟨⟨Z863,Z4138,Z863,Z863⟩,(R u71 Z1994 71),(R Z2698 u84 84),Z3619⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3919,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R Z1294 u25 25) u58 58),(R u106 Z2265 106),Z2847⟩,⟨⟨(R u106 Z454 106),Z3991,(R u106 Z454 106),(R u106 Z454 106)⟩,(R u32 Z1544 32),Z2415,Z3158⟩,⟨⟨(R u70 Z661 70),(R Z4063 u91 91),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1839,Z2594,Z3384⟩,⟨⟨Z977,Z4154,Z977,Z977⟩,Z2042,Z2747,Z3756⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3935,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1384,Z2311,Z2886⟩,⟨⟨(R Z524 u91 91),Z4009,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u1 Z1647 1),Z2436,Z3231⟩,⟨⟨(R u71 Z721 71),Z4083,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1886,Z2649,Z3488⟩,⟨(R Z1053 u69 69),(R u106 Z2145 106),Z2768,Z3816⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3955,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1442,(R Z2351 u42 42),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨Z561,Z4027,Z561,Z561⟩,(R u106 Z1727 106),Z2477,Z3292⟩,⟨⟨Z766,Z4112,Z766,Z766⟩,(R u70 Z1944 70),Z2665,Z3570⟩,⟨Z1110,Z2201,Z2794,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3902,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1176,(R u106 Z2252 106),Z2834⟩,⟨⟨(R u1 Z373 1),Z3977,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 Z1496 32),Z2387,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z619,Z4049,Z619,Z619⟩,Z1810,(R (R Z2562 u49 49) u58 58),Z3333⟩,⟨⟨Z905,Z4142,Z905,Z905⟩,(R u71 Z2002 71),Z2716,Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3923,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),Z2274,Z2856⟩,⟨⟨(R u106 Z466 106),Z3997,(R u106 Z466 106),(R u106 Z466 106)⟩,Z1575,Z2420,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u70 Z674 70),(R Z4069 u91 91),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1848,Z2624,Z3390⟩,⟨⟨Z1022,Z4158,Z1022,Z1022⟩,Z2059,Z2751,Z3761⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3940,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u32 Z1388 32),Z2325,Z2896⟩,⟨⟨Z534,Z4013,Z534,Z534⟩,(R u65 Z1679 65),Z2453,Z3241⟩,⟨⟨(R u71 Z729 71),Z4087,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1900 u69 69),Z2653,Z3509⟩,⟨Z1057,(R u106 Z2154 106),Z2780,Z3828⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3961,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1468,(R u106 Z2362 106),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z574,Z4031,Z574,Z574⟩,Z1742,Z2485,Z3298⟩,⟨⟨(R Z791 u96 96),Z4126,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u70 Z1950 70),Z2675,Z3589⟩,⟨(R u7 Z1127 7),(R Z2219 u123 123),Z2801,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3906 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1210 u84 84) u96 96),Z2256,Z2838⟩,⟨⟨(R u65 Z412 65),(R Z3981 u84 84),(R u65 Z412 65),(R u65 Z412 65)⟩,Z1534,Z2394,(R u121 Z3138 121)⟩,⟨⟨(R Z628 u69 69),Z4055,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1823,Z2570,Z3341⟩,⟨⟨Z937,Z4146,Z937,Z937⟩,Z2011,(R (R Z2726 u49 49) u61 61),Z3660⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3927,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1375,(R (R Z2297 u41 41) u61 61),Z2863⟩,⟨⟨Z484,Z4001,Z484,Z484⟩,(R (R Z1583 u91 91) u96 96),Z2425,Z3198⟩,⟨⟨(R u7 Z694 7),(R Z4073 u91 91),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1852,Z2639,Z3425⟩,⟨⟨Z1035,Z4162,Z1035,Z1035⟩,(R u121 (R u106 Z2096 106) 121),Z2755,Z3776⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3944,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u32 Z1394 32),Z2329,Z2907⟩,⟨⟨Z548,(R Z4017 u91 91),Z548,Z548⟩,Z1687,(R Z2460 u64 64),Z3251⟩,⟨⟨Z739,Z4104,Z739,Z739⟩,(R u6 Z1923 6),Z2657,Z3515⟩,⟨(R u6 Z1073 6),(R (R u106 Z2164 106) u122 122),Z2785,Z3832⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3965,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1478 u94 94),(R u106 Z2367 106),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z578,(R Z4036 u84 84),Z578,Z578⟩,Z1774,(R u121 Z2519 121),Z3307⟩,⟨⟨(R u65 Z830 65),Z4130,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u7 Z1968 7),Z2681,Z3602⟩,⟨(R u71 Z1144 71),Z2223,Z2805,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3910 u91 91),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1290 u25 25),(R u106 Z2260 106),Z2843⟩,⟨⟨(R Z443 u42 42),(R Z3985 u91 91),(R Z443 u42 42),(R Z443 u42 42)⟩,(R u32 Z1538 32),Z2410,(R u121 Z3148 121)⟩,⟨⟨(R u6 Z648 6),Z4059,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1830,(R (R Z2589 u82 82) u122 122),Z3375⟩,⟨⟨Z972,Z4150,Z972,Z972⟩,Z2023,Z2736,Z3733⟩⟩,⟨⟨⟨Z161,Z3931,Z161,Z161⟩,(R u32 Z1380 32),Z2303,Z2882⟩,⟨⟨Z504,Z4005,Z504,Z504⟩,(R (R u32 Z1609 32) u64 64),Z2431,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z709,Z4078,Z709,Z709⟩,(R Z1874 u5 5),(R Z2645 u123 123),Z3437⟩,⟨⟨Z1043,Z4166,Z1043,Z1043⟩,(R u121 Z2104 121),Z2760,Z3801⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3948,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R (R Z1423 u84 84) u91 91) u96 96),Z2337,Z2911⟩,⟨⟨Z553,Z4023,Z553,Z553⟩,Z1705,Z2466,(R Z3260 u123 123)⟩,⟨⟨(R u32 Z751 32),Z4108,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u70 Z1935 70),Z2661,Z3564⟩,⟨(R u70 Z1086 70),(R (R u106 Z2168 106) u122 122),Z2790,Z3861⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3969,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 Z1483 32),(R u106 Z2372 106),(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z596,(R Z4041 u84 84),Z596,Z596⟩,Z1780,(R u121 Z2528 121),(R Z3316 u96 96)⟩,⟨⟨Z847,Z4134,Z847,Z847⟩,(R u7 Z1978 7),Z2690,Z3615⟩,⟨(R u71 Z1152 71),Z2232,Z2809,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3897,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u32 Z1168 32),Z2243,Z2817⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3974,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1490,Z2384,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z612,(R Z4046 u84 84),Z612,Z612⟩,Z1795,Z2541,Z3321⟩,⟨⟨Z868,Z4139,Z868,Z868⟩,(R u71 Z1997 71),(R Z2699 u84 84),Z3620⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3920,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),Z2266,Z2849⟩,⟨⟨(R u106 Z457 106),Z3992,(R u106 Z457 106),(R u106 Z457 106)⟩,Z1545,Z2416,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z664 70),(R Z4065 u91 91),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1841,Z2613,Z3385⟩,⟨⟨Z1004,Z4155,Z1004,Z1004⟩,Z2043,Z2748,Z3757⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3936,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1385,Z2317,Z2890⟩,⟨⟨(R Z525 u91 91),Z4010,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u65 Z1670 65),Z2437,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z723 71),Z4084,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1889,Z2650,Z3495⟩,⟨(R Z1054 u69 69),(R u106 Z2148 106),Z2770,Z3823⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3956,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1450 u25 25) u61 61),(R u106 Z2356 106),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z564,Z4028,Z564,Z564⟩,(R u106 Z1730 106),Z2482,Z3293⟩,⟨⟨Z772,Z4123,Z772,Z772⟩,(R u70 Z1946 70),Z2666,Z3574⟩,⟨(R u7 Z1120 7),Z2207,Z2796,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3903,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1178 32),(R u106 Z2253 106),Z2835⟩,⟨⟨(R u65 Z396 65),Z3978,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 Z1497 32),Z2388,(R u121 Z3132 121)⟩,⟨⟨Z622,Z4051,Z622,Z622⟩,Z1814,(R (R Z2563 u49 49) u58 58),Z3335⟩,⟨⟨Z907,Z4143,Z907,Z907⟩,(R u71 Z2003 71),(R (R Z2721 u49 49) u61 61),Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3924,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1339,Z2276,Z2857⟩,⟨⟨Z468,Z3998,Z468,Z468⟩,Z1576,Z2421,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u70 Z677 70),(R Z4070 u91 91),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1849,Z2626,Z3415⟩,⟨⟨(R Z1027 u5 5),Z4159,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z2060,Z2752,Z3762⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3941,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1389,Z2326,Z2899⟩,⟨⟨Z537,Z4014,Z537,Z537⟩,(R u65 Z1681 65),(R Z2456 u64 64),Z3245⟩,⟨⟨(R u71 Z730 71),Z4088,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1901 u69 69),Z2654,Z3510⟩,⟨(R u6 Z1063 6),(R u106 Z2156 106),Z2782,Z3829⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3962,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1475 u89 89) u94 94),Z2363,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z575,(R Z4032 u84 84),Z575,Z575⟩,Z1746,Z2486,Z3301⟩,⟨⟨Z792,Z4127,Z792,Z792⟩,(R u70 Z1951 70),Z2676,Z3591⟩,⟨(R u7 Z1130 7),(R Z2220 u123 123),Z2802,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3907,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1214 u84 84) u96 96),Z2257,Z2839⟩,⟨⟨(R Z417 u89 89),(R Z3982 u84 84),(R Z417 u89 89),(R Z417 u89 89)⟩,(R u32 Z1535 32),Z2398,(R u121 Z3142 121)⟩,⟨⟨Z633,Z4056,Z633,Z633⟩,Z1824,Z2573,Z3351⟩,⟨⟨(R (R Z945 u84 84) u91 91),Z4147,(R (R Z945 u84 84) u91 91),(R (R Z945 u84 84) u91 91)⟩,Z2016,Z2728,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3928,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u32 Z1376 32),(R (R Z2299 u41 41) u61 61),Z2869⟩,⟨⟨Z496,Z4002,Z496,Z496⟩,(R (R Z1585 u91 91) u96 96),Z2427,(R Z3205 u122 122)⟩,⟨⟨(R u7 Z700 7),(R Z4074 u91 91),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1860,(R Z2641 u123 123),Z3433⟩,⟨⟨Z1037,Z4163,Z1037,Z1037⟩,(R u121 (R u106 Z2098 106) 121),Z2756,Z3778⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3945 u84 84),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1395,Z2331,Z2908⟩,⟨⟨Z550,Z4018,Z550,Z550⟩,Z1693,(R Z2461 u64 64),Z3257⟩,⟨⟨(R u32 Z745 32),Z4105,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u6 Z1924 6),Z2658,Z3524⟩,⟨(R u6 Z1074 6),(R u106 Z2165 106),Z2786,Z3854⟩⟩,⟨⟨⟨Z315,Z3966,Z315,Z315⟩,(R (R Z1479 u89 89) u94 94),(R u106 Z2368 106),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z579,(R Z4038 u84 84),Z579,Z579⟩,Z1775,(R u121 Z2522 121),(R Z3313 u96 96)⟩,⟨⟨(R u65 Z834 65),Z4131,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u7 Z1973 7),Z2684,Z3610⟩,⟨(R u71 Z1146 71),Z2228,Z2806,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3911,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z1291 u25 25) u58 58),(R u106 Z2261 106),Z2844⟩,⟨⟨(R Z446 u42 42),(R Z3986 u91 91),(R Z446 u42 42),(R Z446 u42 42)⟩,(R u32 Z1539 32),Z2411,(R u121 Z3149 121)⟩,⟨⟨(R u6 Z650 6),Z4060,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1831,(R (R Z2591 u82 82) u122 122),Z3376⟩,⟨⟨Z973,Z4151,Z973,Z973⟩,Z2025,Z2738,Z3735⟩⟩,⟨⟨⟨Z163,Z3932,Z163,Z163⟩,(R u32 Z1381 32),Z2304,(R Z2883 u64 64)⟩,⟨⟨Z507,Z4006,Z507,Z507⟩,(R (R u32 Z1610 32) u64 64),Z2432,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u71 Z714 71),Z4080,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1880,(R Z2646 u123 123),Z3439⟩,⟨⟨Z1045,Z4167,Z1045,Z1045⟩,(R u121 Z2106 121),Z2762,Z3803⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3949 u91 91),(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R (R Z1426 u84 84) u91 91) u96 96),Z2339,(R u121 Z2939 121)⟩,⟨⟨Z554,Z4024,Z554,Z554⟩,(R Z1715 u42 42),Z2467,(R Z3262 u123 123)⟩,⟨⟨Z752,Z4109,Z752,Z752⟩,(R u70 Z1938 70),Z2662,Z3566⟩,⟨(R u70 Z1093 70),(R (R u106 Z2169 106) u122 122),Z2791,Z3862⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3970,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u32 Z1484 32),(R u106 Z2374 106),Z3095⟩,⟨⟨Z599,(R Z4042 u84 84),Z599,Z599⟩,Z1784,(R u121 Z2529 121),Z3317⟩,⟨⟨Z856,Z4135,Z856,Z856⟩,(R u71 Z1988 71),(R Z2695 u84 84),Z3616⟩,⟨(R u71 Z1153 71),Z2233,Z2810,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3900,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u32 Z1172 32),(R u106 Z2250 106),Z2818⟩,⟨⟨Z368,Z3975,Z368,Z368⟩,(R u32 Z1492 32),Z2385,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z616,(R Z4047 u84 84),Z616,Z616⟩,Z1798,Z2557,Z3328⟩,⟨⟨Z898,Z4140,Z898,Z898⟩,(R u71 Z1999 71),Z2700,Z3632⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3921,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R (R Z1318 u89 89) u94 94) u122 122),Z2268,Z2850⟩,⟨⟨(R u106 Z460 106),Z3995,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1546,Z2418,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z668 70),(R Z4067 u91 91),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1846,Z2621,Z3386⟩,⟨⟨Z1013,Z4156,Z1013,Z1013⟩,Z2049,Z2749,Z3759⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3937,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u32 Z1386 32),Z2323,Z2891⟩,⟨⟨(R Z526 u91 91),Z4011,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u65 Z1673 65),Z2444,Z3239⟩,⟨⟨(R u71 Z726 71),Z4085,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1892,Z2651,Z3498⟩,⟨(R Z1055 u69 69),(R u106 Z2150 106),Z2771,Z3826⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3959,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1451 u25 25) u61 61),(R u106 Z2360 106),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z565,Z4029,Z565,Z565⟩,(R u106 Z1733 106),Z2483,Z3295⟩,⟨⟨(R Z786 u96 96),Z4124,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u70 Z1947 70),Z2667,Z3575⟩,⟨(R u7 Z1122 7),Z2214,Z2797,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3904,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u32 Z1181 32),Z2254,Z2836⟩,⟨⟨(R u65 Z399 65),Z3979,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1499,Z2389,(R u121 Z3136 121)⟩,⟨⟨Z625,Z4053,Z625,Z625⟩,Z1817,(R Z2564 u49 49),Z3337⟩,⟨⟨Z921,Z4144,Z921,Z921⟩,(R u71 Z2004 71),(R (R Z2722 u49 49) u61 61),Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3925,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u59 Z1341 59),Z2278,Z2858⟩,⟨⟨Z474,Z3999,Z474,Z474⟩,(R (R Z1581 u91 91) u96 96),Z2422,Z3186⟩,⟨⟨Z686,(R Z4071 u91 91),Z686,Z686⟩,Z1850,Z2630,Z3417⟩,⟨⟨Z1032,Z4160,Z1032,Z1032⟩,Z2061,Z2753,Z3763⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3942,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u32 Z1392 32),Z2327,Z2903⟩,⟨⟨Z544,(R Z4015 u84 84),Z544,Z544⟩,(R u65 Z1682 65),(R Z2458 u64 64),Z3246⟩,⟨⟨(R u71 Z732 71),Z4089,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u6 Z1912 6),Z2655,Z3512⟩,⟨(R u6 Z1067 6),(R u106 Z2158 106),Z2783,Z3830⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3963,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1476 u89 89) u94 94),Z2365,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z576,(R (R Z4033 u84 84) u91 91),Z576,Z576⟩,Z1754,Z2487,Z3302⟩,⟨⟨(R u1 Z795 1),Z4128,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1952,Z2678,Z3593⟩,⟨(R u71 Z1139 71),(R Z2221 u123 123),Z2803,Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3908,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1215 u84 84) u96 96),Z2258,Z2840⟩,⟨⟨Z421,Z3983,Z421,Z421⟩,(R u32 Z1536 32),Z2408,(R u121 Z3143 121)⟩,⟨⟨(R u6 Z642 6),Z4057,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1825,Z2579,Z3372⟩,⟨⟨(R (R Z949 u84 84) u91 91),Z4148,(R (R Z949 u84 84) u91 91),(R (R Z949 u84 84) u91 91)⟩,Z2019,Z2729,Z3675⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3929,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1377,(R Z2300 u61 61),(R Z2880 u64 64)⟩,⟨⟨Z500,Z4003,Z500,Z500⟩,(R Z1586 u91 91),Z2429,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R u7 Z704 7),(R Z4075 u91 91),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1866,(R Z2642 u123 123),Z3434⟩,⟨⟨Z1039,Z4164,Z1039,Z1039⟩,(R u121 (R u106 Z2100 106) 121),Z2757,Z3780⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3946 u84 84),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1417,Z2332,Z2909⟩,⟨⟨Z551,Z4020,Z551,Z551⟩,Z1694,Z2462,(R Z3258 u123 123)⟩,⟨⟨Z746,Z4106,Z746,Z746⟩,(R u6 Z1925 6),Z2659,Z3531⟩,⟨(R u6 Z1077 6),(R (R u106 Z2166 106) u122 122),Z2787,Z3859⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3967,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1480 u89 89),Z2369,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z580,(R Z4039 u84 84),Z580,Z580⟩,Z1777,(R u121 Z2523 121),(R Z3314 u96 96)⟩,⟨⟨(R u65 Z837 65),Z4132,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u7 Z1974 7),Z2685,Z3611⟩,⟨(R u71 Z1148 71),Z2229,Z2807,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3915,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z1292 u25 25) u58 58),(R u106 Z2263 106),Z2845⟩,⟨⟨Z450,Z3987,Z450,Z450⟩,(R u32 Z1540 32),Z2413,(R u121 Z3150 121)⟩,⟨⟨(R u6 Z651 6),Z4061,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1833,(R (R Z2592 u82 82) u122 122),Z3378⟩,⟨⟨Z975,Z4152,Z975,Z975⟩,Z2028,Z2739,Z3737⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3933,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u32 Z1382 32),Z2305,(R Z2884 u64 64)⟩,⟨⟨Z513,Z4007,Z513,Z513⟩,(R (R u32 Z1612 32) u64 64),Z2433,Z3211⟩,⟨⟨(R u71 Z717 71),Z4081,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1881,Z2647,Z3446⟩,⟨Z1048,(R u121 Z2107 121),Z2764,Z3805⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3950 u91 91),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1428,Z2343,(R u121 Z2940 121)⟩,⟨⟨Z556,Z4025,Z556,Z556⟩,(R u106 Z1721 106),Z2469,(R Z3263 u123 123)⟩,⟨⟨(R u32 Z755 32),Z4110,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u70 Z1940 70),Z2663,Z3568⟩,⟨(R u70 Z1099 70),Z2170,Z2792,Z3863⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3971,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u32 Z1485 32),Z2379,Z3096⟩,⟨⟨(R Z601 u5 5),(R Z4043 u84 84),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1786,(R u121 Z2531 121),Z3318⟩,⟨⟨Z858,Z4136,Z858,Z858⟩,(R u71 Z1991 71),(R Z2696 u84 84),Z3617⟩,⟨(R u71 Z1155 71),Z2240,Z2811,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398605 ok2398605)
