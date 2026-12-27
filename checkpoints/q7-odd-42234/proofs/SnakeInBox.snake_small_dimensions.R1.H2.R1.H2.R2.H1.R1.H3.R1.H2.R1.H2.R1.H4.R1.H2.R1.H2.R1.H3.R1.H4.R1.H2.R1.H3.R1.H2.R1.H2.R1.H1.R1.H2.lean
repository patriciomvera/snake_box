import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2431402 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 136354877866086) (lf 1204357) (lf 1204357)) (lf 68723839311925) (lf 53332690001951) (lf 3342663)) (node (lf 117110136316053) (lf 55531042086981) (lf 128108608430249) (lf 1187973)) (node (lf 14966579351) (lf 14832738501) (lf 1085498367919390896) (lf 17046839422)) (node (lf 103366442524836) (lf 53332287348809) (lf 8523817073) (lf 1523808))) (node (node (lf 1188989885655154697) (lf 139101174472861) (lf 1603345245998456900) (lf 3490135)) (node (lf 13745439023113) (lf 8412670172896167501956) (lf 8255299693) (lf 16912523388)) (node (lf 1035927981531652230) (lf 1712209) (lf 7852433461) (lf 139648178307096)) (node (lf 35737953558581) (lf 119311441764553) (lf 14167666970339759226944) (lf 138551351017536))) (node (node (lf 148439304486928) (lf 140200686117047) (lf 131407143297191) (lf 3408231)) (node (lf 120407194837147) (lf 99135754527523827993837576) (lf 139104396091565) (lf 15436144742)) (node (lf 12684992677) (lf 48933972254741) (lf 16712016057) (lf 100067638165556)) (node (lf 66524816023593) (lf 122610379350171) (lf 3211535) (lf 126458065109076))) (node (node (lf 10134659219) (lf 106115691421881) (lf 62129454227497) (lf 3375481)) (node (lf 12684894365) (lf 1663051) (lf 140203907735759) (lf 14228267092)) (node (lf 132503030849705) (lf 52232641470535) (lf 16980345020) (lf 109963377180726)) (node (lf 106115288604825) (lf 121510733455565) (lf 3424565) (lf 131956025983066)))) (node (node (node (node (lf 1597587) (lf 138554572243056) (lf 1597587) (lf 1597587)) (lf 106115557187757) (lf 140202699612375) (lf 3490121)) (node (lf 7822230220957683957892) (lf 125907571876035) (lf 136904835899593) (lf 12214902838)) (node (lf 725166411895472272) (lf 6375989319) (lf 958547) (lf 12483493912)) (node (lf 846777897163456660) (lf 48934106505241) (lf 8523751489) (lf 16644522104))) (node (node (lf 7379454313395251101828) (lf 9298010295745849426076) (lf 129757943210180) (lf 3440987)) (node (lf 119307280507029) (lf 56630687948871) (lf 1630370142700273738) (lf 10201653272)) (node (lf 97318121824421) (lf 132505178595533) (lf 2039991) (lf 105564391079976)) (node (lf 35737953558569) (lf 119311441666201) (lf 3514795) (lf 119860189937736))) (node (node (lf 1433735) (lf 140200551866543) (lf 62129454243941) (lf 3539303)) (node (lf 120409073901723) (lf 128107132035271) (lf 1135039063399366828) (lf 17046757502)) (node (lf 11879702695) (lf 102762974708232082422267924) (lf 1024123) (lf 116560312827956)) (node (lf 101717107974297) (lf 122060556427418) (lf 3375385) (lf 139652204838996))) (node (node (lf 1220629) (lf 7121298999747529801888) (lf 66528037642313) (lf 3187075)) (node (lf 14832607389) (lf 120410282221763) (lf 1144046262788341966) (lf 786449)) (node (lf 132504104607917) (lf 12617996333166656897046) (lf 8523735103) (lf 12214599734)) (node (lf 7084382990303170461848) (lf 139103053766813) (lf 3359031) (lf 15301640288)))) (node (node (node (node (lf 1351813) (lf 139654889193596) (lf 1351813) (lf 1351813)) (lf 103916399665309) (lf 1144036915530023070) (lf 3424597)) (node (lf 1252030385236410391) (lf 117111747322053) (lf 136905372803241) (lf 14228168788)) (node (lf 125906229469349) (lf 14027448519) (lf 8121131109) (lf 117657945423896)) (node (lf 170428060852246) (lf 53332287332377) (lf 8389599297) (lf 116561118134336))) (node (node (lf 1679505) (lf 69823350956087) (lf 1062977070777794724) (lf 3514795)) (node (lf 119309428007061) (lf 127007083520195) (lf 8389501029) (lf 1523847)) (node (lf 8560118009301034123428) (lf 1080978823360118928) (lf 1892567) (lf 119858042454056)) (node (lf 66524279136297) (lf 136903762026649) (lf 3227913) (lf 131954818023496))) (node (node (lf 1695919) (lf 9371810785588751548574) (lf 66528037642343) (lf 3482023)) (node (lf 1946378261) (lf 114912455598217) (lf 1957999) (lf 12080783412)) (node (lf 16040452263) (lf 119311307415701) (lf 1007707) (lf 125356405981236)) (node (lf 136902151184567) (lf 53332555817045) (lf 3162395) (lf 126458199326806))) (node (node (lf 1243039678521868309) (lf 869299194036617376) (lf 132506789404901) (lf 3441021)) (node (lf 10805829787) (lf 5167996997) (lf 1144045712428351662) (lf 15436226662)) (node (lf 8855301943827497320592) (lf 14967038103) (lf 17114718399) (lf 136351656640566)) (node (lf 105016045559963) (lf 995415378645057692) (lf 3506487) (lf 16912449632)))) (node (node (node (lf 1368199) (lf 106115557138605) (lf 1876069) (lf 3359063)) (node (lf 100615985504407) (lf 7822338331541218279556) (lf 9150666052579048063144) (lf 15301910628)) (node (lf 1026919682362613892) (lf 16040714443) (lf 8389566549) (lf 126454038577176)) (node (lf 12819292311) (lf 66526963769417) (lf 8121098337) (lf 125357211287616))) (node (node (lf 1417373) (lf 106115691405471) (lf 196819561537606) (lf 3457381)) (node (lf 7969822190145161576584) (lf 8486466157489704943750) (lf 139104396091621) (lf 14362402902)) (node (lf 8560118009301034107016) (lf 6107619411) (lf 2039929) (lf 131952670539816)) (node (lf 31339638497305) (lf 1117012018962432152) (lf 3244301) (lf 117661971955796))) (node (node (lf 1187977) (lf 1581121) (lf 66527500754985) (lf 3473779)) (node (lf 10537361557) (lf 8560226109437932765320) (lf 8523735143) (lf 12885426193)) (node (lf 62126769446953) (lf 118761551593620) (lf 114852565098911132447113276) (lf 138550545711156)) (node (lf 136902151184565) (lf 53332555767885) (lf 3457321) (lf 139652339056726))) (node (node (lf 117108525670547) (lf 13624729795) (lf 136905372803303) (lf 3473791)) (node (lf 10671579287) (lf 15906480331) (lf 132506789224625) (lf 16644186232)) (node (lf 11363716799950966136852) (lf 53332287348821) (lf 8523849849) (lf 13423296584)) (node (lf 12617998490) (lf 1826911) (lf 3350935) (lf 136354743648356))))) (node (node (node (node (node (lf 1597573) (lf 138553901154406) (lf 1597573) (lf 1597573)) (lf 68723570810909) (lf 69825364451415) (lf 3375433)) (node (lf 117110136348821) (lf 1459221259950293061) (lf 136905372803301) (lf 10201636888)) (node (lf 14966841503) (lf 15906480325) (lf 1085498367650955440) (lf 92369177608216)) (node (lf 103366442524820) (lf 66526963769431) (lf 8523817057) (lf 15302344804))) (node (node (lf 110512261243017) (lf 139100905971885) (lf 130307766132933) (lf 3539287)) (node (lf 84628054252200188107210772) (lf 1630279) (lf 7449976907) (lf 17046741118)) (node (lf 1384489) (lf 62128917192777) (lf 2089209) (lf 98967321215016)) (node (lf 31339772813353) (lf 136903762043093) (lf 3219847) (lf 139650862661696))) (node (node (lf 1433745) (lf 140200686117039) (lf 15503777959) (lf 3424615)) (node (lf 120407060603027) (lf 99135754527527676485877768) (lf 139104127590605) (lf 16107233392)) (node (lf 15906218149) (lf 102762974726248130400632900) (lf 16711884985) (lf 12483723316)) (node (lf 66524279021593) (lf 121510733373595) (lf 3260687) (lf 131955623329876))) (node (node (lf 10403094675) (lf 106115691421857) (lf 66527500738633) (lf 3408249)) (node (lf 14832378013) (lf 6107537483) (lf 140203907735727) (lf 14362001425)) (node (lf 132504104607919) (lf 47834326425623) (lf 139104060407996) (lf 116560447045686)) (node (lf 136902151184553) (lf 139103053766869) (lf 3473717) (lf 136354072559706)))) (node (node (node (node (lf 106662426886276) (lf 139654083887216) (lf 106662426886276) (lf 106662426886276)) (lf 106115557187741) (lf 140202699612367) (lf 3178833)) (node (lf 1237015) (lf 117111747289283) (lf 136904835899561) (lf 1523845)) (node (lf 864779649745649808) (lf 7449731143) (lf 1007699) (lf 105563317338136)) (node (lf 1499191) (lf 66526426882073) (lf 8523620417) (lf 16912957564))) (node (node (lf 147339658625040) (lf 9298023808193998979228) (lf 129757943210148) (lf 3490139)) (node (lf 119307817394327) (lf 1468229558850879559) (lf 1941613) (lf 11275395112)) (node (lf 128105521160359) (lf 132505178595529) (lf 2089191) (lf 109962437656616)) (node (lf 35737953558553) (lf 136903762043033) (lf 3547567) (lf 13422559304))) (node (node (lf 1695879) (lf 140200551866527) (lf 66527500755045) (lf 3391851)) (node (lf 120409073868947) (lf 128107668906183) (lf 1080994217999302828) (lf 10200743953)) (node (lf 12819243183) (lf 102762974726248130400518164) (lf 8389615707) (lf 117659824472116)) (node (lf 136901614297269) (lf 120960977551514) (lf 3408153) (lf 119861129461846))) (node (node (lf 29139004497941) (lf 869299194305118384) (lf 66528037642281) (lf 3219847)) (node (lf 2080595991) (lf 120410416439491) (lf 1144046262788341934) (lf 1187936)) (node (lf 132504104607913) (lf 12617969311018801217558) (lf 8523604031) (lf 125356540198966)) (node (lf 9150449853405433594024) (lf 139103053717709) (lf 3408183) (lf 15435874400)))) (node (node (node (lf 1613957) (lf 139100906021045) (lf 1144036915261587614) (lf 3473749)) (node (lf 87421443301523) (lf 125907840344261) (lf 132506789159081) (lf 14362386518)) (node (lf 125906229502117) (lf 14966989007) (lf 8121131093) (lf 119856968712216)) (node (lf 1396149973103861782) (lf 66526426865737) (lf 8389533793) (lf 117660629778496))) (node (node (lf 1286277) (lf 1432213955031851038) (lf 1892455) (lf 3375461)) (node (lf 6789122479188201341064) (lf 127007486189767) (lf 68727060930661) (lf 12886007872)) (node (lf 8560081976655523119240) (lf 1080978823225868432) (lf 1892535) (lf 11275075624)) (node (lf 66524279136281) (lf 136903761928345) (lf 3260681) (lf 136352864600136))) (node (node (lf 927837191354318982) (lf 9371810785588751483038) (lf 62129454243913) (lf 3359091)) (node (lf 4093878293) (lf 128107668906181) (lf 7584211047) (lf 12215001142)) (node (lf 16040583343) (lf 121510330671253) (lf 2072701) (lf 126455917625396)) (node (lf 101717107875993) (lf 68725987057755) (lf 3326235) (lf 131955757547606))) (node (node (lf 99516071190675) (lf 869298094524989600) (lf 136904835916005) (lf 3383707)) (node (lf 10805829783) (lf 14027432139) (lf 1974385) (lf 16107044881)) (node (lf 8855301943827497287824) (lf 14430036119) (lf 17114587327) (lf 138550679928886)) (node (lf 12752224443) (lf 1135028616763703452) (lf 3522871) (lf 17046683744)))) (node (node (node (lf 1630343) (lf 106115557138589) (lf 13134604257418583777348) (lf 3408215)) (node (lf 7896026205551489900678) (lf 8412634141899923931268) (lf 9150634525732254580904) (lf 15436128358)) (node (lf 1026919682631049348) (lf 14966972615) (lf 8389566517) (lf 131951596797976)) (node (lf 12282290327) (lf 53332287234073) (lf 8121098305) (lf 126456722931776))) (node (node (lf 1679517) (lf 140200686117051) (lf 1612349146718330950) (lf 3506533)) (node (lf 7969822190145161560200) (lf 1646665) (lf 132507057823949) (lf 14630838362)) (node (lf 11879686309) (lf 1744981) (lf 8121131065) (lf 136350717116456)) (node (lf 66524279119913) (lf 1794139) (lf 3260685) (lf 119860995244116))) (node (node (lf 1319057) (lf 35738356260913) (lf 57731273269289) (lf 3506547)) (node (lf 12684861595) (lf 8560262138234951729288) (lf 140203907735783) (lf 12886089792)) (node (lf 97318524526761) (lf 120960574849172) (lf 139104127525053) (lf 139650057355316)) (node (lf 101716973658265) (lf 68725987057749) (lf 3522857) (lf 14630518874))) (node (node (lf 117110136283283) (lf 111063963566275) (lf 132506789404873) (lf 3211649)) (node (lf 12819095707) (lf 14027432133) (lf 1085498367919587536) (lf 16912449553)) (node (lf 1387172460663054356) (lf 48934106603593) (lf 8523849841) (lf 14228602964)) (node (lf 12752216218) (lf 53332690034775) (lf 3547567) (lf 138553766936676))))) (node (node (node (node (node (lf 1204359) (lf 139653412798566) (lf 1204359) (lf 1204359)) (lf 1423205656265465884) (lf 69825364418639) (lf 3408201)) (node (lf 6641530511650192507012) (lf 112713432342723) (lf 132506789388489) (lf 11275378728)) (node (lf 106113677910169) (lf 15906611405) (lf 1085497268139327664) (lf 98966247473176)) (node (lf 101167217803412) (lf 53332287348761) (lf 8523817025) (lf 15436562534))) (node (node (lf 6198790635083801870468) (lf 139100905971869) (lf 128108474179749) (lf 3359067)) (node (lf 84628054252196339615170568) (lf 47834058006599) (lf 893003) (lf 1105937)) (node (lf 1333122668064800809) (lf 101553901283135817486237712) (lf 2040039) (lf 100066832859176)) (node (lf 31339772813337) (lf 119311441764505) (lf 3416479) (lf 116561655005256))) (node (node (lf 1695889) (lf 140200686117023) (lf 1071984270166769830) (lf 3457383)) (node (lf 120409073885339) (lf 128106595147973) (lf 139104127590573) (lf 16644104312)) (node (lf 15906349229) (lf 102762089264516544363790356) (lf 136904768684216) (lf 105565196386356)) (node (lf 106115288719541) (lf 122060556427466) (lf 3277077) (lf 136353669906516))) (node (node (lf 10403111059) (lf 106115557171377) (lf 66527500738601) (lf 3449251)) (node (lf 12684861589) (lf 6107553867) (lf 140203773452495) (lf 14362484822)) (node (lf 106114751766697) (lf 52232641372183) (lf 139104060407996) (lf 117659958689846)) (node (lf 136902151184537) (lf 121510733455517) (lf 3506485) (lf 138553095848026)))) (node (node (node (node (lf 1122437) (lf 138555109113976) (lf 1122437) (lf 1122437)) (lf 139101174472891) (lf 140202699612319) (lf 3375445)) (node (lf 47832447000599) (lf 125907840311491) (lf 128108474212521) (lf 12885991488)) (node (lf 99517413531813) (lf 7449862223) (lf 203417839370322) (lf 109961363914776)) (node (lf 170428463513655) (lf 53332287332425) (lf 8389599345) (lf 17047175294))) (node (node (lf 1286289) (lf 1564735) (lf 127558718357668) (lf 3342685)) (node (lf 101715631349909) (lf 113812943986883) (lf 7584194661) (lf 12080701492)) (node (lf 128104984289445) (lf 132505178579145) (lf 2089175) (lf 116559507521576)) (node (lf 66524816023607) (lf 136903762026697) (lf 3383707) (lf 125357748158536))) (node (node (lf 1433759) (lf 7084410014100092207262) (lf 57731273498697) (lf 3457387)) (node (lf 837756402579759250) (lf 119311039013061) (lf 1135039063399170220) (lf 10201735192)) (node (lf 16040468655) (lf 121510599237829) (lf 1040507) (lf 119858847760436)) (node (lf 106115288719529) (lf 122060489179290) (lf 3490073) (lf 14362083414))) (node (node (lf 46732801155093) (lf 869299194305118368) (lf 62129453998121) (lf 3375485)) (node (lf 4228112407) (lf 113263389532354) (lf 1080995317645164718) (lf 15302008932)) (node (lf 7084346957107568115856) (lf 12617996333166656798742) (lf 14093884496544365527102) (lf 126456051843126)) (node (lf 9150418326558640242840) (lf 139103053717661) (lf 3424567) (lf 16107044960)))) (node (node (node (lf 1122439) (lf 139100906021037) (lf 53332690051153) (lf 3490133)) (node (lf 100615582834835) (lf 125908377215173) (lf 136904835670185) (lf 14630821978)) (node (lf 810742502202318980) (lf 16040730831) (lf 8121131061) (lf 10201333784)) (node (lf 12416639127) (lf 48933972287513) (lf 8389533761) (lf 119859653066816))) (node (node (lf 1417349) (lf 106115691405495) (lf 1612349146718330950) (lf 3391845)) (node (lf 7969714099905612644488) (lf 127008023044291) (lf 62129722662989) (lf 13422878792)) (node (lf 8560118005452542083208) (lf 5839167571) (lf 1761463) (lf 125355600674856)) (node (lf 35737953542185) (lf 977398781112287384) (lf 3178765) (lf 138551887888456))) (node (node (lf 139273) (lf 9371810785588483047582) (lf 62129454243881) (lf 3391859)) (node (lf 6241361941) (lf 128106595131529) (lf 8523751535) (lf 1523729)) (node (lf 1071961176731410598) (lf 120960776315076) (lf 8389501021) (lf 131953475846196)) (node (lf 106115288703145) (lf 51133398294605) (lf 3375401) (lf 136353804124246))) (node (node (lf 117108257235091) (lf 13356277955) (lf 128108608659657) (lf 3408255)) (node (lf 12819112095) (lf 13758980293) (lf 132507192074417) (lf 16107315312)) (node (lf 1482805) (lf 999917878962077846) (lf 140203773386943) (lf 139650191573046)) (node (lf 104466222637210) (lf 1135028616763637916) (lf 3178813) (lf 126459138850916)))) (node (node (node (lf 1122313) (lf 139101174472885) (lf 1603345246266916965) (lf 3424599)) (node (lf 7896026205551422750854) (lf 8412670170696942895236) (lf 9150666052579047833768) (lf 16107217008)) (node (lf 100617059377319) (lf 16040845519) (lf 7852564565) (lf 136349643374616)) (node (lf 855785096552431766) (lf 66526963769369) (lf 8120967233) (lf 131954281152576))) (node (node (lf 1679533) (lf 106115691372719) (lf 196819964190790) (lf 3539301)) (node (lf 1269787) (lf 40136939708425) (lf 132507057823917) (lf 1106016)) (node (lf 12685025453) (lf 46734814781461) (lf 13872496542763149099064) (lf 138549740404776)) (node (lf 66524279119897) (lf 104576584825608357357961290) (lf 3326221) (lf 14227865684))) (node (node (lf 1450129) (lf 35738356260897) (lf 66528037642341) (lf 3539315)) (node (lf 14832345243) (lf 8560262142083443769480) (lf 132507192058063) (lf 13422362641)) (node (lf 132503030849709) (lf 990910679573102740) (lf 16980476124) (lf 12483739702)) (node (lf 136901614280873) (lf 53332555767837) (lf 3375413) (lf 125358956118106))) (node (node (lf 99516339658901) (lf 1613893) (lf 132506789404841) (lf 1106053)) (node (lf 14966579355) (lf 14832771277) (lf 1085498367919587504) (lf 16912621692)) (node (lf 103916265447573) (lf 66526426882133) (lf 8523849825) (lf 14362820694)) (node (lf 1548349) (lf 69825498701915) (lf 3195205) (lf 139653278580836))))) (node (node (node (node (node (lf 1597575) (lf 136355548954736) (lf 1597575) (lf 1597575)) (lf 106115557187765) (lf 122610245099727) (lf 3457353)) (node (lf 7822122132367603810436) (lf 117111478853827) (lf 132506789388457) (lf 12080685108)) (node (lf 106113677893785) (lf 8707854109071898132676) (lf 1007733) (lf 100065759117336)) (node (lf 103366241058964) (lf 66526426882121) (lf 8523751521) (lf 16107651184))) (node (node (lf 7379382255801213173892) (lf 7084401006900703232156) (lf 130307497435301) (lf 3391835)) (node (lf 88520954929301) (lf 56630687899719) (lf 909387) (lf 1187975)) (node (lf 1333122668064743432) (lf 114912858317001) (lf 2040023) (lf 12483625000)) (node (lf 66524279136309) (lf 136903762043081) (lf 3482023) (lf 117661166649416))) (node (node (lf 1302663) (lf 140200551866551) (lf 1908841) (lf 3506535)) (node (lf 120407194820755) (lf 119311039013063) (lf 1135039063399366860) (lf 16912539772)) (node (lf 1062952877965025444) (lf 102762974726248130400632852) (lf 8523849851) (lf 109963242962996)) (node (lf 101717107974313) (lf 999920078253801626) (lf 3277079) (lf 138552693194836))) (node (node (lf 84672462880915) (lf 106115557105825) (lf 57731139051561) (lf 3473785)) (node (lf 14832345237) (lf 120410416455883) (lf 140203773452463) (lf 14630920282)) (node (lf 132503030833321) (lf 12617996333166656897094) (lf 2089087) (lf 119858981978166)) (node (lf 136901614182553) (lf 139103053766861) (lf 3522869) (lf 139652607492186)))) (node (node (node (node (lf 1220741) (lf 139654620758136) (lf 1220741) (lf 1220741)) (lf 103916399665325) (lf 1004422578034032798) (lf 3391829)) (node (lf 47832447049751) (lf 125908377182403) (lf 136905372803273) (lf 13422862408)) (node (lf 125905692598437) (lf 14027448523) (lf 8389599349) (lf 116558433779736)) (node (lf 1396149973103861782) (lf 66526963769429) (lf 8389599329) (lf 109964048269376))) (node (node (lf 1417361) (lf 35738356211743) (lf 129757741613220) (lf 3408225)) (node (lf 119307817394325) (lf 118210990497987) (lf 8389533805) (lf 12214919222)) (node (lf 6789194545579406164104) (lf 941365585509941392) (lf 2089143) (lf 117659019165736)) (node (lf 31339772715033) (lf 119311307448473) (lf 3178761) (lf 126457259802696))) (node (node (lf 1695903) (lf 9371810785588751548590) (lf 57731273498665) (lf 3285391)) (node (lf 981871590655615122) (lf 128107132035269) (lf 1135037413527748780) (lf 11275477032)) (node (lf 12819226791) (lf 121510599237781) (lf 8523833435) (lf 12080382004)) (node (lf 106115288719513) (lf 1810525) (lf 3522841) (lf 125358687682646))) (node (node (lf 46732801187861) (lf 869299194305052832) (lf 66527500509225) (lf 3416479)) (node (lf 6375858207) (lf 1679437) (lf 1144046262788145326) (lf 15435874321)) (node (lf 8855234388183685070992) (lf 14564384919) (lf 17114718431) (lf 131953610063926)) (node (lf 9150449853405433495704) (lf 1135028616763703500) (lf 3473719) (lf 16643981408)))) (node (node (node (lf 1237127) (lf 139100906021021) (lf 106389051217826615441096736) (lf 3539285)) (node (lf 118207768879251) (lf 125908377247941) (lf 9150666052579048063176) (lf 1089632)) (node (lf 1026915284316102788) (lf 14966972619) (lf 8389566565) (lf 125354526933016)) (node (lf 105015642742935) (lf 66526426865689) (lf 8389402689) (lf 12885688384))) (node (node (lf 1679493) (lf 106115691405487) (lf 196819964199015) (lf 3424613)) (node (lf 7969822186296669536392) (lf 8486466154191170060422) (lf 68726792429645) (lf 14228185172)) (node (lf 8560118009301034123400) (lf 6107603027) (lf 1144050660230742198) (lf 126455112319016)) (node (lf 66524816023605) (lf 1117012018962530456) (lf 3195149) (lf 139651399532616))) (node (node (lf 663569) (lf 9371806279240076607646) (lf 66527500755017) (lf 3424627)) (node (lf 10805813403) (lf 7969930299079227113608) (lf 69826572574823) (lf 1523857)) (node (lf 1450033) (lf 120960776315028) (lf 8389500989) (lf 136351522422836)) (node (lf 106115288703129) (lf 68725718605909) (lf 3408169) (lf 138552827412566))) (node (node (lf 99516339626131) (lf 13624713411) (lf 128108608659625) (lf 3441023)) (node (lf 14966595743) (lf 14832738507) (lf 132507057856689) (lf 16643981329)) (node (lf 1387172460931514421) (lf 1777753) (lf 140203706269886) (lf 12886425664)) (node (lf 104466222637210) (lf 1135028616360984732) (lf 3277119) (lf 131956697071716)))) (node (node (node (lf 40134926082057) (lf 139101174472877) (lf 1603340847951945796) (lf 3473751)) (node (lf 1253401) (lf 8412670172895966150788) (lf 9150666052578913616040) (lf 16644087928)) (node (lf 127005338443943) (lf 8781650092566125297862) (lf 7852564533) (lf 138548666662936)) (node (lf 1515577) (lf 66526426767385) (lf 7584096321) (lf 136352327729216))) (node (node (lf 918828892453732484) (lf 106115691372703) (lf 16040911015) (lf 3359079)) (node (lf 155033153011739) (lf 99135754527527676485877828) (lf 139104396091597) (lf 15301927012)) (node (lf 15906250925) (lf 51133264076821) (lf 16712016089) (lf 139649252048936)) (node (lf 35737953443865) (lf 104576584825608357357961242) (lf 3162383) (lf 125358553464916))) (node (node (lf 1712273) (lf 4362592289) (lf 62129454227529) (lf 3252619)) (node (lf 10805813397) (lf 8560262142083443753096) (lf 132507192058031) (lf 13422960712)) (node (lf 106114751783081) (lf 1761367) (lf 16980476092) (lf 105565330604086)) (node (lf 136901614280857) (lf 105181121531399715726917660) (lf 3391797) (lf 126458467762266))) (node (node (lf 117108525703317) (lf 55531042054213) (lf 136904835915977) (lf 1089553)) (node (lf 12819095703) (lf 15906513101) (lf 8892402629997261095088) (lf 17046683665)) (node (lf 103915996881045) (lf 48934106603545) (lf 8523849793) (lf 14631256154)) (node (lf 35738221977629) (lf 69825498701911) (lf 3342661) (lf 131956831289446))))))
set_option maxRecDepth 524288 in
private def p2431402 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x111c2418485090e1be436f86cf0732262c36881bb10c2199c3288645124e263629686e4931712e402f805d0a0a120c37c855f043a26262ce86da90db044423b842c8c2b18544368178930f11c42824979811a06ac49e823112f21882478c8310c1921960fe855e90af067c47888650da11956337865510ad249e26884db124d261606880be930711c42144981854e25fe1b3861f0ca2191421a497d843a22824a1c05f00ba111c4a1497b897214024bcc6310be2063a4bbc59d0df125d600480cb1245177e256841c8b4b16942ef81768bd30f040fc45ad8b5a17a40c84973887225c64b5864092df0da44b6c61b12d7169432a850c92d3020405d49678afa1baa476c05d00b623b24b2c4d30869258e0fe84ab0abd257e034895e92c301ec0c3495f84fa0d624aec51f0839256e29386f892b3017c02e850290f3143421b88790ca9255e33b85ed8cca17b2321c6650c852556479860c90cb017402d819f035a219436d4953811a24f44a8c191129f18844a6c6310be1252e30d866f0ca92526486855e928f167c37a4945866a0a9c13f836710760d0a4a1c5030a0a136c25c86f108961bb24a0c8bb0cc124fe2908902927b02341b446198c1a02342d6861906d124de49b8178927724bc42d4939866a0d0a49bc8bb0bb924d62c586da9267148c46c4931883a24be4798632925b198c2d28635083a24ae255855c92530cd41a34927916a1bc2492c5830e01248e17683cc92431c0448fc5830dd515662a48558923b0a9c26c8434923714943784919845a24341374917838a09ca47fc8ff0df917262f486730b91245610986d692270f8c2ae45b78b6e0102488c08d032123c602e805b036e069c47886da911301b444445a78c8a02342d385ef032120be417853c921f136421b490d841a1b5a2dac5b50055242e036817a9213163c37c4907847607ca482c23b04dd240e19a890180da0d1a47fc58f0dd523f6438841a91f7169431a841c91f30a9c1b348f78962107247ac66111e716b4329c6530a1923c647686d291df117437a48ed848209c2475c27f11d3106c31c834291cf09dc17a829e91cb238c43984bf1101238e2b0855f07da227a439c22110e5238617f82fb0851237e180829891bb0c0414f48db8f9e11243e8402f805e00c402f84cf0a09234e46784c3098a234a46cc6f50b0e1c0246bc42d0d31235646784c1097e234e41c803f11a308842b048cf8aba157c10f8838919b23343d784670e6d2336226844f0e5520e61f4883891970c641878502919313841958502918f08740c1489581c60c1444a48c582d609aa461c151026d23060a1803e8c0f194430348bf8c1e198a45ec141007d0d1630783448c3b199430e48bb8ce6186245cc85f0c6517de2e1864f0bed22de0888487085522d6153843491670754448487783aa21da458c207030118fe31f86730c0522be19c83fb077d22b62ea8126915712ec01f45db843a15822d5c5ab0bb522a63198420914f21c442d48a5852a10a2451c4bf0a09228625c855e913f12fc44a489d854e10e244dc8970bad17d60a78052840b17d410248998cde177a44bc66f0c692256260803e8ba320c42ea45cd8c6217321a5c6690ba10d161a285090695224e10681f4912305ac138488f842607d2446c17f085d222e14b803e91130cd41a445d98b4e1762443c50d0bba19cc32948858ac2157c1f583ed1107131401f488187d6157243fc8310bb921f611d882c90f718d421b88798b4a190243bc16b04e5179e2d585e690eb078c0b5813690e7087c01f45a98b521852438c3490c7318e4328861290df05ec30a886d8c621792302c6050c1f19bc307486b9086178a434c43510be1982433c5a90c110c361548367061a10d2432c21d04e5218e10e855e90c3145429e485f8ce618fa42ec301007d216e28e827f0841215e2a883370a19215617b885490a710b42158303097a00fa428c42d08560c0c14c483d896212a241bc5490fe221442b0883710a215443ed83c90a921fc410b86eb0d2e085401f883710a215443ed86bd01960f14174800a906f15443ed883d018a15343f986eb10a215243f8869710a6085401f855d0a4612fc41b87ee907b15243f8854d0fe61a5c37585510fb6214435e883d0492215a42cc4d30fd5215e0fa855d042e085401f82f9079520de41b87ec90ab0be42ae485390a215242b087f090a315243f885510fb60f9c375869707d200fc10a81f30a921fc42a887db07ce1bac34b83e9007e08542a687f304761e5c29187ef0abe13042cd87ec909f18d43378662909b1c54036874e9097063421b88498bde211e328864487870f0c0fc484581960f22421c5a70c712106046818e907f142c283827f06f60d0a41dc83b0c3120f6206840b00a520ee2d6860c90730f9c01f45c1842e085401f45b78b82168e01585a30b6d20de2a487f1041a166c3cb483589a610da419c18d0cc220c633985e8905f19842d6863f086d20b610381f4905714540bb482984fe1eaa175c2ad05d609ea413c5c1008120963398660904701ec1ac482181020d6240fc1b70ebd207640e87cd07321e9a40ec383070e1eaa40dc8190ebe06dc3a04819834e06b43a24817902e1fe44008449100d205e40b87f508a21fda40bc44b08ba1ffa409c813102a1ee41c187bc902b0e3c1be87cc90271f143ea83790fdd) (q (ReplayFast.packedGroup 6 0x1b0e008800f03091af602580470825142e2a3878c88d7142c4a8836887370e6c2358399073e1c52235c7ab073a1c321cdc7ef0e3a0e6c3d9438b87161af20dfc46108d61fe202cc117031100a602c8028835706fc39281ab0e0506fe0df81a90e0d0e2e36187cd07161c52362c35901ce0d52361c383073a1c4235fc68107061aaa35ec7ef0faa0e1438e46bb8e9e1d2c1c187568d7300ec06646b788720d8e1b181908d6b01ec359c1850306050408b46b1889e1bc2357c51d11d51ab61bd894480171a7400546ab8d261ac2354c6910d5d1a9634686ac8d431a2435546958d421aa2340c6970d4919ce34f86728cdf1a8c33746658d1e199232fc6870cbd1976341865c8cb71a6432d46578d0a195a327c68b0c9d18c634a86308cfb08d444940538d02014a2fcc67f0bf100560068014805300340144025801a0092013c00d004d008602a802080a719f40294007800e014a002c00500a5002e361800a8d631ae400546af8d6e002a356c6b300151aae357800a8d531b1c00546a58d7a002a339c6c5001519be364800a8ccb1ad4005465f8d5a002a32ec6a90015196e35f800a8caf1aac005464f8d62002a318c6bb001517e6352800a809301240054047808e002a00dc01b0015006600c800a802b0054005404b8096002a00bc017001500ae2fc802a8ba717e42e945bb8c9e16ea2d9c64f0b6516c632f85b08c4f199432b46258cde189a2fdc6730c49173e2fd85ce8c5718c431546218c621882286c65d0a19196632d850c8caf195c28645bd8cb21432015c5bd005516ee2dd802a936f0c1401f46058a3a1812378c51f0de118e628e863891d71134475489580b622524a2c51d128901ae28d806a805f017401749af889e2572192c057064920f62a4883c92b7076445848ab83aa22aa02fc05f12b5237e00988de91bb004c46e42b980360ae215bc01b056d0a76009829c80530054014433380be0cca197c05f065d0cc602f8330810b003c0424087801e021a044c00f011105be02e816e82db01740b6417380ba05ca012c0150049009e00a80268213016c084409b802e026a04ec01701390a66009829882e301740b8410b80b6042a090c01902410a7e009829e8537004c14d42a180260a8208dc0110235045e00881168233004408c4115802204524c9c05b132519a617a866891cf004c473499f871624f2370c03d0455080e3708691040608ec3e4899f02d626bc3e389b7137926fe01180b8937b083444a8272936f078c4db49bb820e09ca4dcc31d0626140a18ac4fd062a14124cfc20304761f244cf87c2936f26943e2465193621f1a326c6510c9926d601180ba8bc319942f0464b8cde192a4d3c0d704d9265619c87b8912b157c44a856084071ef44d387c50dc216642c787c30f8e05ac106826b04de07844ca406b80d6080c0bc49b387a61eea4d3c6e10d22078c4d387c70a4626c63e489af8afa1ef24d6c4fd05fe140a4d5c0f704e126a604681a50322253c1b649a7841a157c2b0826b04da04fc18280e3007d26962c187bc934713643e449a18a461f244cfc5870f7919ae0fe806902f117f633585fc933b08342af499b876615124ccc0230165265e488870e90ff05dc2fbc87f032116e62dc802a846702343874041808217dc119499583ee264e07880d7021123ee47d864093230ce43dd48ab822222c2264c29308510d961b28190897b12f445544c7898e00f4264498f807600e4265498b87c61584128c3c9078a051406d8855007d093e128804d049d261e046838906d525ee1f683eb007d259601d803d044d214642880130859256e17f832e91d30cdc1c688e88beb00642fa494b82c2138c2814949801e004c1ac4933890610c2492c5210a3e1efa378c6f112b923b6362805291b3148c29687d49137036c1e546c18d821a6c005486b883a226c093485787f61e02378c86b02ed1b96153844d086919a613b82ec886b10d445c841a8c6b003c072889e8b8f14344a583668b87003c009835a805b010c37c86eb005a23643784091808202442e1864f0b8d00b602186f90dd600b44c445bf8cd216fc020402d805a0f8c02186e506be1be43758813124a1bb437c844b0a221b7c29e86630cde18d420e84ab12911b7e0cf885711da1b4a31cc3430c721082302c44904fe0afc302834280871bac4998523005a256c1f186e1124e1bb428e86e50dd60de429286f1079e1c0402183ff091e251436f495b8dfa1916375857d0c89253622982a712c918463328610923318e420d46378cca18da304c94d0c111b96372891912b5256622784208be717ec2f9491992321baa434c8690a7924d610681f28d4f1a04353800a808b0784134402d808a1be4375802d11b314ac49244ef908e187a016c0450df21bc427786ed0896144401686eb0dce236448cc6e50a5a249246cc3390706160c380852f0da6215c412c5510ca7194c412853c808b0114322c5230e01011637586451269010e021804509e22562322c6eb0b0e1bd42928567005a252402e805b008601142ad827309e215044ac403180ba016c48c402d805a00c41fa44ef805a00c41fa86450df213bc375898700be01744bd4645924e148c46c86ea89df1914021804509de14ac27649878b321bd2493c4b900be017424185048c8b12e402f805d130e12e402f805d0086011427885050dd6) (ReplayFast.packedGroup 6 0xb043f383390f1a0cfc2af88e30956202c22489450aa224ba19fc215042e25ec01f83030ab90b062e183e30ac2157410a8217060600fa115c08d04fa1c04351822b0f920a5414b87b7054e0e2416083390fce170c2e089f885831c04351836b0c3622644b585510fce27e43358a148457023438086a3066a0dfc03685f7069207f4306855f0ac21e34418888301ba063c11681f48403149c3ec85290eea023403c801d04fa14940cf87010d46078c16087b7032217ac307820102ae1ff446982950fce1fcc3e4833707a22402100c51f0a4218243fe4079803a09f429487750a4a201429387d90a82150c0cf88110a3616bc3fe833f095610ac1158721011a01e416087b7052a06443e485eb066a0dfc036860f069101e6390851b04fa1dd40ba819f0e021a8c3d181e90402043c2fb81770f92177414a8297051e22ec3db803f0cde0a9c4c3807906720d5c1f287e6845716bc3fe8541067e12ac21588110a3614a43ba8175033e07943d1820102ee1774418818d045a1e340fd81f3028208aa304c2950f910cfe408833f0f6e0b042f2c5cb0f450b0629387d90a4a2014153801d04fa14a43ba819f03ca078c390873f011a0e2422d801f03221824160433f8b5e1ff4408851b003a09f429487750a4e1f640cf82950f920cd419f87a303ca1c84046837f00da06444788348867f149c3ec801d0b5e1ff414a87c91022146c13e819f040218540bb83350bca17842d48671067e0d0c1ed87f2867f0cfc2ac4615833e1f6419a81790bca16a41a483790fe517de19a837f00da18541a445af9022146c00e827d0a521dd429285270fb2067c0ab81e303ce16bc39045df84ea0ae22e5c5970fe516be3ec808d10221e8c100851b033e21fa0abc8050eea1bfc39f844f12b218cc31e885f106216ac3648191024e0a9c154808f011a16ba00ec1750a4a20142a0819f003a20442fb851b03ce079439f87a3040205dc2f185d9108e27743fe86b1089e12ac2598125086e202c0ab84d109f908ae06d822a803b00743c645b98c8210da00ec5410b961cfc29288050a52150c46081750a4e1f640cf87010dfe1a8c00e855f0aba267421481fd042a085c1e781e90ffa05dc41c897b007e027c22785e30bca1fcc4e687c905de17642d483790d5a16e4494401d8b961cfc2928805033e1c0435184ab003a07f410b86b111061ff200ec5cb0a8615044608525100a149c3ec819f0e021a8c2b0801d146e1f243fe88e30bbe202a2e5c525100a14a43ba85270fb215042a1819f03c6079c2e587a2803b0f3c2558335100a1c04351873f146e1ff422789af0c6618ec31e885f11e616a42d586c9107e049c151801c946f220c2e6c0dd03f1172e46081750e42023451b878d1476172c2f5818f045a28e43e4837f0b9a028c12e817894771c8451b81750c1e22640bc81fd0ac20f3c51d87c906fe240a51dc359141207e2460c7010d46147c29087fd11821f222fbc5430e4228dc29387d90a521dd4046819f102217dc28d819f02f517361bf83350bba179445d85cd06d6029415182a7003b007416d87b694730d6450481fa946f01a403683590f91177e269844910f6177a51ac111085528ce28f892f0bbd28c60e581c9071522c6497841a904f20dc3c045a38dd6001434040ef8b4603ba184c1d7116103be18480ef104d222e1ab835901d2222a517c02305b528b641a88049457001c00b4983852e260a514c4ab0839289e47985dd02f528960b4826e94470cdc1df4a2182d214024f5c37d13d5287e22e8734943b11842ef48838986220a2d7c5bf0b5e008250dc27705ea0a6a50cc2a7057d284650882be942f0e841aa4a1587c60d5a509c42b085e122414c4a119176180a507c33506cd2836188833094170f1407e83ca941303640318084940f0bcc1974a058da20014003865e94070e0c3ec49b387b626ca500c0e3017527fe26c880093fb0a541aa443b88b610ea44dc3e30aba158444d825093f70f3c0fe856093f315842af84c5107127de2f1884313bd16e603785b18b7216c4010812693eb0cd43ec49f3908610724f8c6990972135434e49ef87d223424f6c5270d2527ae19a836893d30cd431349e780de05e24f2c0f704dd278600380050031262e238842a91370884439885506060f2c4f0835a84a31584128855c8b870f8c2b0855d028a170c4c5889b098600fc06d80e507960d6c4f1c3170cd1226e1f185610aba05142e1898b1136039401f88550796278603189c0913705141f185c306ae0d6c1d68303053600fc13b889a867b0cf4210486f80da21bc48049df88ce216a480c3911201257e44b88990842257c0bd49dd885a10a40a1811493b7238419749d993b21ef41bd87aa93b30de41c087a4918310b421486c5098623024ebc1e50a892756147827a8dcf1b9c00380050c61274e4b5867487b30f641408342836f274c0e081b70e45274e39481bb0e8927464e881b103761d024e8c723034e1c924e7c54f0efd27364e689cf0fb6100c3e649cf87fa0ffc3e549cd8fe61f641fd87e693971fbc1e987e286370c4c18d82dc9393020c10d81828e0702341b641c38e061c940e187068e0706cc0d88702938f03dc08449c586360c5c13d49c389621ff24e0c0fd0199251620d87fc91d7106c32d4893895e12c43fb46f18646007c16146c988722012363c04d0825))) (q (ReplayFast.packedGroup 6 0x193a438c001008e0422318c21d0c62219e260855e8c63087431885608d3b037c137463180021a740ec867303ae19740ea8657033e1a9c46a8631043a25ec34086a9073a0cdc289855f0972196c2a884650ca5216e0718108905f0374067469d843a1a740b581690abe12e4351c11703011a76000821d112a09ca342c0010d4e1a7444f86848d3b156c06e81f90c9d1a5e0c1818703ba045a32fc241039a0672006c335000701b434e40018002000c34b800d0cbe19cc2c1852f0d451b0e24885448d3f1654005469d8a3e09fc43889de8d33147c50e469186720fec1b3468f86721a3a346c68d0cc51a3e20183688d1b225c42d468b89b225fa344c33907f60da2343c84708711a0e1ed89388cbf14a4006463f906a002a186c30d0b6d186633185c98a9225aa008c37f1279003634b800d00221a8a006c5230002000c00645c1819207ea006c673001a1a322d7c5510c4d10160a9825483ff14840ff89e6854b1014152836689cf06844438176806703cc04e401387f6267a008c00d0b81003e19b852106fe240c2018618801b1a2c00080030d0e1a5410685af0d3e1584008895b0cbe00cc35186890026003c273800d0cba0d6434b83cf0006000434885c90a4e1aaa273c69709ce27b2304c06d0a42219a273c377041a15841e78001000600444ad865f0c121a0c1d883b30d22139c347460987fe000c00081a5011a1724354863f0c62153c19c83690c36188c2f9818f0c4a18222e4c5210d31029605285c903211a661ff85ce8d27123c2a2468780661a8c2be86968ad310dc2b4818c8d0b1604005467f866a25aa19ec33d12d519c628a8a268c7f004c007892e8c130efc11680bd03e916be01988bd0d45139e1ff80130006000400885610abe0f3c2738525085a18fc36044e7866a0ffc33885ae801b003c006800103ca149c05d80b7020a0272272c96b0bd60632266c18504c2061a019c001000600cc34a852310fe19ca019c68900661b0c51d40338002000c29186730002000c51e865f0a2a1a2401983f90ace004c00784e70a5614b426686c10d26139429e8661126e22ec12c867f06d20d9c04782a90081139e0008003147a197c28a852d099a1a4c27288330a7900ce01986090aed00d60478368806700cc343800f0022061c103868a8067000c00080330a5a1aaa019c00300021a2401980350a4619cc026800d0022139c22386990d3a136c360812108b21a140b581328d33111c009801108ba235a266c003000214ac26686c08c2b10341e244e78a46000c00086730a2a069c1af86bf0a7a198c4bc896a89cb004c007800300020ddc1be8972899b004c00884470896235a029c461146500de0268614806b004c00780030002148c29686730d260cd4442403389a2014c02884e309ce00d4266800300021b0400586890a4619cc01b82ed00661b0c22885090006000446086a912920ddc417403580a6000c00084e70d82138c0058037006a1a6426584e50a4628543394979800600042a48695147e193a272c0030002139400548c18006000419b8335136d139600180010a4625e4339405380a6138418e831909ca28e401984cd8006000400586c1006a00dc46084cd0d1628fe11d8934947b003c008821d030d1b0e0cf81a70d861a1a460c013000600040088431147a1a54460855e947b111c00780110a92163434f8a0d0a361a1c0ec8184806700d40198013006e00040088a3d019a08ec0f9820d099a10ba51ec00300020f34296863106721a4a51cca391477148c34f4a3980a6000c00084e100161a6427286c1006e00d42658979142b000c0008a150a921a5451bc99d0c9d28b610381f292f3004c0078003000214b4349833506721aa4318835b07c625e250ac51108922836269887893ef144c49449f183c2271a4dbc6ab081218c2077c0ef06d5261e08e823d033925e62c6869492e70d6435449458a9625aa49bc339066a18c4354892f87c60d6a478c23103192306106868a917b160c34b468d8d1a167434b488586721aa4318835b07c61a5443fc58f0d2d219e4fb817a90bb15ec005483f8a420cd41bf806d126e24f2364c37f12f11ac605d80b701e6042a34dc2db141a0b7a338c00300021ab434d84790b0e002a335c27f0c7118fe35686988c7717cc0c84617854e26a230ac04f09d9182611d868a8bef080447c45cf86f20cd449e883b120117062c5868c8b5f111c00180010d3227c423989810d810c5e18b83ca882b060c0c0855f0ac201f40a189b6867f077c15fc081030508ae1b5820189de10e20abc2a708b6007c21c863f0585028e1118225007d01e62af855d0446089442e401d8a4a201429485270fb215040cf87010d46007413e807901461c840f3873f04021f2419a852102ae1ff411587b70526097444184b910161154516864112d615443f389f9042e1e3212ec55f0aba10ac07488bc84571f2413e82a708b610e41bd83350c82191c30788670c4224e415f8367082a1fca100c8050e7e09f438086a305821f9c19c820102ae1ff414a87b70aa20a9c22d897284031c04351851f04561ff2051c079003a149440285290eea149c3ec8543033e1c0435182010f46028c28f85210ffa1f24115c78d067e2212051c08d04fa08ac2d787c9066a0dfc03685f70692183430b88310b9e063c12e80a28b5f1ff413e87010d46) (q (ReplayFast.packedGroup 6 0xc1409f8871007d2a2e0f1826b04da0594071803e951311f44a44a8780fa060a542c21b043200fa541c303007d2a062a8877e94f3230453c8a7f8abe15741f580a294fb08740c0855f0bb6050c18284ca94f715842ae8a79897e028a53bc1f901f6033a53ac20b041200fa10bc217042a00fa539c5610aba085c4414a718a2e146c3a84a6f94de1cd422c87f494df112c232873694db1fec232873c93bf1fbc1e887e2805b00b44ef49e7805a279a108c02d042126de01689b6800300b400042c1805a0b02051c02d0145220e016888284bb00b412e488b805a222a128c02d04a1238e01688e28b8700b42e148cf805a233a44dc02d113500160168004800f00b400348d5805a2352469c02d11a512f601684bc8c6b00b431a48c1805a230244fc02d113d22f601688bc910f00b44434873805a21ca442c02d110920e6016883890a700b44294025805a0092013c02d004d00fe016803e905f07e40f980fb105d29ae225841a94d300b41f283e1007d299e19c83fb11f129961d2835894c7038415f4a618282046a52fc02d0146157c52ec143030d296e01680070ce523b6016840b081a23b251ac02d022228d4216830313cd296642f86c2841f00b41074a57828a050c0c44a1180fa075c02c430b805a001c32b425b84b616342c787ec84b71fbc2c98806840b16342c8879c81db068c227851f084218cc31e885f106216ac2f38437087206340c8812502ee05ec18580ed04b6034c2df820486d728441b54a55870223e2529c3e10795294652888110a961f9a528c5470a9e1f92506c8090a8e202a327c02d000a001c327494392862032503c02d052a27f4214842d0d8a0c140a1803e8d87116c21c44ef83c61b0a1b6c4ef06d9248607c892093ef15e43ac49b3818a07e24cfc49311ad26360d98740931315244c3c33712d505760ae8500917f22fc29e498383ce26d24bbc30f140d259e151897e92bf25ac33a856c928f0234115455584fe0dec19a88f90c36225c307841b0aaa0d0a496c2a7096210d2372c27f0dc9249e0d081b50e49248603280cc923f113422487b091cb00b400288e4923726cc3de83d70fb50bde17b82ec922b239c1e683c5121b037418083f692170cd42724909805a001c0028694920b0b6c16e82fb053d240613e82da91ff008c09c48d7804604da437c151109700b446b483f88aa2832380c1b90c1113ae0d2884089d300b406c803e87e713a402884ea87df0fbc01d83f28dfb147c4af46f98a42267a376c52110dd055e1c481568b9f14842e746eb834a20fa36dc52112151b5e25d89828da3148448046cf86fa27da360c51f02f51a960e68986803b148c00e45f5805a001400386c086c700b400280070d49010e2fa802d80861bac4bb86eb008600b437683630dfa249c4a340438da21b3c37c86db00861b5c37ac20d0ac11b7e09081368d9f1b4436b86db0d9e2482369c115085d1b461b186fc8d9f08344824645810217460ed818486c71bac322890880f30d8c49e403189061512016c0310e02148c016402f8426158a016c6f900621c04016844708ba01e4017402d8df223fc37c80310e021bac0168383131900b620c802d0ba224b42e880310e021bac29e86df1311174628b851f0dfa1744368402f8dea106401745d1883200b448a8560883f112421b433d867a05ea0e8c4b1083d00c6018891f0df101760c885d1024d016e19c85c68063246c52886db12ce1bf401884d900ba016c0e8890d04e507460cf81d103c61b4c367844f109523de28b88f694a3162c3754a4f8352113c21b8a4d8c9217cc4784a4b8a7e0d52524c11b0271291e19c840311f1291604381869487032c0fc4a418c8610f24c0c335130128f606583ca920b017402d890493c3114c4f04a3b854e171a51cc51502f519fe33f8662946702ec05c8061013928ae2888420944f02041ab45df85ba177c16f4a1d838a060a50ac16b09f927e610981f293db243c3c649e7830a060407289e684230604107c20f042200fa4f3c145007d24fe1bf893e93c30e244c049df860a03a401f49bd842a157a4dbc5610aba085c44f499f866e0e4c430c96b0cc621824bdc35b084e061a4bcc16904d525ce3698005000e1a824a4c16b0a09250e36687a10b0a2042366c5790b221e8a18bc317079119763668007000a197249bc51f0b8d24be07280849207134c4bf48ef85a6237a03cc94311dd000600080788583000416040a38002028a472c0011455220e000888284bb000412e488b8002222a128c00104a1238e00089f8919f000446748d78002278244dc0011135012600080488d7b000435e40478002011a00bc001002d012e000804a8033000400c401b8002006a44ac0011129235600089bc91a700044bd44bd800212f2460c00111c5227e000889e917b000447248878002234a439c00110e5221600088d49073000441c48538002214a01fc001007d21c607480dd03ed1a9e2cc800a8d0b0ebc0424631875e02d220ac0010c6208740248685082a07540b7813f0abd1056342821d0bb600043538181030604ec073897b082a021a342c21d0ac2000410e86850d4e2214318855f11060c14265814303011a1610e887103b21a14339488590e2087443f827303b219cc2ed86858abe1a14337823b0c9d21fe10e80e30ac121c610e826b04de075c43880d7111e) (ReplayFast.packedGroup 6 0xf1259bc23b166d18de028814b0cd228f41e5804903e203141468636966f2c741248b37081623b41b1859112112cde1248b1d108a2ce457783631212164452d44058aba10124b0ca8512c12b8e57187c70a421d62571c51b0a321d224f6c91d0f0a1c9c41f878682af1ecc400873b0faa055c38e457193da1e12202c405048e2c2c2b8490392061f2256bc2f504ee0a622b8caa7080b10141238ad7052e2b0c2b885230ae60f14334830f1672030c01f8a2113652b5e2918573078a0bd413b8299128712144d944058aba101231bc147007d101620282470c6e120c56b49038f6e0dec3ec464f8f6e202c3ec8805054e0cd44814637880a250a23fc5130a1e1f1a202c5730a5e0f241e280fb0cd20144126424788fe2c743278ac3019607c4062856316720f14123823704761014553859384fa111c20986bd063a0c4c143828b007e1494510859315c510162038aa3000e242419fc57d0d01091e23f864f1586032c59c83c507f207c42b180c5163a08b413e824716760954202805102960124143828b007e051c5a089430a4a2b7458984470922140408c8321067e2bdc31b87d70f6a200c39e81570e3d18de31b857f0cee2cda5a1c4d90ad92d062988b1b0a4e140424b4b3b84922bbc003890906c6165c3404247848e14a44a14b398cd209dc025464f8aba193c59c8b1694e329c459d4b3f89b21d4a59ec775034e1d6a21ac2a708692ce63278b1d1672213c12b4b398c9e2ce259dc7fb0a3e1d6259cc529154d2cde2b684d90f352c760278b1c909f052c0a98051109d2cd626c8802909f2c6c280464f958603ec427840b0aea2c6c3278b338296090c2808b3295ab2b543ce85970fd92cce3c58ad50f0d2c6e16782fb065d213e23f8ac301f62c341e282f504ee0a6c2c6c2d306ad11fe2ae8b1b0b1a11fc4278b1696570e343e64b118d2a2174337484f8b1a2c6c427847f15a6239c5888b1904fa111c247849108f20a741508007007a0f14203831d022e0fe4280816d046a256c5768af711d715f459587bc909f11fc55341d1909e074223fcad311ce2c4413e844704762bbc1b18007000a242414e865b096223ac319885f0b22296c247847f001620d42fa4b1b8b1a239c0a9824902960f2c0f885651635207e40f877103421e7a40fc819103d2c6e58c8501162d163658d855d0b192cc64678252964b160c3f646b990161fcc2cc880e8b1b239c58886b916622c94553848f0b192cc647383ca8d73239c57786b907952cbe2c787808d73001c00286b9053d2cb61538a8e965715f43d587eb0fd215543e64b1b8aba2c6a594c51d0a261fe2593c54d0f192c6e5938b1a961b018c5864b1b91ce0f142b9858c961f15243c54ad796361e322c6cb0f15c515ee56b858d101e15ec4034b2782a6052c58c8500964b0a7415080090d712c6616782fb05412b7656e8b1910212b7656e880b0b2a1e8a2c6c5790b192c8e28089b2963f2c7c590c50f0a361d5a58fc80d0a2a1d6258ec10301f619a41e34b1b95ba2c6640485890f412b762bd8adc962f2b845714a4f89aa293a589c54916252c5628785190f892c4e2a6881095a72b4c3fd851d0f8d2c4608180fb078d2c3e3c6857b0f0d2c3606c80cc9617120c584c78d0f02161c3c34b078eb6161c3aa4b05903a1ecc3ea83810fdd2a9e4498aa6913b1f64402889d0f6d2c0e2be87e896031d3c57fc57d0eb52bf605b80b901be022257dc7c3066a1f4a57cca85038a060248ec77d066a1dea31bc6370c86074448e4af78f6e1cfc40887fd0fb2201415381d114b218ca48ec7cf0fea24743d64af58a1e14443fd489395ea224c4064af58af2160c3f84af383ae0afa4a1c6cd12852a9e553880e95e313643fa4aef88160f12449c57d0fdd164e2c9889310161ffc3fb87d315ca136428b843495db1fec37d88030e7a1dcc076875895d720443eb83ff0fe12ba640587d307fe1fb2573c7d310161ffc3458ae58ffe0a9c3d84ae3901220442c387f095c3164c405857d0fd9164e2bd859295bf1fcc3e483790fb1164e2c987f295bb202c2bf879c95b71f541ff87ee95b305940a34a038fe6280c4074ad7901220442c0880c95ab16542c9879695a7145c28c87be95a32b44569870f070a1ef2569c37906fe1c52568c7cd0f720e4438849b384b6202440685990fe103e610789b280cb03e4032809c959f00ec01e8228959b06d40934acb890a22920c4c11103aa0622564c64b0c812b1e0de84570a7919f60b5847d026d073e41c821f07d219f411a80c904d609bc0e7810890cf088c43348fd8a3a23f2562c5110a7901e630d85eb00f12b0e18b866907952b061f188e30aba220c06d80e5152f0c5c54b83ca8d9b1b343cf857f101d2afe14282d905e609ea55ec03f150a2a1a55dc30115092ae60868188956f16643b74a65810229922dac475140d0d2e3e985990f9902fe2da834b017d2ad62c78802956715742b0822111052ac61e886d0955f0f6c3764aad8fd62aae2ce879a856b0ad400d4aa9938e09ba553c8110b1e1fca2c6c58d10152a960a5850095470014003866e9543136c2bb4a9f800e00143554a9d8b3a0d8a54dc305007d2a66073808682e304dc09a813b02e12a5654a8792952f19a41ad4a958b3a1f32549c7a30b3a1fca548c44b034e14f2547c3350b8d2a36546826f04d607944c981f6951b)))) (q (q (ReplayFast.packedGroup 6 0x296c4bac5a3125b163c48448dd8f821ee43de8a550f491a76072869c90bb2c5423f880c909f0f6c3bd481984d609bc0f089928d6f19a418c840b0aed1ad628887be82af07b40ab4615834e06f438345e9800a242442e8aa28b2718c405b81e10215055e0ab89b282c304340c0406180c2005a07ec161158603f41ab4319863219a22c6c7fd0a22203a2b8c7f90a3e1d5a27cc77704621d7227ac3c501fa0f2a26ac7d7100623e43da44738c8215c207ec0fd1619055e0f6815687e7217c41886b687871fbc38e83910f890dc640c881f0e8100ce05d86b5006602da0abc157154d0c7e3fc87b30faa24b440042b794360a6c18083c482af055c0f6c55d07c623720abc157059e14bc08c87a103da07c4123c4e302c614020f8c40b081a2d2a0f6c52d09260b5448a85770522138c27084f502c219a41f28353079a01940f8820501e209c431881ec840b001406641f1950a2bcc4c9826e82c30f142c6804f0cd1055e2958a1b05360a7424d803b05f60c045298aef0c2a033400284e302c2140208cc2470602055c10282b716620464212828f090614a4291831f007207c412a899d07ed0cce26a84d90ffd07c611b84f9042a2b7208cc205048e0ccc1f18b5b02ae081412383330a5229a41a98b310922148c4278255041207c408c827583b2060a0f8c247066629a40ab8205056e14a4598827704ea148c42782550a4e0f8c1f280090b2607c2199c157040a091c18082a1091e148c18f8039137a0fda18fc839162d0ade1238301040a28640ab8b5d084a284c5348b310a4614a41b8825504120f0c23983e30a5229a412a820909120ccc15b85e907e60c7c4ba8b1086e3055c102824706022d742128a130a460d4c1b88b40856f149c15b4b5d848e0c041028a19053e0f8c5adc523162d2866241848f053508160ab8247040a28645acc8390b13085447144f98296051a0f8c3cd03e2051c27c858896af0f3406e83f6840b091c0ab8b4f0409092e467824e840b055c125857b04760812125c24704960f8c50cc15714322a9a125c24b02ae091c5a7c9bd107122e645c890e8b13051c55284f5063e001a125c1570b1209dc13a8b19154e092412580070816138418f437182ae091c18080510092032c033837112e92d36243849305352d06028804d082625d40244b3382d2051a2c4c2470b120f8c5998aa69663040c5984b33848e16241f18157143308ec3d0c8ef0fe220342ce87a091df185c3cf85970fdd185e2c785958b221e5a2c4c24711ba237c2428589080e23722c4c24711ba237c242848d084a055c124823b02e626cc41c8215028d15d63c0875d0f1a1d0c3bc87850efa1c241ff83810c2d101e5538887049d055e2ba88ef1616055a127c24f04a7094c3f685890f2d094e2c3858b0f39093e3f9880b0b3e1e8a0abc8ef0aea055c081824f154e104c028888704a5093e47785750b2a055c0818407000e2c6c50c824f047a2a9435c8b331677201c2c387ee966716142c0879c943323bc55345958aea23bc58588ef048e2d442ca48ef8ae6055a2cac157048e15d42128301079e111c46f8a13091a12142ca857b049e14d4599424f910e093a2cac3cf08122ccc4d94157848e2d040ab4321830e06040e4808682af091c2ca815706420f8c58b44cd809e2d3a190c157048e16541f1857509062a9a0abc59502ae148c123830f87c626ca130ca850311055e12385750b2a14bc59883e314d20d4c1f28295084a09f4223848708e2120c014852d160a23bc1908b1b09f20144187824d079a24842668b1f028e098c13080b302ae274429e86670c0e1df459d858f0f6a28644014b3b8f5628643f548ef94d223bc1218b45167523be5988aa5049916562ba8425048e0c041e7844711be23bc50982c5091a12142ca857b07d22d345994b538a2a144c3a445958602284c1e7852d0b2a2cce44381b7902609f40008b33036e2cde3f788070b3e1e7a0dbca95036e2c8a599c7c30f7a167c3c84b238a2622fc49c45958602284c4d94205964608142ca4b238f4220342cd88088b2b201c2ca879e835706dc0d5879e8aeb2c8c2ba810316a62ccc59b4b39950a060a599c52716a52a960a98aa48aeb2c8c123857507c62d4c59982470602286c14d800916712d565aa87f10b161e825aac57f0afa1e5a5a9cb23048e15d45a8c3e3154d2d365a6853506ea19a407f8b4f80a2095a5a6c37512420f32591c57316452d2e48488ed1693001c2c785a29647091c5918b41801209dc59c4b238aea2cc41238a6907c60c0414d82cf16462cec2918b41168a26ca5a3c7f107061f5a5a2c4e114412d06297824c95eb2bd43fc851710192cee5988669000a2ce634f83cc9663013c07d866907992c8e1238575059e0f8c0a9814b0a462c8a2bac24711ce2374004869f0aea2cc41e64b37882601442948256966315cc0818b31020601442098535119e093a58eca950a7a198c44b860f084224e43df4575848e0c044738b1911ba0a842ba8b1d1667123c58b4b1d954e15d6004869f079a040c2ba840b1666001a34fc0dd01f6033231bc20f030d16361e283c914362c342c644058a2a14443a842478aba091c2028637051e2b0c42280cb0ae62a9c2418b108c6f091c21284050c6e2c7459b848309122b5c58b8a3d04762bbc1b180070d3e242259bc405166e2a9a422c8451672) (q (ReplayFast.packedGroup 6 0x3c4167881307460a8416a82d304fa111c249855f0a5e000443981eb017206ac58e8788828f074404488e7022e0c0414f815b016a0f341f48839001204640a380cd01e2055c24c891910e62b720abc1d10112239c08b8301053e056c05a83cd00120fa40a380cd009a013c41c8b1909e2288448c4147822e2d3c05ac1d10112056c48a4089835a148c08b829d03a207b40ab828902b606b41f48277079a248429383010d6a233c2458009019a01340b980f1107210940a380a3011200a429f8529016a15d20d6c49d03da055c08c8117079e056c0e8829d0a5a221c58a8813051209f422384870a5e15dc00084d10f122d4c0d6859d16c5127608b8301084a07b40ab8289053a20e448c888510e62b6424e431f944a00fa167c4ed0aed06b63c887930ebe06b4591429d83da055c13b815b022e074448683cc83db0a7429181ed16b2045a0f6c1ed13650a7642281ed83a2056c08b8301090a2b5c1e680dd007e16240e881170602121456b815b16ad07460f6852303a107b642281d102b6045c1808483143200242478a1b07c629a41f28119079a07b4066804f009a2c6c2788a2116aa1e320f6c5e502d229d4137826b03ca264a0e8c11707c626cc35181170cde14b41f18a6907ca056c08c81ed001209dc14383cd053a033407887a10936059c5828af504fa111c5b0827109a2067c0e8880d0fae1ed4434880283a32c1418f858f0a7a07443f4429d8232045c18083e313e21e820f6c6a3023214bc08b83010cde0f8c534827d03da0a7414d8b4d03f60b3c57680cb01921e841238b4516572d2452d466f822e0f8c4d9811707c60a3c0f6842514d20c0433787a093e329d40f949c18036005c1ba466f82d229d40a3415b82b6148c08b830102b619bc492c6b5108b092c58b46b58906123c150466f82b6045c1f186b50a4e19ba35ac4790a562c5a337c15b0a46045c1f18a690bca2c5c36381690cde2c6c2788a2086db29d40fb433f916a0a9c1b6415d924a1d2428e875082b7057408b86b507d220e419f83c10602046458a815b0a56092a0adc49902b61fbc403859f0f3e05944f8415b964a1ae4205840d000e21140ad89c113e321cc13789f104d52c962c08b24962b045c41c88e3110e08544eccb3713831e042ce89798b321e720aec6b502ba237e4428918908b08540fb415d822e1ad441c833f0816103458d800709c6057235ac33f154e103442246a396a2045a1d1cb290d6a1f1219fc117023207b41e081fa822f0cfc13b855d078a045c5ad88de822f157408b88df091e120c19f8277001204641d182a1007627041e543a38a461794145849109061a8c291852907451a8e54281d912f21a8a1d1c479091e27641d883a30ae9276624180fc822f157446f8523022e17965aa85e51021045e46f848313b22b4c2918479091e0fe422381170f9220443db87fd100a1554475c5270fb1045e46f84910906123c4ec82a1007a045c4ad847904fa111c2938ad307f223ac2948aec93b30cfc13b83cb018a0a2c46f852308f212442478483023209f4223852713b200fc53a81690a8209aa1bfc37b06fe1c32588c7ad0f7e1f3c59687f491bf0cfc46f827707892c2e3d283990f79265e4cb876295270e3c3c048df8aba237a48cc919101e1e7c4bac58b0fdd246654985850b061e5a46fc33f04ee282c55388459366102c00387a11636091a35ec66111761352355c3930f551a0e19a88f8835b06b40d887288cdf0c4c18e8500867f07b442289750a4607b42ae89e3147a0cfa327c9030c9d12ce2be890f0fd50cfe34a833f0cdd0c2637f87fd0e7e1d6c0768774856f202c41f873e853b07b408c8309053a07b4585868309660b4c1d18a1b056e28f429186bc89670a741ab807b03da2c2c341811909660adc29185270d791a0e21282970a820842340c20715e512ce14888de853b07b408c829d06130c0446f42f5830e02c40c0429d83da046417a8a3d005e09f42238309053a2c2c2478b110a5a2b4c354865b00161a5434086ab09660de448c8682961707b4017811905ea28f433986950b1e1a02184c1ed005e0c242418b5a948b1d8c28c8772861307b408c82f5005e2c2c51e8425090a0a6401d87a1040e0c245224b0b83da00bc4d942f585ea237e10781f283db055c0f688de95ef162c3bb46c780a21b1a4eccb5515ed193e32787c892c313d45618669009e2c3246fc8df12872c543c6415782ae2c2c46fc52302ad1ade135826f03ca04220dbc9d90f4e2cac3dc415782ae25d435b83e311be1214203815712ea1adc1f188df090a12341e78447110e14b40db46b782ae1adc23889b28d6f1adc55348ed92c219ca35bc9750602055c2128119088e250c14a83e514d214b458289b30f42121c5b084d109c6138459986b7150a2c7c5af88ed079a0814063867296bf2d8c2c788030fae1cf43da8b5f0eb12d8e3d587cd0fd61ccc5af874e96c328842bb83131635250e4a188de92eb15744ba4b5f837621a6153886896bb13643c2497592ea2a9a427c78b109e1e025a0c2310eed2b6e56d880e93eb27d43e44b31901e143c4084b158f162bbe2be878095bb059413749758aba25d2529c7eb116a1eaa444c7bd0f9a1d3c444871492eb25d4206804f0cd20f124bac9751365269e06d89a692eb04643d086b7078a102c58d856f0a02058c4ba88ec9427) (ReplayFast.packedGroup 6 0x106c1e7892a951b1e042c5878c91472ce43ec459385fe0cc2098c1310f11043e0b2810f0c090f7619688a280df148403783dd068d035628e80d48543148415043938046164a097c393025d1556226855486fb144c1be4a118a222a422adc55b133922d610d8a10906b113445a46db88aa20d21cfc515073d0dfe24a83b306fd117e0d286da81ab117c06a42c38a3e0b0a07ec0fd06a9164e1d78592825f1484097466f82be19ba444cad11111155628b8554904300b441041ad836a06b2535c23703e517a600385e88ab7156c5464a5f807a297a508c03914211b9628e86e4945b08dc516496186a62582001c39500050e7e1cf8ac68d070dec341405782ca015a533c337156127b62258ac492f30e0453348ff8a2229aa40fc3e306a9166e2cd89788d9f05d440f46c9838a231a016c145005918160f088fe87b301bc1ee86ce861b144c22583d9061909463e48605101504c62948b2d04a22cb412683e707d204c4441825c8c0b1ff43ec88050fe627d430287b682632cb4364852302622bc412741318a461b24596824d166604c4293815d164e27b2098c839119e04fc0a183e710e6078c4108b1502612cce291824f0d9314a4596888510ce148c12686c904a22d24599852702ba0ecc2a2819f164e1dec3be87770f1a1d74118890a96930f9c1f48839113e157c09e8b449647057459187ea8d93149c3644b458a0a0c5419746c9965a148c44286c896731e4c2c587cc8d931dec3c0877d123a1ddc3c687090eba0ffc3644b1996321d52599c37109720972119c2330f712126424890e95af2b5c22d84530e712b5e3d884550e55260e1d9898291970ecc4eb43f787ee0f141e48ad7119610a44ed84bd0a06269c0a984f0965f05ac0f183f7078a0f2446589930cd209cc21480db09790dfe0f38544801b1f441bf87d10ea61cdc38c800d0f5d2cb6291894281b3050401f408780c603640434b2b84fe2c6a591c7e90f7a1fcc3a787330ed2113c15043f796162c8c1fb4b0b860a2c2a591c0e901c609ca585c2fd0a0922fe22d873489ab2bac26a424d849a22fc2e18b0a8c0b0a9c1918604963b25940a284ca96331d142cf874e96170934291824d0a4e2c2a58ac273099a03d40214b0b849a2c542478b0b16321ffa58acb150f092c2e585878c963725541a14b19849a2c542478786962b111c0db878d0efa24743bc8781054e0ffc5ae897e8cd71edc4fa866a9617161c3c04af190ce2bbe0ec8a7c90cf219c41c8a7a92e325c445a4add898e02d256cc2af13812ab60a78120896b011c0258049124510d613f87b681ab0cd413f837b116a10d432084b501a928960028a24806702040ef83b1006524e637e8640914f09fc0c18069114d22fe3c588bf15de1e321a4c7eb100a15f440140d58c1e24e406a8348921b2bc43fe48bf8a46093224cc00516550df61be88bf0d9d093655a89d9049a2ab44868498955b1e2455a888514a71e042ce877693b30f8c128424d849a124c24b87888b37166c2ce87ec92f325e43cb44978f0e16643c0424d956a093424b890d910e27621b8c4c307ce1572126c78903a22ad424383a3022e14bc4428aad03a22ad42968885152a074455a844704a2093441c890d10ce13441b8853d0cce211c52988b50b3a1e3a55ec7d70b1e1f3255dc7730b1e1da255ac789152f2cbc3c543df956a1faa06ac0d507bd296e0d1875693d327a43ea4a4d83aa2ce251cc16504d1081627182430aed035e07880d704091bbe1e4835b01f62c32058c0af016209c202ac6ef00aa1b72512c0070cb5286650c87ac944301a451c44a1894210da50cc7f50f7e1a0c3e749f18f0a1df43bc891d11f1243641c84c112190936027805109c209342bb4923840a001c49149e58a5a204a492c1d10a5a1a741ad835705a60ee424d810712430784138491587922c341ad490d90720f9c0b3832f0a0105ce01c817282ab090c0aa48e7848a10342bb4869800e00143544097812e005a0e8c1d110d21ae246fc02303c20ea457e486983a22c9459d484587c615842ae821301460c0c17c84f506b50e760fe8564872f0e741cb87bc904320e40b2826a9033080c3bd46e3834e1dba35ac3af06a91aae10987888d47053c13542e985ce0ba415c462d94ca168c55d8af287bf00ac31683de8cdf083411b881903e9182e2b28273020e227a2d1c3af144d162608189e4854315340d182a089db09f4458449d87c623042ae889f0c6a036c54b44718982087c2b24345800e168a19eca75046e09ba150c2a10587225c44c833c825f2b1c03683450cc5015e0ea810d025d015602b80550dc60a9c16144078606133a07cc0f9007d0c960518560861717040a342eb800a0c2a167c60b06490a86320890e853f225c47b429d875e2082144c095002d05ce041817284ef1c9c0d8875c8113108c044424b841207ca0f6c83510010556271816302a907ae3da82a70fad074646f8aa6835b293448741ab841e07d20b9ca6906b5056e175804a82af075c55e4147800a296a08cc35506b602041dc411796160e3c35540b581121494044852b0169033600380c9079902d6044811706022a9c1f180b5054211ec12540b5811211c420340898112148c04481d1022e0c04492408983a20224473811706020a7c0ad80b5079a20e41f48009079e04640a3852d137a2484066804f009a))) (q (ReplayFast.packedGroup 6 0x148c102823b0aee1384185412b82ce043409c40fd805202ca058c44b08ae1eb2044c52b0a46102c206830f093a02241f28a6907c20cbc3d08b4b02d2226c1218247005a12f4135849b02560552044c30f093a1034205852316960c3c24e85230f42022420584090a56138c44d816304860bcc0588423097a1a741ad40b18936249407e83b903c209c413580af028a2a0c1ad4089861e1274206840b0a462d2c187849d0a461e8411d840b081214ac44d80b1016a092c1818089099d02c611d852302c60d6c1aa80b10771226e271816300bd0c3e29189b31582148c18789970a4626cc44d855d0ac2211458e49978a460c3c29189b30dea26062cd8b369273031c07c4423884602d2496c92d068901160828044923f1fe4258880c923b102c206800691c324e436148d7800a001c005450180ea0d62179c05f0a0202d4197835b05e613d2467c2c1103d23361f188450ac20b04497835a9197169c38f434f961a1a741a78109079609bc56782ec810b1a7404248bf81122b72428c173007d1bc61c284550de1169e15386c3035e169a14cc85113ba045401e8298914f1df43bd891d0eba004438447238e461e4242ac855147913ae3a887cf0ed613ac38b489d932e1ee2444c7c915621f62220c44109fd1b8601d86e0910f149403548698b0e1ec241ec7c90f6e1d6c39f872100061ff2410c49503ce235a2bfc7910afe1f22391c7930ebe1c2c19a80108dd7233437587ac8e031f3c3d687f516721cd2375c8bf0fe9194650282eb06c617d40d68972803b00743ad464d8f921f643ba875b0dd61c822a3c86915462a7c33285f513360baa285c96d0021135606f827287ff0d2421483f785f200fa1a4c42d028610a217bc113030d0a8622782a085e31ffc2c3880485ab181453081f284a3047409b406b8a4e01aa0b6c2fd029b141427d814d02d908e63f5873308b6243a11bc78f0e161ca43cc87010e89068616e82db05f60cc20c7cb41031d05c6425817081f30f3417b83c881df06840d4872280d7148c03587cd162a1f640778885010d03be03587d90f9a03562c387d2810f15f43eb406b962a14e4098806b040e241c58a80d5110a0d2458a80d5110a19440358b1503b214e409882070306035444280f901de1fa43f987f103f2136425880870dca2b143d540ef866a01ac58a81d90a7204c4103818301aa03e44428ad306f207e40438ac5046e0b540778250846f1fec3da80ef889a229a035c523162a03544428349162a035444280f90a5219445898ad3066a08dc3a786e90fd21fcc3f88b230ed2136425884ef0dca0ddc2e485bd0a1a23cc3d585eb0c3619342f3860d158a20f4444871505e20694046893d108201ac0774237866a2c4c5698379046e0f6c11c857d0eb6270c35788f30f6e18345628ab085ab15f43fe42518afa1eda11cc3db06f21d443b587fd0a8e0ffc2e78717158a2c4211bc379066a1d643fd8aeb046e2b143da84d504fe113430d8aed1302225c0b5849109a227c420d40d58a462c5406a8ac7162d035629180d4846f1dcc146871e839f08ec0adc55b0de9035658b80f9162a14e409883bb0aa6233c10686f513de20e409f81cf02b61fac3de86e90fd21fb442c8b2301aa078c41087ab04e608e41bf810882b7056c59987c282b72c5429c81310dea233c41c813f039e0f3c4f780f9066a0de41fb875b04a2056c0cf81e50dda1c820adc6f5119e20e409f81cf041a290c1358273047208dc04e885b15460ecc2a28afd05aa056a1fbc15d07fe0fdc0f285870eaa1dbc4fd871a87ef08341358273045a08e408485870ffe15343aa83ff07ee247c1bf87390346242a1fbc5870edd0a3619a80110c36226422f40f9962a14e409883f712b6081c0898b4d0906148c51681f901f2032c25d88e1085213ec146804b09e10fde2918b15169a221c1fb86510a52120c57183350a161fac3a787f30fe21ccc3b485c9034617ac3208191121e023422d871511961eaa285c52915c60de4578850b0afa2012285cae30a520de4578833509062d3c580857d0e7e17240d185eb0c820644046872111961edc22d889c87ef2c54241888702d6078c2858b2f11960fda5a7c5290afa1dd2578c33516262bac3b986590c4213540088af0969b148c58a8887162d132625d84c8969300e4089885296730a9c361499b89b2116c4c042118916077451a420f841e08440c1811300fa00fa21ec48913350d961b2843c8de30a9c3784b338b0e1f22471c72d036a23c43b1437191c60dc410b4b15962a2cb6291824e92bb225c4ae4b158a7204c457f8b09936e0f9c1f48217113e157a57fc5230bc9250e3a78aff0eb104c6098878890cf04e409a8149024104c609888670e86148c563894295e32b1438f4ac7910e2bc2546c6410d85219e09887430f021ddc433859f0f0d219e3c0877710ce165c3c5491f8fee147448f49f1895613f2098c1310f1126ae00e8544909f253c275450b83c605ac4dc8413020626aa02fc50300be13f2098c131151a148c5848175110a2b8c1fc877d0f1624743bd8781109e0de4291850b0da21c24562895592da27c2368c9550da12b160f283b30d252ac649f872095231c8449e87749257211c361491f8fee247c4954665800a001c332492b8fee1ec413f86830d5a24ac30d49fb8dd627ec2e74a8d8eee148c546492b912e) (q (ReplayFast.packedGroup 6 0xb62055c16b136502a60f083b3015202ac1e0887702390f061e081e101560ecc10e8409136605ac464899f116609140214409892626ca200c21d154d0f360f088c6878302a41d981e106e7231c553436f92360f443f2419786da04dc134819702410db6028804d02be04dc021826884e3078401189b505ba0b6c08382fb03372a1455c803e802f07840118017078204da08ec8c71365005e0f081850306081c526802302520474059819b06de14ac08f8443157e005c1b6825704e10dbe0f0818502520dba08ec1e1030a04a40c18a4d118e008c082826306fe0dcc05b83a9079a1004028811d02a214dc020840f0aed100609083f38a5e2a9a1ecc3030a0a26ca1e6c1e1149a061409488c706fe10fc4d689b286e7008c0558373023e110c425832705b90dce0cd812100a205444d681a106e60ae4004809c86df07840118983016626d41b7819b0a6e048412182708783231c0b5837f1365005e0f08023002e00644cc8267026d0db6049810513310cf624483ad140d02ee04181df0762298c05d430f8f6e1c843ba873f0a4a149c402830d8b4e1f6214ec4d310090a3619b87e6845301043bf40138672004a0f8cb250d71058e23b81db146904c63e484350ff9023e11487c4810b04fc0a2826e808314b4291852f053a14ac0428041011e04c2063c1051241023e0f887a1136608ec2bb84e103f60324496814680830a7429587a1010a0c34146829d0f4226cc271820507f214ac04289e50ace04c41cb87a104b221744d9804106da0cd40638485011e200440687b30a9228ea047c4870b1e274404740c782c626b427e8a75067a12f40fc81071325023e22384850d7a14f2020c7eb0f7a1fbc37488370ed21d3c19a81a70b8e196428682a90c4217cc063818d011e0102146c29d0f4214ac042828d061b28b4098ca9702610a3614e87a1048626cc10283f902c60e5c295808513ca0a340988781061a0db2146c39710ba0c3c146836c872f2af43ea428d8f4226cc19a830d0ee22004406891f0ff21d5c2a48555051a23cc3d9871d0c6626bc39d849305a90c3619a830b15760f7c2c786fb061a1d621b6c7c50b1e1f1a187c7eb0f7a1fbc3e688370ed21fa43a7867f14210a76291830f110a0a74042852b092e04c21a7c66314210c3e14e87770f0216743c4429d853a0c3a18cc335061b284433186670cc2183c42388bb07b200d4186430f810a221c584898085db051c54e834485d3051c2ce834485a70e5c387838f0e290b363b781a70ea90a7611d824b10721bd2124c22d031906fe0df8a1f0e7508a63d9827f0ff105f63de88290fd10556549877a806b100401a40e184d609c453a8a85028a038411440f18fd6115c3d540b181621ebc23187f481af1fa43a786990e65032e3f587bd0f561a0c3e640c78f7a27ac3e640898f7a24a43e64085861e127404485230f420214063820502aa032c143829105a62a141e283cd07ca29a40b4824901ad032e187849d018e055458785230f420814042808902e60bb429684d109b6138412680cb14d20f840b4821912460914137826b01e207545a483cd05c22a5c3fc891f10021cec254844f159210da065c24d053a05cc48a83c507921bbc07882e8818f0214187849d0a461e84044856f0ae6031c0b180cb05220b3454283e515e62aa2065c173053a271c1378271150a05f41f0835a818f1034205830f093a148c5a54085861e127429187a1011202141438291019608140aa82d3078a0f945348169018e0926187808904922322169c08905220a54187849d04920c62065c089010a0a5413e8523061e127458f87a10812278c0658b0f0ade14bc166852b0ae60f945348169069e13f4255802d04de09ac4e3819f03c21e2453782d2869f022404282950a56278c065830f093a148c2978409161e09f458f8447016a124c255878913a20b4e55e8abb07be0c2c47f88b107e618ca166c9e3019625840448291052a0c3c24e85230f420d5c16682d309f611ec28140cb881a102c0448287061e127429180cb147a012450940858a4602140aa8789010a126a185c7e90b1e1fea176c155061e127429187a1040a0bb4124c52b04990556187849d0a4605543d04085810a032c187849d0a462ad2056c26f015a09aa065c3c107c20c3c24e852306da1e82042c0890d6a103420580cb061e127429187a1011215cc1aa835b075e13d43428163010a00241a740cb861e127429187a101960556185815481970c3c24e85230f4208ec205808906aa0d6c1d78a09079607d434280cb125d035e12480d70d3e09ba18fc85b04dd0ba61748a85063d0ba619682f905d2141416c816b00490c6618c86690656232427d847b82d2133a176c30f0112239c48a83e514d20f840b488c91245092649c8922848f0ebc51740cb80120c3c24e8089019628f412481f505da0cb417c82470dc1111626d847b08891b3e0168a5c8c2b1f5c38f87590ee606f448844b58d9e206c3ab40f98c2a263438240c7924603e406384b4923b07844df46b58d6a17021b6c23b06d91a16206840b01122474002868505d90a7e14f85b891370ac413d469d804a0b62342c03b05220d54342835a8b830f24504835a85e71f3441a87e88113148c04489d913661e8417980890937276454b830b93b2148c3d089b3040a08ec2bb84e10b8224b2179c78902ab) (ReplayFast.packedGroup 6 0x25cc0d1845b054e169c32e81e5076215144708483144902e6241829880a709c4294827100a602e42918aa280a705c432e805311ae09c42938a9f158a0ab433241a18b160d1205cc271017205c432e81df03ce0a142928650817305c432e8377000e001400a88e5017202dc06f810a82e309c42938a9f070a0d12029c0530cca0ac4138405389e6014c1388377000e001400d80150a820682029c4f304e20a4c1bb8007000a0cf432d82c702e212541b182eb0a462a8c2f48415119e149c50286e7153e153c19c805282e3001c002827105260cf432d85250bea13cc12c817105d614a429182c512e50b1e13883770a8905c60038005002a12540b842c5949e2a8a149c007000a1aa41498a9f06f20d1215cc34102f50a4e2938271828e001c00286bf0a5a09c2142c377000e001400d8015088e0a142fa82b9028e112c22b82928573149c1588665000e001415c82850bea196c2278657068a2a7c1bf83850cb90ae6158866506ee001c002801b088e00541a282db050a239414a852300d61aa4208837906ea2a7a158c527153e0ab61c08344850b001c00282850a4a19ca142c53105090a4e512866505b60a54354838f06890a1600380050d7d09e62c1834484e30d145518583028d09a63e483db102109460ea8a34849b020c4bd41f3876207942938ac50a4a151427787d90f6e201422384830e7e0a9c47087fc8237046c37841ed80720fd20e8c9b70426157c2e6889e83331e0457b878c82c71f3419a87bc82c327d40208098826b08b40f9815e813304d404c87b882bf13e43c6414f84fe23f209ac0991321029603480a4825b1da41fe87668257058401f411f811a0e14344411d8762140208dc603117625e2050c6330c7a20c42d585e70322049c050817a8203277c3e240cd8f7e1f741e887e8815b246c3f287f107a21f1a055c1a708c61be204ac2a31201015e03486b2808b147449d4043826e04d40b2811a8033008c0f0811f02d619f4302884b020a00640a082728033008c00b816b03c219f43028019020a00fc063827301fe03940594019807600f4196811b052612f422082d8802f07840118017019a0114240811f012a00fc021816b0cfa02ac4258105016601cc02b82b1003102ae196840b09ba0c0c27f404380860ecc4d980cd012a00fc0228023090202b41e68073082a0ac414282d8812b0114240811c808b010c04a804503c2231c057821d03c206040968272808b025410e80cd00860ea41d9801703c2008c022816502be00fc1e68073015e105405582f50252040429b823f03390406122826c808b025410e81e1004604dc02286c90d4602a2022c0cd0c0a043401f81e1004604dc04a821d008601cc057801906da011405540ad843a0bf417f856281570a1400382ad0781025602183b3012a0b2c16389b302d62a9c297894b015101160948045024102560218101015e0334056809500a20ecc20480ab015218140bf891682030334056809500860ecc0f0802303361024055832707b20b62066c01703c201f40838998815b005c01181e1020a02cc0268043076610240558605015205fc022c23f008902a60f080230dbd025602183b303c2008c04a8073000a066c0af8409026e21bc4d9832d09fe0c0c16c409580860ecc2048043076626cc02bc1e1004604ac01f81e1004605ac196899f05b20a1400c4043802e078401180b7012a01cc02b80a9019a053c02180ad0086033400b891d020a008c0f080b7010212040b1811f000e2412056c1010bbe0b6c0d082fb025600fa021c0570202005c48e802303c202dc03980cd020a006c15880070d4a057c433813702fe010c056414f95b20dd208ec10d02ca1812066c37f00ae005c01181e1016e01cc20489b303c2008c0b5832b026e0b7415680188153015c01180a902020c6a054c017123a0414030852d0a4e07442084061881e0104209405780ae005c01181e1016e01cc20a891d020a0ab400386a502be0abc15880610486010c410853680c3005c48e802303c202dc0398415020a0ab4003815f043a02b202bc02303c2005c05b8073012a105410e8061007e043402b816515f218142408121029e02b2030c28505b60b5c24983270b260bf42b140178152005c24a806500c218b404a811d043a176c053c55f060a0fc204ac1e100fa041c4da409383da201a030c01703c2018404a8093019a01f4053811d043a0c84096819904d1047600b8101892a1022066c061002e125424986c91365024e054809280c302a4030809381020d642d183011499018600b8495092602a40f0802300c228cc053811c80cb01040e84061802e12340328493012602a40f08023009e013407f8105020226d403e8061058a0b2415c827904e20934066888f07dd0936126825107dd09c607f840d060e131c128c21d04d9018607f840d092a124c030828505ae0bf417f89b3043a158a0cbc09906de0d1a04cc337066a1f2a00bc0a903c2005c08289b50126026401180ff10ce05fc1364017802e024c05481e1004601cc03e80a700c2065c16d82ad055e239404e815f04a1065e0308285150a00fc0b28196812702a40f080230902047c04988e5056609c403985330a620272049c48103c2008c054809301fe041402389b5056201f416e82db05f610365428a39007d047e08f815f026d102e15983c1864e))))) (q (q (q (ReplayFast.packedGroup 6 0xfbc02980d50496149c04c837f0a4a06dc29182ed0f261e3c3a287950f461e6c523852105d50bb62c587e70eb61edc3ec88050a4223e4175c0150c350ba606a87910f7a148c2c587c885b3162c3ba42d38a521dba165c0d516590ad6290895d095621942d240118e9e1f3438a893f1076004214dc5270f71092e29188870535035644383ef03c608344ce830515160fc411d80e304e605ac06a87e70fb6161c3f040d5910e0fbc02982030a4a2674182820d151608b411d81e307e2038c139816b04960cdc06a87f30fda209c3a784d70a420a6c4af40d5910e0fbc4ce8305041a2a2c11d80d50537149c4e640d5840603541c8809f110e0f3c1f780530a4a2674182820d151608b411d823503c60fc4071827302d60a6c33b82d30eb6149c162429b8c22299c58340d5910e0fbc4ce8305041a2a2c11d81e307e2038c139816b01aa1c6c2c3872081ab080c19b888707de14944ce8305041a2a2c116823b03c60fc4071827302d6092c1bf8527036e273414d867701aa0ad430f884705960b4c4a6880a85a7153c199856c859721a43db42b586ce25e457285870f6d035606a87d88537014c30e829b0e8e1a0c3a5429b866e14842d7424b85e21faa121c3e500d5066e0fa824b01ba00fa002c245048600120c4c29b1046011a03dc07b008d04ae03b83770b6a0e6a08cc42b0852044c14b803e80ef0b4c1e1404b8ffa1fa41fe87dc80930124025821d03aa05ac44f887701c6182a025c1d50096044453e404b843a07540c04049843a075402488c7030201dc088889f14f9012610e81d5009206242ed83050336038c43b898e8093012454c85da8093012c18182f9060a0124023889b04f60ad42928118809301ec1ad4047808e0122025c1d513922a1409540498096012400342c983461822163c491076214a401386de858b05843ec888910762a42158c4df09ba001a156c96b0c36229a14cc7110e5e1e9c3dc80030f9d0a4e53485a2850b0784448427188061a2a12ac55d08520c0412e41e78f621c6c1bf873883bb014412a41cb84fe1c320e0c8050343162c3f5414786aa0d5c18184e880a7084c2b0814700a606761f18886828f084c2af8561060a004c059803f03f2018c52f40b38072039c34b4053842620bc2b0401b8426077c15f8183110e01f4039821314ee27e2009c2130abe15842e68882801f07643c7870b03ba1ca400f81cb033e1c8c30f85d90eee003c0e8879c801f1e3c2368126800f09c45518007001d002e23288f6800f002c0a3800506c6006c2c28aa2800b001c002800b028e004c175845903ce014c0598695082a28140dd853d0cce211c00d890f154502ce0058147003615e4551401b80260bac005814708b2014c003800500821b9c059865b0a22067429e866300360ce4149419d80260bac005814711ca001c4258005038206741b1401b800e001400581470166196c28880410dce006c4a289088037226444b8007000a02cc32d800b028e004c175801b140a06ec4d789631055006e0038005082a006a09bc03d022902ce00982eb0016051c22c805311ca001c425800501660d8c0f3819d0a7a04dc333884703421a5445e863e8343002c24c419d833e06c40ce86a0826f001c00286a9026e242402086e7066e02cc1b1801305d6002c0a3845903ce014c30c853c826f002c0a380b306c6001c00283450b32235c25c8a368167002c174401b80160bb200ac55112d5004e00582ed0016051c1a280130b062a8a009c3450016051c0038005002a212c02086e70026111c0d088d702d604dc0cf81d503c2281432e801b050a1aa200dc3d1066e1bb2009c8e51096197c4b981e70016051c0298007000a004c29e81a70589004e42583450016051c00380050036004c2fa86a702d6111423e84db00bd004e00982990cca198445d88e51096197c4b980410dce0d14005814705622394425865f12e6010437383450016051c0038005002a005c48e81e1016628141d483af00d2069c54f86a907a20df2009c2990cca198c44c88e51096197c4b9800b028e004c32e8017140a069c5108007000a0a643328017140a041c472884b0cbe25cc1a2800b028e014c2fc82ad0cb60e4c46f86a906322a7a009c661117625cc02086e7068a002c0098146858b281420a892c855b198445d88e51096197c4b980410dce0d140058147091a0ab4158c65d0027004c14942ad88662394425865f068a002c0a38007000a02a40b586a68533198445d80410dce0d144bc82938a5a2a7a142c8bd125909e62a7898684e3002c13c814683cf002c0a38007000a143c28a8695082a28120d0c00b028e1144007c52b0be9002e0038005001e002c2918aa30b0e0d120cec2410339003e2918aa3001e06841b141718a422c6c13e8428801f148c00740b987a20fec2e7400f9096001c00280150142003c5028aa3082a24242be83448143124443a400f9546014c05088870dce003c05c8a9f080614942a340b9801e1994003800501421aa444386e7066e0bac0ba801511ca02e432d80030cba07941d58afc8173001c05c400f9546028444386e7000e0014354852912e62b141a284110cba0f440078a9f074e2702050c52912e60bac0d18007000a006c00a85250a4e22f42fa8a9f1212146c0b88665091e2b141d682db067a197413e865b089e02844ac41718a52) (q (ReplayFast.packedGroup 6 0x1efc3e7876b0e2e03342e7400f809e013427840018002227c00785610c6a088453d89b70a4614942948527017e0d5c1d683b10ae902fe29485250a46057c5938527002601ac04c80e880cf019c023400f8a46003c00084c111a620e429380fd02d614a405f815f1502026400980e881fb0c6400084c11072149c469889f01ba00b425585250a52273404c801303f22a0407e85bd036e1bac4f98b1081cf1fa42c58798816720f42a686eb002625ac33a80b3121a012c2b640b3802624c200ec28d0f91003e000889f063200b4059800f0a06000426088d31072149c29185290a4a227c07180dd005a039c29380990a4a14a42918013003a13c40a981f904de04d459380e9827a1e32073c099139a004c05f80e9164e06dc4aa400f8002130446988390a4e026418c8523139a14942948013113e039c07180dd005a0f3c25f84ab02420cbc007801d017e1e3459384cd0c4e09bc09a86770215007629380990a52148c009801d04e607740fd8b27029a1e3200ec5270132148c2948013003a04cc0f281dd03f62c9c0a6c15f027b274c08541338a4614a40f4826f03f21332007c1b700a60bec0c1877b0f06003c0e086af0ef1048600084c111a620e444f80dd005a149c04c8523139a14a429281f901f9042e2918527139a14942b684d903421e6a07ec013164e189c32c86770c42229c562815f0f0a2d0c3c640e9802602fc1bf8b270559000618c855d0abe07f407485230a4a14a429380fd00020c0401f8873042e050409e815f0a0a13f418a84d1029a12741a68353139a04842a28b45033e00741688b2709e215b4099804d0cee07a408585e10bda18c4193808b031d0536180806b07e103f6291855d0abe0cb401e8b0b07ce0fac17e84fb01fa014c3c685290a46149c029855d07ce273c4e6886302be13442b6867707d6004c04c862681fb149c04c8523139a14a429281fd079e0c640a6899d04ca05ac133854506ee089c4e780fc844f1cfc3fe87c9100a19342278ac50cd503f61bb80130a4e19642d486210ef60d1c034877d06ee149c50783690546022c07e8ac50d3903f607e83b4829b03a40a680bf044d0cb62ae855f01d207f401f80a310e6085c09e832c82931f4420187de82430524090432d89fa1344294852302be149c18c8b4506420fc44e683ad0a8a067c00e89cf0ada19dc2f085ed031a0c9e3a0876b0a3e05da190c525093a01aa18cc4b9090609520a4c151029213f217ac4850991072e17a81cb03850bd617a87330b3a163c2cc87290e7a1ce410e855f12fa22d444f42f5839627420cdc305005a066a0e5c7330b0614bc39f417183961c3a0aec0730ba1004e0ae82f50a262174290875700260e8a053c0a70ac1057618c82f50a4205c4571815d09e62c640e7874286330bd429081710e9e05742c3875a82e305c4291815d09e62c5a12ec07d140105c60b880530f02161c0ae41718a4605c210ac10300c105b64e6864e82bb0bd428c85130a42057440387551012014c3c3415d82da057202cc21d113e130427b84d500b1057617a851d15a6057428987f900a61e0a0b6c16d042a0bd428c8ae30a262034292806b0fca1fc412e8a450632149c56282110fae1c7c39e831d811a047c0d7895086330bd428c851315fe203212ec2f50a32144c294880c842b0bd428c87b515c6144c4068525100601ac29387d70a4608444e68683054e1cf4495861e82db0c6417a85210a261d5c24184b90aba157c0b68873043e0c0417e8933129204520b6c4b90abe1574241825d042a085c05f816c84bb12e4241896504b90c6625c831909060004214431985ea144c009c0130f110c0e2ce879085eb0bd429c83a316a611fc009877a85eb1f1429287c50f7a0bd43e1852316650bfe18e806085eb0bfc17a8ae30f8e2b4c24185450a4607642bf42f585fe14a418183190642076434982f4864314a418c815d097226743bd43198f22149c3dc82ff060601ac3dd87c10ec60c640ae8749090626ac29188e30462255c28387c91346100c2b642ff8a4e01ac3dd87b906061cb43e082ff0f4a0c6e22d82a70f7a08044bc42ff860601ac3dd83b3074e1ef4294870f05fe1cb2181c30315a6057418cc0530ef50c0e1088ae3060612e43bd80bf0ab90c0e4d087c285ff1d8c0d787630e1e1ee444e894f023d0bee0ef8a8682df09b4139814b02dd0bd63d2872d00d61eec3e085090a46149c3e487b9054e100c36186470c422372178c51d0842210c333833b0c7214f4407806b0fce0f443f942ed889e16c20eec04f03b90bae2be87e685d3149c568415980fe03a41ab412582b2118409242d9842e0fac4db42cb8762077c04080b6858b05c43ad40d5892a05c43ad80d50f920eb44d5424b910e273206ac33b110e0cec29381710eb603543f987e7139a0f44294837f058905c6029878c81ab149c56f40bf910e0fbc02983cf049614a4293809905d202fc3ed874f0ed21484008837f0a4a0bac06540bf85d2221c1e783ef00a6035412582cb0a4e124429482ed05e202fc29182d8817f0f3c44383ef00a60bc405f8523114502fe44383ef00a602fc2c585230eb502fe44383ef15a202641e785210b9e1c4c365855102e21c5c32c8621006a02fa0b8c4b902e102fe2a885210cb22c6c2d4862b050201bc05f8a2285e31e4c3a2875f0b9e1c2a176c2e9110e) (ReplayFast.packedGroup 6 0xce1d88009023a0574513811106020622014c08103be00a405d80430a4e00cc14b82bf01b20612021c2cb03be0ec44b480f3023a299404e401b85a6006c09687e10a4a01ac0f2833d0fee04cc3aa87ff0766062c09a813d0e721254011804310ce2ab43c3812905a904f60d1844f0df904d600d812d0fc2149403581330eaa010419e87f710160aec3ff809f0bd619040f381a3089e15a2099c1e50526020410c8182825b14943ff801b03ca10f43fb812d0a3e0ecc2a284470a521dbc04f82bb03ce068c291852710161f4c2a7833912d617ac3208568825b006c0f28755087a29f45ad410b81021aca00dcad50036149c3e9401b90121e74292835f00361d540858afb00d61f841bf8529124e1dbc077812180260632085c529067a1fdc3ce82bb0a4a1ffc04f876f03ce113c0d680ef8a46202a00dc01b0f0d03b611d826c81d70f4413f846711d1039e04086b0819b1fac26c87f280bf12440f184ef02d60eb4163805100bd018e0318046817f013458b409184e609ac07a885a809b221c02685c28097012c0208b27162601360ce8887119e15841d8821710aa2332025c04b001b1524006404b950201340e785510f2a0004048804a816729cc46984c5137902462cf8836809b15342a887e6809715443f0400d8aa21f92000c5290001000e15385f68003003429380fd0efa003407e83210efe0244006800109220c6424780290096149c019800301fa215a006c04d001a0c84000848f09221e943dd872d06360a6a048c04d001a0c84000848f0922149c45e87a50f761cb418d87b8809b003400084790f8222f400084790a4e0134006800108f21f040258321091e1244014831900660524001404b809629e40258053001a1dea025c00d0002123c2488447009603f43d2872d0ec61c3c3a481b9003e017429382328097042c190800108f2012c3a9852701660524026c5231009012e3ae800109221c9c000848f0ef2149c38485a70ef900360268523000211e4294800d0676004c0858321091e124418c804b017e149c0f289cd036e02444ce855f0aba07f41e78227139e02cc5958746817f0c64000849108f2123c085804d0a460cec41e8529064203342a7801312d602fc32083d104721eaa025c04d0a52148c1908319009604d205fc3190002123c085804d0a46124419d883d0a520c84066854f05d2004c32c8b1b0b5205f405f83fd02690136000800d09220c640ec804c817f0cec13f81710f52299c3a34091897e13dc4398059912a09ca02ac22d12bd013602c8862801b148c000848f001a1edc3c7858b0f550036006805303310036293833b02160c84000848f08f212442238319009a00343ad87fd0f461cfc4818131036a0bc2026c33b00261f743e587310fbe09fc4ac86330fb6273445d8a54801b000423c80bf0316042c190848f0922111c18c804d136e27341e780e7067606dc009827f0686183430988bb1086181c09e805501d61ab4048809f001903ae4ac87d08123153c19d801304fe0d0c30685fb144622ec152868f01d60242026c00108f2042c190877d08061e1419d8013009902fe00084790242000424883190aa602fc3cc86d90e521d7c3a2827f01d902fe18c8001088e124423c832102be000c05f87510e6a04cc3b540bf864202fc0968774817f02fc3ad83fd0e9d02fe000849101de09fc19d80130216111c18c8553017e1cfc0c6c54f0462139205fc0ef017e23c4184415f8fba1cc43b387df0fce1e543a681a9017e23c2085c3210216149c04c415b807a00e41f88470821714a407e83210002123c248802908f2111c18c88bd02160ec4293877d00660ce400187dd0f521cc43a687670fbe0d840d188e0821703f41908001091e11e4248810b0a4e1df2085c33902161ea20a6c7d906721f9a059c00108f2148c09a851f0642111c05980fd029902ce00084790a4604d428f80030642111c059814d829a11ca059c3210002123c23c849106321bd44ce855b095613dc11688d503ca02ca0a6ca8112d504f6395872f11f21cda09ac00306321d443b581350a461ff209ac3190002124439a81a3026a0634116815b0f0504d618c8001088e11e442487f4826706b43fe41218f3620140008479034103a659f84368007149c00140bf8a3e17bc42385d90bd6225c3618acd057a2562001c001091e000c07e8779000603f43be800301fa000423c878500021244190800301fa02fc15386c30e4d02fe07486470c4229543c04003800211e4190848f088e026400187b90f4a1f0446e82a70401000e000848f064202640098003013e11e424884470632154c05f87ad0e8e1cac36e878f0ec21ebc0d180ed0242178c2ee8843108e23cc25089ae82430a040ff82b50bae0bb205fc001091e06dc23c8491063202fc50c861f108e1c0205fc0bf136e0f3c000848f036e0c8404c800104fe111c31c40bf86420264009800108f2123c3bd877d0ef21e14026c37b054e2a042e340038002124423c848f0632148c187800301fa15d2001c099017e04844db804d079e000c09987a50e1e1cb42d387c0826708dc2c5801082431de43c18003017e1c243c285a70e4d000e3a087250ec61c1c0018760819b03343b3410b8e621c4c3b385a70fbd03f616c88c081d30ce43bf40cd8fba1ea4398874d0e260b243dd40bf85321d2a026c7e90ea2))) (q (ReplayFast.packedGroup 6 0x75c29c808106e5056e148835881771f5c1be87c680fb08fc0d88769048201f43b38041049501f611f81b10ed22adc1dd8af3047e06c40eb8abb118e056c03e80bb007d092e2c187748483005c103827682df09cc09f816e847f005c0e5421b85ea2d240ab418183aa060424381110436214a0e7c8f3115102fe2498a1481430fec1c289a8813b16dc02fc05f013a1bda02fc0bf00be1b54050823b00821ba42c781cf0df626dc106855f060a21c41f841cf8b3a163c36c88bd0df505860b58160830304440c0416183c2267a06ac21d112a21da050c0d50dfd027605086fb00021bcc04e81cf02c21bfa0e7c0a10df6073c36a41618dd2028437d80010b0e1bca050c523014103562c186e8817f1bcc2cc86e881431ba42be86fe813b1b642cf86e880f31444232853c80bf1b642ce86e8803b02fc00e805f09de05b202fc52500f20eb41d88027003a05b40f180bf02d6028402f8151058d01e604e83b3074e007406a80790e4205843ec80130fe61494294806b0eea1f9c0bec96d023d02760be83ab0f6e1fcc05f8525013908f60d3876883e71f8c2c787da83730a5c5a241a388fa285209bc353069a088a094c3a114ca285c1ac86c5004a01ec01f82af0345048650580610789046e446856481e70504072803e80f3221c528401180221ef200ec0bf026e007403c875b02da149400087f30a522b14293833d0eea1c843ec8adf00261f2403582f5011a1f9c542868904ea186c034812080f3000409b87f300f21e8c08d8529158a149c1d687750e421f643e480f30496173a03cc0010b96204200ec137003a0eb403c875b017e046e24789aa803b149439f80790eb604dc3f987c900d600740b6812910222c5c562872103722aba03cc52500f2046a0d1c2fd05ad01e6293813700f22b1405f407983b21ff4402873f089e04dc39085290eea06bc03c83ad0d2602fa03cc7d9011a1fcc1c2880500260584035822b139a01e4235896a826f1cfc29381a30e421edc2928137100904ee09d8b44826f14a409b41a38e7e14a43ba823d00521d6c0d180bf000207cc2f2423d8a4e1fcc3db87d907021cfc0b08525100a01ac22d89cd0005027600088110f92004c3ec880500d61f9c04e8978846f0204111411b823602fa0b6c11b049d053609e8640826f0c343ba4129800202fa08dc0010bc902fe05f8b170fe61f244058227009a1494402811b02521cfc06a85270f6e1f640a689cd08a604da094c805009a1fcc405822708aa149c3ec814d139a04a43db8137854e0e044bf41298246093c0f2833d046e04a43fe851f0eb5046e3e48525100a23ac113880b009a1c840b680250e7e1f9c3f9811b06721edc162804b02ea04dc3fe851f056d05b606a85270f6e1f640a689cd13c102fe19d80bf162e149400e80131016201411b80d50f6e114c0b6423780960ada0b6c52702d9053e1ca814e846717f414141258b560492118c7cf0a3e1d2a0a7c06d029d089e11385250665006e00d87e10fda1f4c3aa876f109e047a114c8d3005a04fc04842278a46202c292829c80a7014c099422588b22092111c1850226222c0c14137852a12241d682df05b60c4409b421980f60d5a100c2a707121c0a0fcc8d3044607e20ffc083044a25ea0fcc8d30226061c469811307da220c1a9842e83e300f426186d283d307a43ab87450b3a1d3a0f4c745163200043ac85970e9d079e4a687f683bf2c0c3fe41dd8afa1faa0e4c5290a461dd42be876881cf076c07341c1851202da0dbc1c9057d06d6294815f092200a20c7c553031d06b602f8886834313f418a84f0833b0bf41974199856213fa0cbc4b10fd1063e258830a831b08f411f80068243183c090418b92d60d3a0c4c5830f0105f629383b4826f0a542c98331026e10c20b8ca591159057e1d889d68267148c099878c82bb23cc2ee845e82671e042c3857d02661e2a0acc2290f19052612081cd04d504d65408041164d04ce0008786825b01ec31b4129800229f2090c33b032d047629086d081d71474075408980260222067c041154d01d629c81f0808f01d4023407380e6011a004c009019d04363f287f107f61f5a00dc01b0e3503ce13487f28187030c02340ef860a09b413580e3027e00fa06cc4650a22194a024c21d0092157a05dc5db060a157a019c0810bb6075c53f8a5711a5006e019801b0f6202ec1d5852500d61ffc1bb87c30fda1f4c00987e1054e1a4430d804b130d02ee1698523101600cc3e1852500d61f8419b80bb0a8a067c0f281210f3902ee292803300d61f84291880b0f860cdc00d87b1088e149c3e9837b08062b9a04ec9890c3500ce01980ee80870a9c19c8015151900ce12983b103ca151405d809d0a4a00cc45f87e08067149c3e980330eaa02ec404851b0a46202c292801b0672111c3d887ff0a4e1f4c021833312e102ee291880b03ca02741d8801b0f6214943ff8527058215143e987e1088e036204ec3b100361ec429287ff013a2b5c05d8809103e1f84291852710161f4c06cc2a7067209c41c087ec8177148c570409d80661d541d8801b0f6214943ff83550d8a02743fb85270a462c5c3e982a71016207c3f68ae90fc20e0419c854f126d02762458349153610a2021c8090a96283402087e080670ec40408359003614a4014803303be0ec432282bf021a011c1458159007d) (q (ReplayFast.packedGroup 6 0x13600087f10672056c0ba8523004e294408f861b0c1e299c3e3833d14e225aa018c7f110060ce452889cd05760e0415389370ff6026402681e3006102660f2803180622c5a014c01b0a4600040ad801d013202b401480c3162e15f427787150e662b140af87ab09060a9c05a40c3876215f438a40b5816a1fa2014c01b02b6023428d804b0672148c2938027139a00a41b485c90c3500a6291801d0afa000458b801b02b6069404680ad01320ddc1c484ef0f5600a419e81910fd204f42f540af867225ba056c523003a14940ee40998036012c29180270002294429385250132146c19c89cd003a15f44b680ca8133009c00080ad0036012c19c815b02ea148c29389cd003a0264562857d0021006e00d804b8002009c3f287db0a460baa00dc01b0002148c0258b16813300045ad404b804e000402581d90d260eb40098ac50672148c528815b01321fc40be871e8133009c00080130a46294429389cd02b600742be89b10a161c52025c1d90672148c013800114a2149c4e6801d0a4a012c2be88030f6a295430f861d108e19dc04c88350ada1fec116878b0906081c0fa854504ea09b405789928133148c2928001003a012c2be8b348097148c2938027139a056c29287eb0f560a9c025861f108e033429287eb0002148c00e852705e6084421d802880971eac3f58201019606d438a401b8a46250c000c04b0a4605b400085230a4e009c4e6801d0a52149406280c90186026406080db044e15b433b86430036037c3e888db086d037e00d83390b0e1f6a064c0c50002148c2938027139a0074294852500260304113856d0cee17b432180db0192006a06dc0c100022bba064c227002608c4064851f083e1d4a064c7f509d6079c1d881e50db61eb42a284950e69030e0628001044e030a062c22d126a04ca061c5230a4e009c4e6895f0039030655983eb11a621cc262855e80d7116c035404d809a1cf205ac13d151901ae1538389128d018e31d850c809b1f5c46587b480531cf42be8732804f149c292806b02b6148c00e804d162e05b403184ef004e200c3eb87f115d62cd439e80290e3e0e1405a833d01861fec3ac844f027a16e205ac8030f6a116c06f40298a4a200c0ad84ef0e7a14a40af8ac5088e120c01484370ff605343ac4027809a148c2928527162e05b403184ef00d6056c00e857d0f9a1fac39980b50c8219242f980270ad6030438a815f158a120c0ef81b5027a1d3a060c08d035e064a013c0b5108e19e429280270a4600742be80cd009a2c5c0358a6902da05a4121804b0ada08b409981fb0192082435b40b58a4600742be8525009a2c5c0b6806309de1ccc3f5806b096608e422787ab067a1fa2031c04d0a4614940138b1700d629a40b6816907c214fc2a183b1075a2d140168090804f013429180270bc9017e02f85be80c3017c2dd402b80be00aa013c52500d6009c1aa83571586018405a854503b2079450440618a4a01ac013835506ae2584561827d00c60134291801d0a5212ac263814709de050c4ad8a7114122bb456280da804f018c02685270a4a01ac291853f0a860eb458b80c506b6009c18b83c907961b1c03080f7020625dc278826d09f603940a283f6804f149c292806b009a018c29f83ad0a462c5c062835b0762150c29489930182282401381210192081c535800704e605a401f82e706520c1a090c5270a4a01ac02680630a7e0eb42918b17018a0d6c27a8b0d12ee003c27d40278a4e149403583b1009a018c29f83ad0a462c5c062835b1412150c013803d0286279a013c4ab0a4e149403583b1009a018c1d68523162e14a42a189930182009c375837702b6007401f82f9078a0fe406f81df0a2e036a06fc8030fae1ed459a871f011a0cfa06dc6eb03be23ec25940c59436048450583c506260bfc4dc84fb027e101a031c04d0a4a01ac2918529067a2c5c0b6848302be05bc2a1806306b62b0c14b8993018212f4429813b007d030606d80c50182269c139814b04ad018e0b78543009a148c58b84830a4e1494035816d02be0d442148349085a12ec25e806301e613a406f85c1062e0854136416f809a148c58b84830a4a01ac0b6815f06aa0d5c2a28ac303b22822061c5e503b21a4a031c52500d629a4061806307962b0c17c885080c7149c292806b14d2051c29f854302de05cc1ad83ff00c604844e283c482df0a5c21389e681871494035816f08462b0c14780c3023105be5258428804f124427781ad03c605ac0af82c7004e230a0adc52903921dcc291801d00021dbc2c3876881db12f408c40d98fd62aac40040a7842617340534073866e036202bc0730a72015c05dc52d154d01ce0398041048101ce00b80570c5a01ca044c08b0b5901ce10e81d700e5015e00b81d7047e01040ad8057043a01ce12780a70abe041c0b740098082075c103887d047602244d38105001201cc0c1407d840e241a02bc23f00fa015c1294089840e03b202bc60f02b6010400b81d7015a092c10d830b08ca015c29c88130176163c044421b8a72086a129c07d02b6005c29c866304a6086e4d984850435092e125873c84a7004c29c8813061614f403c8a6d0497163c399415b875e0204579815b150908fe11f824b0483221403a423f8a7201d411f8241154e005c127c97d116a029a125c539154d090629c8400847f) (ReplayFast.packedGroup 6 0xa543d9827d0fde019c3b88099005a200401885090e3a0e6c04b87d5011a0a9c2d3836b0e760c8c4038487005e203427980e4812f026405d4083805e0264406805d00260d6c04180cd085d017602e806781320fca02ec05d005e01ac3f1802d1002004c3b880670f66025c39d809b022604a43f787d501420d641d7831d0e39028601787d500620b840098509010201ec38e838b13aa0234151822a813700bc04b873b00620b84009809b0102020c38e842f035e12f404986490be6064404680a10fa9026e065842e812f1234088842c80cf00bc02e809900d61f8c016880100260aec033835f012e1cec04d8111077202cc1fa8305085d02ce3628012814b00f40f64097854e1b0c323862112f21fba033c02f0ee21f540338097005a0174017801314ca1c7439d8801003f007c0d78031024e175442f84a7086d025e01788ab0f11019e04c87a080bb00bc009829706a6037c0098137033e0a3c01782950f660d4c14b806b0fc600b440080310226044401f873b0fde0374033808b032a1dc40c8805d0be2007c310871d12f2025c3ea406b819e00bc009806b108a15c2035c02f06e21e22016c001005e00b4024c013163e15c40598788805b0004298804915ea01ac052802d08ea0ee2035c0a500260ec406d802f01da1e7c035852b166103b601780130d021e2206dc02d005e029400983b1075e036c355856081b70264009808107d6234c05180db14f2127a06dc1db1571029602480a4818700043c440a5805e00040168af508ea1ecc23b873b01861c7400f812b0a6614c43b887d5035e0234052801304460d5c1ac81ef06020a3c21288ec818700bc000802d15ea004c0408a2706b20c0421280de805b00bc00980010a6214cc3ea87710092203458f8af50186036c128873b005203b457981d7005a04dc21440ed8026142438e812b035e24f43c486230be62104116882d0336037408c40db800214ac36640c380020124017880d0a561b34000804915ea2c7c298801301b603b407b80ff052a0a3c06140ff802610a41a4824d007d03de000804915ea14ac00986d70af503b60098a85052e10b40bf835a81b7004c0408af306b60a5c5424049805e0004295880f0fde01243f7880f002602b645e8587100d014e00986cf11a501262c5879e8063012405680311106004c1f6802f00a629cc3c440ad8062111c12a804880a7004c0188049016604ca024c02f009200042b84049806200bc009805314f2201c40b81bf00922602035c02f12e900c6018803b80022bd2018c06b088e0004590803100760004018802f0e7602b43d9845b0a662002056c00100d62c842238013015a020c45280cd897a096a056c001002601ac14a803106b602b4590802d143a23ba065c02d030d026e04081db02220612018c013006200bc000806b16421e2434088ee810f020406f4031805e00043b8806b088e1c74018873b01961ecc236845b100e200459080130dae2d2401f8083005e021c0668356810f004c043828f0dae2d2401f808301ba019c298809b0f1203fc0d54087810e033629883b8819706bc01784470026142406683a106ee1f540148952806301ac0008b21088e004c0888031052a10b2018c06b00022c840888013006221b414b828f000201ac0178b2101961e22018c02f00021ecc0358b210222111c009880108a6201c01880da81cb00bc009880700622c8406dc0db01bf18dc3c440db8026020c4294031852e00c2065c12d0025021e00986c501d901ae017804b80022032017c0130a72143c2888087163e1fec06587b5005e11bc23484570e7a202440181110dae262c02584bc8077071c51a402f810e14e4553852f0a72021c28780cb0f6a1fc41cc85110ff600bc1dd80db0f422a9c4d987b5163e004c284852d0fae043401d806b06b60fd436b8003100501ae06f801280771f5c3b987a1154e1ed458f8509007600e4130873d02ae1c7c295806b1005037e14b8a8505ee00fa06dc50f010e14e455389b30a76032c3da85110ff62c7c17080130102020c38f84bd116e14ac39e8803003e01ec4ea82a302e1012e041804a8143028403d40cd940e004a065c0cb0a1e144404387fb00260a5429c8b1f005e0eec066835b060a2a9c3d083f501ba21f43c540cd963e004c04184bd1365032e2878511010e1fec29c80ad80262b2c4d940a1855e2752043c515010e026400980a111060fb453987428143157c04380990a2a02b444080128133004c050801303f20262064c5830eb50316009855d0abe0fac43940998132158a061c3b90431028605182970986028204cc88303fe004a043c087013102d63cc859d0fd1026628887e90b321fda043c01314f21012017c087013200bc4898012815b085c3a140a1802607e408d835a805f021c28a874d0132004c28887dd03f200bc3bf4099810e004c04c8ac1108a101204cc0130a2214543a687dd03f2130c19240878a1e1f94026c53900c9012e31b878a806312ec21840298fde1f5456d83fb00821f8a013c9d10e76296c3b8401b8d0e199a000c5230002179429180010a4e007400d80870f99006e29180270002294429389cd02b6149400d804b0052200c3f8803101321c7c02681eb014102661bb83b10766004c3e381eb151d00c600080290096006c29180270a4e056c29280310f6a013438f8ac5162d)))) (q (q (ReplayFast.packedGroup 6 0x15c3f2877f147e160c3f34057800207ca00dc01b0a79014e0b581d504d500de01b803d8f422604024803d009b0b643c44049930224643c4852d102600a402081010fc61e843cf87ef0a5614bc4db877100a612d440087d50f8a0cdc009859f0aa2013448589e90b8e18bc12f822f0c520a9c154841700be012416740539232010405387a0809b004c32a87c480930b8c1ea83bc807307844dd402f86f224dc4b588f316360aa430d860d050200d4037809c805703440158282805b0cdc0a740218002154c014825b072e1e84553850f0b1e01043ed8827004200bc29583f90a5e2aec102800b005a06c40e5816b008e001c270857704762a5a016c3f9040a00e42978abb00821f6c19c853d005a08b44194047848a031a01cc3df08b200e41258005000e05ac063403987be111c0788459119205ac125402d87f214bc55d8205154215dc1ef84d109c225ac00385eb0c820414142824b03620d92010c3390b1e209c2878553004214bc55d4021811a06cc0314017880a15c2005c3770a722074409838b00ba0e0c00b87e9052a002c1ac807f110627f41f5842f01e6157a005c539001626ca00bc05d0706002c3f6802d0246005c20c85390d76145406b85390c660124019400b903a01741c18539002e1aec016802106ee204c143800b06b201a440f87db104e0ce40dd8670801700b429c80170d7601741c1881d10260e2c01c8acb057620545a387e9013e002a01cc5391026008440e828706ee1b140168539002e1aec02e83830716027c40e82bb102a12f444f87e900162d1a010c02d0a72005c35d805d07060e2c04f881d057620544098377009a00840238b47007212f400587e88073011c182803900fe133c14a8358808f0fb444f4021809a00b429c80170d7601741c1838b013e207415d881510260ddc0238053168e002c56587e88017002c31e85e70041014e1f187db0672209c1ac851504fa0a543f48465039d008623281bb0a2a05ec41580d300e217142d98061004212dc43540478a720e2c0238812809b14e41c58813008e00b429c80170d7606ec02e8383102620741bb835d052a1fa413e851508ca108431e85e70c6620ac0fe803d117a2a9c024c827008223cc19c87da807b23043d0402d86ee14e4409805d07061ccc016838b007a20740248291007e01fc1ab40498a72204c02e83830e6600b41bb8354807b01741c1873300922d1c413803d06ee207429c8813005a27f43f4838b0046005c35d8515009a1f6c19c818f00a6015c03287ed0d36117427640658046019c00c859480af27f40c7803d0fd2008c29c87eb00ae059c30b8aa703c218144648141000a09aa02bc7eb0896209c28a84ed0d35014e3998447092612043f687eb10b20a7a024c539005a012410f856080932604260855c805b14e402e83830716204c01681e1009200f402989811182085c3c040538a721e82024c539071600b40f08052805b14e41c5881d0046204c1bb802d0092234c01f829105fa102416f404980ae14e400b86bb00ba0e0c0b2804900ca1f6c0528339104e087c03a806b0ed101d610f8165029201d2035c515034e14342f9824904d5012602b8539071620740118377092601240338018809301741c18057103a14e41c58493021e1fa4011807b0282050c1bb8813002e1aec28a87eb0896157c5a3806b04fa0a1c1a98421009202dc3198769047a0222035c7eb0fd2091c15184390c82225c0cb841c80af14e41c5881d0046015c02e83830f2e01ac2cd807b8926059c09c406b828605042c8855f168d015e29c80539026234c3d0402d80fe038c4da401780ba0e0c29c838b102620741bb802d0e66008c0ed801700d6168a016c53910260e2c091805300ba0e0c29c838b103a015c3cb88130b2200b45a3406b84ba039a033c2b306560b7202ec53910260d2c55e88bd1529014e1bb8a31046e042a024c1d30381007e29585610abe007c01bc23b0f11007e07788071002134c02087e30fde007c3ab81d7038a075438e87710e76115421b86470c42047c46c401f8fde03bc02087e30aa20f3c1828807006e1fe400f888307da1f1419b8801107e012201bc8071002134c25584190892263c265813f010a00dc08481e10e7621ec4d74037806e16242bb4049823a1cec0f0871c80671ae403a8b3a8063189430d402f8e260fec38a402b805617fa001c0010005007e00980c511060fb44684003805e0124017801300062bd4029801300062bd453f801f005e00c43cf81d50bb600cc114403189e609644c0402d94f2260200fc01f0a5e017448c85350026000c57a83eb014606dc1c5802f0a5e203c03587e30faa100c016880100620b8428488bd0d92201c1a9807b09ae259c13d405d80062bd42ed891880a729e4403401f805e1cec0018af5003e01743cf85db00a6031202ec02f00062bd43fc8771002606a453c880700ba0494324405d805e00b40188092803f00bc0018af50ee21fbc00f880f0026000c57a8a79005e020438e87ef00d61f8c01680310126191c2968621023e1f5200fc02f0026162c056879e800700bc033877100ba00b4400801300061ecc14a8a1701420d6a001c02f00ce1dc404181110e7600b4400805d0006007c38e4003806200bc00985090b46289c3d98377074a1f540148002810700bc0098083052e021c0098083005e) (q (ReplayFast.packedGroup 6 0x2ce18187bc8153209c161409b873a05e2039c55100e5025605a803c810b02ec07e80e4809f1de43be89790f0900e62e38080805f1fa423187aa804f1c2408f877c80470fec1fe87d88013118c3db4001804e032c02780230012019400084d1005e0214014809500be036401380cb009e05ac01180090006153401c806f08fa0ac404d86750c9612a4170810502d614145a2828505fa040c07d80d2813715b411680c68073025402f80d90a9a00bc065800109a2020c0428029012200e40404001805e020c04280290122025402f80d90102013c0118027019615340d1806f000200e61538a410cee15f42b6804b007208b449a4095805e032c013804f012a012c0b5819f11aa00e204ac02f00ea146c042854b0196009c0048023009e025406c857d012102560b5804700ae124c23e8094810b14b401780850185025e13184cd04ae15940ce8aa4810b00bc02780cb004e05ac0cf808511aa012a042c0d90aa6026a027c033009e032c51f8038809f00bc04b804a807300bc06140198032013c01c406580a202fa017c02f034e1d3c07980c8804700240178027019602140188023034e03cc4fb875a8047032c0138009010a067c0328023015201ea011c0650012021405b80910196009c018804b00be0f4c059819f02d6008c041800d002e0e3419b8b1a816f032c0138009010a00c405340b380ca067c0138009010a032c0b580230152023a018c16b006102a60b58023015200c405340a9802e017c45e800d0a5a14ac04ac05b00dd008e01184931492050c09c4009805e03e40048074810b00cc03284c7010a001c0654089897a041c105826c810b00bc0d380f3010a1d6a032c02f0196019404480f3034e019c4418221003d02260328032810b16041664065805e009c065816b097212ec032809b01b101960cf80f3034e038411d80c280af05ac50a831500c900be043802f00ae009c065819f02d602143ba826b04761d72042c0870b061da202bc7690196015c3b9858f010d015e106875c80a30584249816b02a202a426e80188073124c0b5805106560664054402f805e1da2018c4bf113e21cc01c402f806603cc2cc86e2805712340314025822a10c2004c1a500e1000e00180f70096021400e803d000f007c10680c2800b024403d83d1066e004c0378029016601fc078862911e6016c511860d057600ac1a34003816e01bc042801d00be1544017806b012213cc01e82590006004c03d833707a200142a988a10a5a21cc07882ef00b6168415d82330cf500160488085003a017c001807b07a20cdc01e802f016e01bc2a8806b095600c4242800902d6060450a831500ea138c0028007018e0474038400980d6012c02f807b066e004c2a8800900ea23cc2ab80c30bba14bc02b8176801301ac02f8551004a00240614025890a024402f807b07a20cdc0098077004a14b4040802901e2022404a85c681330f4419b811c8063021400e805f000601ec19b8013007a00bc05b806f0aa201ac25580830062128c04c809308b621e204cc48702d61414021c31513b500c6041803100dd000e01e802f010a007405b806f00d612ac060804300062b2c04180318a5a017c0488081008200c44bc4043807a00bc03584ab0216021400e802f00d602dc021809280b700a404180810132016a021c06f00be12ac296808100862b2c041410b9596121c0b581b9085103c603f8b1a816f0214295801c814721cc18081f0810b159c25580c3014e267401e4057810e024c0cf81af004e01c417a820e807f015c078803e809305ac33781a0805f0214017804901220f4419b801d07fa1064051854d0c4e18a425283bc8093106404280b7067612ac0808048821308340d18a890aca13740ce41018abe15740788872810b10640428101016d00be20c8085016e00bc080c07b009b013446040ff8a5a01fa017c419016e00bc2968028805f2364048805f07a2106405183370aa214ac297806f010e03fc017807481ff12ac2af82130185021604284ad00d503de257808481e707a43a780750b1e1d6451f874280af0fa402b40f187ce015a008c163002103be30a804a8033120400c40ed81e20242073c1550185039652980c281c72aec04340df952e030a06ec3df00dd036e55e808081b32cf400e40d78a5602b2069c3c700ad034606580cf8a5e02b2066cacb052a0ebc36284bc800300044ff4037800200da024c001009100f6000803c809b000402640cb800212d2013c001004d005e000801680530004014401f8002007a062c00101b101de0008076811f000404740bb8002260205bc001123d02ce00089e8815b000448c40a780022a9a019c00100650296000858c8147000459440a180021e8204fc001163d02760008a0281370004449409980022c1204bc00104b5024e000873a812300043f7408980020eda043c0010ee102160008806810700043d9408180021f5203fc001102501ee00087c480eb00043ab407180021c72037c001100101ae00087f880d300040058af5001a2af41ef8abb06160ce40c5401b870e0a9c00d40418002010402b87d5067200a4006880d13960ef2006c00d00822c4a033c00113650196271800680c70ebc50340618122159202dc2a700b5017e0208056803b0074407405780021f8c3ed80570b3a1e5202ec2351269015e00087e30fb6) (ReplayFast.packedGroup 6 0x200a011c0070fe1007e00387d6803b001c39e4019801a03cc00c800700be14b42978068803314ac0064017800e03ba009c007001200ec479400f800e0282006c007014d00260068007800e00a40198007001e07440614007801e001c05681d10e4e001c004800f015a02dc01e81d1002614b410e88a110c6227c45a81c30eba002c3c08783004e250403c4013815a003c0e8878d001e160c05681d10f01003e00b8029002e003c0268032801f003c03f852d0066008c007807f0a5a005c00e806b00f6003c03f8075000e024c0048087054214c4037400f802e003c00c803d1566004c00380250146007a012c05f0aa200f45598017000e14b425c88a10a5621cc10f806f06020094242805a801f005c0618019006612e400740198032005c014c02d0079006600b801d0066005c004806b0006024405b808700f601d40038093054201bc2a6801307a20cdc1fe80eb0cb216a4310862b068e0ef41df82e50a62020401c8035055626142e98600802f005c01e80c1015a005c25c800f01ce004c05680170972003c00480b70002001c00c852d0a56021439382250f09006600c80ad002e12e4007878c8033160c0568019002f005c01e88bd0159005e05680b7002e00240008007007a00c40058085005228fc09a852b14de194a014c02f005100c6014852d005f002400080070b061ff439f80b30f9100a600b80090002001c3f48733104e1d3c3de833708ca02540394023807a001c55980a31141006625c8781001f267401e400980ba14bc3c681890169001e01e8007001212e4243894902d6010c1ee88730abd002600c803d000e003c0148077001202043ec87cd0f9e1d943a5805f147e22f409a87b9013202ac38880230f4d00260148059067200f40078017000200bc0058009147e03cc09a80310a5602c44304031800e00a402c803d001228fc09a80f3117a003c017800b0002005c19c8031008a14ac4b58663007d01163f487bf0ed602e438b403f8a7a27b405d87c0806300f4011c03100c90026007802f001600a40008017000e006402c8339007a1ff43f980230aa219644b586210cc62a4429e803100ca0022017c019007a0074016ca3f018500a600c800f0a5e1f6400c800f000e00f40b5852f003a1ff40248805089600a43f98023014a027401f8339026a00b410e8917018e014c43f87c9031a227c022831509261eda016c007007e04d419c8049100a007401e816b0eb625ac05785c70cc6022c153853d0d4a1edc0de84930e4200c40d04029800e00fc0ac80198032160c01e8029000e22f4101800f00b202142a7802d000e159c030874f0002005c00c800f001600f44b586710cc6213429e803103c201540174061807a05ac10e81d510ee014c43f88d501ea227c02a809680b302dc0034055807a05ac24983dd00ca21cc0304049807a07340b5847d007a012443984bf16161572024c059007900fe01e81cd041a08d4462402d807a001c0e6816b11aa00a60c4801980d600fc014800f009201bc003803d01860744016803100320422024c00f010201ec003803d0006159c21984d90dca020c24980c300920744018802c805300fc03d801300d600a4299806e805300f40e6800f01020cd4003854d000605ac26c86e5010600a424983dd10e60154462403f809a001a016c01300ea00042a6808100e201ec03683350a1a179c360400f807a001c0b5852d00ee00b425c84871292010c01f8531001d010e25c804280ef035401e402d800e00f445e8531002e001c296803d005a00c401f8077003a1ff43db87c9022e02c429a801d00021a3429e4077807a206401e8007005a00c401f80770a6214d40588117002e000429e86630b0600043f480a90e9d01de298802d007a001c018808f007f14d4032402d8a62001c2968077005a003c255803f003a1d6c3fe8721100a06f422589ed12ba198a01fc0070a5a14c4016800f098200f40b5849307ba21cc04d803f0ac1003e01e816b09260f7443980bf034215940078153063d026e04d89a50a9e0cdc2c1874f0e2a21340de86708177112c3b6815d0e31026e29680ba805b14c400b852d005a00743ad87fd0f6e1f240988721100a02c41cf812f037a01b433183cf013500b603b8531007a00b40478535103214c40588017000214f43338847019203a43a940c98a6202c400b80010a7a198c44c80c90ed6117c38b40c98a6202c400b80010a7a198c44b803d14520402047c01700d6020c047800300de113445c841a805b14c401e802d019201740c4402d80d601d4041807b000601c4037844d0059032640c80b1002e01dc000853d04f2198a04dc897113228a404d40c7917a00f205dc075003a01ec04880710a9e026205bc03d0202130444f803f11a1001e056803d000e00ca05ac05d018502ce1c78072815b02b4019803d147e1e1a056c599006600f451f878080bb017401e409591e618cc2ee82b91455021619b8994807b00f404a80ad016e03cc02f80850026034405d88a103fa02cc3c883370aa214342f3882a8167033c2ce8769017602cc04a80ad114207f405b80f300be021400983370aa2139a059c0850f79025601e80ad010a03fc056805f0aa202b402f8085016e035c05983370026034447a80b5012902ce04280b2816f02dc01e40c58aa222ba05bc0bb03a2294a05ac9ed0189))) (q (ReplayFast.packedGroup 4 0xd4016800d01e6017c001803f0016004c0428011003e009c017802307a20fec2e780290032007c1fd802f044a00c401c801d00a608b4243816b03c2019402889ad00990046006852b001a017c01a8013005a00440228085001600fc2c782250e650046001800d00be005c024820307ae163c02580210021005e01d8048802700d4005800d00be004c00f802307f6005c00cc52b0049005e006802d00be00d400f8339000600fc00a80310bd6014c066801680270034295803f0006003402f8035005a00ac00c8013007600da009c045007e004c2c787cd00361eaa01dc23b090e05ac0f080470112015a015c02b007e003402f8035005a00de005858f0086012c0108715011a0152015c003052a121401589dc806b14b4006402d8a5e003200cc00b003214f42c780ec8033198445d804f0f01004e22c84570e55000e00c800d000600dc048802d00be0f4c01d852d01020ce401a80130c5619b40628559017a07f40fb80488013002402d400580120012003c0070081015600480ae80a7001c0f5404d800e0382025c00701c5012600380de808b001c06e4043800e036a01dc007007500fe003809e807b001c03340398012242a01ac0090cb100ce0048626806300242e3402f800e1dca016c007009500a6003871e804f001c3e34025800e) (q (ReplayFast.packedGroup 1 0xc29780008007003c0068003007e00b401a800b0a56017c04880810672021c20c806f002a0024019861b090a18a408f800700e20b8c03180048017) (ReplayFast.packedGroup 0 0xf001a012403e803d001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2431402 : (runProg 6 (evenMask 217) (s2431402,get4 s2431402 0) p2431402).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h53 h64 h112 h122 h123
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2431402 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4155,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1494,Z2389,Z3651⟩,⟨Z463,Z1710,Z2683,Z3902⟩,⟨(R u71 Z730 71),(R u70 Z1949 70),(R Z2909 u128 128),Z4014⟩,⟨(R (R Z1317 u89 89) u122 122),Z2228,(R u64 Z3269 64),(R (R Z4082 u29 29) u112 112)⟩⟩,⟨⟨(R (R Z163 u2 2) u3 3),Z1523,(R (R Z2565 u18 18) u49 49),Z3722⟩,⟨Z529,Z1745,(R u53 Z2702 53),Z3936⟩,⟨(R Z950 u81 81),Z2011,(R u57 Z2956 57),Z4031⟩,⟨Z1376,Z2251,(R u64 Z3286 64),Z4100⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z1567,Z2639,Z3786⟩,⟨Z610,Z1823,Z2794,Z3968⟩,⟨(R u70 Z1100 70),Z2132,(R u123 Z3087 123),Z4048⟩,⟨Z1393,Z2306,Z3384,Z4117⟩⟩,⟨⟨(R u65 Z396 65),Z1614,Z2660,Z3858⟩,⟨(R u70 Z673 70),Z1852,Z2840,Z3994⟩,⟨Z1196,Z2181,(R (R (R Z3207 u122 122) u125 125) u128 128),Z4065⟩,⟨Z1418,Z2360,Z3566,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4163,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1509,Z2420,Z3658⟩,⟨Z472,Z1722,Z2687,Z3910⟩,⟨(R Z787 u112 112),(R u7 Z1976 7),(R u57 Z2917 57),(R Z4018 u29 29)⟩,⟨(R Z1321 u122 122),Z2232,(R u64 Z3273 64),(R Z4087 u29 29)⟩⟩,⟨⟨Z190,Z1532,(R (R Z2588 u113 113) u122 122),Z3737⟩,⟨Z557,Z1763,(R u53 (R Z2721 u49 49) 53),Z3944⟩,⟨Z978,Z2040,(R u123 (R u121 Z3029 121) 123),Z4035⟩,⟨Z1380,Z2258,Z3337,Z4104⟩⟩,⟨⟨(R u71 Z309 71),Z1575,Z2648,Z3792⟩,⟨Z622,Z1831,(R Z2801 u117 117),Z3978⟩,⟨(R u71 Z1142 71),Z2141,(R u57 (R u53 Z3110 53) 57),Z4052⟩,⟨Z1404,(R (R Z2325 u105 105) u125 125),Z3432,Z4122⟩⟩,⟨⟨Z421,Z1634,Z2664,Z3866⟩,⟨(R u70 Z679 70),Z1883,(R Z2853 u117 117),(R Z3999 u112 112)⟩,⟨Z1204,(R Z2193 u59 59),(R u64 Z3220 64),(R Z4069 u112 112)⟩,⟨Z1422,Z2365,Z3572,(R Z4140 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4167,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1513,(R Z2432 u112 112),Z3710⟩,⟨(R (R Z495 u3 3) u9 9),Z1730,Z2691,Z3918⟩,⟨Z886,(R u71 Z1991 71),(R u57 Z2948 57),Z4022⟩,⟨(R (R (R Z1346 u19 19) u25 25) u59 59),Z2236,(R u64 Z3277 64),Z4091⟩⟩,⟨⟨(R u70 Z273 70),Z1541,(R Z2593 u122 122),Z3763⟩,⟨Z569,Z1775,(R u53 Z2758 53),(R Z3952 u29 29)⟩,⟨Z999,(R Z2061 u112 112),(R u123 (R u121 Z3039 121) 123),Z4039⟩,⟨Z1384,Z2265,Z3353,Z4109⟩⟩,⟨⟨(R u71 Z313 71),Z1583,Z2652,Z3830⟩,⟨(R u6 Z638 6),Z1838,Z2806,Z3984⟩,⟨(R u71 Z1155 71),Z2158,(R u57 (R u53 Z3122 53) 57),Z4056⟩,⟨Z1408,Z2330,Z3441,Z4126⟩⟩,⟨⟨(R (R Z443 u2 2) u9 9),(R Z1638 u128 128),Z2674,Z3876⟩,⟨(R u71 Z714 71),(R u6 Z1912 6),(R Z2858 u117 117),Z4004⟩,⟨Z1213,(R u123 Z2215 123),(R u123 Z3255 123),Z4074⟩,⟨Z1457,(R Z2377 u112 112),Z3578,(R Z4145 u112 112)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1518,Z2541,Z3716⟩,⟨Z506,Z1741,Z2695,Z3926⟩,⟨(R Z895 u81 81),(R u71 Z2000 71),(R u57 Z2952 57),Z4026⟩,⟨(R u123 Z1367 123),Z2240,(R u64 Z3281 64),Z4095⟩⟩,⟨⟨(R u70 Z277 70),Z1563,(R (R (R Z2618 u19 19) u49 49) u59 59),Z3780⟩,⟨Z578,Z1798,Z2790,Z3960⟩,⟨Z1003,(R u57 Z2076 57),Z3052,Z4044⟩,⟨Z1389,(R Z2274 u112 112),Z3375,Z4113⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1587,Z2656,Z3839⟩,⟨(R u70 Z664 70),Z1848,(R u53 Z2817 53),Z3989⟩,⟨Z1181,(R (R Z2167 u105 105) u122 122),Z3183,Z4061⟩,⟨Z1414,Z2340,Z3512,Z4131⟩⟩,⟨⟨Z454,(R u65 Z1679 65),Z2678,Z3884⟩,⟨(R u71 Z723 71),(R u70 Z1941 70),Z2904,Z4010⟩,⟨(R Z1292 u25 25),Z2224,(R u64 Z3265 64),(R Z4078 u29 29)⟩,⟨(R (R (R Z1479 u85 85) u89 89) u125 125),Z2382,Z3613,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4156,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1500,Z2394,Z3652⟩,⟨Z466,(R (R Z1716 u2 2) u33 33),Z2684,Z3904⟩,⟨(R u71 Z732 71),(R u70 Z1950 70),(R Z2910 u128 128),Z4015⟩,⟨(R (R Z1318 u89 89) u122 122),Z2229,(R u64 Z3270 64),(R Z4083 u29 29)⟩⟩,⟨⟨Z187,Z1525,Z2579,Z3724⟩,⟨Z550,Z1746,(R u53 Z2703 53),Z3938⟩,⟨Z951,Z2028,(R u123 (R u121 Z3026 121) 123),Z4032⟩,⟨Z1377,Z2252,Z3320,Z4101⟩⟩,⟨⟨(R u71 Z302 71),Z1569,(R u123 Z2640 123),Z3787⟩,⟨Z613,Z1824,Z2796,Z3972⟩,⟨(R u70 Z1102 70),Z2138,(R u123 Z3088 123),(R Z4049 u29 29)⟩,⟨Z1395,Z2311,Z3386,Z4119⟩⟩,⟨⟨(R u65 Z399 65),Z1616,Z2661,Z3859⟩,⟨(R u70 Z674 70),(R u53 Z1860 53),Z2841,Z3995⟩,⟨Z1198,Z2185,(R (R Z3209 u122 122) u125 125),Z4066⟩,⟨Z1419,Z2361,Z3568,Z4137⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4164,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1510,Z2422,Z3689⟩,⟨Z474,Z1724,Z2688,(R Z3912 u29 29)⟩,⟨(R Z789 u112 112),(R u7 Z1977 7),(R u57 Z2924 57),Z4019⟩,⟨Z1322,Z2233,(R u64 Z3274 64),(R Z4088 u29 29)⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z1533,(R (R Z2589 u113 113) u122 122),Z3739⟩,⟨Z560,(R (R Z1769 u3 3) u33 33),Z2753,Z3946⟩,⟨Z986,Z2043,(R u123 (R u121 Z3036 121) 123),Z4036⟩,⟨Z1381,Z2259,Z3339,(R Z4105 u112 112)⟩⟩,⟨⟨(R u71 Z310 71),Z1576,Z2649,Z3803⟩,⟨Z625,Z1833,(R Z2802 u117 117),Z3979⟩,⟨(R u71 Z1144 71),Z2143,(R u57 Z3111 57),Z4053⟩,⟨Z1405,(R (R Z2327 u105 105) u125 125),Z3433,Z4123⟩⟩,⟨⟨Z433,(R Z1635 u128 128),Z2665,Z3868⟩,⟨(R u7 Z697 7),Z1889,(R Z2854 u117 117),(R Z4000 u112 112)⟩,⟨Z1207,(R Z2194 u59 59),(R u64 Z3221 64),Z4070⟩,⟨Z1423,Z2372,Z3574,(R Z4141 u112 112)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1514,(R Z2433 u112 112),Z3712⟩,⟨Z501,Z1731,Z2692,Z3920⟩,⟨Z889,(R u71 Z1993 71),(R u57 Z2949 57),Z4023⟩,⟨(R (R Z1347 u19 19) u59 59),Z2237,(R u64 Z3278 64),Z4092⟩⟩,⟨⟨(R u70 Z274 70),(R (R Z1558 u23 23) u29 29),Z2594,Z3775⟩,⟨Z574,Z1778,Z2764,Z3954⟩,⟨Z1000,(R Z2063 u112 112),(R u123 (R u121 Z3040 121) 123),(R Z4040 u112 112)⟩,⟨Z1385,Z2269,Z3355,Z4110⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1584,Z2653,Z3833⟩,⟨(R u6 Z650 6),Z1839,(R u53 Z2807 53),Z3986⟩,⟨(R u71 Z1156 71),Z2161,Z3158,Z4057⟩,⟨Z1409,Z2332,Z3449,Z4128⟩⟩,⟨⟨Z450,(R Z1639 u128 128),Z2675,Z3881⟩,⟨(R u71 Z717 71),(R u70 Z1935 70),Z2859,Z4007⟩,⟨Z1214,(R u123 Z2216 123),(R u123 Z3256 123),Z4075⟩,⟨(R (R (R Z1476 u85 85) u89 89) u125 125),(R Z2378 u112 112),Z3579,(R Z4146 u112 112)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z1519,(R Z2562 u49 49),Z3718⟩,⟨Z525,Z1742,Z2697,Z3928⟩,⟨(R Z896 u81 81),(R u71 Z2002 71),(R u57 Z2953 57),Z4028⟩,⟨(R u123 Z1368 123),Z2241,(R u64 Z3282 64),Z4096⟩⟩,⟨⟨(R u70 Z278 70),Z1564,(R (R Z2619 u19 19) u59 59),Z3782⟩,⟨Z579,Z1799,Z2791,Z3962⟩,⟨(R u70 Z1095 70),Z2117,(R u64 Z3065 64),Z4045⟩,⟨Z1390,Z2276,Z3376,Z4114⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1589,Z2657,Z3840⟩,⟨(R u70 Z667 70),Z1849,Z2837,Z3990⟩,⟨Z1190,(R (R Z2168 u105 105) u122 122),Z3204,Z4062⟩,⟨Z1415,Z2341,Z3515,(R Z4132 u112 112)⟩⟩,⟨⟨Z457,(R (R Z1687 u105 105) u113 113),Z2679,Z3888⟩,⟨(R u71 Z726 71),(R u70 Z1944 70),(R Z2906 u128 128),Z4011⟩,⟨(R (R Z1293 u18 18) u25 25),Z2225,(R u64 Z3266 64),(R Z4079 u29 29)⟩,⟨(R (R (R Z1480 u85 85) u89 89) u125 125),Z2383,Z3620,Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4157,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1505 u22 22) u29 29),Z2399,Z3653⟩,⟨Z468,Z1720,Z2685,Z3906⟩,⟨Z771,(R u70 Z1951 70),(R Z2911 u128 128),Z4016⟩,⟨(R (R Z1319 u89 89) u122 122),Z2230,(R u64 Z3271 64),(R Z4084 u29 29)⟩⟩,⟨⟨Z188,Z1526,Z2583,Z3733⟩,⟨Z551,Z1751,(R u53 (R u21 Z2710 21) 53),Z3941⟩,⟨(R (R Z973 u18 18) u19 19),Z2034,(R u123 (R u121 Z3027 121) 123),Z4033⟩,⟨Z1378,Z2253,Z3331,Z4102⟩⟩,⟨⟨(R u71 Z303 71),Z1570,(R Z2643 u113 113),Z3789⟩,⟨Z616,Z1828,Z2797,Z3974⟩,⟨(R u70 Z1103 70),Z2139,(R (R Z3104 u122 122) u128 128),Z4050⟩,⟨Z1402,(R (R Z2323 u105 105) u125 125),Z3417,Z4120⟩⟩,⟨⟨(R u65 Z405 65),Z1624,Z2662,Z3861⟩,⟨(R u70 Z676 70),(R u53 Z1866 53),Z2849,Z3996⟩,⟨Z1200,Z2188,(R (R Z3210 u122 122) u128 128),Z4067⟩,⟨Z1420,Z2362,Z3569,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4165,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1511,Z2424,Z3707⟩,⟨Z484,Z1725,Z2689,Z3914⟩,⟨Z882,(R u7 Z1978 7),(R (R u57 (R (R Z2929 u25 25) u49 49) 57) u59 59),Z4020⟩,⟨(R (R (R Z1344 u19 19) u25 25) u59 59),Z2234,(R u64 Z3275 64),(R Z4089 u29 29)⟩⟩,⟨⟨(R u70 Z271 70),Z1534,(R (R Z2591 u113 113) u122 122),Z3749⟩,⟨Z565,Z1773,(R u53 Z2754 53),Z3948⟩,⟨Z990,Z2049,(R u123 (R u121 Z3037 121) 123),Z4037⟩,⟨Z1382,Z2263,Z3341,Z4106⟩⟩,⟨⟨(R u71 Z311 71),Z1581,Z2650,Z3806⟩,⟨(R Z627 u69 69),Z1836,(R Z2803 u117 117),Z3980⟩,⟨(R u71 Z1146 71),Z2154,(R u57 (R u53 Z3116 53) 57),Z4054⟩,⟨Z1406,(R (R Z2328 u105 105) u125 125),Z3437,(R Z4124 u112 112)⟩⟩,⟨⟨Z437,(R Z1636 u128 128),Z2666,Z3873⟩,⟨(R u7 Z703 7),(R (R Z1901 u69 69) u117 117),(R Z2855 u117 117),Z4002⟩,⟨Z1210,(R Z2195 u59 59),(R Z3237 u59 59),Z4071⟩,⟨Z1425,Z2374,Z3575,(R Z4143 u112 112)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1516,Z2437,Z3713⟩,⟨Z503,Z1733,Z2693,Z3922⟩,⟨(R Z892 u81 81),(R u71 Z1994 71),(R u57 Z2950 57),(R Z4024 u112 112)⟩,⟨(R u123 Z1358 123),Z2238,(R u64 Z3279 64),Z4093⟩⟩,⟨⟨(R u70 Z275 70),Z1561,(R (R Z2615 u49 49) u59 59),Z3776⟩,⟨Z575,Z1786,Z2765,Z3956⟩,⟨Z1001,(R u57 Z2067 57),(R u123 (R u121 Z3041 121) 123),Z4041⟩,⟨Z1386,(R Z2271 u112 112),Z3372,Z4111⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1585,Z2654,Z3835⟩,⟨(R u6 Z651 6),Z1841,(R u53 Z2808 53),(R Z3987 u29 29)⟩,⟨(R Z1158 u85 85),(R (R Z2164 u105 105) u122 122),(R u64 Z3172 64),Z4059⟩,⟨Z1412,Z2334,Z3508,Z4129⟩⟩,⟨⟨Z451,(R u65 Z1670 65),Z2676,Z3882⟩,⟨(R u71 Z720 71),(R u70 Z1938 70),Z2892,Z4008⟩,⟨Z1269,(R Z2218 u105 105),Z3257,Z4076⟩,⟨(R (R Z1477 u89 89) u125 125),(R Z2379 u112 112),Z3598,Z4147⟩⟩⟩,⟨⟨⟨Z141,Z1520,(R (R Z2563 u18 18) u49 49),Z3719⟩,⟨Z526,Z1743,Z2698,Z3932⟩,⟨Z929,(R u71 Z2004 71),(R u57 Z2954 57),Z4029⟩,⟨(R Z1369 u89 89),Z2242,(R u64 Z3283 64),Z4098⟩⟩,⟨⟨(R u70 Z279 70),Z1565,(R (R (R Z2620 u19 19) u49 49) u59 59),Z3783⟩,⟨Z580,Z1803,Z2792,(R Z3964 u112 112)⟩,⟨(R u70 Z1097 70),Z2126,(R Z3076 u59 59),Z4046⟩,⟨Z1391,Z2297,Z3380,(R Z4115 u112 112)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1590,Z2658,Z3841⟩,⟨(R u70 Z668 70),Z1850,Z2838,Z3991⟩,⟨Z1193,(R Z2169 u122 122),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4063 u29 29)⟩,⟨Z1416,Z2342,Z3563,Z4133⟩⟩,⟨⟨Z459,Z1693,Z2680,Z3898⟩,⟨(R u71 Z727 71),(R u70 Z1946 70),(R Z2907 u128 128),Z4012⟩,⟨Z1307,Z2226,(R u64 Z3267 64),(R Z4080 u29 29)⟩,⟨Z1481,Z2385,Z3633,Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4162,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1508,Z2419,Z3656⟩,⟨Z469,Z1721,Z2686,Z3908⟩,⟨Z777,Z1952,(R u57 Z2915 57),Z4017⟩,⟨(R (R Z1320 u89 89) u122 122),Z2231,(R u64 Z3272 64),(R Z4086 u29 29)⟩⟩,⟨⟨Z189,Z1528,Z2586,Z3735⟩,⟨Z554,Z1754,(R u53 (R u21 Z2716 21) 53),Z3942⟩,⟨(R (R Z975 u18 18) u19 19),Z2038,(R u123 (R u121 Z3028 121) 123),(R Z4034 u29 29)⟩,⟨Z1379,Z2257,Z3335,Z4103⟩⟩,⟨⟨(R u71 Z308 71),Z1573,Z2647,Z3791⟩,⟨Z619,Z1830,(R Z2800 u117 117),Z3976⟩,⟨(R Z1105 u85 85),Z2140,(R u57 Z3106 57),Z4051⟩,⟨Z1403,(R Z2324 u105 105),Z3427,Z4121⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1627,Z2663,Z3862⟩,⟨(R u70 Z677 70),Z1880,Z2850,Z3998⟩,⟨Z1202,(R Z2191 u59 59),Z3211,Z4068⟩,⟨Z1421,Z2363,Z3570,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4166,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1512,(R Z2430 u112 112),Z3708⟩,⟨Z493,Z1727,Z2690,Z3916⟩,⟨Z884,(R u71 Z1988 71),(R u57 Z2947 57),Z4021⟩,⟨(R (R Z1345 u25 25) u59 59),Z2235,(R u64 Z3276 64),Z4090⟩⟩,⟨⟨(R u70 Z272 70),Z1540,(R (R Z2592 u113 113) u122 122),Z3759⟩,⟨Z566,Z1774,(R u53 Z2755 53),Z3950⟩,⟨Z998,(R Z2059 u112 112),(R u123 (R u121 Z3038 121) 123),Z4038⟩,⟨Z1383,Z2264,Z3351,Z4107⟩⟩,⟨⟨(R u71 Z312 71),Z1582,Z2651,Z3823⟩,⟨(R Z628 u69 69),Z1837,(R Z2804 u117 117),Z3982⟩,⟨(R u71 Z1153 71),Z2156,(R u57 Z3117 57),(R Z4055 u112 112)⟩,⟨Z1407,Z2329,Z3439,Z4125⟩⟩,⟨⟨Z440,(R Z1637 u128 128),Z2667,Z3875⟩,⟨(R u7 Z706 7),Z1905,(R Z2856 u117 117),Z4003⟩,⟨Z1212,(R u123 Z2206 123),(R u123 Z3254 123),Z4073⟩,⟨Z1426,(R Z2376 u112 112),Z3577,(R Z4144 u112 112)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1517,Z2457,Z3715⟩,⟨Z504,Z1736,Z2694,(R Z3924 u112 112)⟩,⟨(R Z894 u81 81),(R u71 Z1999 71),(R u57 Z2951 57),Z4025⟩,⟨Z1365,Z2239,(R u64 Z3280 64),(R Z4094 u112 112)⟩⟩,⟨⟨(R u70 Z276 70),Z1562,(R (R (R Z2616 u19 19) u49 49) u59 59),Z3778⟩,⟨Z577,Z1796,Z2770,Z3958⟩,⟨Z1002,(R u57 Z2070 57),(R u123 Z3050 123),Z4042⟩,⟨Z1388,(R Z2272 u112 112),Z3373,Z4112⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1586,Z2655,Z3837⟩,⟨(R u70 Z661 70),Z1847,Z2811,(R Z3988 u29 29)⟩,⟨Z1163,(R (R Z2166 u105 105) u122 122),(R u64 Z3173 64),Z4060⟩,⟨Z1413,Z2335,Z3509,Z4130⟩⟩,⟨⟨Z453,(R u65 Z1673 65),Z2677,Z3883⟩,⟨(R u71 Z721 71),(R u70 Z1940 70),Z2898,Z4009⟩,⟨(R (R Z1291 u18 18) u25 25),Z2223,(R (R Z3261 u125 125) u128 128),(R Z4077 u29 29)⟩,⟨(R (R Z1478 u85 85) u125 125),(R Z2381 u112 112),Z3610,Z4149⟩⟩⟩,⟨⟨⟨Z161,Z1522,(R (R Z2564 u18 18) u49 49),Z3721⟩,⟨Z527,Z1744,Z2699,Z3934⟩,⟨Z931,Z2005,(R u57 Z2955 57),Z4030⟩,⟨Z1375,Z2243,(R u64 Z3284 64),Z4099⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1566,(R u123 Z2638 123),Z3784⟩,⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z1820,Z2793,Z3966⟩,⟨(R u70 Z1099 70),Z2130,(R u123 Z3086 123),Z4047⟩,⟨Z1392,Z2299,Z3382,Z4116⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u64 Z1597 64),Z2659,Z3854⟩,⟨(R u70 Z670 70),Z1851,Z2839,Z3992⟩,⟨Z1194,Z2170,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4064⟩,⟨Z1417,Z2353,Z3564,Z4134⟩⟩,⟨⟨Z460,Z1707,Z2681,Z3901⟩,⟨(R u71 Z729 71),(R u70 Z1947 70),Z2908,Z4013⟩,⟨Z1312,Z2227,(R u64 Z3268 64),(R Z4081 u29 29)⟩,⟨Z1493,Z2388,Z3641,Z4154⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2431402 ok2431402)
