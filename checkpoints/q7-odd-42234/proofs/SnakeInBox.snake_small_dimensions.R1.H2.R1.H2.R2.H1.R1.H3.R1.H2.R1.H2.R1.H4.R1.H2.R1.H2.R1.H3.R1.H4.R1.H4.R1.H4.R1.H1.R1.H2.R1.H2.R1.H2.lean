import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2477971 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 679987) (lf 155653) (lf 155653)) (node (lf 127005338427555) (lf 119856968712216) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866527) (lf 51133398294605)) (node (node (lf 1433735) (lf 17114579134) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486564) (lf 117660629778496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687948871) (lf 6778806339)) (node (node (lf 7896026205551422750854) (lf 3318163) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101717107859607) (lf 1679437) (lf 136905372803303)) (node (node (lf 10671579287) (lf 13422362631) (lf 10671579287) (lf 10671579287)) (lf 104466222637210) (lf 52232775721031) (lf 9298240007368015970476))) (node (node (node (lf 303109) (lf 8121147447) (lf 303109) (lf 303109)) (node (lf 3837174995301750308872) (lf 125355600674856) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115691389105) (lf 16980353237)) (node (node (lf 1812127763) (lf 3162371) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 136352864600136) (lf 16040583343) (lf 16040583343)) (lf 8486466157489772093574) (lf 15638241477)) (node (node (lf 119309428072601) (lf 1089553) (lf 119309428072601) (lf 119309428072601)) (lf 66524279136297) (lf 7449862223) (lf 9150666052579048063176)) (node (node (lf 12953329817) (lf 16643981319) (lf 12953329817) (lf 12953329817)) (lf 68723839311917) (lf 122060220711062) (lf 140203907735787))) (node (node (node (lf 40134926082057) (lf 16712016057) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123400) (lf 128654940913716) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13356277955) (lf 14967070879)) (node (node (lf 99516339626131) (lf 3260685) (lf 99516339626131) (lf 99516339626131)) (node (lf 8855301943827497320592) (lf 131955757547606) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 114912455614601) (lf 130857454854342)) (node (node (lf 120407060603027) (lf 14362001413) (lf 120407060603027) (lf 120407060603027)) (lf 106115288719529) (lf 14027448521) (lf 1071986469458493610)) (node (node (lf 55528894341157) (lf 12885426193) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472877) (lf 14564384969) (lf 9372026984762366017710))) (node (node (node (lf 1679505) (lf 8389500989) (lf 1679505) (lf 1679505)) (node (lf 837765199746654370) (lf 138550679928886) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907840311491) (lf 14967087265)) (node (node (lf 47832447049751) (lf 3227941) (lf 47832447049751) (lf 47832447049751)) (node (lf 252230719546621972) (lf 139653278580836) (lf 252230719546621972) (lf 252230719546621972)) (lf 58829979639883) (lf 57731273269289)) (node (node (lf 14832345243) (lf 17046683653) (lf 14832345243) (lf 14832345243)) (lf 7084382990303170461848) (lf 6107586579) (lf 132507057873125)) (node (node (lf 56627600613411) (lf 16107044881) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705567) (lf 4501428942933745877066) (lf 132507057856721)))) (node (node (node (node (lf 1335429) (lf 2040021) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 131951596797976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9371810785588751548590) (lf 68725718556749)) (node (node (lf 1695919) (lf 8523849849) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 128655746220096) (lf 4228243495) (lf 4228243495)) (lf 118210990497987) (lf 6913024035)) (node (node (lf 2066179465188917542920) (lf 3187075) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 101167352037526) (lf 13758980293) (lf 136904835915945)) (node (node (lf 14966579351) (lf 14362001415) (lf 14966579351) (lf 14966579351)) (lf 1548349) (lf 4353854988144777773078) (lf 62129856929895))) (node (node (node (lf 1351813) (lf 7986798679) (lf 1351813) (lf 1351813)) (node (lf 128104984289447) (lf 136350717116456) (lf 128104984289447) (lf 128104984289447)) (lf 106115557171361) (lf 9298154428528259072156)) (node (node (lf 84672462880915) (lf 3227907) (lf 84672462880915) (lf 84672462880915)) (node (lf 91882494649641645491191824) (lf 119860995244116) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 48933166964745) (lf 15369543845)) (node (node (lf 7969822186296669536392) (lf 11275378728) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023605) (lf 16040730831) (lf 9150666052578913616040)) (node (node (lf 3422871587) (lf 17046683655) (lf 3422871587) (lf 3422871587)) (lf 95509714830349899919622172) (lf 48934106603545) (lf 132507192058063))) (node (node (node (lf 110512261243017) (lf 8523849851) (lf 110512261243017) (lf 110512261243017)) (node (lf 58827831894059) (lf 139650057355316) (lf 58827831894059) (lf 58827831894059)) (lf 1613893) (lf 17114587343)) (node (node (lf 6641530511650192507012) (lf 3244303) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3557187619) (lf 125358956118106) (lf 3557187619) (lf 3557187619)) (lf 114912455598217) (lf 1071984270166769830)) (node (node (lf 120409073901723) (lf 15301640197) (lf 120409073901723) (lf 120409073901723)) (lf 136901614297257) (lf 132505178579145) (lf 62129722712165)) (node (node (lf 125905424130211) (lf 14227767313) (lf 125905424130211) (lf 125905424130211)) (lf 7084401006900703232156) (lf 119311441666201) (lf 9372022478413690945710))) (node (node (node (lf 1417373) (lf 16980484285) (lf 1417373) (lf 1417373)) (node (lf 7315234853) (lf 116560715481146) (lf 7315234853) (lf 7315234853)) (lf 7822338331541218279556) (lf 14832836817)) (node (node (lf 87421443301523) (lf 3309863) (lf 87421443301523) (lf 87421443301523)) (node (lf 103915996881045) (lf 138553901154406) (lf 103915996881045) (lf 103915996881045)) (lf 129206509478091) (lf 66527500738633)) (node (node (lf 12684861589) (lf 10200743943) (lf 12684861589) (lf 12684861589)) (lf 9150449853405299277976) (lf 414379549934632980) (lf 130307900350669)) (node (node (lf 56628540137507) (lf 16912449553) (lf 56628540137507) (lf 56628540137507)) (lf 106115691405487) (lf 4501428942383386017818) (lf 1085498367919587536)))) (node (node (node (node (lf 1597575) (lf 2072757) (lf 1597575) (lf 1597575)) (node (lf 31338833174565) (lf 98967321215016) (lf 31338833174565) (lf 31338833174565)) (lf 9371806279240076607646) (lf 16980353243)) (node (node (lf 401425) (lf 8523817025) (lf 401425) (lf 401425)) (node (lf 11879702695) (lf 139650862661696) (lf 11879702695) (lf 11879702695)) (lf 127008023060679) (lf 57731139018789)) (node (node (lf 3246879176145877762056) (lf 3309953) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 35737953558581) (lf 14832771277) (lf 132506789388457)) (node (node (lf 10625612834976808796176) (lf 15301640199) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 68723839311931) (lf 122610110881991) (lf 69826438324327))) (node (node (node (lf 188423) (lf 8121147497) (lf 188423) (lf 188423)) (node (lf 128105521160357) (lf 102266661453876) (lf 128105521160357) (lf 128105521160357)) (lf 869299194305118384) (lf 52232909938719)) (node (node (lf 46732801122323) (lf 3350935) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030849705) (lf 131955623329876) (lf 132503030849705) (lf 132503030849705)) (lf 3837319124235667931144) (lf 4353927054535982596166)) (node (node (lf 50031738724379) (lf 12214902838) (lf 50031738724379) (lf 50031738724379)) (lf 35737953443865) (lf 14966972615) (lf 59930565173291)) (node (node (lf 93469629776035) (lf 11274616849) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472891) (lf 66526426865737) (lf 140203773485287))) (node (node (node (lf 237585) (lf 8523833451) (lf 237585) (lf 237585)) (node (lf 129204361732267) (lf 116560447045686) (lf 129204361732267) (lf 129204361732267)) (lf 46734412161093) (lf 122610245099679)) (node (node (lf 7822230220957885309060) (lf 3211543) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3691405331) (lf 136354072559706) (lf 3691405331) (lf 3691405331)) (lf 128107132035209) (lf 66527500755045)) (node (node (lf 981886983952629915) (lf 15704342533) (lf 981886983952629915) (lf 981886983952629915)) (lf 136902151184565) (lf 5839167571) (lf 59930565189677)) (node (node (lf 125905692598437) (lf 14630469649) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808193998979228) (lf 14564368537) (lf 7584210993))) (node (node (node (lf 253969) (lf 2089087) (lf 253969) (lf 253969)) (node (lf 12684992683) (lf 126456320278586) (lf 12684992683) (lf 12684992683)) (lf 8412670172896167501956) (lf 122060556402896)) (node (node (lf 118208171548823) (lf 3326257) (lf 118208171548823) (lf 118208171548823)) (node (lf 1499191) (lf 138554169589866) (lf 1499191) (lf 1499191)) (lf 120410416439491) (lf 66528037642281)) (node (node (lf 1302559) (lf 12080021511) (lf 1302559) (lf 1302559)) (lf 4501284810151336230938) (lf 14832836821) (lf 139104396091621)) (node (node (lf 88859811120685952352403462) (lf 92369177608216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691372703) (lf 122610245001371) (lf 1085498367650955440)))) (node (node (node (node (lf 873787397950718084) (lf 1135043460841767092) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3837174995301750325284) (lf 109962437656616) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 2398355985748246003744) (lf 121510733455517)) (node (node (lf 1450129) (lf 8389533761) (lf 1450129) (lf 1450129)) (node (lf 12819226795) (lf 125357748158536) (lf 12819226795) (lf 12819226795)) (lf 127008023109831) (lf 468429893160960036)) (node (node (lf 119307817394327) (lf 1089543) (lf 119307817394327) (lf 119307817394327)) (lf 35737953558569) (lf 15906611405) (lf 136905372803273)) (node (node (lf 12953329823) (lf 15704342535) (lf 12953329823) (lf 12953329823)) (lf 68723570860077) (lf 122060287959238) (lf 69826438324271))) (node (node (node (lf 1237127) (lf 8121032761) (lf 1237127) (lf 1237127)) (node (lf 6789194545579406164104) (lf 117659824472116) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 869298094524989600) (lf 69825364418591)) (node (node (lf 46732801187861) (lf 3293449) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607917) (lf 119861129461846) (lf 132504104607917) (lf 132504104607917)) (lf 128106595147973) (lf 4353927053985891008550)) (node (node (lf 87421711769747) (lf 13422362629) (lf 87421711769747) (lf 87421711769747)) (lf 106115288719541) (lf 1712209) (lf 130307900137643)) (node (node (lf 55528894275619) (lf 12214255633) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021021) (lf 14564384981) (lf 140203773485231))) (node (node (node (lf 368645) (lf 8255266875) (lf 368645) (lf 368645)) (node (lf 102816082649251) (lf 126456051843126) (lf 102816082649251) (lf 102816082649251)) (lf 112713432342723) (lf 140202699579551)) (node (node (lf 30238650343447) (lf 3244315) (lf 30238650343447) (lf 30238650343447)) (node (lf 29140480991253) (lf 128658162139236) (lf 29140480991253) (lf 29140480991253)) (lf 8560262138234951729288) (lf 62129454243913)) (node (node (lf 6241361941) (lf 16643981317) (lf 6241361941) (lf 6241361941)) (lf 106115288604825) (lf 6107619411) (lf 62129722662989)) (node (node (lf 8412526037914533249156) (lf 15435874321) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823350956087) (lf 16711884953) (lf 132507192107185))) (node (node (node (lf 1302673) (lf 4686022498755334094910) (lf 1302673) (lf 1302673)) (node (lf 15906250925) (lf 138550948364346) (lf 15906250925) (lf 15906250925)) (lf 47834058006599) (lf 122060287901856)) (node (node (lf 118209782145171) (lf 3342663) (lf 118209782145171) (lf 118209782145171)) (node (lf 4353683833214512447510) (lf 139654083887216) (lf 4353683833214512447510) (lf 4353683833214512447510)) (lf 981897982156300482) (lf 132506789404901)) (node (node (lf 10805829787) (lf 12482723847) (lf 10805829787) (lf 10805829787)) (lf 105016045559963) (lf 14832803989) (lf 139104396091565)) (node (node (lf 100617059377319) (lf 105563317338136) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309487) (lf 999920078253801626) (lf 974931))))) (node (node (node (node (node (lf 286739) (lf 549504032302579762) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 125354526933016) (lf 127005875298467) (lf 127005875298467)) (lf 140200551833775) (lf 68725718605909)) (node (node (lf 1695879) (lf 140203706269886) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 119859653066816) (lf 1433647) (lf 1433647)) (lf 98530627489893313900199942) (lf 6778806307)) (node (node (lf 1253401) (lf 3228009) (lf 1253401) (lf 1253401)) (lf 105015642742935) (lf 5436448837) (lf 132506789404873)) (node (node (lf 12819095707) (lf 13422878792) (lf 12819095707) (lf 12819095707)) (lf 855787295844155546) (lf 48934106488855) (lf 9298226494919463764140))) (node (node (node (lf 565253) (lf 8523800679) (lf 565253) (lf 565253)) (node (lf 97318121824421) (lf 126455112319016) (lf 97318121824421) (lf 97318121824421)) (lf 106115691389089) (lf 14832803997)) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 138551887888456) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8486466157489704943750) (lf 15638241445)) (node (node (lf 6789122479188201341064) (lf 1187973) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136281) (lf 14027448523) (lf 9150666052579048063144)) (node (node (lf 7084274890716363292816) (lf 16644104312) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723839311901) (lf 1777753) (lf 132507192090831))) (node (node (node (lf 79790579942186610048679940) (lf 16711884985) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118009301034107016) (lf 131953475846196) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624713411) (lf 14967038159)) (node (node (lf 99516339658901) (lf 3326221) (lf 99516339658901) (lf 99516339658901)) (node (lf 8855301943827497287824) (lf 136353804124246) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128107668906183) (lf 130857454854310)) (node (node (lf 120409073885339) (lf 14362386518) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719513) (lf 132505178595529) (lf 129758144315562)) (node (node (lf 88255274378863047984037892) (lf 12886089792) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139101174472861) (lf 16711885015) (lf 8855513644349823500462))) (node (node (node (lf 1286277) (lf 8389369917) (lf 1286277) (lf 1286277)) (node (lf 1053937981860438178) (lf 139650191573046) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111747322053) (lf 14967054545)) (node (node (lf 84022336846697872777953286) (lf 3162407) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 270245118056103956) (lf 128658296356966) (lf 270245118056103956) (lf 270245118056103956)) (lf 58829979607107) (lf 66528037642341)) (node (node (lf 10805813397) (lf 17046741118) (lf 10805813397) (lf 10805813397)) (lf 9150449853405433594024) (lf 1744981) (lf 139104396091627)) (node (node (lf 30239724216359) (lf 16107315312) (lf 30239724216359) (lf 30239724216359)) (lf 69823216672815) (lf 4501428942933745877018) (lf 132507057856689)))) (node (node (node (node (lf 1597573) (lf 2039989) (lf 1597573) (lf 1597573)) (node (lf 8486322024707362447494) (lf 136349643374616) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9371810785588751548574) (lf 12839492372788972978204)) (node (node (lf 927837191354318982) (lf 8523849841) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449468967) (lf 131954281152576) (lf 7449468967) (lf 7449468967)) (lf 127007083520195) (lf 7181459523)) (node (node (lf 3246879176145877778452) (lf 3219847) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 855785096552431766) (lf 14832738507) (lf 128108608430249)) (node (node (lf 14966841503) (lf 14362402902) (lf 14966841503) (lf 14966841503)) (lf 35738222026805) (lf 4353827965996922093590) (lf 69826572574827))) (node (node (node (lf 1613957) (lf 7986798647) (lf 1613957) (lf 1613957)) (node (lf 128105521160359) (lf 138549740404776) (lf 128105521160359) (lf 128105521160359)) (lf 106115557105825) (lf 1826911)) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (node (lf 106114751783085) (lf 125358553464916) (lf 106114751783085) (lf 106114751783085)) (lf 3837319128084159971396) (lf 1062977070777794724)) (node (node (lf 7969822190145161576584) (lf 12080021509) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339638497305) (lf 13893198023) (lf 1925227)) (node (node (lf 11208532131) (lf 17046757502) (lf 11208532131) (lf 11208532131)) (lf 106115557187765) (lf 66526426882121) (lf 132507192058031))) (node (node (node (lf 6198790635083801870468) (lf 8389615723) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 58827831861283) (lf 102266795671606) (lf 58827831861283) (lf 58827831861283)) (lf 46734143692867) (lf 17114587295)) (node (node (lf 7822122132367603810436) (lf 3260687) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3557187603) (lf 126458467762266) (lf 3557187603) (lf 3557187603)) (lf 128107668906181) (lf 130857387475110)) (node (node (lf 120409073868947) (lf 15301910628) (lf 120409073868947) (lf 120409073868947)) (lf 136901614297241) (lf 16174948557) (lf 68727060930667)) (node (node (lf 99517413499043) (lf 14228267092) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808194401697964) (lf 136903762043033) (lf 1974385))) (node (node (node (lf 1679517) (lf 16980353213) (lf 1679517) (lf 1679517)) (node (lf 7315365933) (lf 117660227125306) (lf 7315365933) (lf 7315365933)) (lf 8412634141899923931268) (lf 14832836769)) (node (node (lf 100615582834835) (lf 3195179) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685058213) (lf 139653412798566) (lf 12685058213) (lf 12685058213)) (lf 120410282221763) (lf 66527500738601)) (node (node (lf 14832345237) (lf 10201653272) (lf 14832345237) (lf 14832345237)) (lf 1531963) (lf 396363501956268052) (lf 130307900350637)) (node (node (lf 56628540203047) (lf 16912621692) (lf 56628540203047) (lf 56628540203047)) (lf 106115691405471) (lf 122610379350219) (lf 1085498367919587504)))) (node (node (node (node (lf 1335443) (lf 1876181) (lf 1335443) (lf 1335443)) (node (lf 31338833174537) (lf 100066832859176) (lf 31338833174537) (lf 31338833174537)) (lf 1581121) (lf 14832853149)) (node (node (lf 663569) (lf 8523751489) (lf 663569) (lf 663569)) (node (lf 12819243183) (lf 116561655005256) (lf 12819243183) (lf 12819243183)) (lf 118211393151171) (lf 59930162274341)) (node (node (lf 88520954929301) (lf 3342721) (lf 88520954929301) (lf 88520954929301)) (lf 31339772813353) (lf 15906513101) (lf 136904835899593)) (node (node (lf 10805829789) (lf 15301927012) (lf 10805829789) (lf 10805829789)) (lf 33539064504365) (lf 122610110881943) (lf 61030076833871))) (node (node (node (lf 319495) (lf 8121147481) (lf 319495) (lf 319495)) (node (lf 101716705222793) (lf 105565196386356) (lf 101716705222793) (lf 101716705222793)) (lf 869299194305118368) (lf 69825364451407)) (node (node (lf 29139004497941) (lf 3178761) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607919) (lf 136353669906516) (lf 132504104607919) (lf 132504104607919)) (lf 3837319128084159971336) (lf 4353927054535982596134)) (node (node (lf 50031738740763) (lf 12483338298) (lf 50031738740763) (lf 50031738740763)) (lf 66524816023593) (lf 16040714439) (lf 61030076604459)) (node (node (lf 1351717) (lf 11275477032) (lf 1351717) (lf 1351717)) (lf 103916399665325) (lf 48933972287513) (lf 131407411994831))) (node (node (node (lf 368657) (lf 8523833435) (lf 368657) (lf 368657)) (node (lf 102815948431523) (lf 117659958689846) (lf 102815948431523) (lf 102815948431523)) (lf 55530505183301) (lf 140202699612367)) (node (node (lf 1237015) (lf 3227927) (lf 1237015) (lf 1237015)) (node (lf 3959840803) (lf 138553095848026) (lf 3959840803) (lf 3959840803)) (lf 8560262142083443769540) (lf 57731273498697)) (node (node (lf 981886983952621714) (lf 15704563818) (lf 981886983952621714) (lf 981886983952621714)) (lf 101716973658265) (lf 6107603027) (lf 68726792478797)) (node (node (lf 125906229469349) (lf 14630920282) (lf 125906229469349) (lf 125906229469349)) (lf 1564735) (lf 119311307448473) (lf 4169459615997977296944))) (node (node (node (lf 385041) (lf 8523735135) (lf 385041) (lf 385041)) (node (lf 15906218155) (lf 128655343566906) (lf 15906218155) (lf 15906218155)) (lf 1630279) (lf 999920078052524192)) (node (node (lf 118209782161559) (lf 3277117) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772698647) (lf 139653681234026) (lf 31339772698647) (lf 31339772698647)) (lf 129206509461699) (lf 62129453998121)) (node (node (lf 2214846487) (lf 12080701492) (lf 2214846487) (lf 2214846487)) (lf 4501275802401721630746) (lf 14564368581) (lf 132507057823949)) (node (node (lf 96218610196643) (lf 98966247473176) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117047) (lf 122060556427466) (lf 1085497268139327664)))) (node (node (node (node (lf 1089541) (lf 8523817079) (lf 1089541) (lf 1089541)) (node (lf 3837138962656239321096) (lf 116559507521576) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 106115691421881) (lf 139103053766861)) (node (node (lf 1712273) (lf 8121098305) (lf 1712273) (lf 1712273)) (node (lf 16040452267) (lf 126457259802696) (lf 16040452267) (lf 16040452267)) (lf 7896134315035445444742) (lf 486444291670442020)) (node (node (lf 101715094462601) (lf 1106053) (lf 101715094462601) (lf 101715094462601)) (lf 35737953558553) (lf 8707854109071898132676) (lf 136905372803241)) (node (node (lf 106113677893785) (lf 15704580202) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860061) (lf 122060287959190) (lf 69826438291535))) (node (node (node (lf 1368199) (lf 8120901689) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034123428) (lf 119858847760436) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1597507) (lf 14967070935)) (node (node (lf 86321931657363) (lf 3178765) (lf 86321931657363) (lf 86321931657363)) (node (lf 132504104607913) (lf 125358687682646) (lf 132504104607913) (lf 132504104607913)) (lf 110514274869385) (lf 131407277777063)) (node (node (lf 102815008792731) (lf 13422862408) (lf 102815008792731) (lf 102815008792731)) (lf 101717107974313) (lf 12396716465226540220432) (lf 131407411765419)) (node (node (lf 29140078370853) (lf 12215001142) (lf 29140078370853) (lf 29140078370853)) (lf 106115557138605) (lf 119311441764553) (lf 140203773452495))) (node (node (node (lf 9887797121271134814212) (lf 8255135803) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361715875) (lf 128655075131446) (lf 129204361715875) (lf 129204361715875)) (lf 117111478853827) (lf 9371950412022486253726)) (node (node (lf 47830836387863) (lf 3178785) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339638464533) (lf 131956697071716) (lf 31339638464533) (lf 31339638464533)) (lf 8560262142083443769480) (lf 62129454243881)) (node (node (lf 10805813403) (lf 16644087928) (lf 10805813403) (lf 10805813403)) (lf 136902151184553) (lf 5839151171) (lf 62129722662957)) (node (node (lf 8412526040113556504708) (lf 15436226662) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823350956079) (lf 136903761928345) (lf 132507192074449))) (node (node (node (lf 1433745) (lf 140203773386943) (lf 1433745) (lf 1433745)) (node (lf 12684992677) (lf 139650460008506) (lf 12684992677) (lf 12684992677)) (lf 56630151028807) (lf 120960776274080)) (node (node (lf 118209782210711) (lf 3211601) (lf 118209782210711) (lf 118209782210711)) (node (lf 4353710855362368028694) (lf 138555109113976) (lf 4353710855362368028694) (lf 4353710855362368028694)) (lf 1053955576194228418) (lf 136904835916005)) (node (node (lf 10805829783) (lf 12483354682) (lf 10805829783) (lf 10805829783)) (lf 103916399583387) (lf 990910679573102740) (lf 9298240007368016167116)) (node (node (lf 127005338443943) (lf 109961363914776) (lf 127005338443943) (lf 127005338443943)) (lf 105015911309471) (lf 120960977551514) (lf 974899))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 2072825) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875364007) (lf 126454038577176) (lf 127005875364007) (lf 127005875364007)) (lf 140200551833759) (lf 51133398294557)) (node (node (lf 1433759) (lf 140203706269886) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 125357211287616) (lf 3288719399) (lf 3288719399)) (lf 98531217785703672605851654) (lf 7181492323)) (node (node (lf 31338296188951) (lf 3285391) (lf 31338296188951) (lf 31338296188951)) (lf 104465954168998) (lf 6241787981) (lf 132506789404841)) (node (node (lf 14966579355) (lf 14227767303) (lf 14966579355) (lf 14966579355)) (lf 103366643761306) (lf 47834326425623) (lf 9298240007367613317292))) (node (node (node (lf 1122437) (lf 8523800663) (lf 1122437) (lf 1122437)) (node (lf 101716705222823) (lf 128654135607336) (lf 101716705222823) (lf 101716705222823)) (lf 106115691323553) (lf 16980353229)) (node (node (lf 10403094675) (lf 3195139) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 139651399532616) (lf 1450033) (lf 1450033)) (lf 1646665) (lf 128108474179749)) (node (node (lf 7969714099905612644488) (lf 10201636888) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953542185) (lf 14027448519) (lf 8855486620552901755048)) (node (node (lf 1335331) (lf 16912449543) (lf 1335331) (lf 1335331)) (lf 68723570810925) (lf 48934106603593) (lf 132507192090799))) (node (node (node (lf 79791760533807327459983364) (lf 136904835801273) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 136351522422836) (lf 1400875) (lf 1400875)) (lf 13624729795) (lf 17114587351)) (node (node (lf 117108525703317) (lf 3162383) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691421747) (lf 138552827412566) (lf 3691421747) (lf 3691421747)) (lf 119310502125705) (lf 1071984270166769830)) (node (node (lf 102815008776339) (lf 14630469637) (lf 102815008776339) (lf 102815008776339)) (lf 136902151184567) (lf 16174948559) (lf 130857655943338)) (node (node (lf 95119098552483) (lf 13422362641) (lf 95119098552483) (lf 95119098552483)) (lf 139100905971885) (lf 14564384921) (lf 9372026984762365821102))) (node (node (node (lf 1417349) (lf 563017030879117372) (lf 1417349) (lf 1417349)) (node (lf 1053944579064430763) (lf 105565599039546) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125907840344261) (lf 14967054497)) (node (node (lf 84023517438318590189256710) (lf 3211559) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 270246767524872212) (lf 131956831289446) (lf 270246767524872212) (lf 270246767524872212)) (lf 113813212455107) (lf 62129454227529)) (node (node (lf 12684894365) (lf 1105937) (lf 12684894365) (lf 12684894365)) (lf 9150449853405433594008) (lf 48933972254741) (lf 132507057873101)) (node (node (lf 56628003282983) (lf 16643981329) (lf 56628003282983) (lf 56628003282983)) (lf 69823216672799) (lf 4501428942933745811482) (lf 132507057660081)))) (node (node (node (node (lf 1204359) (lf 2072805) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 138548666662936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371810785588751483038) (lf 14832853205)) (node (node (lf 139273) (lf 8523849793) (lf 139273) (lf 139273)) (node (lf 7449600047) (lf 136352327729216) (lf 7449600047) (lf 7449600047)) (lf 118211393167559) (lf 7181459491)) (node (node (lf 3246879172297385738248) (lf 3178881) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 104465886920854) (lf 15906480331) (lf 136905372803301)) (node (node (lf 8191210140627843104918) (lf 14630469639) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738222026797) (lf 4353854988144777674774) (lf 69826572574823))) (node (node (node (lf 1105927) (lf 7986667575) (lf 1105927) (lf 1105927)) (node (lf 101716705222821) (lf 139649252048936) (lf 101716705222821) (lf 101716705222821)) (lf 106115288670369) (lf 52232909938767)) (node (node (lf 29138736029715) (lf 3293443) (lf 29138736029715) (lf 29138736029715)) (node (lf 132503030849709) (lf 126458065109076) (lf 132503030849709) (lf 132503030849709)) (lf 3246987285079943315464) (lf 1892455)) (node (node (lf 7969822190145161560200) (lf 12080685108) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279119913) (lf 14966972619) (lf 61030211084363)) (node (node (lf 11476967587) (lf 10200743953) (lf 11476967587) (lf 11476967587)) (lf 106115557187757) (lf 48934106505241) (lf 140203907735759))) (node (node (node (lf 7379382255801213173892) (lf 8389615707) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994736874783114616866) (lf 105565330604086) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55530236715075) (lf 122610245099727)) (node (node (lf 7822230218758660702340) (lf 3326223) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3959873587) (lf 128657491050586) (lf 3959873587) (lf 3959873587)) (lf 128106595131529) (lf 1908841)) (node (node (lf 837756402579759250) (lf 15435874309) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288703145) (lf 16174948553) (lf 68726792478821)) (node (node (lf 125906229436579) (lf 14362001425) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808194401697948) (lf 14564368585) (lf 7584211053))) (node (node (node (lf 1679533) (lf 139104127525053) (lf 1679533) (lf 1679533)) (node (lf 11879686315) (lf 119859250413626) (lf 11879686315) (lf 11879686315)) (lf 8412670170696942895236) (lf 14832771233)) (node (node (lf 118207768879251) (lf 3211569) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148056213) (lf 131957099724906) (lf 12148056213) (lf 12148056213)) (lf 129206375243971) (lf 57731139051561)) (node (node (lf 14832607389) (lf 11274616839) (lf 14832607389) (lf 14832607389)) (lf 33539064487963) (lf 414377900465750036) (lf 139104127639757)) (node (node (lf 88858040197222780681601030) (lf 17046683665) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200686117051) (lf 122610379350171) (lf 8892402629997261095088)))) (node (node (node (node (lf 1597587) (lf 1876149) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 102265856147496) (lf 57727112224777) (lf 57727112224777)) (lf 4362592317) (lf 121510733455565)) (node (node (lf 1187977) (lf 8389599345) (lf 1187977) (lf 1187977)) (node (lf 16040468655) (lf 117661166649416) (lf 16040468655) (lf 16040468655)) (lf 127007486173379) (lf 486445941139456068)) (node (node (lf 101715094462613) (lf 57349) (lf 101715094462613) (lf 101715094462613)) (lf 31339772813337) (lf 14832738501) (lf 136904835899561)) (node (node (lf 106113677910169) (lf 15435874311) (lf 106113677910169) (lf 106113677910169)) (lf 33539064504349) (lf 119311441649815) (lf 61030076833839))) (node (node (node (lf 581639) (lf 8121147449) (lf 581639) (lf 581639)) (node (lf 128105521225897) (lf 109963242962996) (lf 128105521225897) (lf 128105521225897)) (lf 869299194305052832) (lf 69825364451359)) (node (node (lf 46731190542357) (lf 3211529) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751766697) (lf 138552693194836) (lf 106114751766697) (lf 106114751766697)) (lf 3837319128084159954952) (lf 4353900032388126785574)) (node (node (lf 50031738707987) (lf 12885426181) (lf 50031738707987) (lf 50031738707987)) (lf 66524816023577) (lf 16040845519) (lf 131407546245323)) (node (node (lf 29139809902627) (lf 12080021521) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665309) (lf 66526426865689) (lf 131407411994799))) (node (node (node (lf 630801) (lf 8523833403) (lf 630801) (lf 630801)) (node (lf 129204227498147) (lf 119858981978166) (lf 129204227498147) (lf 129204227498147)) (lf 55531042054213) (lf 140202699612319)) (node (node (lf 30238247673875) (lf 3277079) (lf 30238247673875) (lf 30238247673875)) (node (lf 3959840787) (lf 139652607492186) (lf 3959840787) (lf 3959840787)) (lf 7969930299079227113608) (lf 57731273498665)) (node (node (lf 1286173) (lf 16107044869) (lf 1286173) (lf 1286173)) (lf 136901614280873) (lf 5704933443) (lf 68726792478765)) (node (node (lf 6641602578041397330052) (lf 15301640209) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356244535) (lf 16711885001) (lf 132507192107241))) (node (node (node (lf 647185) (lf 8523735103) (lf 647185) (lf 647185)) (node (lf 11879686309) (lf 131953878499386) (lf 11879686309) (lf 11879686309)) (lf 47833655337027) (lf 122060556402848)) (node (node (lf 100615985488019) (lf 3350935) (lf 100615985488019) (lf 100615985488019)) (node (lf 4353710855362368127014) (lf 136355548954736) (lf 4353710855362368127014) (lf 4353710855362368127014)) (lf 129207314800843) (lf 66527500509225)) (node (node (lf 2080595991) (lf 12214255623) (lf 2080595991) (lf 2080595991)) (lf 4501284809600976371738) (lf 14832804037) (lf 132507057823917)) (node (node (lf 100616656707747) (lf 100065759117336) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117039) (lf 999920078253801626) (lf 1007735)))) (node (node (node (node (lf 73733) (lf 8121147495) (lf 73733) (lf 73733)) (node (lf 3837174991453258285064) (lf 117659019165736) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115691421873) (lf 139103053766813)) (node (node (lf 1543675923) (lf 1729451534465237056) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 128656283091016) (lf 12819226791) (lf 12819226791)) (lf 8486430125394151096454) (lf 486445941139210276)) (node (node (lf 101715094446217) (lf 139269) (lf 101715094446217) (lf 101715094446217)) (lf 66524816023607) (lf 5436465223) (lf 132506789159081)) (node (node (lf 10805813401) (lf 16107044871) (lf 10805813401) (lf 10805813401)) (lf 35738221977629) (lf 118761685827734) (lf 69826438291503))) (node (node (node (lf 1630343) (lf 545000433077911608) (lf 1630343) (lf 1630343)) (node (lf 8560081976655523119240) (lf 125356405981236) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 4765294659) (lf 14967070927)) (node (node (lf 99516071190675) (lf 3195149) (lf 99516071190675) (lf 99516071190675)) (node (lf 7084346957107568115856) (lf 126458199326806) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 119311039013063) (lf 128108608413863)) (node (node (lf 120407194837147) (lf 14227767301) (lf 120407194837147) (lf 120407194837147)) (lf 101717107974297) (lf 114912858317001) (lf 130857723322570)) (node (node (lf 55528357437477) (lf 12482723857) (lf 55528357437477) (lf 55528357437477)) (lf 106115557138589) (lf 136903762043093) (lf 140203773452463))) (node (node (node (lf 1286289) (lf 2072701) (lf 1286289) (lf 1286289)) (node (lf 129205167055019) (lf 131953610063926) (lf 129205167055019) (lf 129205167055019)) (lf 125907571876035) (lf 14967087321)) (node (node (lf 47832447000599) (lf 3211553) (lf 47832447000599) (lf 47832447000599)) (node (lf 270246767524986916) (lf 136354743648356) (lf 270246767524986916) (lf 270246767524986916)) (lf 8560262142083443753096) (lf 66527500755017)) (node (node (lf 10537361557) (lf 16912449541) (lf 10537361557) (lf 10537361557)) (lf 136902151184537) (lf 5839151123) (lf 68726792429645)) (node (node (lf 8412526040113757855876) (lf 15704342545) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216705591) (lf 9150562459341049888920) (lf 132507192074417))) (node (node (node (lf 1695889) (lf 17114710238) (lf 1695889) (lf 1695889)) (node (lf 15906218149) (lf 109964048269376) (lf 15906218149) (lf 15906218149)) (lf 56630687899719) (lf 6913040483)) (node (node (lf 6715326495144419672198) (lf 3342673) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4353710854812276670486) (lf 139654620758136) (lf 4353710854812276670486) (lf 4353710854812276670486)) (lf 1053962173398221003) (lf 128108608659657)) (node (node (lf 12819112095) (lf 12885426183) (lf 12819112095) (lf 12819112095)) (lf 105015911211163) (lf 1761367) (lf 9298240007368016167084)) (node (node (lf 127005875314855) (lf 116558433779736) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866551) (lf 122060489179290) (lf 811091))))) (node (node (node (node (node (lf 1204357) (lf 2040037) (lf 1204357) (lf 1204357)) (node (lf 6715398561535624495238) (lf 128653061865496) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7084410014100092207262) (lf 68725718605853)) (node (node (lf 1695903) (lf 140203706269886) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 126456722931776) (lf 4228243499) (lf 4228243499)) (lf 113812943986883) (lf 6913024067)) (node (node (lf 48932092846103) (lf 3252619) (lf 48932092846103) (lf 48932092846103)) (lf 104465954168982) (lf 14027432139) (lf 136904835915977)) (node (node (lf 12819095703) (lf 14228185172) (lf 12819095703) (lf 12819095703)) (lf 104466155389082) (lf 4353854988144777773126) (lf 1957999))) (node (node (node (lf 1220741) (lf 8523800631) (lf 1220741) (lf 1220741)) (node (lf 97318121824393) (lf 131952670539816) (lf 97318121824393) (lf 97318121824393)) (lf 106115557171377) (lf 16980353181)) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446953) (lf 117661971955796) (lf 62126769446953) (lf 62126769446953)) (lf 48933166964805) (lf 130307497435301)) (node (node (lf 7969822190145161576596) (lf 11274616837) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953542169) (lf 14966989007) (lf 9150634525732254580904)) (node (node (lf 2617548835) (lf 16912539772) (lf 2617548835) (lf 2617548835)) (lf 68723570810909) (lf 66526426882133) (lf 140203907735783))) (node (node (node (lf 79791760605864921497911300) (lf 136904768684216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831877675) (lf 138550545711156) (lf 58827831877675) (lf 58827831877675)) (lf 111063963566275) (lf 14967038111)) (node (node (lf 117110136316053) (lf 3211535) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959857203) (lf 139652339056726) (lf 3959857203) (lf 3959857203)) (lf 128107132035269) (lf 127558852591782)) (node (node (lf 120407194820755) (lf 14630821978) (lf 120407194820755) (lf 120407194820755)) (lf 101717107875993) (lf 14027432137) (lf 1941613)) (node (node (lf 99517145063587) (lf 13422960712) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971869) (lf 136903762043081) (lf 9372026984762097385646))) (node (node (node (lf 1679493) (lf 16980484317) (lf 1679493) (lf 1679493)) (node (lf 1417261) (lf 109963645616186) (lf 1417261) (lf 1417261)) (lf 125908377215173) (lf 14966988961)) (node (node (lf 84023517546408279781031942) (lf 3227943) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416622757) (lf 136354877866086) (lf 12416622757) (lf 12416622757)) (lf 120410416455883) (lf 62129454227497)) (node (node (lf 14832378013) (lf 1187975) (lf 14832378013) (lf 14832378013)) (lf 9150418326558640242840) (lf 414379549934633028) (lf 132507057873069)) (node (node (lf 56628540153895) (lf 16644186232) (lf 56628540153895) (lf 56628540153895)) (lf 106115691405495) (lf 4501419935184131276826) (lf 132506789224625)))) (node (node (node (node (lf 1335431) (lf 2072789) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 139648178307096) (lf 1384489) (lf 1384489)) (lf 9371810785588483047582) (lf 14832853197)) (node (node (lf 270353) (lf 8523817073) (lf 270353) (lf 270353)) (node (lf 11879702699) (lf 138551351017536) (lf 11879702699) (lf 11879702699)) (lf 127007486189767) (lf 1876069)) (node (node (lf 3246879176145877778440) (lf 3211649) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 1515577) (lf 14027432133) (lf 132506789388489)) (node (node (lf 1318945) (lf 14630838362) (lf 1318945) (lf 1318945)) (lf 35738222026781) (lf 4353854987594686316566) (lf 69826572574767))) (node (node (node (lf 73735) (lf 2039929) (lf 73735) (lf 73735)) (node (lf 128104984289445) (lf 100067638165556) (lf 128104984289445) (lf 128104984289445)) (lf 7121298999747529801888) (lf 69825364451415)) (node (node (lf 46730922074131) (lf 3326211) (lf 46730922074131) (lf 46730922074131)) (node (lf 106114751783081) (lf 128657088397396) (lf 106114751783081) (lf 106114751783081)) (lf 3837283095438648967176) (lf 57731273252903)) (node (node (lf 1269787) (lf 12214255621) (lf 1269787) (lf 1269787)) (lf 66524279119897) (lf 16040714443) (lf 61030211084331)) (node (node (lf 11476983971) (lf 10201735192) (lf 11476983971) (lf 11476983971)) (lf 106115557187741) (lf 66526426882073) (lf 140203907735727))) (node (node (node (lf 7379454313395251101828) (lf 8389615675) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102816082665643) (lf 109963377180726) (lf 102816082665643) (lf 102816082665643)) (lf 55531042021443) (lf 140202699612375)) (node (node (lf 7822230220957683957892) (lf 3162391) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3691405347) (lf 131956025983066) (lf 3691405347) (lf 3691405347)) (lf 128107668971721) (lf 62129454243941)) (node (node (lf 981871590655615122) (lf 15436128358) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288703129) (lf 8855378520966094717072) (lf 59930565189709)) (node (node (lf 99517413531813) (lf 14362484822) (lf 99517413531813) (lf 99517413531813)) (lf 9298010295745849426076) (lf 16711885013) (lf 62129856946257))) (node (node (node (lf 918828892453732484) (lf 139104060407996) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11611234469) (lf 125356808634426) (lf 11611234469) (lf 11611234469)) (lf 8412670172895966150788) (lf 14564335777)) (node (node (lf 100615985504407) (lf 3260721) (lf 100615985504407) (lf 100615985504407)) (node (lf 846777897163456660) (lf 136355146301546) (lf 846777897163456660) (lf 846777897163456660)) (lf 129207314784459) (lf 66528037642313)) (node (node (lf 8117414157133615939732) (lf 11275395112) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4501284810151336230954) (lf 414379549934518292) (lf 139104127639725)) (node (node (lf 88859811084653856798556166) (lf 17046839422) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691372719) (lf 121510733373595) (lf 1085498367919390896)))) (node (node (node (node (lf 1597603) (lf 1745077) (lf 1597603) (lf 1597603)) (node (lf 2066251531580122365960) (lf 105564391079976) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 4362477601) (lf 139103053766869)) (node (node (lf 1319057) (lf 8389599297) (lf 1319057) (lf 1319057)) (node (lf 11745452199) (lf 119860189937736) (lf 11745452199) (lf 11745452199)) (lf 127008023044291) (lf 486445941139456036)) (node (node (lf 101715631349911) (lf 1105925) (lf 101715631349911) (lf 101715631349911)) (lf 66524279136309) (lf 15906480325) (lf 128108474212521)) (node (node (lf 10805829785) (lf 15436144742) (lf 10805829785) (lf 10805829785)) (lf 68723570860085) (lf 122609976533143) (lf 69826438324303))) (node (node (node (lf 1122439) (lf 8121032793) (lf 1122439) (lf 1122439)) (node (lf 128104984289417) (lf 116560312827956) (lf 128104984289417) (lf 128104984289417)) (lf 869299194036617376) (lf 69825364418639)) (node (node (lf 46732801155093) (lf 3227913) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030833321) (lf 139652204838996) (lf 132503030833321) (lf 132503030833321)) (lf 114912455614661) (lf 4353927054535982366758)) (node (node (lf 10404368998033204142098) (lf 12885991488) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279021593) (lf 8781650092566125297862) (lf 131407546245291)) (node (node (lf 55528088969251) (lf 12080783412) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021037) (lf 66526426767385) (lf 140203773485263))) (node (node (node (lf 237573) (lf 8255266907) (lf 237573) (lf 237573)) (node (lf 129205167038635) (lf 125356540198966) (lf 129205167038635) (lf 129205167038635)) (lf 55531042086981) (lf 140202699579599)) (node (node (lf 47830433718291) (lf 3162395) (lf 47830433718291) (lf 47830433718291)) (node (lf 1482805) (lf 126459138850916) (lf 1482805) (lf 1482805)) (lf 8560226109437932765320) (lf 66528037642343)) (node (node (lf 4093878293) (lf 16107217008) (lf 4093878293) (lf 4093878293)) (lf 136901614280857) (lf 5704933395) (lf 68727060930661)) (node (node (lf 8412490009117514285188) (lf 15302008932) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823350956091) (lf 14564270233) (lf 132507192107217))) (node (node (node (lf 9961593105864873607174) (lf 8523604031) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12685025453) (lf 136351925076026) (lf 12685025453) (lf 12685025453)) (lf 56629748359235) (lf 122060556337312)) (node (node (lf 118208171532435) (lf 3227975) (lf 118208171532435) (lf 118208171532435)) (node (lf 4353710855362368126998) (lf 138554572243056) (lf 4353710855362368126998) (lf 4353710855362368126998)) (lf 129207314768067) (lf 108807751488355205487820872)) (node (node (lf 6375596055) (lf 12214919222) (lf 6375596055) (lf 6375596055)) (lf 105016045559979) (lf 121510330671253) (lf 139104396091597)) (node (node (lf 127004935774371) (lf 102264782405656) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117023) (lf 122060556427418) (lf 974947)))) (node (node (node (node (lf 172037) (lf 8121147479) (lf 172037) (lf 172037)) (node (lf 3837174995301750325256) (lf 119858042454056) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 106115691421857) (lf 14832804045)) (node (node (lf 3422724115) (lf 1729450434685173824) (lf 3422724115) (lf 3422724115)) (node (lf 16040452263) (lf 131954818023496) (lf 16040452263) (lf 16040452263)) (lf 8486466154191170060422) (lf 15906709733)) (node (node (lf 101715631349897) (lf 1187845) (lf 101715631349897) (lf 101715631349897)) (lf 31339772715033) (lf 5302214727) (lf 136904835670185)) (node (node (lf 12953329821) (lf 16107233392) (lf 12953329821) (lf 12953329821)) (lf 68723839311925) (lf 999917878962077846) (lf 132507192090855))) (node (node (node (lf 1122313) (lf 16712016089) (lf 1122313) (lf 1122313)) (node (lf 8560118005452542083208) (lf 126455917625396) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6644359235) (lf 17114587355)) (node (node (lf 117108257235091) (lf 3244301) (lf 117108257235091) (lf 117108257235091)) (node (lf 8855234388183685070992) (lf 128657222615126) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107132035271) (lf 131407143297191)) (node (node (lf 102814874558611) (lf 14228168788) (lf 102814874558611) (lf 102814874558611)) (lf 136901614297269) (lf 14027448525) (lf 130857723322538)) (node (node (lf 55528894308389) (lf 12483436602) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472885) (lf 119311441764505) (lf 9372026984762366017742))) (node (node (node (lf 1417361) (lf 8389501021) (lf 1417361) (lf 1417361)) (node (lf 129205167022243) (lf 136351656640566) (lf 129205167022243) (lf 129205167022243)) (lf 117111747289283) (lf 14967087313)) (node (node (lf 47832446984211) (lf 3277089) (lf 47832446984211) (lf 47832446984211)) (node (lf 270246767524986900) (lf 138553766936676) (lf 270246767524986900) (lf 270246767524986900)) (lf 58829979623499) (lf 66527500754985)) (node (node (lf 12684861595) (lf 16912523388) (lf 12684861595) (lf 12684861595)) (lf 136901614182553) (lf 6107586627) (lf 68726792429613)) (node (node (lf 1368103) (lf 15704662122) (lf 1368103) (lf 1368103)) (lf 69823216705583) (lf 1794139) (lf 132507191877809))) (node (node (node (lf 1302663) (lf 17114710206) (lf 1302663) (lf 1302663)) (node (lf 15906349229) (lf 116561118134336) (lf 15906349229) (lf 15906349229)) (lf 56630687883331) (lf 7181475939)) (node (node (lf 7895918115861830975622) (lf 3342685) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015777091751) (lf 139654889193596) (lf 105015777091751) (lf 105015777091751)) (lf 1053962173263995074) (lf 128108608659625)) (node (node (lf 14966595743) (lf 12886007872) (lf 14966595743) (lf 14966595743)) (lf 104466222637226) (lf 48934106587207) (lf 8855504637150434525356)) (node (node (lf 100617059360931) (lf 117657945423896) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866543) (lf 1810525) (lf 811059))))))
set_option maxRecDepth 524288 in
private def p2477971 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x30c604b809b139e170c33c4c2f8f4e276a616c05f00c2026c3c187f298572a943768ae098530cac0208110984f309454d86ed1445309636986d5143112f62cd84bd0b41308e0bd818708692d1e30e8b46984314bc29187f0983f0fd460ec7af1109306e1f9888098170d645efc1a102552f4e2eb8678978f123c3604bbd8b7e16725ddc6430ce12ede3f88ba78f562dc24a2c7030d8525060d08bba925f0aec218492b8fe60a543f4492783e608fa48fc1f506112476321848d0b3d245e3d486c0922b11cc36548ef83be0bd246fc9510e9a2522467c1df0d8523361ec82f491571e8443e410788fa1ad2000c0d3128a256400080dd125e041c19783351256233c49a410780020374497894512b2207c083891f122e233449a88ab12c20fcc41e888110fe192c324808b0f5e1ef44aa86d7129922ae44488aa91b7063c08848cd800225144ac8107112e22ae4ae880f17bd05ce23e86b081cf1d8c02cc61110dd015e1f98bf68003041c4a289591282016445588cd065e015c48e801f003a000448a811102e6039a466c32f003e007444888cc915725144ac832f178d01664a2895900b224bc455893501a624ac467cbc507e62584444881112b9039e0738191119e242446d48ab928a256419a8941020e007c00e88ab119b2584088818f0c8a2edc40e883d11361b744aa8bc3127122ae4a2889112b10166083894512b224ac5d389350646250448f891700b22584455894d0c8a21f444082a10f760fdc04548ab90422f4c41e4105869a2f8202cc107128a256449580d9174e24d419189410206247c48b805900ae247400f801d003604440c7888f111225544ae8191077e237c45588ef179a249c02588cd129a302c5de81e305520412605c6cd0dea24e42e0854d0922136a5e6c34d17752e9e1918941003e0074448896102222e9c5dbcbb712992e9e1918821107a226c36e8955174e24e2466c1e7179922c603b88b111992ff61cb8370928b25140838c0a973f25345cf8948928b25042e1894497eb20042b54bf1888212724a2c941020e034c40489451279041e5fa810697cb052c1c341079282041c5f2895897db1dcc0374be785360dfa5f2c0d317ca25842da8bf11279041e4a080d3020e24bc5f38bed12992f9e2d188090b3a24f42488be697db168c5fe8349124e201c4a486d5173d041e0838bec973f008c0108b9e98331ddc3f94c178ee61fca5f7c77717dd30561f98bc498271e34608c67d0d61303e23e8c0d8cfa1ad2605c80917bf2f7c49e4c0987ce0c1a603c1fd0d852fd62d785a917ea2562602c65718071eec43e4c0189221b025e9c6d117a52ffe0fe8ba497fb247c48b859b0b3a0c24183818b0a622fee14e808a97f318cc3cb887897ef19144404bf5901224f25e4c5c10b3525165e4894517e718ec2cd4bf19112203c4ae4bef8ef201ba5f6c80b178e24aa5f5c7910d712fa616682f491af242446b4be78b6624e25f2c5b5177e24f25f1c3b107012f8615d843697bf008c00f8bd897bb1eb45edc5450fdd2f662a8856a97af0cfc1834bd58c9a13d42fe4bd3902a25225e8c7a710fd2f3e24b85a0979b1b7c5de4bcb83fa0c225e4c023003e2e425e3c021003e0b141704b2787da2c9a5e2c339060d2f0e2e08bc18a9a19e25dfc5b90c8a166a5dec021003a08725ddc2bb08712ede3228bb6977316e42cd4bb791362eb44aa4bb589ee17f25d9c021003e0b925d8c60d0bed2ebe15d8240975b1e9c43e4bab8c5621e25d4c3c100dd2e9e0c785c10a9a19e4322889112c12e9619d830883a70d340e9823a9747193c2d04ba188f61ac25cfc67d0d312e762a2867691cf241c4734b9b8ff60b825cbc7a70d912e3e2488b8e8a4312042c385210d612e162398586820b25340ef810501ba25045cb8b9b12b22e1449c86ed100e25225cdc6cd0dea24e45ccc4910d8d2e5e010801d044123de48388f6972b20a42ac862d0902161a5c9c339170d2e462a9856a971f16ec2ce4b8d8dfa1b1a5c5c7a70fe12e262e086450cf12e1e1df8438970b124438386c697070b1c1cb82dc97030b1418982e096ff115434c4b7d8cfa1a5a5bdc85716f3154c4014b6d8a662db25bbc7bd0a66022a5bac25f0e892dce0fb87090d8d2dc63d4808a96df1e7c3a24b6d8542022a5b5c50d04e601ba5b4c50d0bf52d9e0f386b296cb1eb443e4b638e921a525b0c1e903d62c7658e800496bf04ec1c04b5d81560b825adc381031617da5acc14b0bed2d5e1f5838096ab1154372869496a7037417b4b5183ce0bd25a7c0dd0b112d363d0887e969711545a4c5a50acd2cce00281c116652d1e30d806e968b0ffc1c34b4387722cb25a0c73f0e8a09fc286806e967f17242ce48c7853a06c245ec8c7114f016c45388bc967b1e2435948a19142001259dc4f70e852ce60588b3781722cd60028b3380b6228448488ba96631b8c34b4b2f84e60dfa596c76f0eda01ba595c4f51653194c2f94b2787560e02592c4910b312c8e41486b09643121c58fc4f1088d2c7603b88a51216231a58dc8c700ed2c661668802962f110c39e4b1581e61672589c1fd0d8d2c461948a4c961f2934586c33314252c2e55686d715612c2652785ab14a52c1e5828a4d065228ba582c317063a28ca581cb0315ba2b9c3678af496072c0c56b86d715b52c0e36886e315c92c060a6800700dd) (ReplayFast.packedGroup 6 0x26ec18b82c519ce26bc40d8c970b62271c44789e319d21c0c38789db13ae33ae33e880299d3026c04c809500fa01ec26d87f30fe212443b187c8992f206c04d8099012e20f4366888f13c61fcc43687710872275c1ac8c9699cb17fc67289af19cf16d46354ce5812e0254671c0f3068604aa670c81119b5337e2da883c970f026404b830f063a2e1c4e14cdd815615b25c9c099012e2e4a66dc05f00c2017431d8628999b33344e14c639052318a66cc551198931be4ed8b4f90521544631405f9396273c32e805f169e31bc4f389c30b4e3364666c891112e27bc66689ea99b3025c04a830f066a04ac4d74ccd903e026c04c883d0d9a226c4f18cc78fe21fcc3d3877113b61b444eb4c6f9396273c5a789e70b4e207c02f85ff00c2017466389af19b218fc63a8629107a31bc366809b0132025c1df8439086a0d3443d89b30fe2333266cc07d00f227bc32d861119af22244f54c758132025c187832318e9331e2d38097012a331a5a7c9cf1396025402f8097169e04ac4d785a90bfe202c637cc6f136d33564b389ba99930eac2084b4f80be273c4e585ff012e0254187880b136e33244d7812506be0d7405589b3169e270a669c1bf05c133264058ccb136d2d3e402880713d6275c1cf81bf05c9259e4168b4e80bf034c4e589cf0aa218ac66489cb0bfe18ac66989b7139e017c66589ae80bf26dc04b809500ba248c02f80eb0696033c096405f81a6273c04b809500f2259c4dd8101105a0b1400980a3014e04b4187835f06ba26cc4e1807b00be0be417b81e707a60f641ea89db13de26fc43f83870f62098a669c0d3139e202c4f38cd18b4e333e2a8881f0b11331e6638124999b1bc44f14ccb8b5231ba664c9e7103e169c2c44cc7815632c2662c4550acd330e1c482dc99831d3434b4cbf8aa2159a65ec7870d6132ee33f8cb98e921a5a65bc78710f932d61a48308996711242b54cb18aa215a2657c17313b532b62a888029957080c3654ca984061b1a653c5ff0ad132962a98568994713ec2f94ca189f617f264fc7910d61327622a856a9937037464cc2cd05ed325e37589b2992b1e443594c93867210e2229c4530d2932461ea82f6991f079c35a4c8d8cfe1d3c22b869499170d344db4c898cfe1d24371869491cb001447288a59216229245ec8bd00ed321e06e82f8990b0b1417b4c7b8132025c194831718ea270a5ecc0b717b1316e40e883c8ae3168c2b88805102220344f389b713ae316c4e1832918f6276c641c81d0da220f2640c329058e0e2c16e4c7b900a279c40689d718f61b3437189e3171622444f74b8b813602645c54c7b902226dc40289e71902206c40f89ef139e20444db880513ce026c04b8c7b10ce191433b4c81865220f263ec1fd061931ee194809b013220f4448889b103a27bc4f189db0f4e1fba62dc571101a275c40889b7100a279c2d1809b013201f403d8c7b10d231c462d89ef103620f419689b3111e278c3f987ef0e0a1f2245dc8bb00b5316e63e83f318b60c5c4dd4c7d8132025c21b8881061e20f440f8645139d31c604d80990d9a1b8c6384c7b8ae220344eb880f139620444db880513ce026404b8c7b18fa10e263fc1bf16fd31f618785a318b627bc40d883d0dd21bac4e389b30b82175c1a089cf135e26ec2a880b7058a0b84348856a98b7026c04c83f31376208441e86cd0da21b8c62d4c7b8132025c21a4c7987e631de0fe8c4498e726bc637c55118d702dc2b44b558dd231522b8c9eb13be02642b889e7101220fc40385d5139630b45aa89d68ae327ac2b88c57911227ba2b8cc5718de204c4e585710136025c33b89eb0c7e274c3018c7298b7278c5c589da98af168c62b89cb0b72205c2e889cf136e26bc40f88a3865e20f2450c8a31141315e2b8809b012e19dc4ef89eb0b46315c4e786450b8227bc4e3881b18b5315e2d1881f18ae26bc2eb89c718b7316c4eb881518d626da631c47d0b0d315e40f8c688ae327ac2d185ff0ae2272c62b89e718c6271c2e085d7139e26bc40f8c7318d3026404b883d112e2224187832318d131d663389ba98e7277c4f5884b013602643668c6f102a26dc63287470e9631c63f989e298df1b3404c89d7185a31b637189e298c7277c425809b0132318c36686ef0dd2278c4eb87f3102a1d1c6364c6393be212c6318c5b13ae201c40a89e718db31944db4c6b8132025c41e830f06520c5c4448c69938626ec4f78c6787e610da632c099012e225c4e1886511120e241cb89ef086a0fb44df4c6393be026c04c87470e96278c3f985a313be20fc4f38c5b13ae1be440a871113b626dc4d98c61903a317e196883c98bb02dc16f4c5b8cfe31663a68c5498af15c44e589df0132201441f880713d6275c61685d516ab1d3433f89e316aa271a62ac4550d29314e123824b0bc61784098813509c6137c59a4c518ff602dc0df832b05c1313e3a68694879b110c284846e87970f3403483ca989b19f433f8ae70f3e2bba60bc54b182d312e1a08c4983fa09025d4c3c31751311e3d582010d8531161a083049887067c3138674988321f444083f716d9245e24c8916987f146403786270f052ede0cc866f176d30f628a84689877125c61d86c10b421eac3d480fb011530ee00b84970d821b1c3d582069873170c55d4c378baa170c54a4c358a2a11ba619c7ab0fe1)) (q (ReplayFast.packedGroup 6 0x7f45568da7156636743668807108e2aac3698db78baa2a4a6cec3411812369c55989cb130e0c140fa893f1b6e201c6ce8ab10e360aec42384310232202c1d681db0baa01341214d9d8682302418281df03fa2ab44e5898703f236ac6ce8ab69b6f0d0460489cb130e0c140fc8dab156e10dc21982bb15620ec46dac88b156936ce4038aaa9b3b36745554db18e3e171c4234daf8b4616b45498dad8e3e211a6d3c341060a07e460489871396369c55b8dab90fe220429a8189011536a62ac8aa89b4f0d046d04da58ffa162a6d1c54d0fe13686447888915622ad415d83b10861367e0ef80d306152fb61c3837f02be2d023bec77517d91dee3bd806d0ef9367633e88230f1a1aca6cdc1fd0609366616683dd06e1365e6cb8827105a2b1a6cbca53104a298a6cac81f1042294a6c9caeb104a2af26c8c2030619102e03580690efd102620580850811363e06e85ad0b15363624d85250a661fb26c5c3fb16d9362614d82629b0f1894313806e9b0b01ac03683c89b070fc407783069b0320ac6bfc685100535f633e8c549af71a143594d79859a35de1ea82f49aeb0b346b9c82b16a135c622a8d6f808212c26b6cc55153535ae41586b098d7154c6354bfb80762fea6b4c7af1acf0ffc43f4d659056200a6b1c2b10f5e1fc26b0c4051101357e16382c51495357632c88809ab71b4c34a4d59830e16826abc5591005355633e867f15c5354e0df86969aa321646a64d4f9a9a29da462c90911893536163880291ab11f436986b09197110c27d40e380ee038c465890511a9352e16382dc9a930ff41864d479052161a6a2c2c516a5350e224869498e7017402f85ff101626dc40489cb0136025c33c85a30bb231ca6a0c551169534fe18a82f69a7b11542554d2d837e2e0202ec05f0136025c33c805d13ce170c4e74cd78cfa1b5467e405d939e01744f78cfb19ad31a62dd8b2480bb017430889eb1a5a278c02f809b012e19e443e85a30b8217143d389c7135e276c40e86dd18d134ee00a80a7194134e600a849701fa168269bc7b110f934d633e8d338eae3152696ccfb112a27aa690c359085d33ee308805c999f029c1c04c318ab233aa5c5c6cf1046304a02ec05d00be21b604d80970cf101860fb86c280bb274c02f805d00c217fc2d1886d139e30c42dc85c10b8a279c4e58629138e26bc2a98b93199e275c67d8d2d171634843d38c5b13b534862ff85a30b72272c2e089c70b8a26bc02f85531726333c4eb8d2d1716278c41e889b1a42270a696c9ef1a5a34c644789e29a5b206c5c9809b01321dc469787f29a1b206c41e4cfb93ce271c68686cd0dde33ec4f14d0d935e279c5c9805f107a206c43e89ee999f168c662486d90da279c030805d0b9e20143144ccd86360bda4dfc2c705bd21b64e9805f00ba0184436862f13de34b44df8628995f1c3c3f94b878cfe1a5a4dfc87d103e168c4df85d7138e2e2c666830f18f626dc5c389bb1a1a270c44d8caf13c533364e38b8b199d23264648076937f168c4d78b93199a2e4c40f89bf110134b64e9886d0c5e27bc2d1809b0132173431089c713d634b444a89e3199e30be3668c2e999f207c41e4caf8f0e1e9c68f8cae937f0f4c1f983ed1376326c4df4c6f88fa162a436c9d3199e27bc4298c6f103e168c44788911112278c4e189eb10da34be366883c90db026c04c80970fe633ec43687871a5710d4692c3d310f131be66789ef0b46026c04c8097061e335c31089cb172626bc2eb89c7111e22444f189c3087221b41df87f3136e0cb44d9870518dd2e4e19a8323065e270c4dd8b93136d333e04d809900ba01846928d2b0d9a333c4f58629112a17344f189c7185f1fc436e8c2e999f1b342d18099012a18845c58cc71396271c4f185d711361b5c37889af1386276c4d98c4b137603746674d2593a615642d1805f061e31ec4db8d2d170e26ec686887d13860cd444d89af13c6175c69289c69a5b017403089eb0c52225c2e889c318ea26ba695c81f1a53168c41e4d278f4e22161f988849a4b1e9c691cc6313b534864108c1b1375331e04d80990d9a331a68ec5590b112e2e36686dd0dde276c5c589e29a2f00540a58ca09a2706cc34b4d118132025c1f98d0f868a10da32ec84f08cf0e5c432405f9a1e27ac68b8d11139e017c2ff8d1313ce225c44a89c313c6183432e89d3109a119c68e4c65835e098a233c30f103e026c04c8467136e31943a387f30fde1b343d0883d13be16ac3a689c70e1e275a233c30f103e0d3c1a689af136616bc41e86f508ce271a68fc7a70f42276c34289de9a3b213404d8099012e10dc21c887b07121fbc3a388649a37212c4324d19837e087268bcd1100be01f403c860d0cb5344602f864513de343c4f588891a213456020821c88cf026c04a86cd0dd6137423389d69a27202402f4d119012279a687c62100bd343604c809718cd342e3c48d098d0a1ac2683c2c505b934160f382189a0711cc65e4d018f0e21fa67fc0f31779325e0df8b7c80bf017c3228c9699fb06fc34c4cfb813602643f84cf98e021fc267bc7470d29336e05b82e0992f336c64b8cf5900a279a679c0b719e316cc22a856e99df0b144014ced88aa33a62d9856699cf06fc16e4ce588aa1a72670c1bf0d39325e2ff89cb19b627bc02f863b13a6154c4298ce1136e197444889c319ca) (ReplayFast.packedGroup 6 0x164578004915b22b400248a991520012629c85918a538ae33f8b7a9b4b20a46d24d7d8da635f261dc01118751486414852096c300cc5b04d8d807a363269ac6d91a6938a61978cde9a73004469c4c41807a31026c7c82d1b1d30b604c8c2c97d71a145f54de586be37926c5c03d1b15375e1af8dd69c4f0d0c6c14c978daa325a63dc30f18f52dde01e8b7681cb00c407242a981220aa20c8c08f0321070e01081c283df00cc0f741ed806607b20f8c03303e1120e01a8482890b00d42424045803a0112021c01d008514ee049853a808f00740234ddd84de37725f8c03d17e130f60158c3c986b00ac61a44a3807a128a24dc03d0935127e01e849e894300f4250449d807a1272236c02b08d9013e01b804e8a9f026c2a740c9804e0322066c0270199032e01380ca819f009c06742bf81320afa15ec09905790b0e04c82c28347025c0d1404b806e012a026c03700992db601e8b6c81fb00e407e40ff807203fa105c03b0415081e01d8206820300e40804469805611a2068c02701a10b0604c82c083bb00a40ee420d80760832104c03b041111be015846e88d700ac2354471805611c20edc02903b5075e01481d683b300a40ec41d5805207526efc0271bbd232e28488ca879b00ac1e64e258b861662711c06d07a1371e024812a982713d42f94ba78a7a135238ac715130e272c1f483eb0116371c60982bb174e1c143f885250d81388624c86ca9c3b068433d4e0b8cee19c40d085dc9b8f1c541f38a5107da2adc413898713960fa41f5808b07a62ab460982bb1b8e0c3c1ad835908460d3455989fd146e22241628ab50a8a0bdc06e8aa70c8619dc33c86270b46387441e4dc798260aec556871507da2adc4c389cb07d20fac045893f0a8a371c7058ab311122ad41d88bef08721fcc3f7886f03421c745b685350c2219ac4fe8a93155216642db8aa71c3f11f431785591a8d38764e5893f0d9a1b446d7877d1555382e1d7819f0871371e15d835b100e1c6c4238daf101617642ea804d0486090413e8dc69bfb13d439e4dc3833610e26dbc5350a4e1fc26d7c7eb0a521fca609c71507da2adc558888f11162acc4028ab4976f13d43d9873c96e3012426d4b0b89ea14da38ac71516160aec5588bb716e22aca5dbc6e3112a38745554b7196160aec55887150d9a0d6c423880715561b946db4b0b96161c545db8aab100e2acc5b88a930dde2ac45e88e1e96e31c543668bb71556201c5598b0b130e272c6098ab7111e22245b88ab098272c2c4c389cb10fe1eec3de8c12976f2c2c38a86cd130e272c5db8ab30dd21b8c5498ab117a2370c55b4bb796161c54366898713960d6c6fe8847086e2a4c3728bb715612c2e55687151b5e201c5598b0b1c16387e55b88891c3b203455a4e0b930e272c43f87af0f5a304e60988809b5f382c549871515561b44559835b1b6236ba705c7150dba1b4c7054e1b892217042694e198922168270bc5c10b313856024812c9c27077c23986c69c2307441214dfd86b636c46fe4daf9bca36bc5534e0f8e7217ea706c15b0865382e6d98ab29bfb2a9c4038de51b5d36ae23286aa9b4305e41c04d9d830a0e0238acd9d14a236ac5498715156620846fe8da1061e0d644fe8e098b6e20f2703c559154d38162a586769c071d943b3806e9c03095c1bf48c5893214da03bc8c500ed37f66ce8a510e2a2acc4108dab15262adc5fb8aa70b5637f46ffc30f107937f638a8ab31b562a4c55b8bf7154e16ac6ce8a511042261c4e58dfd156a225455882bb08620eac6df8a369bfb0ec42188433055e06640458dfb8c9222026fcc27304c537de32488829a1311f4684428d851a0a2c17a4df581660e9c16f4df38c5e37a62ac85869bab05ac33947159b5636745288987139624fc1ad87151bd22ac415d8431086e0e241d58a37034227f402683151ba937c633787f29bdb1fac28987f09bd3201455a8de91bda2a9c6d58a931b3a29444038aab10fe220429a89cb130e37c455687bd1827192c04547159b3a29446f68aa7105a36ac54987150e121c6c5558aad156211f46f88c13156d37c623e867d105a32f443f4ded86b637b4558871b1bdf170c4234ded900a2ad45fb8de991162ada6e1c88916e32ad41d884350a9a368c0cc8c3316e136ae6ce8a511b560c3c1ad8ab306b237a455882bb0e3a27f46e18ab7139624fc2a687f31bda222455a4ded87622fbc6f5c19f086937a66ce8a511b560c3c1ad8ab306b227f46e1888f156d370e4108dbb1b85229645280049bcf09741bf4dc581560b7a6dfc317107936ae6ce8a511b7e20b46d589fd1b8a2acc2d78dd3864620f26e2c71f0baa211a6ddc5af107936be6ce8a5113fa10c41d58a37062a10dc0c7838901ba1c7c6d78dd31ba936ae6f082af1b7637945598987139636ac6e24de58e3e378e2ed88469bc3068421b4ddf814a05740674ddd835a076a6edc1af06fd376623986c09baf01242ed812a9bab0b146e482429ba700fc0874dd1809213726d7c93f1b5e202c4fe8049048609040d581db04f609bc1bf4dcf83be0be26e6c82b03d21a243594dcb84be0dfa6e4c1b305b9371e0d581da9b7f36fc5598dc31b8b368455b4dc397ee2a9a6e0c64f110d36fe6d88aa69b7b06640a4818c9b7701240d085d7025536e60248c0a9b4f056c1c04da59b4a1ac26cec341060a))) (q (q (ReplayFast.packedGroup 6 0x23425a89c49f0718bc55d4f818a9619ea7bfc1a1068604b27bec44108d13dee15c84349ef3154c2f14f77814603227bac2b90fdd3dce0d08432855318ec1544f718dc628827b7c0b702193db64038a849ed7201c4c84f6983423abe1a18eae9ecf068433a4f65864e31727b1c55114353d86291854e9ebf12e4220846a9ebb1114295849a9eb719d433d85270a9d3d660df8cba9eaf201457b4f558e7e3d4e122836e9ea3191c3218ec69e9f02ac2b54f4d805e00cc68c899080bb025c04d805d0ced3d2e76e81bf13a93d260d08343086521b622884aa80bf21b404b809b00be19ea7a3c1a10b8a338a154cc430c223d0c15485f69e8b35fc57342a9833205340538bf2850b00d4018858a8443088410e828505513d0e3088efb8c7619d21cac2c7072a3bea7a0c4570eb2338279fc67f16c53cf60cc84349e7718042b34f39865a0c945464f3790262ac279ac0b70ad53cce2e08b249e63079c5f44f2f888614242354f2d88fa12aa795c8b7117d3ca62a98566890b11d42424f27872e3c961638f2386563172242c55b0b0d10fe21f84849e43171c5924f1f8a5613ea78ccf190be53c76577867f15b93c6e06982f6922b077c48a4f19830a17ea78bc2050d953c560ff83049e27057405280c89e231bf460043e187160dc21efc3e107be2c6a74ac75f131d26de1668e94826f26dc0068011001e242a050c175014204da787c67d0daa1a62786c00f12053c2e007896e9e1326b4069810e9e0f02ac1714f058eae2df2781c2b90fe53c063c88ae69dff20246d94efd81e604a20dacd4b037606d459a455d8aba02842c44efb81720b8a77cc5cb1d45155e2ab80b10ad13bde3af875d16693bd6520878b14853bce22a84b09de31c0c6004eef8d061a044524eed835e0982775c551158d3ba654883d514c53b9e6698ae09dcb03cc7704ee39dbe080c2d0864d1d8d3b862e484910b393b7e10184991d8d3b76046809104413b6e4068adc9daf21bc2fb83891dad3b662fb8ed7825e0dc276acadb0f162b621c9c1df192906ee1c981bb1a953b4e2e384dc8aab155434588029da3095439f4ecf8aa21622766c2c7072a3b2e05c82de9d9305fc21a4ec78022003401d4ec5808212d2761caf5037e1bc465d4ec1837e352a75fc80915693af615282209d7714b44654eb9861e0b7a75bc79f0d813ad64028ad09d6715542ab88a09d631bb45bf4eaf81e6049a756c0b713e115862b088a89d57203c5694ea993b2265445e4ea78dea2a62752c5bf1d4703cc2cd4ea183ca078458e4e9f8ee21fa274ec3431d3703cc1834e9983ce325274bc5510b0d3a561ee82f69d2714cc24d4e9186ba012a747c3e107be22f2746c0d3060d3a2e09a8b349d130cac6a54e878cfe200a4e9c9d30022003400788f49d0b19f433f8acb0f622b32741c80515fd3a064028ad29cff115c2b34e7d9cfa0ccc1948a109cfb285c1968a329cf739ec190832d145d39ee5088317142539e61c589aa9cef21544298a6c9ceb09443a04e738cae19640084e718a4e14c426d4e6f84be2fb2736c0dd0b1939ae7358a13066e27d2735c323064227c2734ca5b0e9a295a733c185029d399657086eb1459398e14d829f0361398610086ca9cbf097c701873e9cbb380c39e4e5b811214b43a2899f04c1396638186c09caf213c4258a729cab00f401c859c9ca714c42514e51909a212c5664c958d0a208c64a4e4f87ae0f745264e499c923936579874d15c1392e0c2814c9c932bcc7228ae0989f35546274e4792ca2414722c67f0d2938e671c8aed0e9a2b6a647cae1145a2bac531867d1056323a721c84f109229ea720c18901fd38fe23184d49c7b116c26a4e3b83120402378c6e70de22b72027c095009d38e63a5875715b138de50080dd14a938d607c83069c6721344278a6c9c6309b439f4e2f80d60532716c03d00761b2a2c2c58505f1377639e899f0f09265e0d6899697d706fc5c14be394ae0d2c50149ab858e269e1928ce6934713dc223499f8e7a09cc3a2499b9056264a4cbc26f03a9264e16683d506322d424c7c1bd16f9261e2d28b4e9307208c5f5401992ae00624bfc943130d25ee49f898292ef24dc4bf4973926225da4afc95f12f525be4ad897292d7258c4b7496592a625aa4a3c93b12c9242e496890a921324944844907929e241a482c94b1209240e4948902920324cc48048f5928e23d24c5c3e717c5022e491808a91e324844784037804a00da016c9190059246e0148ddc809f0094027404b804a012a026c025009901160468044808702340214047811a011a022c02f0089010e0178042808f00bc023408b9236022a008c0110115003e007808a801b00340454019933e00624c3c98b0031260e4c3801892ff25fc00c497792ee00624bdc9a7003125ce4d1801892df26ac00c496b933600624b2c9830031242e4b98018921325ac00c4907932e0062482c9930031240e4b78018920325ec00c48f5931e0062478c96500310206040801880ff01fc00c403d807a006201dc03b003100de01b8018805b00b400c40838106006201cc0390031016e47a805a800b23d400248eb91ea23c2456c901115922e648088b8915f241445748a9920e22a2471c9071205238648388e091a7241c46948b7920e22da461c90b11d5230648488e280b7230c02d48bf917e016a457c8c100b5) (ReplayFast.packedGroup 6 0x166a2dfc5bf129622bc81f45bf8012001c00588af12b6202c48585bf12c624c4832892506ba41a449d8ef7125241ae82d9008a00717648014ef788aa0b14490891900360c4c0df86ed16fe334c67086830d0202e40588ef6a0d30d740058009000e176c80490678e32211a832c9310012001c00588af12b6202c48585bf12c6222c4ab8d2d12520d6c82dc71b203934b605b8d2c915f16fc4b1800b0012001c457892d1022416a814c2070d9522be49885bf12c6002c0048007115e40a482dc88912bd41663cb8076a053002c00480071206416c18b88270016002400386eb111240a44af502d8a561b2a814c88f12ae20f4407893f0b6a24940d0902c915f16fc4b18889115d036641383e501b20bda80dc02b004a15342e084dc91e71c4435548af92620c5c162901b0b7e258c413800b0012001c4af83b120b224244478957101e24fc4578611016e16d40058009000e21bc406894b0d2215444bf883d005600940058009000e1b3437486d12052251a457c93f016e16d40058009000e23d42a9880d12961a462b582e10d2220f21d4c3a9115e23ca831c6e320b541661ac9058a0b720344a55059a0360ec40138025000e06847cc8433024617141f58100a03724c42df8963104e009c012800b0012001c49982cd07ba406c4af905912de2044485905b062e24940d0906312520d6478d8122a0c7001c004800b12be20344a5905b124a258c4b7881112160c5c82f81a1104e1bac831883d205b00ac01380250016002400385a30b4e16c4092902d12fd418e0058009000e25bc4b19061911e0062816c9470a9a40b426a505f800e002c004905d901e25ea82dc00b0012001c4b7895f12c60c8c00480070016204448583dd059a209c406880f129624fc2da80b7111e255c17a82e103be009401481bf12520aec697823ca0b3001c004800b2036415e402895ea0a70f741668fdca0070d747cc49438016002400385c30bb217544a190031211406e49985bf1262406c49690531016256a829c5bf1112258a80dc96300160024003901b20a322244b7501ba0a2258c1ee82cd104e002c004800720a6170c2ec901b1285414e82882cd20a6002c004800706b6240c828880717d6252a829c397108e3fac8295055901225ea829c9630016002400390089f33009c0128f98a0a3009c012830f062a0c5c492895b209f17647cc45bfa09e16fc1fa83f70c92022a2dfc5bf10fd413e2df887ca09b108c33a4d5d87ee3572823c149208e17f22dfd0450b7d412e18b88211079412632a85f2a08f1cec1c3504587ee40e632588809eb31b9c7ac4fa9816e3e9a4a9c3f7110116fe49885bf0f5e0a6c1fa87bd0f72254c81c90471f524112823c00b0012001c425885912be410c48050459262002c00480071b02241a81cc00b000e0024440903912f62024407904512dd40e60058009000e154c2a89038a08b002c0048007003222544af504387da41061d8837ea07f201c4ad4fa98016002400382cd1f520fb448045bf811614d42df88809f53002c0048007059a0b14480892d16030eac1bf45bf81161edc03380650f76002c0048953000e241c29785330a6a24c4491806307da24cc58082cd10b23604491800b0012001c2fe88f50ab2154c4bf897b1f5216842df80fca07b0a5415f45058a06141465f503b8b92166a81cc97f0c9e23d281bc1fb055e0a8a7b0c1a10cea19dc2eb8f60a06b18fc440503383f20fbc185503184ba1cfa817c6eb10792e1e3758b86a05b165c33c502b8f3e3bc2814c94f1de212443eb84d6970f06fc5c3501d804a00a480e50278a9a1372812c64916c9408e43f88810f5e1eb4810c64b0115407e77e897ea03b0aec121501b96a6242280cc7af0f5a022a80bc31f1ae9405636086c70f56081a809c82b05e9404634086831141403e1c482dea01b079c41586b2a017002c00480070e021c6c4838cd712053bf601380251df940264458018a00f0e7c16f5005873e339a801c93b200311547e34feb8e1a3fac4a54fff8cfa1a527edc47d0d0a3f6a7fec5511ff716a44b34ff98e0e126a7fbc47d1ad53fd61f688809fe71b4c7f8c67d164711f45914fef830617f27f6c75700313fae0058009000e1c6c67389029fd3155c0e081b901723f9e22b844f16693f9629685fa9fc703bc0914fe199ce252a7efc31b1fbb20b45a94fdb8f122c8a7ecc1c1170d3f5e3b5876900dd3f5603580690f053f4e414858a9f9720a47e54fd18e3213727e7c47d1b1d3f3623f848116390f1e1e283c700dd3f2e23e8fc98dc21ad27e3c5510b523cd27e2c54d09b53f0e22084a29f83153433d4fbf873e0b727dec16107093eee1c08271070d3ee61c08385053237e27dbc1bf1f653ed63738e449f671a5c7d8c7ff05b93ebe0bf81a29f5b0ff41bf4fab8bee17f40b6850b00dd2cce0dc8b329f5331042cc4fa7872e0b7a7d2c6570f76221a2adc18101f90a2617b828905f111d62ad84750b153e8e0fe8349047d3e861cf832705ca0b7405980ad0ffe0b2434b86990eba1d7c2268b349f3f1c5c02484d8967b1a1459e4f9d801e004401c4f9b9e463e527ccc1a102593e5e0b683ce9f2b204c5594f9388d21aaa760c32d1d813e463cf86c2977715145dd4f8f8b6e16b45614f8d837e11547874c298b6630a27c5c1bf1d613e262138c169f0f034c7674f858126)) (q (ReplayFast.packedGroup 6 0xd0482d901d12de1b344a78d2707e6258c4448efd12bd349e004800b000e399c4bb8067115e24a41a08d27004a00a415d823903f2416c4b7900b12be22244b1901920c9402e004800b000e399c4bb8067115e24a41a0802520b625bc4a7901d0d9a3d1c48485bf1dfb2044451890a9a4f019c1f88d0d81f60c1a457c00b000e0024733820f115e25bc6938d0d12c5349e004800b000e399c4bb80670c8a0fcc693907d2032220a686c00b000e0024012806712ee3d1c4848337212a252c37585bf1a19349e004800b000e399c4bb80670c8a349a457c00b000e002401280671cce25dc7a389090b8622bc1a2880b108e242c195900a9ccf019c84a894b001600240038e6712be225c446895b12c620242e188af127e202c49d890b073e407c481832519ce3bf416380b7120224941a5892ca03f019c1a48f998e36211a77ed09519a6252a733cefd1cce258a77ecbf7204a422a2dfc0670016002400385a3210e24947cc896f203e25fc77e8343126e225c44d889112be255c4b185bf20bd407e0058009000e3e644b785a712f6417c4af8897215625da7ccd087124a168c033800b0012001c1a58809108e201449f895f203e251c7cc8719126e424644c8018a10f168c033800b0012001c08190c7127e16a42d985b512fe251c4ad90bd115e00648438977100a257c4459090a10f002c00480070032104c44989630c8a2fdc43e90870f6e422a863d0c7000e0024005880f12be019c2d78897111225fc864d09112ed407e2d180670016002400385b30b4a407c49250ab80ce002c0048007101225bc2d78925068642aa863c80912b540c63da9030a18b1ec443f50c3830203fa860c7d70ced42fe3828c0699a71bb466950bd8e0e00ac01284910b8e136285dc49d0b4135c636a847d1ae142e62a68fd0a0fb019c004808501f641f285bc0fb061942d61d380b305c942ce38e901ca0d7002c004800720d542c60cc8436a15717447cc50a18ab242aa805c93b0016001c00490031212202c4858809127e02dc84a894b08aa1b34805801919a624a485089071a6a415a669c1bf19a61ffc5bf50af889a1a0434c508ba116019a856c1df047d42ae3178588a15315143f448b39166010a496c06707fa21fc1828881053e24b2853c3fd10fd429623e8fd2a14718ac44050a180ce00940148fa38e123e8a4a7c067103a206c4a7896307e6366a84fc5510b1542560058009000e2034403895f12de425484ec8950031426e2f985350e79426624c8657212f1b2c18185a0a12b002c0048007100e25bc406895f00ce225c444897712c6424e1f99022a123015c4b1508f868603cc604508d81e617145f9508b88061014045508980ce002c00480071136223c4bb896318360fcc496864b0c8a21fc14f8305061a0d0c07f508780ce018c43e888105421f0c2028529034619e2842c29d0411420e2d98f6ea1030d0c0d0842ea0ff077c186507d84120c3283dc1990ce541e61f9887e835306a40d382dca0ef1ba441e451d8a3a14ea837c44b166941a64089068a0cb24b444150218aa23f3a651c5ff0ce124b632490208b7f002c00480070b6a169c492897f20ca1914837406780ce24b42df89370016002400388111016328c4af50758aa6180c2b448ef858a0c4447750738e0a1b0a80dc2c519230c4464848f584ba0e1a1b1c8571005019e03389250b7e24dc0058009000e0d8c4bf88f512be406c4b1864520ca22644ab906fa03221f2832c5c5004e00940cb80f10249406e2df8937000e002400588f5111a257a47ac8f512c616fc73389369fc317142cd4f1b91ce07ba733c891126320144ad49238542103a47ac067124a001c005800906c625fc2e2864510fa220473382a1100a25bc47a8923022e03c48328678924717144918027004a04942cf819716d923d6498882100ce2494003800b00120d8c4bf85c5058a16fc49b8311004e009478d812886c70d8c40288f49ccf16fc49b893100c6002c004800707a60f54440887f12021924325863f1ccd2d1612e8b4491eb002c004800712be16fc49b839f06c6002c004800700ce24942be85d911ea0d7c4818931058a0c444038fe086c7406c49f8931105a15f403389250b7e24dc188800b0012001c4b785a706c6175c837896320e620f21cec39d1d9541ce49d800b0d9a1b74377894f12ae1e9c360849b20e3192443e506f80160024003896f0b7e224449b50638c6e11e42c3436380160024003896f0b7e24dc1b1894b204f2034834436385ae16fc03389250afa23d41b1901b127e002c004800712de169c498882d126e0c443478819107a002c004800720c61ba44ab89470056009438e9026a03716fc49b800b0012001c2b1905f12be2024651c89712dd23d60138025000e04a4096817b0201019e003800b001216fc49b89310622406c4b782c510420b5c49b806500c6002c00480071136224444b895712c6257c03383c9204a35a404584012071019e0058009000e019c47a880f101a24fc4a580b70b6a154c34840678c7e1844005806710de21f43b187ad194541b61e88380a0d3225c4af50658a52022a733ce670116415614d8386a07f0e7c62e501b901224fc2df8937000e0024005880512be0e7c49882c506223172457c719203516fe0058009000e22bc4ad90570012001c00588af12b616fc82a4ef78b86) (q (ReplayFast.packedGroup 6 0x27bc44589e318ae348c04c809b0fe21e7c2b84c718c5615442d48cd50aa216a468889c31132278c691809b01321e9c67c4c5796a626bc2d485d50e1a1c6c38089c713ae26cc6b889da97270c6c162807c96d7036c31c858896a7273c5a9901913cd2d4e03c89eb00ba315a03ec3d916a501ee27b85f280f301e44f7880513ce2e4c02f85710ec634c203cc80513ce017c2d1807b00f201f402e881f101a20444eb813716d631ea589c6ff16252e4e67a8c7113de026404d888f13c61fcc36687ef13de206c04d809719f619dc315805f0b46203c2b889cb0f3e276c83e863b139e154481789c7107a175c5c989aea0fb27bc40d809b012e33ec33b805f00f201f432d85c50b8226bc4e38b931ccd31c602f85a300f601e403e805d101a204440f89d7026e31c463dcc7b107941ae36586c104561ca2832c30d04560c1a82fc14b0709416e03d807900fa180c31f89d2a05f16ac63150238e8e35f280fc7570d293b1e3728ec6a03b052c2fd50198b86017a02ec9cf0c8a0172805c81d20071b7441e4feb9bb6081a7f4c12d0256028c0804fe589b63f0c26e4fdb85761faa7ebc3c31241161641688010b093eae5258a7b1d3229ca7cec309210a0c1a7a8c01501953d2612f8742876b0ecc1da806e918f1cd413e88c712853b8e1508411010e1f1276fc5ad18c53b1e3a48c548ac314640b6806e8abf157c2b04e6f82b6053a364c54d0e0626ec24885c11c363b1c76f8e6f1dc611bc1e685170d923bf470186470ce605ec2cf4efd8f52190c29b46c98f561b2414887ec9dc72e3c63481890c86380c3d58ef09dbf3b1c4dd8703092217042a68e1b1cde145461a8623171e31a403781890c86380c1568c329d8f26ec38184910b82153473784db1e22245c36387ab1c06191c2cf80f101ee012c0fb80369cdf005c36085990d8e1eac5a34e678b6220f272fc54d0b9a19c272ec7051cab07ec36144538eba114a6aecc051c5a35747014e2d8f7a0fd443f4e039376003c006801112e5361e15d87f29aef35d4547889115fd35d644488971521349e5478a791aee2982663c02300421a72636c6c30d82122c101803c98c33f942fb4909935e003c008800d121130fe162882d19d52fbe162831105e92fb60b480c897532af46ba8a6a96d7331c6364007800e3eaa1e3c007078d2d1e0038f509687001c7ce4b41800e3f5a59ac0071dbd2cce0038ec6965b001c771498f800e397a4b1c0071cdd0206003808092b7001c72e407f800e01fa01cc0070071020e00380828077001c01d4957800e395201ec0070079253e0038e2c8efb001c3be494b800e361a4a1c00717d924fe0038e029277001c61f4937800e2fba499c007175124c60038b469253001c5b5406f800e01ba492c007168124860038b2c9233001c5a148af9fd232c2451c47d171516fe36c8fda836f057c0a6408b84de0982033c1630869018e22b844f166500ae2a6870309ad009e5be898f004d00a60de8027836e2cd2012c007007600e416282c712e63524480401b83720b24170400b87e600261a0830a800f001c004800b00ce009c014896300c625bc844889112ae25dc00d83412165006e00480070016006c031896f1022242c84a894b004a241c36885bf18c2240a012c01b1262019c457802912c62094013801b0b7e42544a5802b004a002c0048007211222444ab89770a9a1c0c40884d709ba242c24785cd0bae24fc4848551065e02dc45187ab0d7e022c1f8830d0d220604163898b1201228e00480070016006c0148963112225dc408890b004e0094015908912ae153426e85d712120cbc84a894b115e20942df8da3057640bc4814029803624c4033800b0012001c844802912ae424c4bb4027927642544a5800b0012001c031896f0dd222bc40f85bf1bfe009a014d0890052255a013c00b0012001c031896f2112255c0138937005322444b190252116408a013c00b0012001c031896f212a252c37488af103e006c2df88111216009c4518908804f0024003800b00362044485806312de42244ab8027004a068409180291232240a014c067004a00a415d8239060610da48cd0951296002c004800700c625bc37488af103e16fc62f4063900a006e0058009000e257c0318937112e256c00d85cf0baa24fc499893a803742544a58009000e002c4af8063126e225c4ad8067124a0cfc4858349120606fc1a589091242246400d892912761bb47d0493380160024003806712be018c49b889712b624941a48903067e242c1a58909061e42544a5892d816e334a494c0070012002c4af8063126e225c4ad889912ae00ac01290b8924b001c004800b12be018c49b889712b622644ab880b121624b41938325124a24a42ec901e925b0024003800b12be018c49b889712b6202c485888d12c624b449982c7073e202449f889912ae42544a58feb1286211a031c0070012002c4af90951296019c03189631112222c4ad895710120d148359003127e202c481890912160cac05b8cd3128e01962ea906680c7019c0058009000e019400c908912b60d14405806280cb424c033406380ce0fcc457857d00ca018c0038307125a0f3c2198f4902f603fa457c00b0012001c4bf80670016002400388af003242244ad880512be226444590c8915f16fc0338025001600240038e6712ee3d1c48488af1252) (ReplayFast.packedGroup 6 0x3512782c6cf1e093f663a88fd8993f208c64f47c180ba057403747bf8f7e02243e040298dca34ca010c0210051018e01080629f9b00d47e64fa7858e3e9a750c0331d4101f6412807c9ae316a46b84ea9858e3ea24a6c94d1d512dae4128b6a919b209c4664d45905a351281fc327207d418e41290629e831b9c7a04e5b8a6a396a736c82d1cd9327e3428c9e9d2b1b5474a4ec78cfe3b1a72ec7ab1cb9435e2d38cb0a1ab20948504d9990aa3662869c7b10d9540ce1a090329ddb0a5c77640998a560262045c1ad0115156e053855aa1a3269c8598535110142ce43f89a7966620a441689a714b210142018f8b216641c2866c899150d432626c852509b942ce20284031f160fcc54387ad11322b927c5c05d001e00340088906934f2ccc4168f8b134e1eec3de87a71c06297482288991499269e405882d1f1628bc4038a57166641c44d39089831621f24d3c7fb218e2fec1fa86c3149a1c241cf89a714253e2e599840507e6100c1fe8f8b219a42cc86390c91016422444c8a42a19b017420184050f7642f40068bfb10822d0c1845089900e431c86490cd2112433e44c8adaa19b202477f8a1b14d2432e1928beaa19321f438085310d81422686490890fee1b343808707144e34cc50c50c9873e1fec4d350b39d86333a844d0890d813b0e3dd9070999f0174007800d002225da599c829105a207c8498ccf1d86201c402880b15be2ba45238b3307e643245474b3380ba20144058a4710122ad44038adf060e0c146cd8205040628ac43f87bb166603bc85950c98ff610141fe8a7907163e2c4d38a2a978f2f1c86350bd80ba1eec5bb8bfb0d8d3e2e02e81fd0e124332761c05d199e207c416909310522b9c57d880d10222b745228f8b154242f45468ec3080a0ff453b90c9219628a438590cd980e2ddc36350cb9cf22b72864c81f07fa29dc54688291cf2422a761c81f105a424c667882915f60c14761908aa187029c86150bd80ba38b41f98c1b060e0c1443f818921913e2e40f8afb102229144078ab3101a2b743fb8f8b2179432610187bb166542f602e881f15f6203c559880d15ba11544088a4510522b9c667882d212628a48458d9b061210142018fc7141603ac5a187bb21571b2c844c53110f9333e40f882d212620a42be90bd15f62034407881115ba2acc52290ab154243241c490cb1452422c8448341151a0e2c53b83fd07020c340c08ccf01fd432e4068add101e2acc5508811148a1fdc7c550ab903e2044522880d15ba42ac8658343151a3b0c1fe8e7914ed3b0e40f880d102229144148ae715ba21fc86287a71d862bba865c811148a203c559880d15ba314450550ab80ba207c4148ae71452422c38586c70d862ddc20290aaa1930c3c40f857d0ff611546738fc72112282a863c05d001a0044007894ea17b207c4169093100e2024402833f06920d2c56f8ab5148e28ac859cc51141942ae02e888110fe2ddc35f909583120c32849ca61100a297a845ca2903fa2b9a844c34b068e287440f8a2897f701745fd5087801e2cca842c9fd101e283283ec1b308921aaa82dc2cd05f1406619c83f306093f0e1ee8be89b4b0e7c683c3111a0d34c60f38bee9a47079c3428fca9a3f0ff41824d1181e60cf41844cfb802a053267cc5c909b933d605b831505bd33660d98b8299ab0b1c6bf4cbb87b22fba2c2c58512cd32660d681d6991703cc60a4c7b81560bba63ac25f0e7d31ce0fe80f3061130be0fa8304985b004c0674b5387aa32624f7c3530ba6031c70a49eb87da21fa4f3c01708dd278e06e89df858a0be24edc0170935275e1f98c44939f1b8c65d49458f4e25124e5c0150191271e7e88fc309b5270e33e86b2937707740d849b38eb622ea4d7c8270cfa1b545b3409b848609040d581da8133111424e4095873e0b1416f407988fa369202fc0130299017602e89cb00f227ac02f85a30b9e17442dc85cd13ce26bc4e789c71112225c40f889513de270c4f18c75107a026c04c8c2e80bb01e44f5809500ba27bc444805f0bb2279a228c60908a2159a2b8c31d05f5025e05580d30249017604a807913d6017c2ec89e700ba22544f1405d812e017404a805f0bae271c2d185711366276c37c8cd913ad26ce2b8809500be175c4e385d913ce01742d1809b01322d4c3f787471afa26cc4eb86850ec2277a04bc07913d6026c04b85ff20b619da4d9c09901361fbc3a3847d0d9a207c2a88d7d13ae1c444d98c630d6a316c31581e70666220c4dd83f313852d4e04a805f0bae271c02e847d0ae21b342ec89e7103e1e1c68f86b08ae3017404a805f0bb2279c40f85d7138e026c04c87f10f0e1e9c68f89db08fa1b7435840958ac601e44f5809916a615f402f857113ce177444a888913c627bc04a89db0e061e9c6d14095935e01e44f5857113ce22244f78897138631d45a9881f0b5234bc4d7807913d615c44f3888913de225c4e18c75112a278c2b1805f16a615f42ee881f0aa216a404d8099012a368c3f987a1185a31cc60d89bb01ba162c62d84730dbe1abc26b89b305f21a9c1628c8b048531ce03c89eb0ae2279c44a89e3111227bc04c856300be2d4c2be85dd112e270c6d187a113be212c04d87f30e8e025c82d887b18e310d462bc38910c915c602f8b530aa226bc2d4807913d6026c04b8c730baa19dc4e3862b18e2))))) (q (q (q (ReplayFast.packedGroup 6 0x45348598a490c7e1ebc3dc8a3b148638e47288603113228cc8a38c570861451e2a8834506ba28bc7fd89f2a16701742ea888d111628cc52187190a9a419c1ae835b0096271a5efc05d0baa192c0bf8bdf149222344458a3314863f0438c854d20ce0d748a34e9180ba202c5c28a350baa19bc4028a47101228dc8598a3f22ae192c5ef9151149211cc446888b1466290c38c854d20ce3a4426d51579016201452391551492192443f813705260fd4519889914861c646d1515580ba1754446888b1466290c38c90671b460d741ad82b3009639c409b51518baa15443258a49111a222c5198a4320ce0d141ae8a2f13e616a406e8fd2a16701742ea880b100a291c404880722aa1c1c298848b0d86211c859864b02fe2f7c524888d111628cc521835d1f8215340258c351fa142ce4058805148e04dc5fd829110fe29244458da314852e16337862b1012202c51b8551100a291c4038a3d0b4a45444c38a3f21662e148aac80b100a291c36086cb0e02290c4458a490c92192c5fd887ea167202c41290b31491454622a85a50c5615448a88c63147d454629a914d026e190451d914f8c0632fa8a6c7ab0f7a44ee5218ec5911629225efc64b031605fc524888d111628cc521835b17c119be02e880b100a291c4048a37100e28f489d8a49111a222c5198a43229228d47629141147e1c043618bdf0dda28447ed835b057607dc42387f10bb219bc0268439048609fc0ed4bdf9016201c51e8809146e2014523913b14922234519888b1486452451a9141147e3b1438086c108e611542d288250aa22f7a8a5c4f509ee126a5efc4b10956162c01f853901a61fc415d8a11008227cc2ec835d17bd45062d288250aa219f423e86d318c621cc3584ec5900e202c51e8809146e452451a85a5100a291c42488250f0e45048a8914b0a721f7c8a78807101628f44048a37229228d422a87ab026e066421b835d06b627cc50886ed1d89452e02e88251016201c51e8809146e452451a84550b4a453441f85d9108601348aa8199229619da8aaca3522a21e1c09b90eb0f560a541208a3f184e454e23e8c10a2a31e1c3d4914fa28a28fa8a6c4550b4a19c48a5c5ff197d452602e87190a9a1754833867106ba0d6c8a3c04b1fa2136c2208c34a283202c4038a3d0542450409b83f107d628bc51882cd1012202c51b8551100e28f48a38a410f3e33ac51f51479016201c7438a3ca2831e1c3d48529147e450451a914588fa450e3698c10a28317548338423884619e289ec719227944ee404880b146e15444028a47100e28f4440887d134e0a8489d8a43113228cc1fb83f307da04dc5178a310f761edc42782cd227f3554401513d8baa134a89dc2a1101620145238807147a22ac3d387ad1aaa290409b884b080210145189139963228ba89bca31059a28ba89ac50b09f544ce53781bf142944c60c38406a25f17f42f98161029944b62cc91290b3544ae053814ca253017444090f110f9449e36986cf153d44965218a37147e34d451a512380ba00345a1512181da033c09644bb8976130428d511f88da146a88ecd7d153d446e078859aa23307e4182511780ba09744a151158aa230fa889c67d195944465bc8ad2a21f0624875510d83be270a885c403220544261fb8401151e0e2c53c51078cae44163db887ca2071ee443f510185421f0a87dc657203712342cc48d580ba2014574880715be19f44058a4710122ad486890fb203621f415088d516da43f43db87ad0a522bc457b87490d9e325c34a8a2b0892115455185d50e3e134a87fca2b1bca2a8a6ebc3151fb9235680d887d0f0e0f4c40290dd158a202c523880715be20bc1fb8405030e05f42008a8f212629e46af831111aa3f7450648d58cfa375c46a8aa29baf375c73c8a2aa03720244028ab521ba2b142a8880715be27a44ae880b148e20bc3158649031643f414183f508060ffc547909314f20c4480d838b01ba038406f8a0d1cf2352c51581b91bca3f3455185a50b0d43ee4048805156a4374562855115d2201c56f867d1016291c868882f10fe2204324864b0c7e43ac56990fb21260b1487e87b906c62bc287ec05d001e0044006895ea1f701743158809100a2ad4562855115d2201c182830d0692210c420834b009628347208edf002a2a8c87cc4a321e7136426d850f08dd43768798bf6a1a3201486889a721ba43cc56250f78a6621f287ac89914fd437686890dd21e701742e186450b3621f42cc90f1830e2db2871c64510f9437602e90d1134e2af44158a53080a100c86e800f002200344bf50dda1a2269c55e882b14a60fcc54090710f5a226456050d19bf6434487190dca1df012412150ed80920902875c29f210d43a607d859aa1cb293481f89f4a1c720ac4048807101621fc4408bf71576294c5538a3921ca0a7c843818921c60c1a843c05d210d439e3a68757157e1e8456050e590162fdc51c8809154e20ac529880715760c14871c3490696287462889fea1c3314450450df80ba1964739800f001a380c01d80390619437686890db97ee2af2868c87f105a20a452c8809155a202c51f90d116661fec44090db15ca1ebc7c58189060e0d2c1a28a05207e2a1a86dc829166643444168a591102192c7c5829f060a0d1486650d98eae325a7dac7491f6901f618d807c989f1cac6274d45862a) (ReplayFast.packedGroup 6 0x34ce02e8bc10052291440d886f0c22252c51d82b9087234cc218866b0cda0f4c65e878716da166451c91778c5e21e25e0c05d101a28f40148a4500b228fc368881b10d224cc2a58bc10342107c215842913e61fbc3c3918b22ee28ba8c5c80f146e00a452285b5101a28f4368832318b52f0602e83b114622154499854b10d221ac4068a3d0052291402c8a3f0da2206c33b867b0b462f043f78535231646361878c5aa31710dc69982a1026d2f0602e89330a9621ac33d8677076228c4434880d147a00a451f867d101e28dc15982bb084e3b1451c85512272457409b85350a5a2e1428d84cb0e4d016602e880d147a00a4522881b00b21eac3d4813703322f0415c82bb0fb21f7c4a58a1110de19dc33d86eb084e45742d191899cf620f25e0c0590f561ea409b81991a662f0451a87030a9a1fcc4348867086a45860c586769a6701740cc8439086e21ac499818b1c092f064068a3d00522914374880f146e16c440d8dfe80b3203451e880f146e00a4522881b00b21c0c51a8bc10e8e1d8c520867f16a92f060148a451036203c51b80590e0628d42d8880d147a11545e08cbd0e0a013c3f7886f056610ac21386770cf634cc7628a390bba15447a781229d8b190c32381369a6718ac06985931d9e28e265ec05d10ce3dd44a54bc180ba1f842a5893310de17fc3088f291475016602e880d147a203c51b8029148a2e143a3893710ce067c02c8763147229042a885a70cfe2f042a68b5514692f0636084730cee18ac2c34059970a1d1c360880d147a203c51b8029148a245c7788497146a115437480591c8a29025c2c05d0fd61fa415c854b129624cc437405980ba1d8c39e87e90a0e13e449980588053202c4038809100a28f451b8a47005229046998ec5148622ac5248bc10e023adc239888d170a28cc51c85c3229232f44238a3506ba0d6c22a89f3142235be3768d6e81ef03dc03f515f830e02a265ec80b1d8a290c0148a4117821e7c7788a350e023adc24b89170d8634cc4048a370b4616cc2cd89f301da03c44ab8201026d2f064058bc122c1271e4e38c7180ba08cc0254bc180ba202c0148a411a663b1452188ab149228fc4118805148e21244048807147a223451985c32292166c2cc8cbd146a11cc04c8747127e457c8a1819f0f0e19e433a87450a8a1f940b68c7118462f0265ec80b146a28fc4038a3d0da600a45208d331d8a290c4558a49104619f42cc8473013232f439e4ec59a663b128c3cd7d146946161ee82cd05f9460e41f8670a303153c3385177a21a0c128b7c5a91d9d34ce4058029148220145238d3322ee1ee43d2913aa2db222c521515d8312062c183515784da0af2699c80b100a291c4038a3d1a661d5c521874722de00a4520873f22da29244468a3322ee0a3c8be87eb22a3210421b4d3390162014523916d149221248ae80291482202451b8807147a22344458a33148634cc8bb9157056628d48be8c710cde45428bfc6d318a931c6405880518e2291a8bec05d0cce067c49f87eea2f707e462251738aa2154c51c864f147545be0c5880b0052290439e873f0a5a2f0614c81368cdf1c048b24029a2da202c0148a3922de19ba014d17b22e645bc40580291486171c2cd8599091a04dc0bd8bc0a2f7202c4028a47100e28f43a6867f101228dc51a845522f6356c51f517b900e202c51e8809146e28d422a917322de29240148a43100a291c380888d170a28cc51c89170b8604dc2cd8599108e0664078847306b619e44f98a110a7216cc37684aaa2f307dc11f5173a2de202c52480291486201c51e91730f0e1eac51f882322f228d48a1847308fa389451c5179901600a4521916f149220145238807101245244468a32a2e7202c0148a4322de29244038a3d0e5645cc5c28a390b8616642399179147e1e448a18a350a9a19c438c805d0fe21fa4156893aa2f3202c0148a43100a291c4038a3d0e9a19fc4048a371cba3bc45088a3522eb11548ba516f901629248b7917790162e146998a390c8604da8b7d16f101620145238807147a1d344048a37010a455c51a9151100e202c51e8809146e11540148a43100a291c3a6867f1cba28448bac6ed0d2945ce4058823104e28fc517870122e30814361516f8a6a1e1c8ae862b101600a45218805148e201c51e874d109634cc09b829505360a843d58a3f10462234519886507120dfc2188a31068a28bc8b3c3dd10f145764058805148e20248b38a369a67202c5c28647147100a6395880b0f964574762853522da1efc3e28d33053e00a43638a3509224582762c80b1d8a43743378a389d8b202c4028ec5148d45b640590dd22c32e1451c515d90162014523916122ba292444c887f1466062c8b5c3f522d3192409b4029900e202c51e867f100a291c4048029146d34ce403880b147a19fc4028a47101234cc51b51678c062e1451d863b147134ce36687071a6628d28b2c18b0d861b048b1c53117f54586405915d10fa29228afc80b100a291c4048a370bfe180c2f98a3aa2bb202c402888b148d456e13d837ea2b311f43c88c10a2a335f451f514d80ba13dc2778143029601bc4638080a28f1e444d74ff99ff21b0a748c2010361315e29a864b0f7a04da5efc5350c961ebc09b4b859016201c4048805148e19bc5c28a3517be18ac2be8a371d2214d409b82950542)) (q (ReplayFast.packedGroup 6 0x2bac74d8d1101e608140fe8203244200ec05e8ee50152013c0c18123165a10340cd8150a443206c40e8aeb103e2b1c07984972441487e19e881d1036207c90f8ac715d63a6c68883fb040a2cd4911c0f3244317142ce521f867a0ff468f83071d3603bc55e921d840a421c3dd887ea437205457051998c82466290cc7a505621fb290bc3590342049a6dfc6d11b7d48562a888251005484e14882bea4230d6c2188433056a059c03750598dea20f2436c79920b11416282886ca41f0d0c604520d8e0a361a905c5d71a2203cc74d8e27123a2fea2f3c6030bcd48261de83bb00dd481e2fb85f3028613bc037520586960d2402545bd8b7a1662700c3b71c01480e40e882114b1480690089f9063a27d2900c335064629328ffca07066a2a227d7c67b1f5e19c28fec85910ae29b28fdc27104c945ce2019172a3f3188c49f4e938d863a4c36351f78096135212dc25b001d47d620f887b0ced47ce40e8d7ea3e31ef443f51ef875e0eb403751ed8dfa2f1a8f5c3b9076e01ba8f4c4df1179479e1f38304a3cb18bc81751e38f461e9400651e1a3c2288436f8ad6a3c31b443758a229faf2b7c3758a2a80bb01747eb48c780ba231a2b0c05d0ac1001e02e8006878f01741e34b4780ba2d1a5a1c05d16852d0602e8b40966b017459a4b2d80ba2cb24c7c05d131d258e02e896292b701744ad400f80ba003a006c05d0019004602e80109ce70174739477d80ba1df26c5c05d1b15252e02e894a928701744a1493f80ba24fa61dc05d187524ee02e893a926f017449b4c4180ba3102499c05d126524c602e893096ef01745bb492980ba24a2025c05d0095013602e804c96db01745b6406f80ba01ba492c05d1249248602e89209233017448c51dfa3ba2b7c4028adca3bb20344038afaa3b700a4522881515b9476602e837f0702095c0a1806ea3af1b440e08b7d04d60b728eac7030f52474e24786c4a3a30174843800d0022003c01e86c4a39f19f436886948c33017430c861500dd31be2d58c6e83e3207441081f0998319fc66051cd84f6076a8e5c3471d353c2e02e80111e15472643f90eb0619471e33a86790a22153a8e2c82b1a15470e02e864517ee21f42008b6d0b310ed602e83b4a38309fc13e82eea37f017438384d709a6176c02551bd80ba248439f51bb80ba01bc49884eb0be517e602e83b9076e0de4037893109de17e2786c05d00223c32878c05d06121b1c87886c2a37314bc2fe8ba30be646de0b0912aa36b225444b8a8a9b3b062c6ce51b3853e081a8d8c05d0c3e188c03751af8c2a17ea8d6d1ad15fe213456a51ad9092214c56951ab95ee212457c51a98e861cf414d8260a34f0174007800d002224028d2ca8911222bba8d1cd7715f54686532889114ed3f260f38fc89f330d6c7cc519f8a56111427c519d8c2617da8cdc01709e6098a8ccc05d09de01bc309813d0bed465e38486c297331c2c5cc519581f20c328c9c1c91cc545ce3de8886a25706048954efd8a8a3bf2694c18b1a5145ae37c86c29a7b16c43748d3ca2d3050c1c2513f8c86406a89cc791148143b638e90eca08701247f44dd3864628ba694c1830bed2f7e15d8db69783068433c4b33805229145e08a491666291c44b88951466290c5ef83f707ea409409b4b33978229240148a45101a28f489f8b33208621f41508dd314861e9c5b28a3f026e207436883f702fa10145198a2f063a34a433a4dd396662f04524904310fa0a8489f880d147a00a4522889b0dc628cc1f983f7145e04dc41085290cee19c40d085a31ba627ca821cb33101a28f45e08a490052291443d9043145e208489c8029148a1b343689165147d44e65e08a491666062c8b58029148a2f045248b33208628bc4078a37160a191451c85a71079410e0c5840322d1315e38e87f296672f04524887f101e28dc44091730a6a203451e885d005229145ef8bf70c9618fc62b8a43147243ac09b8a3b147e2c0c44d8b330b4e1ee414d867d146629048218857146244e48c8cdff0609463e6ff8430a27f2f045248029148a21ac8c88a43113628cc89f888110fe463c3258535052a04da89fc80f146e00a452291911486184451d8553113628cc4068a3d178229241f983f707da0fd45178a31026e2084166885b0c9221f43db87bb227d464602e8867101a28f45e08a49005229148c8902512962f7c1e9919310fa2eb43c387af0f4228fc6aa8137103a1b442008405146228bc58282cd05ee1ac441e84730b06168c2cc8a38a327192c32f887b026e0ab43f74bdf978229244408bdf10fd464602e886b17822924812894b0572463c1fb83f5026d463e4408ec58cc210d25e0c029148a0166444888f1122291c5218a33101e203451b8a3d00b228fc36880e7061e2f040d089f31a6716d462d4bc180ba2f0402c8a3f01ce0c3c699886f12960ae44078a370052291421a918f0b4616c42d38a351472153465e867905423b128c7c059147e039c187880d147a00a46418a449a6701744068a3d00522914368867d101e28dc40d8747126e219c0cf8b55107a28d42d18fc081cf01745e080e70052291402c8a3f103634cc315918f10de1d8c49b8a41033e1e446928432a31f01744a5866123170ae421c40e790a2214c52080e7147534ce5e0918b10de34cc30888531475462e02e893710ce067c33b87e50871) (ReplayFast.packedGroup 6 0x28b40fe881f158e2adc08581a512d603e405491951796060c1a08a9111362be43828e5d122e00320d2c81b156e2074575881f158e069457086ff039232a460384991cc620340078d7707e231da0d2c81b103a2bac40f8ac703fa2e645528833039a29243fc845505ce03cc0d242e7903620745758833039a29243fc8bcb068e069679a8a0e8217206c40e8aeb03fa207c5638017092e2e6436586c7154a1bfc3828ae115f2226c548810b0b4232e4004410b81f6491c7638af2815b20d44198831039a206c524881d15d6207c563820f05ce034c07980fb01f2283c02580ad03be0c0c18082050406421c59a896b02162b844098ab7016e0694223852f101a1b0457f86f903e3225457c41a58ff232ca085c1bf043a086402082a5154a069455b80b70216063c20b84371521069663485bb0a4e38f2056c81b103e2b1c17380f3141e03e440e8aeb01f620d44198831135207345248961171a2be492286cb0d863bc42398499092e1be4552912312d62b840208283034a06fc5cd80ad043a12c40f8844d11c92e3640d881f158e0b9c0798a0f01a60734524889515fe203c55b8b8d18a22b825c6c81b039a292440e8aeb103e2b1c5e78aa509222e325e7c0b7106a20cc3fac04102190b9e107881b103a2bac40f8ac7039a20bc3fa8df705ce0da4184820504062d1c5e7896a85cf206c40e8aeb103e2b1c91082031b220fc41f7800f09320b9c2d0522190361fd440e8aeb103e2b1c4b584970b42495440f881b158e0fc41f78643002137de40d881d15d6207c5638ee5009e37dc1a18309244249226fbca911aee226c57c85c50b36167409286430c8e125c0ce866712d624dc6c8800f24a62ee614987ee8feb083c40d881d15d6207c563801301521fd4772804f0b8a42342cd859d024a061491e819d040a05441fc91948feb004c107881b103a2bac40f8ac7039a1fd45dc919503060fbc91e8efd19721b2a5dcc81b039a207c563881d15d6283c41a8a491bee16849198491028a2a9453d8bb9156e02dc7548cd315fe20345704df7840a004c5a347f5905e0da41838309030608145a39232839b207440d881f1bee2b1c57587f5039a494424c9257249e493292bc59724a949466fb881b103a207c56392510fea495c0c492590c86448a92ccaeb040a0c143658339248a490a92bc81b103a37dc575881f158e073492887f524ab0c341028b46a4a337dc3fa818b24a22fec40d881f0c862b1a928c81b1bee1fd40e68cb9103a1b2c5754cb9831614d41508bff801a00444b541cd8fea206c40e8df715d6207c5638203039a2ffc86d859705cf494c36541cd903620746fb8aeb04061fd440f8ac7105e28b465c81cd0932165c18683090316003c14c82e7036107361018ca90d9614d49298d910312448c9228e63039a1ca265cc81b1bee207c563881d15d6494410187f50fee124465486cb0dfa1c0c29a8ae115f2494c6c881892246491c7318af3036632e2929c53503160a8400752518d9a1bd4654849115493bf607c85a08feb1fd440d881d1bee2bac40f8ac710223bf2927c3f117f60ce41f7912306113bf657f8d77112a0fc41f78af91dfa1264925c00f24793bf677e85a0a493080c4b54efd8606491436547f5903620746fb8aeb103e2b1c3fa8a0f21b628b419b924b0b42034c07d80f90b3220442d18aff24920c041028203224625ac6bb889515f2170477e8aa509ca01049048433031e043a924d2490609492e9258bc5249b20446bb524b893203ec8918205060a2044924c3391aed491e3da87b3224549163d487ab2245490e548889b15f149063f887e904f20af26fbcdf72073101481c523f912a2b0291bc7a71105436e19d8d9a9bef207440f90db080637dc55e8ec3243937de86d8df7246d48f624b8499001a00f291dc203001e1eec71052378c8a48dc2d0523982ca068a91bcb6d21c54876008800d001e25fa86dcdf7103a207c186921d21b548d644b8ae8a467081459a85a0a4631eb48754e7389ca14dc28784469bef37dc07c86451ce621f43d787ad16851476258851d096939ce7398df7103a48c457242c1848208fc13a82c0a46320745fb83f311362a1a917c89515d13e9619d91189ce737dc9128fa50d9612642cb8e729f4b37dc07c8303040a3e945a1522d8d8608145e34df79bee207c40e8abd244a48b42018303224614c4365522d903e207455e922ba44a21fa90fc897158945ce13a82bea1571c2c3624e73a2e6448a6fbc81f103a2af4912887c9b1b149424d4b2d857a36323fac33d165a1fd490f8e7301de48949148b431bee020c10190aa9bef39cc07787f5067a2cb490f9229168612546fb5229840a100c1824df7a43e2cb473980ef1bee48963dd87bd224537de596921f1ce603bc3658303040a1fd46fb8b429ce72cb419e8309060e10145fd8649103e2cb490f833d061208143fa820300760c1c2028bfb092a39cc60a8a8117961eec36092251cb2489e44d8ac0a44b20bc5b288150e5139ce73985a0a43f207440f8abd165a0cf474d840508063e2c32b90f78b8a3a8a3facb2d067a207440f80eb06120c1c2028bfb0fea2af432b90f70b411fd6596921f103e02f407580a9025e305419e8309060e100c2028bfb244a2a0453583d30ff61fd44088ac507220dc2912cb350cae1682596d21f067a207440d881f158e))) (q (q (ReplayFast.packedGroup 6 0x57c0ad8069101e205c0ee82310872468a97cc19f00dd4bbe71c92ef15bd4bde056882714bd4bd69738c6111964b2631f85f29377318400b92c913761a9497692f5001e05240c585f5119613bc12f84690e7e1bf438787c6a5eb0a74979c25903614bb61ff8401001d26ee9648c61002e1124366846f079a11b40368f490be6062c0078bfb04b20fa41ff92ed0e3e1c64979881113754bce94d92f115be2bc45158fb515ed4bc6445929ea5df2bc43a48af6a5db062c00783ff07d2468c975c5fb256f0de4437529da53a4ada964c6a125914ba6721885514f14b9e15082990e7d4b2600b846f079a01ac96452b7a56e2bfa972c823104e2962936d26d156d4b2696492e38316060c2fa52c980264b22970c4050806003a96fc15d02994b7696a8a42a5b70b1c5fe52d995da2b6c57b8a270e9a338296bcae715422bbc2df8ac2a5ab28fc51c8a410b7e28d20b1c1290256058c06752cb815a4b2c56152d39562154456052d1955e1a145564b4f969e2b1a967ca6b0aa229a2966c4cb09721662965c0ad10522b9a964c14d0bf54b1e1e685faa58b355434c92bca5872bcc57f8c4f15c14b0640592ab25364afe95e92b99aaa4ae295ecad915762b5c54c92bb88fa327a95cc699189e29040df8a24a537392457f4d93a536364c56352b79092214457851a3a4ba468a95ac69915b93c067808aeea5672b643c88ad6a563194c5b252af95de313c56e52ad857a1fba953caa3254e2bda955cadf15d228ac66b8a46a55328b45708aeb21b22922953cac515e216fc5744b4f954a2adc5a78aeaa54b2b9423e8a9e9b27208c6c94d559aaa2b643428ad696c72bdc5788b6315bd4a8e57f8af125433254574529f95f22234545529d9092212c5794c618d42318294dc8291b25318600b8c612532139c2f8852308d6132c33852998c7a17ca94bcaf715f62bc46448adea52b2aac5578ab119122aca949cac315762b046448abea5230f342f9528fa51e20b44158abca51f294c4148a58a51b11f4685528b8ca64a262f992878a5e21f2942c0ad14be20b45615283901e4a06350846ea4ff143c234527d96c20bd293dc06f09de256a93cc18703020e1a93bc29d081d49d60c080a7020146164139184a4e72ba43018acaa4e301ac03683cea4df06fc192821ca4db169c31d8ac6a4d70c3c056883d1aee16d41a78a0ea00702b419790028f2b07943ca86b2a4d3191c3218bff801e2ffa933c50f0a2a19ea932c2af24c70fbc21b482185761c14120481b98c2232c2fd40ad815a208440d52618f461e94891525f8fde1fa4147826d0e220af292ecd7524b72a344468afca40732fc2b385531571437e28384469b2b071c8bc4bd38a9a2f4a6aec0490bae04b240dcd951036298c9018d5d21bd49660fb810aa4af1b0436586ff040d49560e782eea1bf437c9248a5ca4a316642cd849901e2448a926c89514c1492e3228882a493226c526524589221b2a8e9c6ff0d853a2e0988e8aa157124485550df903620840568a63240620746ca481f853a081a40ec645175902b640f80ad103a437c8e9523b81d60da2910c4050c96221a8e9d1d30f761ef481c921ca3a721fc43e8403080a192490e50df903a02b44108b9b9736195c32c90df10fe100c86350df9736195c3de887b21bd2e6e6028c1b110221f47738403080a1e9c91d800d173520768e9881d015a306c543922111362b92910c88108064882919c0f30b8a167c5fb887d080a2db2910c88116ca10147c551d3815a207440f8645157941ce1a1830aa07b1ebc43f500f8b76406a77ec1f913ad3bc602682389dcf100c20280109dcb1c2c6344df787e6472a65cc2af0471329e7548a0498d31eec8e94bed83fa2e625e7c59706192e6e6678b8d9136006241ac0ef061520ce3d390728ff7125c01e44178b6a16c44fd41cd98ba2ada0d2d0eb0d8d042e37f86c6819b12641f883ef2495032624b86ca815b206c40e8aeb103e2b1c0e680ad0192042c57c889b1522033400980f9034a1fe4068806902c605a420b82bf086a0fc4006923d0c863bf220bc20507de4652066c0cd019e03cc77285c5034201ac0b5859b0cf6190c2a7410b819202b441a881b103a2bac40f8ac7039a042c57f8d77082e03340678ee5068606847a3816908720aec02744179bbe02ac0d280d102d2105a3fcc3411795105e5248fa714f60b9e1f38380834b03e4173410b9036032455b80ad015620cc3fc8ca7103602b40558835039a29243fd810b145a2e34807886e8217206c0648ab7015a2074575881f158e07340fe8705021606944b58b9b232a0d1c068816302d221bc3618cb9218103260648416971b1fec3b88ee6906307f41a087051061032640d881d15d6207c56380c901e60b9e77283431e8e2f2c02740c9903e206c56385b9015a207457581cd05ce2e340fe8341179e2e6c63b83090026061c1f780c9001e058c0b586430ce92f3e00a849701921664363806b02c605ac32187050a9e19ea5cdc30901f225aa5c6c81b039a02b441a8a2d0156292440987fb1dcd2396499886e85cf12445c78c6901f603e4321912317da032410283ef17321b1c365806902c610d4381903c815b206c40e8aeb103e2b1c0568a2d03fa0b9c20b880f15fe225457c85b90e0a0aec6258f6917320132418d0f118ed105e4078d7685cf206c40e8aeb015a) (ReplayFast.packedGroup 6 0x17ac9ad818b0aea30d400b8e5b00214b8e25c857525c54d960c38183015201fa9b1c397072228ca80fc67d203d4d867988a5ea6bf4b9c2084ed9897215d476c4bb985422ee29aec08908214cae0438183119617f276cc4b90c223b62990cab3197e2b0a76cc4b90a2a11c461a9303079a112476c932103164cac36693250e322d8e383929b1aaa2d8c6aa92ef26af222c34a8adaa64b0a4c15087ef03e14c8625c92e3879a30d400a89bb937617f276cc015137618fc2fe49bb82c2060c0a644b98d424c94407935f264a34a476c92e326ba4d5c25c89bb2642116c4b5895f26661c6480453219e5e4c829afc63f25c54aa69548af8a5c74c946948ed9097226ec03d8b59240e17cc48282571e5e203c9af873f12d6020404192e321f94d7e4dd84b91db22d6403d8081010634a440790fd240e095c366807b010234a4041803b007a434c7c5867d08921cfc3d0901f00314c9676c84b9079a4c863a1837d0bf54b8e99087190e0e1f1a76cc6a11db1304e609800c9db312e44dd92e3101e4d744dd84b925c634a476c880926be17cc27a9324a6bf4d744dd84b925c634a476c880926653b669ae89bb09724b8c69483d31656469c008800d21fa213c40b8b33004a0e5c31f8ed8a6bb4b9c25c530995fa4c2457d531f94ae0c8c50152e3879a4b8c9ad931f1cb617ca98fc3cd263d4d6e150873c89731a8425c52c790564b1a9acc96f12be22244b54b1196b22c442f95357801a14b480e535592f625fc4a39335120d4d4e5239351a00628329a7caa514922bac9a6d003141d4d2e5788a6115d23a6451553478b4216642e5855aa68b222455a8ac515d22a8c99ac551205d3eae5388fab14294bde05692f715f94cce31e8bff00220034828d05121f94cc63e290c6a65316ac2d38a9283e307c457f8afb111e2bda77acef514914c9e284844308d14c8e89585f49753294c5d48a1ca58b29dc52282c706e14a7e94f92f1258722645485297954a169456352779f9e27da723ca8114fa2a1c2df8a8a87c30b1c1f0481b95fe208c57444cd8112101a25cc9bb099a34a425c881b0296203c58885f31c8e0fa41f688090c7a4c8c5ff4e47899a12e44dd881b02962c442f98379101e050c1be8d2908924a5c723840f124649dc14980810882116c22f806f050218ec36581b30d9a4b14961530183ce3f2a723c6cd07fe2ca40088e46a52f0ff49995139911a333a588c8cb0886020a25cc4cd101e133458884b910124a5a899d133146142162dc93348973133440484b89c7744e451f44b9899a34a4588932708220224150829d26520a4c997863b26621fbc263850f097211ac00a8e3b1b2e199c1e984490d9a1c9c84280ab268a10e41c4930125364d1c9a4cadd15de2a84561915915cd4d1e4448a7914c2291c166831705bd4d161a6835925364abc9a1ca61148e2b149a0cd4514194cfe53183171491421669484110526158c1e98449242e205c599881b1abe05340af8439061e4a6c9578a61210a3f7456244b989721b2a993d3311622133469483ef10124c9c2668e5f1e5e17ca99ecae1158e2a948a98aeaa6771e4443c533986562faa99bc00d12ad4cd62cd8599224603e4249803ca66720248d144b989724bea998c4cd10122c448d1532f8cc61fba994c089119617ca97dc44109354bae05380fea55f222495752c195e21e445744b118c7e2c42943ca43113228ca588c5f3250e232a266c3cd099a4bac58852919cfa20f2588cb11079a4b8c4dd92fb26524b04948932b265d40a63849028a65f1124366846d0e0e1c7c405929b255618f4445932d801a0062995c63d00214b064dd8b1126524bec1e692e308921b3438c871b0e0211b400885f30c9a4b02994d2fb079a4b8c9944c89991225ba994d291264f18f4992cbff001a4c8e87e932191123c2a644c965120a322400c52fb879a4b8c22486cd165200440068e47a1fa2594482874d1c8d4b1e0f38b3c962313341e682a107d20ffc14985fb06f221bc9634b05960a297c1888a8c960b2c1458852c7a606112436687ef25f5133626683cd25c64b1c94c8e2ea63f17ec717c011001a38bc2375155858e4852266d30318c20f344dd808505420a7414985fb260a13348aa931f0fde20143658723102221bc8e6841b04714c7e04283cd0bf633ec8aa531da63a21544288a72a63b29ec42c8af2a63302b498c8afca61b02b4573882315f933ee43788111b0a057c67d846ea2ab02141e685fb260a17cc15084490d9a4c3431f92970e3e4a6c405915515be2bc498dcaf714563d64523515591164b648aa529788924a5c0f8c1f126122bf296fc0a525bd4bee94d92f125f54c664128ac2a62b4b4c98a90f4a62f2aec7ee8a02a62b4b4c2a8931391322a0272bce5714f221645785311859a4c3e2a88d80a61b0a4c15093030fdd4c2e55b8aa515d6261c563530991162bd2983ca9d0b622aba982c46d08e200547175303898e143c238530185260a8490492ff8a1e1fba630c4b9088211b24ddc9bb1012318297ecaff25f72bdc4498a8ea5eb2b845248a2d15d6393464b52e5a5ca298c4158aea8397072c1404c61a5ea26ec4078c611a52003c1ff83e923454bd66308d29001e0a645fd92f50d4a06c20f8c88903e14b5e96b8af48b23164424d52f5a5ce26ec40489bb010a0a7414c81b100264bd4149881b029a)) (q (ReplayFast.packedGroup 6 0x503e25c90348c2f1a8430b540d9326297aa05cae9158a50265518d0915e14f269b193c914614e660779122a6d74dac9f051b5a36a4e62a03c63b0be5501657e8aeb145a2a945318ac728070c842d58c5aa8032bbc5148ae727ff3a6452f504994f62bcc5758a631dd641229ddc7e7086d3e3e9dd8f8f0b5e2a529aac00f001a4d529fed08722460c2a966c63b25994fee0cf912b0bed4fe605380389dd33ba453d53f7831206042fa4eeb9dd62ada9f9c64127e617d29fac6670869497e92f873e9da319042fb8ed102f21f6c33b53f382f219da84dc4f521354fc612893ef85560a029f6c25b03614fae01c803b00114fa6524832915214a6627a9298a7cf2af44b38a04a79b259c503536f953e282452e92a51b1d0dce34381b4850f0a1c5618ab30b52282a143d36f154e16bc4fe424d86e60dc4143824ca7930e7c53253bd8f42220a9d9c237024538360af8e0c975329ac5298a8107aa2ea294aca4f18c62962824c6851631019e0b480669c5f38bc5284fab859a297a67dd0c71cc2253a30bd0490c2e33ec0438f19119613bc9414cfb99f641244078faa8147028c01c4fab8c2e0f349e685f29c5f0f5453f4cfba092185c42e8fab0972112436693bd0c7e18f431d88cb263217ec407846d26064a5471784cb0e4620449d98b330cf633ec0d093c927ca4f9a717c85d08921b34237846d26064a54717806b09961c2c8958811276a19ec67d81a127d24f2653b909327922bf29f4d3191cf64f9e9b7883ca7c71cf414d8742a0933eac82493e303e14f9618b832f13e94f8e8d7863f16564e942f985f70996131c277867302f2056c9c793dd00dd402600690fd001e40245ff53cd986a11bc1e6806b00da4f329f0cac5156a291c5ec8a0ca7bf0c3c21b53dd8f724f6e128873ea7b3051c03f5049a73e41229d9d3b303f20c14186834725d541267d584b903e2221e31f8887209217ca9ebc63b0b314f564458a5ca797222c54550498a5e232a7d5d0490c2e3eac407846f079a01ac2f985fb1e321cf48f18e4aa5f329941ec8a4aa0934e7c9e590491e323cbc265905183323f02824d0491f564be43d291e30f46003c8288bfea5f34f2c7d5873d09de0f347978573098e4be29e9c88914f54be67e08f7525f14f4612d873ea79f09543a153cd8bf6392c00991a8a79741248d14ed1827a051c768806ea4770c34182923b00714f062f993c10bf54f1679787270f3e1cf2768ced100fd4efe5628ae918c62a8a89bcd5f226d4ea61838305007207fc8914faba09212e436693a90c2e4ef431593bf0996131c381871d261a203c23783cd00d617ec89581850c7619ec4378cfb034210ac40884290fde0c1c3c393c51f5629dc52f93c987ba4b8a7d5d31d1cf63eac41e887926de4f1e1ee8a50a78b2bf45758a2d14c649b49e1c32118b54f060c292dea77f4ea4407846ca77b17cc9d7c80f07994ea682486cd27524ebc26584c70e061c7431d9319235e112494d91a30cf606849de92af15f54ef64448a2b158a4ee650683371b754ebe82493a90c764c6422486cd08d6143c9dc87051aaa4a6c8d182bb0fde1e1c95793aea77727fc2d589faa77318f4320872723464e549dbc00f26654e563d59394a76b081418653b3801a2d0c843830ca76329e41ee8a60a75f2a8c574817315894eb653c8afb14c22b1450682cd07ba39ac7ee53ab8996131c33853a9a35e17cc9d28e5f07994e9e2dc8bf2a74b3cbc23585150be54cae0df8a468c2f185c61a5049a092132c263932aa7471ebc9cac2b30fdd4e3e006814ca65718fc33891af8c1a30d2824c4b917a23cbc235846d0e4e01ac2878515235e2ca4824814d001a1ebc15887eea56b0f5454244b98d4212e276ccae5153e2b0452e92d31f9e282272dce5b0f1a1e2c5714e5b95ca1e4457644b9897215d472d938f1db24cac2208443256a12e428a847126061c6438f8707272a1efc40293a307d24bf29d1c011274318f429b5395802e0ffc1f69395058617f40b0837d06f201bc140880b03b14e7e28a857508dd4ad635092b4a73b0a6414982809db3110c3a192e7162e0df42fe818b1db14ad625c86111cb64ad40f8939b87da4da29cccaf7272f226c547539587fe194c00852b5a56a15d425c539394ae0c5c51e532584ae1d0a95ad2b50c2212e295ac4b90a2a11c43818e5b271e110c22093032726132c2ff84490d9a4c942fe861302920df41bc806f167635542cc93950366468c5e092b52732222455a939715894e6655b8ac7272f4dbc65f539585022ee43ee853700214c9672d938f088611049819393031618f49928010a7270ffc20080110ca61eb429b538f897215d49c7532b83164caa9c8c64f27222db443e5341a68229829c8c64f0b314e3e25c938d8d4230d29c5d2e704ae1cfc3a184f50f8d4e260c39122a70f0d9c21c53858b4e32fa72dc6a11cb54e0e90e8d45121126ee00a84f713754e06448888f15154dfe309806ea6fb2ad42a88ac4a5fb4a7c97e5379a6f22ad49bdccbf15894de64449377958e32fc55b456f948a02dc2b7534f91124d3a9bad00315494d76043935ca6e729ac06e89f6a6e30a8443e536f8b6a169c4ff5369a6d24db68da8af511322a329b5c895156228247148a42a6d32a3c57d889b15ed4d9e1668d80a5c72b0c52f8a451a8a282a76cc5350021396e76c84b925c6) (q (ReplayFast.packedGroup 6 0x27eaa22ca99155616cc50154438e9a325aa20c88d150a29fc5408a87287f450453e533da5564afc99e541b8e1a2024981883f0cf508c61758443046217ca725c2bb068210ba118c2eb088600541188e4b0bf63c640db886ea68b4d14a0d4e4ba7e608c41758443002a12e42fd8f191c9606dc31f815b1206468aa1dc69515b95076559855115854fbe1908a50a56b4ad4537538186720bba481c63d086a0acc008422b84560a8a118c2eb0882110c25c85fb1e32050c11886a1101e4c0c43783b7076201bc22c89030ca621fc00887bd27dd240e481924399fa2bf457a8893151933f69c092429207240c3828cfc920718ac31d890328372b9c5508ab3130e2b0a481c9032817224453e8a7f15024cd454353efa07a1c8422c806f076e21ba9e2c29705361b2a999ca37037e286a481caa515d62b1c775902e84630bac22184c70bf6050c78c801709724fcc31f91a326660acc11893950a1e199c8f7843484634fbc31f863b2632005c99993f323460acc31586cd04624c0c3f787871206116499e93452691240e9f9933323460acc48184b908bf47bc1bf4231a7de005c31f933327e6468c15984b908b6117c393806f23de4f141188430a7df18fc00b86a508c201bc9e2d1a3266647bc8ac535785220a0297fc24f06fd4ab61d69159849e4fba84dca5f07b22a3280ec1bf198133f667e87ab0fde0a443654b0f961e3aee18e8321142d398e2d58a8099fb004415e8906962309b41bf49078a4e14d43f74903849e0a6c97f806e898f3c6484d93e300210bae17585f327561a8479742eb897240d430b84c7100a240c75d8f19203a0bac25c84490d9a241ca0e8e6325fa1efc31e800f04b21a849778d5512fe4aac9ab929a92ff0abc9e249078d9a25944af896b1116006438687190e0218ec48289471b26241c8ac897e920712e481a84b90c2e2c442638cfd255a240c80e940ea74b4af457052ad8c2e221c35084c710120f32731c4c719fb1c3438c941a898f185c25c84c71cc64e94956920719fa0eb49b452ada7e6203495653f38c7e07c29d2c86f206a07c2731c4c70c2e12e473193a5240e33f41d693bd23454e9625c8617098e398c35092ad910e14241e6880f23de18fc8d14e639b9621bc7318b5912de257c44493bd12d5398e6e58903203a3c64040863f26652c467a485f12591240e2f88380910f17ec1bd8742898f185c17586a11622131c9d28ebb1e32221c43783b70762203c23693030e3a077473180890a6a4ab2443c617274a3aec2fd81431e32131c4818887261a2c4435082eb09721b348d1863d0c76003c12c82b306fe0eb4037850f0fde1e1c9f9871d267a4d24444940aa7e7112436692ab255e4a6a9d2c6a127564e929e2c1f30545322651187911449131e443861716221a8448184b90e461c843df84c703e221bc1db880f19120f349f9863d0bf6003c1bd81f3054608bc0d853af83ea0c1411881b0910f12e44434b118c2e2c4475d901d1e3225bc04093af12d64ccc448886f076225da9d7c6170c7e2c42644c5f30bee14240a1806e990f296c1ec8a889207185c25c8903176e40c43508c89190e097c007928382920e1a644c7030e0a4f12643c903190e1a8430b8c8925064ebc80e528392de0064447896a99fb17cc28492829913240c0f88c8789724312481c6a10c2e322438193a51e5e3c6436682eb0e0a4074481846b00da0774a1d490b8626321a481c449121624144b289030cfe33f2644c4b91912221c40781f0a87b14c429a86ca99131a8430b82eb089211bc23683cd00da1c2c80e8f190be60774644943b8c7a4bce9798201001d50e612981b0a86f3ff44b95435858a29747ac8a12a8672a945638a631f9e283aa18cae511162baaa17cfc714094cae9958a2aa85b0204041807f26614e36129806ea593097c1c342eb902e0baa80fc47d0f0e30427daca850e9a2a22175d38d05d6132c350846c85d7202c350846d2592185c25c901f203a50bca16870b0e0611249d5863d05d6240c4b289051f6a0062175c00f0402096497982eb06fd50b625c846d0e06204486281f09cc7003c9798e6305221fba9acc00f03fe4bca964c6a108de01b430b8811260611b425c92c90e3a509c9ac81d7035a0dfc1d591a2a6b3185c25c901f10224074350846f259211b4981942726b201aca168fc1075606849d5837f019618f4177842d0fde0a6c3e4542da84e468a9accf4926b14b2630b901f285e1a844088c612606407439192c9281e3d240e387bf274250b2a17c1490c8217d2a16d2f303e64022979d2f3001d50a654d85ab1579509e31f8670a84b1cf49f187c6a03f1a841e646178c2e201480f53f7a7ee03faa07c081010601fc804501f8c2e202480f52d9a5b2222c56f8e4515e14b6696c8a42a59b081418250b387ba3f7280fd4250c2e1a8423687070e32132c237806b079a4c0c61a940f097211243669429259a4eac33d863d0342509c80f942b2166222c5588ac11f8e2822a15d3b12685509e1a29426a853185c350846d0e32503c97e5427860e44ac2fd54259016185a80fcae115fe2bac80f8af8a8471e3435b542191164a9aa0fca1116ce28ba991d3230b35507637d8707283720242365419944e2fac521541795ae288c5438e79147d5056537913314e23c1453a5413944e2a2c73c8a42a8232884542899b14ad) (ReplayFast.packedGroup 6 0x4c34366947f15ce2bec5148aa1148a29dc1cb82c72346141447e8ac308fa3e6c1b9832b1416068403c88730b0e15447ca4079861e11f403c86b701a60844783812291fb291447e8a769f3716947ca48fd858e3e6c51444b1916223f42584505a61a29dc5228a2915ce297c0f383dd06262fa21b9c47d058e0e5c4f289a112b20b7c4098ab31d9a16942a8850501620dcc4014f9ba11a3e6c505547f8e1e1c4498686cd23462ccc4448a2b15460cb441e947d8b6e16ac2d88a0d158a2ad431d860d183914ee1cb82c706dd140e196833713e512c625884b30a0614eaa3dcd091589367e1e98d9ea8f328541908a4a8d3f342456144cb8d3e132a9fbd1ef05cd426e186830506864fda597c3ad165d3d7e84d8afc96533d7c5945477864220f2a3acaa308fa2b12a39c7ad0fdd132e40684caa8e30fec1fc800e8f8f3d2412f81b109ea1cfc14f87c68997132c0f8546f88e60baaa36c489088d51a62fb85f3028613ac037544f88e6342aa1ccaf11a162bda9dbc30f060946760a58b591f764dfa590cfbb164145669bf84cea08f0eb46ed94388aeb01b40348fbb22b2052c2ba8f0a9643001c1c044cf8cee133c33a45759642020a265c4cb205e4de42ba8bff0c8240bc9bc8bff0292411c1f591a28aeb15d42658641205e4de49db457589961c3c388944f102a40bc9bc8f0b029246742fb85fd09de468c9bf83eb0ae9467681793791e1605242fe80991ab24672785c00d1e15513e40a944ea8b701ec4af544f89964de4817870f0e224c344448b3314562a8c87e832d02922ec455a943b8b624162a02c00f0022003490e85ab128d379e9738de6a6ff183c9bf53878b8a2f029bcd2e7222d456e8ad81d4a64302642d0519da22e42ec0a49047a08e46747dd927aa22f1e9488b50bb8022448c85d502f89ea1e8c39e44cb8e1e132c315932115fa18ec81788131dd540be5758aa5205e2b1a839c3e720e54dae1f4941aa6434c84265862b0e1e204c9a253218c76132e40984caa5b3283c8a8c33710793d7e27880828c2f13c400844cb8e1e1c4436684cb23463d7c705854b0bee050c30b806e9ebf468c265870f0e22501c60e80990b42166406985a3102a2ccc7af8aeb15fa4d345524f5fa2a22acc5148f5f154145464448ae926a22a8a7fbc88926953d7e505832b00823dba69cc313058a336a60ec5c51ecd240e7ba806e8d4709ec1e844cb8e1e1c44366860f0c2601bc8d184cb0c2f20548d1857507ce50149a288730d4622245748af11546298430b8ac48d472b9c5508aef1586297c30bc6851fed15d615c91ef28b610d484081991f760dfc975825304de185c18644cb902a183c309806f0e1e1c442658599013212e435191508997183c309806f057247bca33866b0b8a0f9c9c344b98bfa052c129824f007a124c35042eb95ce327c57742318462145422182eb0aea240a175c2eb0972220426546a1802205242fe44cb8462184499044618b32171469c44438462184425c903508c2110c11885150d4211c4237801509964c0c1e682eb0bfa184c9bc4461888608c428a86a108e2307438f92d908de4c0c1e68f5f05d612e42fe8613029201bc99287bf0a6e004497e944f08c1307622186a104621454237801508e2132c98183cd05d617f43099379097208c428a84430d4211bc175932117ee4b2c309806f079a17f423884cb260611243668149264a355460e872325de4da48f78bc1056a10c4143834d26d650ea60ed455183a00429bcc14d02f219e2990d4690462145422186a105d611c426593030bfe11248d18bc1050e4de4990546b951a0e7c52254698462145422186a105d611c42658f5f0b31185e30b82089c9f393c77454678c2619ac7bd806ea8cb287455e8abf14a6079c6bd5463815a2b9c4158a5ea8c319b421a545f9436079c528545d95e62234544545b857247bc21a843103420d9aa2ccd7b0d6e11f454e54578a8a4e82a2ac7ad11054d5e34286b4a67b1d345425305807a00e42cf5151857247bc14049038df61c1c23842eb897240d4118851505d6240c96c84b90c22184c33092fd00de1a8423794210556454296cc70d0e3211c2940d1ef07052d8e4148d08920720241754617852e4d5a175c2310c224fcc31f82310a2a19841758641088612e435091a31206482440c44438aea08c2175c2310972185c28a92810bda3eec30c423185d6110c11888050be612e481a92d9267a0bac22184c704622024a10844308921b343508b63010a4c12a26cd552899508631e86410021391e7238a8888c3118400b81d90e4a11648ac52d985d6110c2fd81431e324cf431584c70462005425c90350c7a18ec00892fd10124b6438f870906b60abc985843703423904819942128a14b6697e846108921b3496c929aa8a7068450752d9a5fa513c96c545195622b0452e8ffd14114b6696c92fca89f0eac1a8944aa5b3118497784490d9a4b62a26c6952579512e1bf828f08611a9654e8a2514822abc4968a0688c31a942309159a3de4564037541b856610d299ec231100a4cf2982d3050bf54cf617584430c8218f400893e30c7612e411890350e021c6c38c870d0c561124366941b10124cf49859449a8922a8c55a8ae9130e2b12a24c88d14fe2a04543898714f94cf63338d930566202c3f787872679511ea238a950b6627faa23c5a50b52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25dc1bd8379275e36fc5264f2d8d9a1c742a68e7d0ce2168c62d48fb950e1b34034877910de0edc2fb85f3225623ec8d287911cea29f404c85a11a122a0273ac54d099e19c40bc85d7034523ee3bc886f076e01a42fb912b04e201eca52902f0e7e12743ed87a50b4219dc338938f032e17721b9cd3300f222248d18ae915be2ad433e88fb23c60dcc73a871d154652248c68f2d24e2152c7058677183a06640269353069a152c38e8aa305761b34118851b0fde139c8758239275b06cc5bf4f2d88aa1b340379209033e291c33b90030a723cb45068c1d1589463638e948915460aec57486cd29b628348c6819f00de152c705945b05760d34218935126a71434a0353518a9608c428d87ef1772139c3e4518d8576463421c4373a3c6222403c91a31a6652a403d935300de1c9c0cf94e30cea1f843ed837302be17da1b9d1a30576536c2ee873d06e64664a6f51e3911201e456f8ae9156a468c69986cd00da478c73a871d154651f422a93512412291c8018a0d183a2b149bdce0b0a723cb29a8caa315e20ae49d68ae8a3c701b403c8ae90ece4d4c3938aa327e251f4523935104e2478c0cc94670ced478e03d876729be257c8f1873ea6a30ae4a6d9350a6a7133ca5681990f461e9487e48fb91122ba48d18d3316b239d438e82bb154651f447d937b0a96382c33b9407033251a428684e712be1fbc87e825905420dfc60e83ab26a54deea63806e91f7468c4448e750e3a2a8ca3e82bb1a6601e456f8ae9075a536c47d874729a123ee5ac82bb075a4dec50688fb28b7400c523537b80d224fc12a945a9ceb222403c8ae9234634cc36687271456153426786710342168c506833718b534ce3088d330bd618ac444930d0d9a468c5748ab50c76184c31e864126fe198415c8ac521fa169c4c38aa30e3a39d47fb83ef1bfe10da73ac93f0f4a39d293cd1ef07d210d2699c61100f234cc393927911124c3436691a315d22b7c5518ab50c1e4dfc15d947d0cfa11549bd8af1258254049048a47200628340b98dbf158a4234530550195464eb6a6d804d141a400c5238393296d4dee551947d05764dfc3098ae90bfe24fc9d68a4720062834a6d827126f653fe2e28bc128cf1f6c39f53ad8c2624fc15d937f0c1e53ac9048bcd13760954a6e895e9a67184438e927911124c3436691a3156a183c9bf82b9275a3fdc69985d70cd628347148a472412324a9d6c60f0a9a1c7444486cd295a1e8c3d290fd03322f4c33c8a0d0b824eb41f894671c5248245995279911249e430880790e4e468c5748aa30c26183c9bf82bb28fa47bca6d804d141a400c52394eb069a073ca5b83e707d20bbc10694fd8026032aa5bc34d039e08e293cc6110e3a222493c86cd23462ad430791ef1a66519c1f38ff69a671534574871d14561b345e08a0d066e34ca93cc07924f21c9c30891a32952184c9bf82bb23de24fc12b8255299a417c4af52798c22468c2a694a90c264dfca5b82570f461e9487e814907d6066493c818c9f0b11547c254fba3d621baa7bc3d307ae0f7454694f714bd4fae1a08c2f1c6a4faaa7cca6b058e28e2a7bc933068224baa7ac60d0c7653ce2dc94e4a9e3024c04689cd08fa12caa77c4530ffa1142a76d4a929d70aec1a69209086152a62a594a8a9d3115462754e784ae417c12a896ea9cb501c04c859891f72d6403683b3039e0a04129824f29c9147645a88fb00861472a72c5f70be6052430b808309f5538e9bf94e18cee056c2fb54dfa05e3b46768800e98f706cc63d4ed18f4a4f42609c06900da18345d8807b1da205348f193db182509560e2825505014fc60e782b700d201b41a6920929a6536c9f882ef1826032aa6ec1990cda478c3f754db86b253660d08438a9af13dc4cf54d5a60a03b42cd54d383322f32a68cae915462ad422a91cea99f059433b4f4989de3d228afd19d22be0032a66c4f7205e4de435054cb82d60bbaa64c1430bf9531e0a185f6a98b205ca4854c3a6fe481aa60c6110a9a19dc437867102ca175c2fb81490345524664b8a449617153431d85c129222c2c33c87a503323c2aa5fcf491b9613bc8f754bd8f36120435854bb87d20fac7854b0b8f46150c2468b0aa9730fec1fc8f0a8c33186490341cb84aa072a8ecd1ef23b13c360068f0ca96f24fc48154b5a5d2212454790fd23de52ce3d282b307d245f421a54a98eca08c4a5454b186721234244924f1c6a4ea2a57c1e50f3a270aa56c54d29561d9c7ba54ab80de067c8ac54a98eca13bc307851aa94f00d401986b4a94b1d8c308854d10de133c33881650bae17dc2f9817909de24cc0d154a389de146a64cc26f1931528622b875d0d29527e28b8442a93b06845e9549b876221baa4cc5d7292f05e40ad81a2a92b15342e08670a927183472f54918a9a170431d8f7526fe19c2a47ca2116ce295aa46c41713fa16dc549548ba49e0c1aa44c5a326fe19d4338819f290f152c037548594ce16c4534548386660cd44f84079901a01e2a40c6410bed51fe07580389f371a1c3584f958b42130c2cd407980f207c2798ca35062e293a47eca37062e294203cc079102a1c3c3888afd261a1b3447e4f079782283a47eca2d14920cb455288131cce2ada03cc81500f1141618f82f889970f741908f3086e722249bf863b12be05042fb407989964ba43878711009e) (ReplayFast.packedGroup 6 0x1c74514854d0c8218f478582b329521e9490487ef148a1d1c64b453788860dcc57d91a300f22b7498686cd0ade2a844dd853711f62aca62fc3ad23de4dfc70249bb86e62b9c03c8add261a468c221856f154234cc5599141158652a48f789bb280e17dc04c815f193526ee1b98ae700f22b7498691a3088615bc5508d331566450456194a9241229142ff861326fe24fc13894ff19e6282a2b7cafb10922b9c4f289590d9a1c74a498a29156615bc577874d0aea29dc62f8ac3137606845058f67850e2c2e2a8867d100639142908b6b192a0b542278ea09377524c55984cf22b22f4c2ff83bb1ece282a2bac3ab292115bea498ab329524824a568a450faa1e8c3d28b0b1e162b0c0cc84cf17a617fc6658a0a8887468c03c837315ba2b9c36684430ade18ec31e864115863c2c15985750e4e2a84a6d804d13764aec57749bb8c8218f478582b329b6282c31d8ac313761a7c5228439086a0d041e98ff79a8a297a2bac6410c7a3c2c159860d15f62b9c366871d0a9a1734514867b0d3e2bbc3a6857498270fbc218469f85661e948be456f88860dcc8d1807915ce4c3436694930e4e15bc57787910d3d23eea7a93488d3f2a8457394f50d3d15be15d860d295223ec2fb856f033e24fc609806e8adf0aec21c84350cee0d040c187e126bd110e1b98afb234601e456e8ae70d9a15bc577874d088618ac31d863d0c824d14785871d056628a42bad40107de10c419c949088870dcc2b7807915ba2bec55986cd08862a8429bc455255d110e03c837315ba2bec2b78aef0e9a2b9c38e8a2929220dcc8d1854d00f22bec2b786cd0e3a500422184cf033e066433884c30a6e0ce42ba84308a6f1f7415982b91e1601bc27385368aeb153403c837323462bec2b78add0aea1b3438e9401088619c426184cf0332067c21283ef1e163ae4037935109ce3fda75cc3390be614bc3f791c125be17da221c71d14522b74577874d15ce4dfc15c8eb90cd606840cc804b29220ae42a686cd067210c41f78f0b28de135422183cd1fef1f5429b4eb99926524262fca290a9a2bec577874d15ce170433c819929221704a0094b10b3115d638e8a2915ce2bbc57d874d0d9a15d42678b590342067c065949119823a640d9938114bd15d638e8a2915de2b9c366937f05723ae40cc8c5f0ae93d9e6658a448aeb0dfc597825304de08c42ba4eb9886a317e1f393fe8adf0dcc55991a315ce4c34a54856f0c5618ec31e864115863c2c4c382b30f4a2a848be871d087210d493c8a29061e0f4c1f78887a6c229da2b7c37315662bec8d1807915ba2b9c98688870e4e2a8415d94db08aa45040268a0b158616cc47d8a770ade501c94c85f7013226ec52280b718be067c64dd12b0b41317e16383971d7210e24ddc2bb295253b45e694d317f6067ca5b806e8adf0aec47d94db141617fc2b78255a6fe0aec309893f04aa53b45e694b71376537401d48fb91f601ec903876729cd23ee309937f127e5334a734887a95252b43ea87dd0f461e945858f0b1586066421c843517a60c3c1e994bb07e2282c53b8c9b14bd0dce1b9880f06e6222403c930d0d9a468c57488870e4e2a8c47d8c5f0c762b147b38af11a134b046844f678c8218f487e8aa328fa0aec30694a90f4a48248be8a4720062834796c5d106b219ec21b87e125cd317e47d91a311124c341b9888715462ba43668d3315e24b0462f4dff8ba23d9a699d4a9176247bc904815f079e24fc60948fb9112468c03c930d06e6221c39382bb29b623ec5064c5fa9ea51ea47dcaa328fa2ba440b945a910f1834366871d292615342e68a2b0c7619ec56281a127711f8e0df832d05b90f263b1902f079221bc2fd8f19110e4f8c1e1938e86e723ec1b9862b1a6601e498686cd102218ec31e864118be2ccc79687e3076224cc434854b0462146c2758dff1fee1c9c9aa82bb17721fbc8758c4522a206849f2883ca2a30aec7c0843706b217727fbc63b0a9608c428d84eb1ca60e24320863d0c5601e438e91511fee2aac50d8a6926660cb46a54ff79f02175c6ff854b0462146c275930d0d9a46343f79351086e43ac8c88ff6a31b0acc20e8427001a003c484921d27fa50da8a8c665034247da6ffc5a3050e06847c047e39a6623ec62f930d0d9a21bc3f187e1126e067c33d84390b4637fa7fbc71d0bae0d9a796d4a90ec6239262fc3730c7623ec408862b11224c343668a7f1502169ca05871d252123ee1b9862b11124c3436691a315d22ad431d863d0c822b1487e85a70aa20acc47d93451a8e1c742a68473145645447968ff72312317c52351898672482421b86650342012ca4f84d4a2a30fbc7fb4f2d8d9a463a47dd1a306e618f4444864121fa0acc55a863b158a15442d3807915be2ba433e8d3311224c34a5494b50f4a45f493c8a7911f61c9c40182c7166648245e648fb91121b3438e8fc11456175c8a88a0c87931d8c27788e486e70dcc699930d079217dc2f988fb1e5a463404c886f076224cc1e1912b0a9616847054f2d91f617dc40886cd0e3a153426794ab0ce206840cc87770b46170443792eb0852107c183918892ef154452848fb8ef20f0443743c986e62044699807911224c345428a8711f63cb43938977231a21bc1e4815f000d46363f094e3126d25de53f8a7d0b6220445198b59298e24dc8dd85f710de)) (q (ReplayFast.packedGroup 6 0x1c39187210c320bac57e8cfd1a662044507837314920cbc6dd8ac6881702c403142eb800e01e41758adb111e2b72175c61900f2001c3908723261a337c5738af511261e3454688ff05d6102c4078373158619f43c68811148a23fc5778851156615446a78ab31a660dcc5618551050e18444088a0b076234ac1bf8381125205242f992eb0c5641944b38a5e9a570f4c1f392e285d74c3400380790e461c8430c8cdf15ce19f457a878d11262a343088811148a23fc57788510d9a21bc40783b1156629dc163880305d615442398e75158523fe30888ff10d21db4490876f12324a64a558a770c82215478582af1a55337e366888f19fa34cc50488111486203c1978cdf156123fe308823111fe23921b9c6110b820dca65cc67d1dad2466490861d123232e276bcb7d00c61a521b9c63b06e539d631d8e169c1f28c419789f69c13095c82f4db5852e06bc1064d3386b2012430881a10bae302c2678f430c7a19047f49265224534be13d8277047132e60a18e0f22d1317e5438329147d307633e8d1291ff151ca514619800e07c2305c99f0c3107ce0f98cb880b7016c47f860a969f246c11c47e3862e32122bac32913e50dce33884bf0b31095630785470ce108ae6da8ab0836f2b044458ac4800f4c34366800715d62bf40db862b0456095438e8aa506e6203c408926d14922d3c326865117fe20f4801830f267e283c1f78e9a86e708ac4078007045606dc57e930d0d9a49b440893e910790956003930d15fa06dc1158a2d0d9a2044524832d107a203c936422b800e095438e8aa5036e18ac57e8aeb261a1b3431d863d0c822b1c5ff85ab266a2adc8d1883d061e205c524933f0456514c9324255800e06dc03c8afd261a1c9c51691a30d9a18ec31e86410a9a2b1c5ff82b304aa0dcc2e6860d0cf606846dd8a0e86e749b441e4255866e0c845078a6303420fbc9ef41b7800e06dc1b988111492203c55b807915c22bac57e861108860e241d8893314f6152c16386770aea1f8c0d08a2d141e1c749ba41b7836e001c1b98afd261a1834a498aa5102e29241158dff141d08ae366832f1c1106de0db8007156e2bfc1b9807915c22bac57e86cd04561c7455285b108aa095462f8c1d26f62b1a62fcab7154a16c49a74255800e01e45708373036e08ac57e8aeb0cfa2adc570871d154a11543668b5525361d1ca5493f1241201bc0cf8bcc845734cc55b41b7800e2adc0db8a7b15fe0dcc03c8ae115d62bf42ff822b14920e5c16387e3145a1c7455285b108aa400c507937705761b349bf94db04e209fca7f929a8457001c55b81b706e601e457086cd0c1e4dfc90482b904561c74a6d8aa5009a115412a929a84570dcc9bf82b90c1e48240038ab700f22bf498686cd0e4e28b42a685750456068496c422b956e49ac21c41b7800e0dcc03c8afd15d606dca498727154a53d415d8ac70b56205c524822b18be06849a6422b902e29245528ac70b562baca6d934c836f001c55b807906e608ac0db8ae10d9a34bc0038ab706e601e4699cafd261a1b343938a2d099e15340d0857525b125ae64b8a2c8457001c03c83730c1e4dfc115860d156e0ae48f78ae10d9a25ac697c71d13772a9422a929a92d70dcc03c800715fa4c343938a2d0a9a15d4697830f066e514c21c41b796b206dc03d91ef12d61d947a4422b875a1d9c12b94cd04560e122bac5a30b6a3c1a1b9c00715fa4c3436691a306e6184440893e9101e17dc55b815f1cea399c55243738886468a115c5ef02964f3c4b541b796b201ec4b5825f1b960e140c18143127e537a003d30d06e62b9c03c8add0cfa08ac0038575036e203c1d88a77077e2ccc1638855156618ec69941b78c560e2454688110c7a19045228f0b036e29dc42a83d7058e0dec99d91a486f71d8c3d28f54836f18448f588690a9608c45dc851b0be20e1c14d828f0fdd001e2ba822b00f20dcc1bd83bf076224cc1e083c310d621a400385f3079244ac27385070d9a19dc0d081990852107c21581b71e160c1c3f7801328020a7c8e6871d1de10dee2ba822b06e601e4546861106f629dc42a83d713761f84a678936937720445228a77058e184476b437b95ba1844573867d0d9a0edc8f583b916b2203c43491bb000e17cc55994c112de0dec0a484e70e4e2a8400781f3275a06c22bac22b00f20dcc56e8ae7261a15d44088b33137618ac308886f07921d1c3bb893715de21443c88f2d14ee3d9c51494f710f13d9e64b8ae69a5718ac0cf8d2a9e5b050c2fd852d1e593b260c58ec89e5b52ec1c04d33a42a2b0a64dccad158526ee11584438c2221bc3f08443126d15d6546861110de1f843b18937234a21443c884430c5618f43208f0b0a6e29dc2b7c3d710f114de8b4814309870a641c044438c225382115c07906e62b74573930d0d9a468c57d84430a6e18ac31d8ac309861c9c550898715664d2430686410c7a3c2c159863b158652a43d2869f241229142b78a0b0aea24fc0af85fb0e7226ec115843693770f4c1f78ff68aeb1834118932f0af605a439f827124f515be34f860d05663cb2261c63b10922b9c366871d145215bc577874d0aea29dc4dd84c303425314505874d158621244f289591ece2aca261cae70c7a1904785854d0e3a28a42b782b30d9a3f04261940107de4624a4849bb871223ee2ff88648adf) (ReplayFast.packedGroup 6 0x299c4e289390ce2168c2ec8b0b13f53ae6134935d10121514043870d0e361c643668c5b0aa23b5c7aa85a508aa33142ff8677033e10940378eb925713d5654e879115493b5e9598ae098b72abc3c88ab69003183c27385f2899f09a4404826910fa1ebc3c392b11dae220438687190d9a110c267840525c23b9c7c5921d001a20a47aa44cf8e1a1f6c3d787871aaa395c38d87190d9a4a3c203817d0cf2176462d9059099e200484e8a6724ee292a84ec2cd14ae454c52750599aaa410e57193b915d1316e947878728c9133e94788030aa24b3c53f8a511326286a221cc1b07ee4a3c7c5921d001e00340088947228a2412134c00704d2110c45584cf18b53cb613a827b0869110e003844326d209a49a78f2d203f4e0481a4f67859a444a796c00704d2110c9a78ebba6d21c8c81a4ca18b4e2ac2391c3f507ee4b7c007800d00224272221c2691156001a134c2691942110c3914ca184d2001c650871d26e936ee4088a42994309a42218c5b901a1c82221c00704d2110c796426998b64abc62d8007203e410c6dd826910261c9a62dc007203e410c6dd82691dae02b43668ca118b6288c5568abd24da296262dcf67112e316c75d8a8098b7316c5268ebba93a416262dd059293a3aec53f85a718b54166735828718b5328680f86cd000e410c76b8dbb04d232847b3cae922b229849e18a2a9943001c80f90431b7609a476b80ad1942288c54d8a5928520c8482c4ca1a03e001c8218dbb04d21b34650930714b64f0c5124ca1800e407c8218dbb04d21b346509479290a316a650d01f112e001c8218dbb04d23b5c72b86cd19422a047b38a4c9943001c80f90431b7609a43938ed7015a395c3668ca10f0e205489b94651ece29442a891f29943307c1b98ca09ecf1a1405682cd195a286ca018a929b7736ec44b926a84d309a482180070c1a3d9c7a1887d0f5e1f6c8e04f678c1a307c43e87db0f5a4702134d01f2086001c13487110e3a3b5c05686cd155e2b8c5788abf260e2a7456c8551112e11f49358a5b18de3034179883c84d3407c82187111aaa1c740038ed70d9a177c7b38adf158a25744f48ab522b22a8c22a85510d32159c2b58695191a09a40ac805aa7732b5c5568c59153549ae60d926b11024ac42028cce9ecf407c44b90430e22355438e86cd1ece2a1453e8c5914fd3d9e80f9043000e3b5c38e8711015a4ac47b353118a96183c705530f8a964822821d01f1cae001c366936927724d5460d918d23ea45f49179043261e22545628ab526222982987c0ad158229745588a2724db169ca3b522f94ea225453c517d95da22545785043a31a1b348be922f112a45645308c5b061e0c8c8218a0ca45f2b0452e8ab10b4e316c18783231412410e2eb81a1208547d69a88372a31b48bc572517d815a1a148be8895158a4a34551517d815a2b0452e8ab125a64a942d3858b231a316a80fce5715ce2bbc57d8685261e407c514917d23ea2b743a694c4a3eb47d45145189862629128bec0071dae2b0c9658ae70d0a29dc559855122fa1eb49369188a2fb1a148be9188a3eb001c76b8ac325962b9c3878aa108fa4ac493691f4a03f001c76b8ac325962b9c366871d0e222a8456e901f10f94f3e2338a44a61f2bec5778ae714ee395c003936d1836297c16693b915664d549878ac2a6ab4d5443e53b9a55e204c39051b78be646dc2fe450581ba14129d7c2c719354eb664d8ab2881702e4205538f81be0bda9c0c3f507ee3c2a64dd2cb19354dee53f8a3319b627e29bbc52f09f54dd643e86110be614bc8808880a6c3273c53a535f95120c7452d44cd810e1332391c80d0e45133e30884cf10fa1edc3dc8f070bed4d568dc910117ed4d4e299852f088e020a9a8c087010a1f0a9a7c7b709ea4d169a2934da6fe17ca6fec7b71bf94d269bf91990be546e629991b89a77029c69d85fd0a1617da9a2c4f5133d4abe3068bb12756133c0bc92ae9a9f22041508d4ea66b13d46ee532fa7fa03bc832532182fa061c0954fed801a003c7f68904a5d70d340e382eea5bf0fd41fb90fca5b30ad421752af8c1a2ec42e692df0af54a6e55a8ac51996291a8bed17d10fd4a460f39356a3ef47dc573526da4d622042028f0aa4d7100c44051f7a8c650328facfc914bd478e200919d00fd47062fb86771e0f05e40ad938e9943328470585f30a9615147834ca1a6fe184c307877505722f7465051bb82fa101a8c8c50b0bf914ee427853aa31f17b47dd518d85e61ad2305c4f50c1540be49f902ea3132c6452f517d880a100c9588f0a888718fc2218611126621f4440854b23e945a61fa903c9ecf1b34440887d07ee3d9a8accab50b4e2b128a8c9d929e2271282fc00f0022241276bc64f20be3b5a796c6111e59417e30c8f95256222043d793889fef29c45358a67259e318a7b3c7870f5e3e2c007800d002248747aac94722a624127a4caad154e454c5494f43810e02243d68407110532869c7801119413cb6958887d11021f543d7886f102236142f98d291e0f185c27d4ed78c9e186495888810f5e34cc85d4dbba56236ea73ac40310fd36ee43e88810f5e353e20290fc9a67193c0c381830bfa3e549904d2b8c7e184c66fc19f0ced24a61ac843691ff0ffc4b18080898f13dc26346198c9e21f21b9c3f70caa220a03cc0ed0071001e366930d00f2))) (q (q (ReplayFast.packedGroup 6 0x1d5c33e871f251e213c6568a3928a7325c50e53c7946e325c50d4b678cfa32dc5b3514596861b348a28adf15462b1465b8ff0a28b05cca1b928f202e44dc5a182690d9a451456d8aab14de2a6452b8a3d157611f41cb8d0b15b250245428311206a133443e87b9080e05f48e385d918ba280a8a2cb4302e61b348a293c7295a43d29e3ccb729554516a1b928f168621f43c393c714d6451453353c78d9a05cc80b8b43286e4a3c89b884f278d501e4279112a78f21f43c394ab0cfa4f1ca298cad280d50de5a18269202e05cc3668c1b286e40d443e947b0e3e533456f8a2b148e353c64b87b725dd5336943941395b622645425287a8261d5c44c9287298b325c50b5413a82629d2a54ce79151551ee3c3947b080a100ca548adb15322aec23e88291a162b643db8ee725c253060068904a9531e1ca5494ad295552ee7f98a66a96b313c55f54ad9a6a226453e54ab95823fc454f54a9954e20a47a4543784d250dc7cacf950b8e528e8948598a86f4d54440910b220e101485d53ff9cf22a3a5a1c26916861c7c0b986cd269e51dc72194172752522456d53a9a86e2b0457c93ff156135ae0db888b153e4a948a14b43a02e05cc13486cd0e4a4bf42ea8b432946389423984bf0cf20684014946712d62b7c530947d1ad52d0e13481730e4a175497e83452946385c80d8bf3091203e407d8b4307de4ea2a51c26902e61c9480b92fd0052175412a94ab04ce1b346c994a3294b29e44ae89a513d22bdc56f8ab514562bfc562932b28fa19f497494af297a0e547a08e8f117621e431c8076a947364c134802902e6390ca0b82c712d64b4ca4fcceb15b525aea44888b0eae25aaa48d4372913222c57054378cfa50da88ecab1223a2b6a4ddc9bb15c151f657b878d15fd51ee56f8aa31fe22b12a3bcaf715be2a8c57f8ac50f1a3fc2892d125147951be28c8784a8cf2ac45138adb14ba28246968a42a5374a6c5065465956e2b1c6658a0ea82350445374d6b8cfa35aaa2fce5b0f122bca4cdc99b14c1514e55794531525516e007932ca8a716fc553544d8a0e153a699c88126aa21f46999107054242eaa21c455154926ee4dd8ab6a87f254c008800f001a00644a38d3512f550de3ab888b156e3154552542989de183c2f95417a57e29ea9b3d36714c1502e440887d0f6e4b7a5b3ca2716ce2972a04c88110fa0fd41fb87b720bf003482f540795822a5469a8aa6a78f220443e83f507ee1edc006800f00223fb44a38d7d12f54afe4458a7482e709a4404817304d21c6480b934f147e09a43868ad70e322a6c55684550e362af47e38a05280631fea0b8a7082e709a440482690e1a05cc45592bf15c219f438c8aa50e3628b43668ab7101631fc52452bf84d2202495f8ab504d21c3456f867d0e322a8c38d86cd10164cac5bf52bf84d22024134870d0e324d3c44692bf150a29fc9e1d43f15014afe1348719269e1c6c38692bf155629bc5108abb0aa24f0c40593c7147a3c9c50153c38e321c3454c8abb08fa295c9dd8d8f14054afe1348719269e4afc5358a692282299a95fc71b0e324afc40593c7267228645498a351e4e27ea99cd339274b450474452bf8e361c649dd93c3274a19f4411847d22824afaa01d3c72775500689b88029357287454089ab14714ffe33e915500514fc650d8a371cf229fa6b8c8231ae227e44c989f49217286c528945f146e242c4fe53bb8e321c6c027835d0342176409586791fd2061c9dd5339943a27fc99c8a38a7bf0cac6734e89943628dc99989fd072e3a229e3c3450e321c6c02781a10bb204ac096867501d6184c06753c393f6286454a8a4f01ba079c8c253b98b4a16b44fe53a5943a294c26789fea57f286c7e48a50a57311545bf8c7b98f615aa7b1cf6314394abe33e8b7ea02f202c1344eb988fa323a267c3dd202d05ce134880904d21c3438c86cd20b209a43868173099e1c6c38c86cd269e364c75c8ac515fe2a8c56f847d2582304275cceb9274a49ac22a94e915e6202c95f526b956a29fc4468ab69d732a944468a7c9a1322345424c5988aa4ae25ebcaaf1556286ca218a369617005407e4173899e09a438d870d0e321b349a78b0b1012316482c8d931d7234240b98a19153a4abc54c41739aaa05cc23e8c5b1dae15442d284551fa6034c5eb92b8a0874f1c5344b0b84d21c649a7870d0d9a20245858c59952a2b1455f8aa729d22aea585c2690d9a1c6438688091aaa410c36682690e321c3438d84cf269e202462c8b0b0f0e364ca0482690e321c3438d86cd24d649b450c8a9d255f1d3464b802898b335549578a95158a2afc5538c5915754d3e2e18bf30b3202648db52af9aaa4abc75c9058a55f0fbc1f890fd001e0034008897b128e241462c89649d7315f46c98d551cae412475c817324ef286454e8e99149d3ae62be8d931eaa1e4423e8a251f92296a585c4cf04d21c3438c86cd10122c2c75c8ac7152a2b1455f8aa715761d3422a944c9d73170c5f985990a5646da585c2690e1a20246aa87190d9a410c267857d1b2609a472b87190d9a2c2c684caff15e234245514b0b8afa364c400826926ba15143868d550e361c643668eb9161649aa936c57d1b2635540b9526b8afa4e92585c345101205cc50c8a9d154a2a4c585937f05723dd413f8439034227ec4058a3522a717fc6654b0b8e9a) (ReplayFast.packedGroup 6 0x2b62648cadb1922522261bcbd9088605cc61b8a71282e29ac43e8c910f0e52ea61bcc37155a110c5ec8ccd153611540b98ed91e9317641ae88469db32af455690e7140933360b98c91286130de4278bd9088605cc61b8345108e175460d9127275130de5ec844302e633348938c37108e0d7476c9491206a21f41fa84230a5250fa61bd127251e176476c888b286621f43c3880b226e3d24a038d35186d33365ec844302e61754423830f06a20d6c648913b12d65342648c5d5108e0d741ad804b206a31044a983f5209a108c26c8541002246ba5eccbd9150a110c8674bd997b2110c0b98c9114e2505c535903510fa1e1c1508ff314ce175466691bb108e19d440580290bfe5054665835f13ed3246221909d1f52110c648912708864bf481a947b10f93ea62218fa9213b43345724fa98baa3244666c44302e6211c4058349250d32462218c9126262b02648d28f0cfa2f644058551109e50025ecc443099f43d4558444388860c3c5ec84cf068a45241a8835b06ba4d3c89b8c9114de28f47d48a02992344dc5f18c25146228544fb892d14cd30966128a39285e2872612c84f251e444a5f1d4f7147d133e2218173099e170c2cd934f0a9a26ae6b886790ce2059c0bd81a2899f110c5ec8173099e0cfc1a4834b135629bc5188a1513ee24b453385d529ce271a4d5c443099e48141a58349067e2f644d58ad7157a28fc5118a05125a3f1c54d84490baa42e24d5c443099e0cfc9b1834905e22f644d58be3147a3c9451049ab8886133c19f834b17b20c3c01494e71b265372267c443061e133c53792cf14ca292c4d5835706be28c489b9005142926ae5358a7102e627dc7e78a670baa15344e38679206a21f4958817d13271ebc8d344cf88860c3c2678a8714b22af41ea82cd1fba28141ab835f18fd133e9478443099e2a1452b83d5059a26ac1af8993144126ae1879316899f110c5ec8c2519222a041c884cf06ae0d7c4d544cf94a60b34540839102e627fc84e8a95199a2b1c7b284cf14720d5450e509d8a9a271c33c903510fa4ac40be87af24393246427928f17b232441ab9137222535c62a68bd30ce2047c7e884db088246ba648c84f251e05cc6b88c91138f153433c867102ce4dfc0d18087010a271c3f987f10ece1f226b8c84f206a21f43d78029080e05f433a85ff19964f0a612c84f251e110c5ec85d50bb24f0c6128a81186e294c1c882cd199a50cca698f6506aa28e2666c6d308aa22aca5a4c258baa213c2ec8c25192350cc8899137059a0d545278d711425309643e8787222644dc1aa8c2521392f665568bd9068a45241a8835b06ba294489b882b12164d3c5534bd995562ab45348a7f199a2f642cd80d3101600a486e82c7156e208c9f88349192229425ecca6915562f645348e2f155629a41ab835f27e1333655585c30bb238bc5ecc33f06924fc2221c173088629a453788470baa299c22a85c314d617644fb85a317b200a2221c173108e17642ea804d0b8633342218d93101600a46f894f5155a2b5ca7bca051536288c496c32b125953d61cb82c729ea4e96163884f274a444c5639339186d4e965498aa7274a2adaa7acaab29d3280c7918a209be30aec1208243035647340ed843904fa37c2810d0211531534e52984cf14394f0e4fa82cd29a5110e2e185d5206a21f49588c1f0f0e110a666c173108e17642e185d529d24a3c6668aad15ae281455e8a9b08aa439e7e38028999b211c2ec90e7150a30e452b8a0301ba0b3495a8ccca1cf211c2ec85c30baa38bc8739433111a4f0aa19ceeb2865439e42788470bb2170c81a887d0f5e202c0148407226e4d8c0c194d30bee17fc4328ccb21cd53a60b988470bb2170c2ea880b00524d8c16394e71b2653d4a748aad150e3d9450254f580520b1c40593631dfe53b65428f65140553a6163884f29d25374a69832722262a02a6ed363058e5372a74c04d127a27244c28a7f13fa2a4c553847d0da64fc4856cfa1181a06cc85654e7a06a22ac43e92b108061014a664fdf87aa3f7aa71ca2f13e6032c51c54e186220c544fc54dd98ba213ca69d11313fd38be53f89fd1c5e29445538fdf859a3f7aa68cbeb144d533e5408ccb13f153360068011225e4ddc035850b029a17da0aec6d3189d032e166807c814b02940ae80caa95b0b1c81f54ab94fa33cc4fc5437999627da5a1cb4315c1144628c85110fe550be1cb8ce6a8171b845105187947e28dc8c38a3ca23b447457253c79eb229ca82cca1d04d33d6455f417384d220140b9501781f23e72699ca2d1eb22bca5a1caa51dd633120b9c269101209a44038b43202e28fc9e38269155a05cc3668ad7206a21f4a05871f153634cc22a8abd285e1edc82c542f90fa0a847c5817d238e1764a17540ba78e40d443e82a116862ba40b98ae515ae405c51f8a2311322a1c4a98f8b1eb21edc57153c796862ba40b99430968709a44038b42a28b0c4c19589f49fa7448c00681629f2b17640d0835d238e021c7f44e8d9d1a3f4a5a1c26910122d0a5b3c3d31fb92d0e0b9826916862d9c7ca8d3296cf405ca1b9137168605cc134928f228a1c7c5b38af715be28ac5308a470626079c9e3940b1a4d4f1e7ac8af096cf09a438f9137282a213c5b38aab14ae2aec2a88d8115b25024a084b6784d21c7ca0a928f226e1b345b38757278e)) (q (ReplayFast.packedGroup 6 0x11f42d29215226e0d141f78e8ca65f29e416b9139257d49ae53d880524bf29944468a788e1b20143864f6d8baa3f02386c1410c7e364c31e86410c560b5c7b68bd70e1a2b1457f8855130e2a8c2ea913915ee51f443c93b1068a201c42391df0d9a1c7c99794a4a27336cc38c91388e1b0b5c320863d0c7e18ac7b68bd71b261c3442782c7195a3096563888b15811c3642782d71eda2f5c1638d931b663094386871b0e32497c6568abaa4bf0e5c16382d724be2b1c99c8a94a4bf261c4fd8f231431309642782c71b2644e46128cad24bd309602682c71b260b5c3478df1274a211c18783451849497e4038abaa27317542a68f991d13012c7f24db39e9206841ae85d91db61c6c0278fe9025a04ac0759123019e0acc1f7806697af2cdc55a8ab7045636cc159868f17ae3a247a481a106ba176438d8437009e0fbc7f44e898d1e0134744871b1be30d6c6f88f9897af0acc38c85d51b463e643d28bd69edb49ac7b68ac721ff2a044468ac49edb364c97e90ff1eda2a3c57f8adf10aa0f5c4c3887915461e1c960854d24bd3db6988888d1ed943fe97e93ad22722a3c4c38e7921fd44e64c3913927ba223453e892b1bca1d1ca6253dd95222a9473c8de514594eb697e82c7275a2a3c3448a0ca75b0b1c1cb89872692223453e89f90baa02dc16f830f20cd4d265488f65141d44e689c8bfea623201c570492b8e32153449551af94e6407c8d3513b930e2a62889c00d0022003c4038904a2072014574501f87ea440a76dc35d0bb6419a59bc00d00222cda6fec3d317d1251e0068011001e251a6a8c32713e92cde007897a92df1e245574769900a29e2344c38b1ec91a1e3b092e689930e2c1638f651cf227c2234c80714dd05060b9844315ce29dc1638d511db619f43428add15de203457d8397028207c460d8a5f08d2132434387691ec217ca343c1f11bfa407a264c61326fe2d049ee8dfd208a3c2a234cab319ea282a0a0c67d0d0a1a243438aef15ba1d8453b880d15f60e5c1638ac3156615444d089e512b21324a4e8aa12622169459b807b0bee11a435581b3072a0b8c05888a908a222fc133806f26920504a6f896e966f169456e880d15f615444d089e512b2114459b44c9941602dc79182df05c628a418781b305761aac12187f30992013259bc5ff26fe15a42ab8267166d3b6e2218edb15ba2034a0a507d856a07448774ff1816e3f1c83e82e29db735442218a77058e2b0c559855115ce4b2c4f289590bbe1a3c9d6885d0c223b6c57a8b03265e17cc7f8942912663d844378a0b12423f1c665815508ae016a7f8d375263a200a76dc551235d35462218ae7287e2174889943f08862a349658ac315663b6c3088a7707160b1c2a88ae722762bd46a8889315de2bf497487870f721edc7f88f0b1542512c7b28a0aa897175c0cb86749aa3354453b513b858e44ec5ec543f88862b9ca0a868515de468ca1dc8ab26d150ce232806e96e3175c2a68b70a85f22ec45f88a111c202c416f82e3064a070aa0ac44314ee4eb657d884f058e4eb260cc54918314f9e05c8568a65f1d6c0e08b7c998f4c7466340278daa009a485c829121522be2d388aea00716c48014fa59f4a4cba92fc76124bd405e0099016a69f208c9f346db8db64b1a863c0ad2875179e2a985e6980b1f2c9a746198f6218648628c0510fa1964863527d8f6221f431f864910fe062c863cbfb0d96431c14c874525ce14348cf504990520bdc07080df24f93d9e4168f669fe31b947f84cc79b2e4122013ccc7004d22be01188ae8d2302b4348538f905a4e3a8afc14b22bd399e0568e66a65f0d4c99740e79022039a9ddd3bb1e915026414945888c3125c230540787d2512a804c011201136fe4158dbea29b1ce48a648c784be231a5c9c82d17253fb60088fec8e471c8c8da53f1904a52f29f3c6d5295d4f0e30e94c68f2b1a143ca53a98b6e400a905c33d2415179e42685e69f9320ac7e44c6f815a31ba714c0ad1c511f8e05687e291ff1ee447f5363856a52da9a7c6ad28bd4c5e3bc8f74a62716e49eb52db909e4b6a932c34124c93da62e28f68a4671914919513d8a9a44f24dbc827136d2cd61028b34a5e302b441e4e4f86d6393a76cc4131db1324631d8c90a5d318fc43e4b0585ae2c127c7c82f1f1d4a1e43892f08b2314c42c852698c8a49a28cdc089233539be43892e882f305e4737456184fe15828d7c8032277216442a8aef11562bf2877c35921dd444e33e91dea1eb10148d350e7889232fa867c80d1509110e4028442a19b4f9c52c4443900e110a85ccab71522292457f8a7b295a283a6b8caa31ae2298284ec5d91f5141362ec8357108d3ea61af88469db3538418d89f29ae33f3c506408ba7c6022c3a1496b83ce087a221c17308862ad456f896b0b8635c47a4880b108e2834014834506b602dc5c0ca6114564cac5c04d719922389423985c30b362b7c57481731ae226ac9a74d7195fe2e2c57b49ab8a9a26ac4234ccd858e00a24b5c443156a29e44b58aff25d22b1456f8ae917b20b1c61bc80b148d2f664149112938f17544238d71138d25ae46a844382e6110c5ec85c3192230dc7a4880b108e00a41a2835b286225aca334c918b86166c8948e24986f2f6422190dd25f92f66221817317b230dc56b8c9115762a6423e8adb0db220a4a488d0b2812) (q (ReplayFast.packedGroup 6 0x448919087094611bc8108309227a0d2ca985119869244620dbccad036d481e036860f240d5496024835f02c5503e40292fca4c3498449f8740a5374a6c8b64e898baa36b47a48e888a6f151c33391ef271614dc03753a1923601bc82392ad281e4e8480448c7aa4606dc7fe88c714194a6e9d6929b2552231c6658c2484671c646f28233297e1fc43f9829b295f3f54a5749239246549420755378e32379411994bf0f4a1fc2a8fd51f15fd4e862a084870c2e4e82a90ca812a422932a05c6412a351fd63fa8b36a4ef151431e87f1057210949bf86768feb242490e8947026e380c78680dd0b5202dc18a87f4984f309ca058a9897c74acc3c88be298b349dc6aa8c592a6d3ae65758ac71d722a92a9bcabb16462b5a485ca51146e0b14485530195762a6456b8a5726022882352c6a515b151766f5877c92172a9c4858aaca4ef49dc54d53bba77619049d24df18e3637c484e804ca817502c56b526da1860e1a4d7c9af257a49b25a1cab7252e2d0aa04d45d10ca1d3468452bd98b24af299eca9b152a3d54a044c879cd2321c1ec933caa6b2a445708a63149228b41cf94c1058a339aa6ed4dd0bb219c2a99ca87150229f47f98a84aa632424786905f128e2cdc4968136aa5f0af4136827706fd54b613e81daaa574bfc0375469a6fe51a21e8c3d125fd54a60428089053643ac1c3837f047a050c3515527958e298c4bf8a48aa4b0a4c3f85523956e2b1c5318ffd141d54867fe89f8aa3f2a3c53083d92685537633b94970bed52fe667921d17fe380c4848b93026d4e2e15592789ff74e2c0db85510e4a3fec46347259e920d740d085d91fd208de3928237086d4e961ae81a127492d0612b8b410e854e2e5758ac71dd64a5c6318aa4a24b2f8c56b5021869232d45fd830692ff351450741c5809a54744dd93ad0f7e364c6b586cd12fe47bc0379407056a185c12181c5281d25fe03684e729ba40241f4825912fd35b60d085d90ce935ae6aa92ef1ad635b456b4d6b836e231c72d8d6b2041372e1ae81a10bb2049a4bbc97714a5268ea3b860f26fe47bc4d183eb07d240249c593350e8e1e1c88e888b2a3d268e9bf8e091b96268a03dcb5900f6503c12f93ad28ee4764a5f89431b96144c3c38389075619c4a8f85d9118e449467ac2c519e9231e4458a088f8f2d642f99299240e268c00788c71bce09ec3e349a3a81e13dc03d860f08e237744d193530941547e5758ac7154a3fcc57049bb95d626ec8938ae0a8ef2ba456f912728ed54769d78a62a8ef51dc5744d71958a35c4574551ba82a05248ce92c900fd50560428087282952060a483fb1f764dfca40547ba8f62b6a8b6ca4922da291aa8cc06b00d21e12a8bc29f0e89316e62d8aac92a325444cc89dd117954564a4899113aa22f23c0c5190f01544e01e80390b4154465238a61058a291c5308a0d2a1f0c5466d54a581e60d2ca52550d8562542e0fc8240a94b529474d437b86f629e2a68cae915be19f4a6844c389860e12a84c80b005224f44e489851dfe27f461393331f41541e1fc9116aa0b1fcc3f48295057926be4d78a98a9772a1ca5d8a4c935f2a6c7aa8a19135e293aa81c7910d0a1b848065501956a28345238adf145624b455152af837e4abaa7fcab515be2a8c22a92aaa9ef1d3452054f581f6448a9a3d3470bf9539e1588240a95752ac54254df950a52ac51954dd83b649aaa69cadf154653463698b7ea99316642cd8099296d531e64b8a14a26b17f489a85f69a6734cc57054c5869236c2087c041021d44661fc9118a9830c4418c8a109a6729246998af8990b0c4464254bd83a21aaaa5dca171d322a22a5bc55b0bf952d613d81dca95f0dfc1e8c27f07a12da613f8b68923f03cc48f54a597f60c22a2fd45f264952464249114a9131b54806547b950a519e44c8ade96d31e14a378b68a8bf17bc1c14d49a10e448c6a48e02a8b33eec1314f9b905211fc7cd51e38caa10044404b458802478a47fc8ff02962d128f1c1492592478aa1fc3ff25da100400894c0a3c7021432a941523c550c61ff8401199d505627b86a091ff1ee412e88ff09ee1d129eec84919dd4f5627a94c9205d49b65538aad1556316c54986d324d94f3621c829308654ebe9ea8a60a75b08ac55b53a58bb23fa299cc84f10aa2bfa282c1e70a093e1e7c38306a4d7090c11f8291041944ee9e68a5a97af202c51f499b9406259c52b437b951e266c51542eb880640f20a0c1410e1a2acc5738a770c8218f431f8f0b15fa0bac1bd8bd70cfa1a1456e8aef101a4fcc881c2b30ec21e943f54bd78c7e2bf442a93ae86f71c340a0863f0c8218f47858a7715ce4b2c3158afd151a0f5c1c58855058e21e48d188930f222bd41bd8aee8e1b05043868bd714e219f42344bd78c7e18f4320862b220620145eb8ae928623e2c55e8aad0c560b5c6d982b3140a3ff452c8345100e0fbc6aa869f086d2f5e40282d70cfa2f5c9359339100e44ec55d533985ae44e44038adf11162b6a6d6c35b1b5949ae33e9310a207201431f910315d62a1c4468ae8a20718fc33e9311100e342456f470d828218fc31e86410e1a2bac9359103155a2af416b94311b6644e45028a9b1f8e1154997c80715ad49ae543888d22053a3638d8fa88e1b050431f863d0c821c3453d926b100a29a48d392cf14d60b5c737932f14ce) (ReplayFast.packedGroup 6 0x4bf23e3d51b0f8e09f4979476b838a1dac38386fb0e12201490394c31016153c0348d1716b2033c4a78d310f6a491c6e5953096b32d64704800d0ac240c2698c94f0f6a43f466780112121253e4a784f71bb9345ea61806910160214a0a940b00fe457c0be80d10bb219e23b5c805038a481ca61876b28160faca07476b967646743e3803b0ed613dc00887b51bb92d0e0a58b4316b132d635f87ec994701ac7114c5988aa39125f1c25307092dce29590289687464468b4b3b879a2fec5b686c2807700ec01e86c6963f17cc2fb8149079a111401e49bb891e46fa4d7c495163d26ae1ad81fb055e08ea4d1d31b15bd242e008800f2a25231e35192f28feb28f41628a5683ff2adc55281ff14911f1e8ce951b20620044007803d03491efe36386c1053e1f12392c70903f61b1a386c9630f6a003a0d2c1a519f514de3e2902889731e2c55744a18d8608040d7928323a1110e30d91eb12621874490825728bd0f3636390eb0d810956384849b16e609521bec52f0a561b02161c6c30a661b1a12ac49b00761b1a0e2c07b192218fc81a844307fe1004014880b100e23540db92b111564bb4008905f001a3e2c0e289652a7a1d3464b8f0c836f01ec403880b100a18fc2219035080221f45b683fd07fe3fd464883cd0baa09540db85410f6e14bc33886790ef617f49bf814b06fa49d41bc94972a4a0b0c14081b303b2005c23784d30d9a4bbc6aa869728f506de1fe928f08020ffc891800d036e54940e243cd80f6235440388050c7e21f43c38443206a3fd464884a10f6e4bbc1e69532894310041ff894720be3e2c7f9921c879b226488e42339db235420e2c40107fe0f4c09b93831a9106de20083ff07a604dca188d491f1634c4786407b905e00a403d870d0c76110a03dc8071016201403d863b0b8638942cd8233038a0f3480d914904aa448c1f481b6879b18ec2cd823329ca0264307937f23de12e41bf83e707d2532485d81a1046f149433c41c580f618ec2e1859b100e0714a078719135508ce0a481871641071603d863b1c4a170c2cd8807101600a440294e5013217fc309937f0bfa12e40a481c529924bf4a9e9261184e53fc94e92f504660e7ca5d4233a8124bd20e2c07b0c76389404c85fd0292170ca72937f0972184c2ff84730b36201c01488051df2068ca0792610cf24a746aa854521760f341fc8c2706fe0e240e2823314fe54245494233a8122a940ffcae1145a24b450741c590362ba457f92c10d6101ee405880503fe08cc03d862b0c7a19040e285d522724eb4a8e90090a6e3a24420940723de183c33d81a1118d07164038029100a07141f4905f243a2ffc7c58e0321fa524459b41c5900e202c0148805038a37c46d994ff2a62445c11b41c5a75a51dc7fd951c80f707fc403880b100a01ec2ea8dad229209540db83eb07d240242a086710cf217fc0d0929a836f47bc590919d038a0dfc0a481430f7e1dec9d0407b83fe08cc403880b005220140db804f29fe01ec9dd823727aa530c3b381c526f20fac3fa42379216309c75c8c5917c628948a286a4838b481c8ec407b900e07fc119880b100a06dca7f8c27009e364c9d6951d1f2a4aa46b589a3046e0fac03d41b783fe08cc6c98807101600a440287151be2547416281c507d608dc94e8d55036e26ea11bc9a30f8d07160ff8805100e202c6f8947706b608cc590919d0292050c39281c523de01bc15a8430838b183c90381c50be508ce1f3834518120c1411b82330c7a19049fe4233868a0f9c81082330342175c12a83d1a3de10ca11bc29705220e1c21b81a1218508ce1a283e7100e202c59090211bbe3d240d085d9280608dc09641ff900e202c402940f03fe18f432084a107a2175438c854d108e3f94491823306c2047c7b6918f26fd08ce38c89232a6e08ca250c1ff0c7a503c1e885d50e32153442392051fc90f460ff862b26162014a2443cda2322cea0ffd40f100e202c40283cd094207fc1e88c2729fe26bc97a43d183fe201ca0784a1100a0f3494e880b005220bca9e804d16860f441e9953887a354f438d88071016201459081490286525c1e894bf0a8a537433c937f10860adc121827d1b5d0f4615895290fd637b41e887829687477c8498ac515d2445455a41ff900e503c2508cb503fe15146518f550bfe51045a14f558a8a02242f991830a5e49026a0cf551535328e403880b100a20bca808d410bb2328a6a0d1df15462b146a08ab4938f15445a444a18e32271a0ffc8050052201c1e69481196a4d4c1fc919d1642503c25090a52042525c86188430cf219d4186854b0bde07fc23884470075429665a8807100a00a41e6948126a60fe41a58f151f3a0c1406981df257a2bac55b8ac71dd64a5c8528aa4a57b201c6138805101620bca69933d257a541e4468a7ea57b309c95e54d39aaa477c5748ab52656534a9a9c01121fa417c667800f001a3e2c786839f12ca1b540df83250e9a3eca65ad481281e201c38d91192a7a271c59d85452a0e052ca4b90c30cee32d4307937f03ea11c415b93530fe1541e2fb85fd26fe0adc61050219642430c1834b3ba24640821e6d40f100e202c40293d5240e541ca6182570ece4c9459d9379079a128c89e953b2a7a53fca209534aa7b1c6c84e553ba7aa52fca8d83d32a3e54e6a209526aa0f201c40595072902))))) (q (q (q (ReplayFast.packedGroup 6 0x17cc5d8880f1012185c9b45205a46a2a1a8e8c30f25e146fe43e87ad12a653328dbc6d70dba2a7a30bd1b70a96151427d887d0f5e185c0c18880a36f2ec430694270cee1744a4b4e11856a38428ced3a91419464619492f0a31f0adc0e78242a05b013c0914dc18da21b7454c4b21856e090c13e87ec8c9f28fc1cb8ae88c332c8430c864e96ef051c89a464f9642193c9d38bb12626029c0c08499092e2ddc01e907325da3702590cb210c7e18348168880a2bf1bbc54c502d8be60df481651398dca2b7288ccaf70dc62b7a816c5f703062cea590c8130c7e2eb4306863f0be617dc4048e55101e1ca477c8881030600345904e558f7a21f2594c7bd1ca926be4d780109643185c5948b2103ee1eec8164b29965200647859115912a43f2690c1951a4142ee5778add0e9a2bea852c6e90dd6286284dc1fb23a5273e0df89cea123122c2695073a36e13ec89a806b2255417e0fd86c4a08f11143605021880647c2804cbeb142d3fee19289f08ca71a147e4460b8ca61edc3054f95801a004401b4f2f9e5e1d127aaca05157a29c47ef8a589df3194c6014b698e022da276ac65512a53ae63da8e549c47126c1e64e0983fa0d246efd0f11b35372e5328d6b94ea226453c4d6786fa11141e64d51aa4229fa5f2c7b50e89210610091e30402071442087011ad24ac45b4c7a723a12106420820116870fb481a4b21802e003c24d87bd1cc126ae3de8d6692ff1eec24a86c0908308040e2863f206a300c40283ff25da50c487e8011001a424212cc01112fd080612c864104011c360428b728be3311c00742019aa20714100870104b234c42f8800f164117c63d582b3186637b425dc66724f1080612c8641040111c628a8470846309b4131420184b2354410081c51016201431d863d04621c2437d870716d2013c84391232a6241cc9d242318c7a2cec1e6870d0c7a2d0c5904201900a071410086fb0e12354412c880b0462210431e933125e652d4a034231838a080438486fb101607643bd87071aa2096431d863d26620fa49568231285a126c9e28be484634dfc6a881c504b218f499882010df61dec118801509761af42228d51038a096431e933107d218ec40582010df61c1c384804f0c56426c01493a5163e5404445952289770fa49e284470be213ac9404201838a09646988b3b266214dc5f2894f079a354440589ab002e4bcc100838706fe201c2f685f123de1deca5a835b048212ec31d82549357071412c8d3116764cc429b8be5079a00f43fd848b06fe071429b8be504b235447a48e41101618ac1d68807276a076ca9194511356222ca804d5184b20714a0787011a6235446238641001d35460e28259281e1c046988d510f3e3adc3208d6a9b7b2a3c1ec8a609b67294c4bb85869ad72cec5a191d09aa3071412c940f1aa202140a4818b16e53546380880b1a62201459d8d510076003429b8be49aa31c046988b3b00221eac29b894f100e52bc3f54d318a6214d43604d1795f22b843728aa496d340c43da825d0e8a17c45b484c296e751641c34b438f6a09743a28be509ee00f2590c641284225fe006803a929f0a5414886c28a6f0a5c14d86c284b3071412c85370e021ea42a2837d0fe21fa413c934c8ed72aec52b8d45140514de12c876b129e07143b587090e0e013ca078259118e201429b88070052202c043860f26fe47bc129837f07a60f9c9d2897e963f2ac44ddcadb1412289c4968a9e8ed7503c0e28259118e201429b88070052202c00b82c306fa3d240fb8203035617cc9bf939f208e1dac1e9897faa0226ec4bf44b989722ac24bfcac712fe298a4ddc88b184a29746a28a08929f17cc2919182918f1264712476b8a8226ea29bc1c504b214dc0448805281e1dac37d877b046226bca16814b233a17f41f3852f16e51dae0e2837d0be617f4307814b0106125422386c10a521a8440384708d433d242ea84db1b5a012a16cc69b05b2200a29bc4f50f664d1212cc1c504b21c0429b86a1002e311c007814922691a860e282590a6e1c045a1803b163e51a430786a123de0ae44a7801107d6308c6de46a1838a09643808537168600eca34876b129e1a844658445227a231a4a7c701010a093c59d837e918f1dac0e282590e0214dc5a18b1f0bfe2d64402880b0d820f3436387ab0292201c1c0802907a60fec103953d2a3e549c44694ab14fd1dae0e282590e0214dc5a18b1f0bfe00eca348b59100a202c94e838904ee15843f587ab00221a844038149088a2c8436383d307f6081ca9e951f2812549a29bc79f2986128612b87670e7d096629b8017100a1dac0e2880b100e44d40a4800f25e60964384884103ba09eca0392fc84b3005c89a8149001e080412c92f3100e202c40287bf1676128414a837f118e09ec7a481dd06b6090442384c50099231e00b8ca309f617cc2fe86130292231a29bc8050ed607144a786fb0ef61c244058b4303b250b4a07946900da4ab41d6933102924fdc29b4b598ff6389229bcb43285a1c2437d880b03b220143bd85fd0bee11149bf8537049e4e741c1494f8ed620140e287bf10162d0c01e8b1f088a183c9bf86a1010a2cec403877b281e4ab48f7921103b11f1e76a8ae08ed707143b587c70e0e253ca61883f238e05f400792f304fa40c24a7d51b0e191f1e3b58805038a530c3e38b3b07d6) (ReplayFast.packedGroup 6 0x29dc0a08a5f0e462bea18dc31b14151c8e522881515ce213c7b38adc8bf305cc31f91050c7e05cc3918b4302e618fc2fc943a968722ac31f8b45208a200248cc7671c621faa391c63f02e617e43e587231101233e31f8bf726e2242c0c3818317e62e8c2fe85c1013117e631f92e90c2222aca1688810bf234a400688011136333c89794290e6a23922fcc9190bf221ba425c5411ba12006008945a8cab448c84392f486e7233c5f4417386e605cc32a92b115e919561b98ef9010e18fc3e5865517ee21f49aa93910a5e14cca2f94aa8cab05cc1b987cb0caa2bec31f880118364db2400c60b02e62acc561855106e63be49658aef0f96195457d884b15ce1a1452f94310f9605cc1b9865515f62d0c9b646559df218fc9ba437382e650b431f8f0b06e647645fb437382e650b478591e314ee195452f82cd2892395c942860b15662b0c2a88aef1e8a05cca168f0b28922bec31f887d208a1e9c9b641738c7e52041b98173237221f20b9d4810c7e0dcc77c81731a562ebc400923f251134ae4009289166f225c5404801a90218fc1b98ef902e62cdc4008baf8f5a49dc44148018c7e2cdc60d948106e63be40b98801251221743058895231a48bc9698a5d059a2ebc18b83210646290c5138a092412536c94582b526fd2ebe3058ab10b4e18fc60d8a5d015a4bc458186df236e289c2a08d2b00de0ad40e890ef14121abe06e82f90d5e162a59bc37329224a221b9d42d0c7e0dcc5fb91d912150dce944942d06e62594822936686e750b4a3d94af256e2cdc90e8abd14a62a0434291f506e61e1c5d78a1d1f2b1b7c8064bafa43a06641fb860b154e0aec0828929086a28e44ff838919e92cdea40863f256e05cca16947b295e4a243058b36829b18fc0a64b3790ba21f44408b370f0e1f0c1e985a7296e41148d39087001e3e2c70182cd1f2a52ec1878321175d52ee7ee92f112121b74a4e8946a96f0f4c9028ccf14ca29340be82cd297620e49008b63296d52ee7ee92f113f21b74a5bcbd314f92ebe5d78f0ca95f18fc60d8655199d4ade31f88812512217495b887c966f2cdc8228a7ea9572e8c2e294b6a90318fc7fa9480a92711249c25481a85a4a24a3d948129234ac49b65481a3c618fc7fa8ccea8f7225c94454778ea61d5445f545f87fa22024b2c011001a003c4b253c3955e169c55f5367912e2a22944d42d0c7e4a245fb887d23b2242c5b6852f272246e45d185fd0b8a0ff42ad5289a5122bc49e18ae928be395ca3b92b10c7e29e43058ab5158a15449b48c1b26cd51de944945f14f250b430593c30c7e2ba4562915921fa1954530947728f64114547547b863a3f7c9788a0d0dba065c5e98aa2a8ef47d49b4545fa51250b48f190fd256218fc7fa9368a78718fc77c887d11024ade3d38722a5135124a16863f28be4a249ba902502994a26a24863f1102184497492890f8600449e18937256e44d2a2fd44925d218fc77c8bad001a004400780191136333c7fa94cca51318fc3089288a8b3175c33854498c7e2204694c6111a5151061c58ecd285d50c658c8a76a85b18fc97482a11101509e8058aa2a82b544455a5371a6e22fdaa05c89714c9502619094038dbe4bc2494c1951251358636692f08cab19546b053fda5a629d4576885915b54ab69568ac0a7ab111424d414d8022003c0069135225e00340a684faa7773f7454053b58eea1fb29d3c6f90d814e860fb8832a07703c481d51d9830e060c8ec8ba292170034485538390ba477a9a9c1af040d4d1687781ab04194cb6529831714714b8652e8317148509be13782629dcf10149708ee726594cf60fe91d28c3303bc30c509f806a00c484f8988a5534aa4539528383ee0b0a7b8c6f115ea4a0c56d46f18de23dc4514515fa2722bd456d86e9153d44e68af913915414c6e550845515b9457e371915ea62707440374b0d863a2c321c6c38d114d216642c8e86a6171bec1e652f5826e2e9478640e38062038a979c7091d714bb6218843723de482413f8165079d4b5e6e08a9b257b1ba456b52b592ce282a760c38b1d814ab64168a5c922b20b417a89151d2d4aa65338ec714dd4a6e2398e96a0bf1c2c82f48cba36e2a6c3778ae48c17182c465863f2925481e6df8f8a98d307f463451d9a40e17f2783c7a70e061b125d8c34700925432595c9b51e9626c2465c60b1012232c306863f0b9a2ec44078b2b0be613bc9b4867523b2407c78351d987da476294bc0491fc94a0e3758a269e1f2b7c7878a2a9eab3d54543526195be304457449e3958a28345238a61065e278a583cb05160e29126e9d3e51ba627ca465c60b1012203c9f993690c1a17345d88dff0be619c42a088cb246b15ec40b8f12a423074411d52078a56111489a4dc786b2371a0a6c06b09d601fc0a6464f8c9e29c28e0c4451ca53aee578867f15bd1dae52b92b50ed5185e02584d68c17185c30587a125d1182e305863f0c2e2024a14860d101e2cac2a7936923822d161fa87b9110523fe1898a5e8c173aec30b880911fe182c5a28f0a9d7718fc30b88ab101e185c404860d16563aea607caa3158a303c56f51bf8e8e1d0230cc33d060d185e30c863f0c2e1834a7946178c7e18644048617237e481c96b51bf983e3fd48df52078c7e183430b8dff101e186440b918d254e225454f8a092752290a30bc63f0c1a)) (q (ReplayFast.packedGroup 6 0x50142a6870309b54a2e32a8972a37b01a412b91bca513291c44a8a429b2b05b4314450f8a1e145433b40ed8b9201241a980f101da365401e4d279a4e29e41668a60a4ef03c407685f1007149ae2cb8189079949562e3923f89221c1c8d9c5991a620f340c4859ca32b06f434b5193a3661b1a01dcb13092e07f437f82c3267a465401d8d91232653d2901cfe5010e39c48fac6710cf2059c0d151e38a66136a063c0ab018e15a455b51d98baa36b28dcc6eb25e127464e8814d13d90e3e531814d14a90e361c7838ca02b110480a51b7859a38aa87dc47321f318bc74b4eeb9dd605346484ee988aa480a69ac49b1b1a022469a4c91992213645534e4f9dd2393c97c4e699cd2298286fcbe926e60bea726ce4d15fd43665648ad30e9a2b3271bce371571423683a856b1f632a8c22a8ade9def152ca824eef8cfe45d26d4c60310c934d63d49240992313646d44bf5951e180c53f4b39929e30ca4d9c6471ded243e32286708ffb2b8416b84a513da26a44b08ab70c161ff457e86e90b624bc499f832f141e2ce42b5890f05b602e4058869919ca40443acc75913652ce655b8eeb0aa6423456a490f8b621ba49788fb1082626a44b0856b0ace0b6c058869919ca3bbc42f890f11391ff63fe84a50c162b8416b8bf521b22a445758df10e023d240ff47fd992212943058ab715c227b44d4896115f2345c4028aff29de1d5c34a869d0ffa1a0c34081c1167215aa648c4a51a6a201468b8c9115fd34d655b85b3141e12943058ae117ea43645488aeb0e023d22648cab70b66283c252860b15c22be469a875715d633846488a2c9f630b5c37485b118574fa49784bf597ea0e7c7414bf5894a182c55b8ae108262fd4a9e8a2d064a06fc6158fb116fd2fd65079349016e16cc5fa50d9956e1ab433e86d3038a2dfc56a81bf0aa628b4a9e8a0f206b02dc2d9856a89071c1c3898aeb21b22b8223dc47708f62c7221ec43d09053e967518309060e191c3218bfa9c130c5c6dcc6e91ccd32d63848e08980f0df427d4ba79dda545a4f7c241047e0ad40ed44fd980e2c4c1f88b6c8607122c22e84d685db01241ac9035057620848779087032a0bb413d843885db012407482bb06b2208487781f705da065403789290872061c0b4812285db01ac036854903b611943be8cb509ad07ce1fb843281d3175c074411386b201249a2824081d336e4408830301e203b440b82ed0e3e1c7438b85d706b2012408980e90ef613f40f881f30c8a4c0c5e040e9860603c407680e905da1c7c00385d713de053c079835900923e945d382af053a08e49b181c700de00e422c84ed28d92e9e8918411091a0eac1c2825704be01bc01c8459174d3e961fa90fb22453be632b859889fb175c4f7830301e6205c07482ed0e3e001c38b8049002e122427e84d508b2482403781cf26c64e7410649ef86b2030c0cd8e1489fb4c0c22385070a4613f2089c30301e203b42eb8359009227bc0f9848909aa437c0894b3d95ea2b9c59e8aee8227175c1ac81131c2a066c773411386b2030c08991b683e700e40e381f32246123426a8527203527be0d089ee9caf4d8c03749ef86060bb438f80f10e3a175c1ac80491c2a030c8db84590146071c0f9912321f607c2181c359060603bc24380c3022627bc2a0854722460fbc8db49ef8bae0bb418188110e3e1c740f88bc107e619247d244878bae0d642434303902e175c1ac8049060606847f44007829a001a181c2ed0bae0d640248195031238540618303097e2f02181c187236e0c0c05184590a8e1352181c187236e062438b8017060513662a9855115710c0e2a384d5186a19ca176c0e90bae0124181808701e2065440a89ef05da005c87c42ed8bae0d6418181951c2a03a4077804905da49aa181c5d706b20c0c243c1a11c290c0e07485d706b2012406380bd0186044c6ca80a306061364243848922460404157950a9b2b005c0e38815124e003c72b848d21e50c0e0518459241201bc15a830281d3175c1ac80490e1640d40749123091e3be426d80bd0a52301c600810081d31c2c1ac80491b2a175c0748187032a01fc70a848b0186136c26c850f236f482496c806ea06b07ec15782409ecf123c29e84d686073d14120842f060608327a2c089010a0abc1208bfb085d3be61ac80491c2a136c26c819b0a1e3b9e904925500dd3b5640881f09caf00e40808e31838e07d411f4dd19b3607f48784d4f8a5214d433c4d2b85ae00a2694c55315a9324638488051e924bf2485c59b01e2242a5d7c84706aa292455b834914c60b141af8a0f06b62a44402903f15fd2e8e3018cca968720240e2484f8dc64bc231fca810b4e29fa305cab728862b820b9d31b15650536305863f02e6071481a8805175a395477c887d029a353ca5788991dcd05360b988070c1618fc0b981c5175a0534648884124fa20146e5884f255a297416693fc909f182c0b988410c7e071493e8805175a05344278c91262a372c72b889915122a045268a85119f20b41668e86909f05cc403860b02e6210431f81c524fa20145d6814d1b9629841668c91158a20b455a85511cae3aec4014723913229920a6c1730c7e182c0e28ef91caa49f44208ed5029917e652689f9059a4eea0b9c63f02e644142fc863f02e634dc4678ac30c162acc43e88810f723c2c20084051a52) (ReplayFast.packedGroup 6 0x19961878321268a25ca32ac0251e1a00b478582a706664bc2012c00b199e00b4785802518dd0966224802a804b0044007800d004a417201bc6e925e1009612c8bff029a274c0058ccf005a3c2c0568011001e421c0068553006e180c4af889b12ca200409b8025101a241432a8d491202216c4198ceb1f15195612c8bff0016259409b8ccf005a3c2c44d8801054e421c4199206806f002c6678011001a003c12c87d112e6083c32a802d1e16448c8438ba50ac60a9c01b889b10023324934921d1962332c0558909068e058c33281228fa31f4412c8bff029a274c2a9802d1e16002c66782a7001e0044006803d05e20c74478840711362fdc400921d12ce2424813890525e21b343748b71128d23c6005825917fe0044007800d11e2009409b8965999e00b47858011001e003483448f18016333c0168f0b04b22ffc0a689d3001e004400688f1109a215c4b2895e91e300b4785800b199e31bc0058ccf005a3c2c18e82a7001e0044006803d210e23c47c592d925e123c612c8bff0016333c0168f0b029a274c008800f001a23c44b2c965171a05343b187a110fe1cfc39e837709f2142c43748f18aa647ca3e8c25917fe00b4785800b199e0a9c008800f001a18ac3e8895f113620045d688111f1604dc4788cc984b22ffc008800f001a00940058ccf005a3c2c1948037210e25cc6a4890110fa0e2c7b282dd121206cc1a3823f0fba08e2637c89721f923c64068dbf12091f460058ccf005a225c7854259805a3c2c0058891199d002e0168f0b054e448c008800f210e003412c921d11e2251c6378f8b0dba002c12c921d11e2251c0168f0b18de3e2c36e820f054e0044007800d0fa24c142e2890925e24ea4191928a8fa3096490e887118de3e2c3e8880111e2251c107802d1e16380c2e2866512124ea409b8655179a33240824e0398de3e2c12c921d11e2251c0168f0b0022003c00680372246302c48493a9026e204444490fc98df1f44400800f0022003401e90870e0a1b1a3e8c02d1e16096490e88f1128e1bbc1538011001e003489190870fa2002e5ff926900164c1470185c512122e5e19192f091e300b4785800f0022003401e8037224617042cf926920c21aa62a6871d09b509660168f0b054e0044007800d2246421c12c8bff0016380c354801911e204dc18b92f112f700b4785800f0022003401e90870d9a1b5c3638f8a91e3003c0068011003200b4785881122291aa612c8bff029a274c2ac9123210e002c7018011001e003401b82bb0d521c7438289471f1611f44788137069a08e499b834d0342536c174812291e31aa40168f0b0d9a09645ff9123210e002c70182a720951aa615d825917fe05344e985592246421c0058e03005a3c2c0078011001a00f401b8241047a0d341ac890901ba1aa44a38c6f172e3e2a354c54d09ae1fcc353952c84b300b478582a70022003c0068037210e09644a386a91f1623c436e82bb12f64744120497b84b2251c01686a91f160a9c00392b68d5300b4785800f0022003401e90870d8e1c148304259801e0044006803d006e421c47882bb0a9a1c7411e84db09ae1fcc2e686a904b123c6008800f001a00643e8c02d111e3c2a205c2bb0e3a368a12cc51708dd00b6008800f001a4c5400c802d20ae2ffa016c80b026e201c008800f001a05344e982591f164c5400c82a711e200b4482867d0d9e202446a897b1fda3c1483a840b0d29086610c87d1138509669858bff04b21c247e98f0ca617003c008800d262a006482bc88b20ad3f4e0148011001e003401e930b120a4c5400c908721a63f4a9a2c3f306154c560078011001a00f401b93152226251a98ac80926294cde6c78908a62b003c008800d12f64c5438081c513a6201c48290570aa64cda98ac00f002200344bd8807120a1154153934513a6154c402931521f94d160078011001a00f484386c703894cde22a82a7262b180c2b353038aa64ba63018cc4a56f387c4e952b18e023ada889c5d5256d02561888094854f255c40482a69fa73d644b242a792ae168c0078011001a00dc4bd92b1243a16a448482a710163f4a153c00f001a004401b803d0b46255c4bd92b1243a16944a392b7003216a44849113061e0d741a5835706be333c70181371e1a0a9c97487130e0e24147c58d05837e341297cc56505c14ba64ab800f002200344bd92b1243a00dc01e85a30b4a251c40390f2a56f1c647e252b18b46004400793369c7f03140ce8124977b151c71f4957801e00340088bbd00323c2c2d1889512be255c90e85a720b92ef678585a3001e00440068bbd12f6169c9744bbd9e16168c0078011001a00f48918bbd0b3a4ac25ded2b71e16168c0078011001a00f401b8bbd25ea255ca0252f58a9a13525dec5a3001e00440068bbd121216bc974c95724392ef67c584490022003c0068817026e2ef4a02870f0e3a241466b8f0c977b003c008800d007a448c5de52b79e16003c008800d007a448c95b8947280a16c42db897b177a242295bc5a3001e0044006803d006e3f12889c5a3001e0044006803d006e1b349748f8b22263c2c36e86d7256d444e88989470b46003c008800d007a00dc3668807101243ca889d2e91f161b4c8894259801e0962974c00d210e003c008803d25b31b3436352b790023f144a352b1801e0044006803d006e))) (q (q (ReplayFast.packedGroup 6 0x10260be817b06190a9e04382a686a32234541407b8ec224fc3b187470f0e1e9439b87a30f3e1f543ec87350f4200f40c1817d28b601ec972835115be2ba42048849148e2ba456f817d0316061c21c8c971456221c1ad8afa910f0f4c56f8ae914c2291c1878c9714560d6450682c50fc64d0c17a80d503be1b444d289e902aa2df465c81b3156a08f402685bb0b35102633e8a61070a10245e6948914550d463d0879f0ec624fc3b387610e6a1e943d1803d28b601ec972817d0316060c3eb87d90e6e1d1c1e9835115d6298c443830f1b52102453d82cd22222f345a88a2ca22329ec204830f15d62b845248c97145a0d645078cdf236239be7548ab69b531e9439b87a3007a060ca2d8384910f10e442443518f421e7c3b1893f0ec21cd43d287a3007a516c03d92e503061cdc6d4835110930e14204435182fa062c3ec874707d610e41a8888710921d1c8888e6f1479444642487d70e8e2224888835b148a0e5c43285ff19bd44463c38747283e1b54888541f90921d1c5088e6f872e39ba888c67d192e507a443ca6f1462222453b835b298d0d463ec817d08720c3c1f583d3179a0d444448887145136a60be818b0fb236a41f5843922220d444448ae6a22321243a3864f1cdf21942ff90c080f7062c0c1874707e20fec7379111261a202403d88231b532234543407b80f6390c5488a7b156e2b541c88da8a223060c0c583f107f639bca46911115d651ec570548d87f60fc45329481911a29eaa3dc3fb0306062c1f88e6f1c864444a3d880b234551ee33e8a49058e468c40485fd156e2de456a511187e205f40c587d70f0e223492e86790baa170ca994e6f95fe2b7c574881b14f239bc33e91a31016291c16388090bfa444455a545b82fa062ca24c5612181510e39f852f0e8538863d98e20a87b1cfc3a2850d09f150ee0c5803ca8630d0460448f587f223d2a16c38506fe060c207541188020ffc01e46598cb200f2a02cd7d18714ff61c08b2f02c201ba837c2c52a1d419e83392fc816b154c2d990750ace114405a80af20dd4eee12f838492030fdc1fa8900a73b107c91c539189164dd622d84d2a4b7496c57d5373941216bc560507b8c8e41ea9b8c497236549ae2ce926b0b314db67c78ac3141616b45505355941216d45585337850e4cdc2d185990c8a4cc42d19337050e16642ce818926aa3b529b1c03d040e50f29aac70326894d2637e93459a620f32637c7b118de434a99bc28709224cc6a468a0b156616cc55051f38a1a467c8f9531583123fa2985c3eb06fd4c163d987b500794b661f5803c845f08bc21c528b80de3b8e15a94da84473b8c9458431055e088c95bc6c305861f12945c17d26ba2cea771c4390866088c77186c2a43b283c1918a62a40f29741918a089ab3062c6ac51618332458421940838f162bd2040c705057608ea03fc07f0106020401e51f38e6a1b028e8c5070e792d7e3b2854b0fd114ae29581f10f3e1c14361852b03e2468c3cf87051fb624fc3b382bb1bda1fc42a281fb007a2d7c3605123a3de0fac21a4b5fa2462dbc77691ef07d62d7a891d199233d14ae29590698f3e1c143b1873f0e7a1fa448c8507129621bc8f58eed1f2114ae57e80ad15f233f476a880f101a14ac5248a63267e448c0ef906913be07dc0fd80d3210e283c06e8ac7168e3862843c1a1210d448e57e8cfd1daa14ac57c880d267e203c57086e3156e41a45cc9115958e44162d392f0a10f175c6e3506995c21b8c55b8e67154914ae40781fd06821fe46cd83ef07e243c401e92470e1650f436584990a56149439e88671c1541860fe87051f2141761ae85cb108d415e559860315a1409e3d587a900793fb633b86750a9a17727e9cb470b413f163178ad297ab24cc2194bb797aa13d432685f302c21ecc5db899f205e2484a374f8b891e3962786c67f0cfa281c93e8a049e0f27fc50e8a95154e24b455d4f0595921b9c50f4e0395be1b9c5154dfb84da0afa6a4c01700da145c8d44cfb867a3a6a354c5d700921aa2667c3d30fc533262d792f081db12240764c6988061014634803c98df3bb43a24bff8cb2195c4804be1806200cc4ef897491870d645f0424d9186229409a824c974b00f45c6c6492209274e05b907492f718bc6a3497386a2211a4afc40500791326264896f142d132616b838b05ba257c264933292df0b5c54281bf26f52596317898692bf53b45554947900619f4a08490592de2ac21d4c4cd1bf50a9e044840e826f11544fd401994b63b1c52b40118c8a4dc2006c011001a003c0128019005a2254785403d826e2ffc007800d0022009400c897b0cca00b478582a725e1009609b8bff001e0044006803d12023e2c8438665004a3c340168f0b054e3c1c4a381a58dea4bc209bc0251e1a00b478582a7001e004400688711112257c4088137065a0ea40d291b912090ea60168f0b111e20044808f8b001e0044006803d0f3e33ea0d2c9011f16003c008800d007a069437c933084d71bac80e415785c20b740ab826b075124060128f0d005a3c2c36f82a70022003c006890112be204409b8909865a4bc2480c65517fe00b44448f0a899702b426548f187ce0c323e8c5cd1f8919960128f0d005a3c2c8918011001e421c00683330cca333a32ac0251e1a00b478586df054e448c008800f210e003432a8ccf25e2) (ReplayFast.packedGroup 6 0xb640d84223809a0b640e2807d01fa1c241208223002e4a0c2f886510b230534100884320e6166a111c1c50b8618ec5f9822316b10b660e2807d196a03f438481f703f6051e0e28147122e1fec12ac5c324d508ce0e2807d0e1237ba03ec80b038a1c240a68201100a55042c8804d00fa0d240fe8fa31892212413a81da80fb44dc1198a7f00fa2ada119c23314662924a718a308467393c6cb8233141e182c7e38ac6846744dc12a823314fe01f655389fd00fa2942119d1370bf208cc81f8a0713f6280c4ff90070cfe1d3422a855105b117e652694e10bf1164640581c5029a080440285910baa32d48338e4f04aa0c3c44685f884ab09545064591829a080485c425594f22b1454780cb14c1088e4638d3a828f004c0a3803d247a34c411141478ca2051a111c37d268d051e00a808716ed03f607e80150026202c0e28709029a080440292fd06b6476465a8847009a170c1118243028e34c42c887be828f0ad49bf91d9002a1c2439285f706fa051c7114223a39a088a07ec1c50e1220140a680fd1ace09543609197088207ec4d7942125fa0d6c0cc87251fde10da392c2b5269909560a681c501fa201438482550e4a07ec4a7848b009a09041ad92fc84ab07143848d67029a0804a1087c5010e44ba07ec1c5100a1c240a6807f250607dc36187c5052a02140e2807f03ee1c2412a85c317322fcc02680fd0692090212ac1c50e1201fc941814d04aa476497e4d67829a13ac6b34d1795f2345c79f554588aa338279fcae10c163cfa00cc019149d411e41394ed14ad359e6b39047180d550e24b86c09acf14bc3e29377010a359aaa0d541029a201494e5541900a394272ac88118063954a94c40100793946728952915e13eb61fe945f10fe14d49a887c323920a6c7d683870772029c0a7553f94660b14a9f420b853a082aa92c82b0d5a1cdca92553f9b022a22a9dca6913ee299c50a892d14dd54e66968a0684e30ae41388ec8aa6f021c0cc8647238d4f2e9e58a8e9ff705f48e34331866227e47fd89f286630cc41958327142d0cc65198331142154d64fd8c55140554c632b8b64aa53215c56955278f6e1ee401e4d3994022aa451d8a551a72287aa92cd551005548e5578aad1b02294276cced929c228caa90c1f7173147a627091e890b30b1c42c551ba04a257c81e551793e2115481a55138b4615a2720c307060a39040098208aa2319ac8c5550f8c4a24caa85c1190615360e6c1803caa1324b450054ff9592154c5555043a0862adaa79c42b032a53be39b87eea98f531c55554ed945e284c52889f5125a293aa72ca5529bb2b2450f8a3b140234b455454c7946e29fca638a1a9e0f3c1c51c496f9466285c53282c712dd534e04380850f91533673c8a2ca993409481e82eb12bd531e73c8a68a98728541638a10a97f27e4519892d14fd02a6054807ea07b40f4a5dcc81110117e62fc8a64a113422443f44c9947a29bc16384c8a96f0fdc21a54af82c20e02a55ca7114ce35f4534533b8f0e21e207aca7b058e292201cc0f5007147f68fe8a7310b62b32694cd29156d3e0e1ee933a98ff3e0c5644947a26e251c63f5491853e0a443f554838b8e1c1c2488f210a6a49aa8c0d1c700d6059c8c0547b91024ef61fb803ca223146413e893f0efa1e0a41cc83b277a20e4a418a171cd620ec18783f327fa289c44a8a2b077e444421853fd85d6377a41cc83b1072285c44b93fc907320ec41c93bd945a22249fe4839907620e418793bd144e22549fe53bd8342523464093bd07ee00f42a287ad0cee51ec3f78561087151ee20e947aa77b0684a468c8117a6286421b93bd110648dc51287870fbe288c3428bc11646171450e548d856652261fa8436a8f70684219945b87ea507e1fb902500794ff64088a2aa6cb28943a68a20a4ff14642b093fc962310bc5889263a4260c128c5d18b129520ee508832f13e239f40d08e7b061e02b48c98a2d1112223c5158a272332498c01e854510760f9c50a82c72316252c93f8676a3170f048c5527f901e286c4068a210a8a18f429a8a1f262e252c7c387631c5628927c3c86f083a241a41dc30f1cf639f4508832f13e2464c516888f144e06848cc88891456498c01e8545107602b45ea86251f0219dc2e285d10c5628747c38a1aa4c706841f88bd50c4a152c8ae8676a3330acc93142db88aa2dfc16d856aa32706848c8c3f3222210da6efcc1b208a377a888c3f31836411443f8649052a00f2856c1a11ea7175c33d4137826e27f278cd1930d813a4e1df886e9bbf192401e4bff97fe22026d4c27505790306060807e896f12dc93f4c818c9232026c5c0d321a93486219843905260afa640c64b00792d4629881890079221e38281fd19720d241a38341141e221c18680d315fa1b1c3618473204e03ec56385af158e2bf405691a30b16203c7754887910e2d4465c834115220d2457e830f149241840fe870507a61b1c36182c31676362c53d931d058e0e2c64082df036602ac9b28f53036132e60fe87051bbd2d460fe870516a1221e0fe8705110e2d4619d90f121b5221e38281fd0d8e125c563848b154a1b0c813801715c229244438a91196a2bf42d58afd0dd2464241ac3471069221e0fe870505760d044f783f1010201348e68d209093005c74947d58da642b239bc7a30f4a00f239ad1991e31)) (q (ReplayFast.packedGroup 6 0x4a561758c81110221f420287ad234d35ae1a28ddf07e639d414f83048ff72024534880514f200a44038a4b252a17fc3018a6d038a32d494f8d6b14ca0d1495f953b0baa1fea95fc809038a17646b689af034218f4027812d0cf651349e0529f94962024534880514f2180c53681c5196a17fc380929f255b0d2c2ec8846a53f1c040148809100e012ca9d91130baa15347b6848f0ce22ce40bf91a6a52b20245348029286e201453c8a7b0afa20249678a69100e4a5492f4d6b900a35aa94aca7b257e29bc76d8b4b14cd4a0e6658028a4e71bfc27e8c76a4d7053498e5231a0f2389c91889d6a4b30b2c05882e0a4af2e9488594baa4a7226c4478a6514f6377c88593c6a35f29e44088a31100a29dc4068a6f1136223c5328a7b208a3d645398b8d971a46ba84eca65244a29ec0a68a6d100a29e486e8a6b1016201c4048029279229bc5348ba313ee42741888a14a4572eb43828bd1075217e2912c4132367497c40291a091d323a40f751ab833219da8cbc5c1236504e609c80a8a32715a44328ab4a2e7169c6df44c9858e5102198c331099125be198896e9f5b05347d642198d9e0862802c57d2009278e05689e29f0721447c15015802e405287cc2c5271d2e6e1788b9a8f7f1ec43df4e858dbe3a62386c82521f1052e0a2870c827f0534742407f827e01fa09cc13900fd05160a2807e81f303e403f40bb817601fa05fc0bf00fd02f605e807e819f052c03f4015802a033a0a7c015029d054e00a81528027004c0a740ff802603fa080c013020145b62028bfaa25f287c3018a1aa1c32fd454150cd891a17242cf50b991362ac22b8c0ad0ae142ae0f8910b1bbd424631880e119a141ce9a08ac4a0cf2b3c569888b15a940fe0b2815b2775405e0758a08a00f02dc2d990749eb7067c7ad4dbd9b7a2bfa802d28f219a4a542c48c6301ba27ea5d2d10b080a2e927f7cfbf08020ffc5d24fbf910221fc3dc8c809f4b49cc55640fd887203f42194fa39d72247271ace35185e01fa39ad37f0e69390e99c8e4314f13cfe2cd85a10b821272007c00f04b62f926ddc813156d3466964925316e931be22e909098db06842eb8672923b00f43d98bc68887170448e41799b760b1c53a82c514ba029e1f3904113160ec4a038431086638346fd826d00de302461780a700fe098c0bc876d0886131a61fc3050522377a3e2c519086610c40b3827900dd1efe4cf8c6e836f496492b40fd852645ca075c5d9100a202455880eb153e1efc56085a501fa06dc5678af70c06154c4038cc515b51efe86e87be82c7013c80b880b02c51efe07e8809036e2b3c55880eb153e2b943e28c3f0f7e3c8456047bf95f21efc23e85a521f130fe52e87bf1802202455880fd036e2b3c2a98ae51016290c1628807293d1f1654587c515f1300657b884d2356053456743958ab230fa075c0fd18da03f4572839514ba00a416280eb100e20144048adb15ee2ac433e884d16f12c460f383130daa34624aacd5310c20b721cacc01117a0e5401448bd86ba464a1cac0fd0bb630044038de51e422b0457c8a2706ba201457b8adb15ca27844ce8955101206845588395282e0f9c5888305086e0eb490943958c0618bc2ac81bf0daa213433e934f27e2178c1ca8e95294204cc45e4f2186ba3b660798fa4980337944038c011eae289c52e8a8b15b600a4711c319058a4012600cc011eae0d2c94f8d679a3e0ff469dc88110fe192c32490ea98db2b3c40481b6980300a45138a75100e52a456d4b779016290a3e2c88d15ed0c460df8d0681fb2ddc07e8ac106220d2c4048807135e2ac49698adb153e169422a88050bb232d4027856b01563dfc97e431194ba3004545880715b60c44187835f06ae289c52182c50f890c467ab85d914ba30044038adb1516202c4238a430e120b141889005144d30061ae8809100e2ac456d89af153e202c7a48a430e12289c02783131733413c0558cd296ef3d5c07e8ac1029a2b3c2ac884d16ee201c93e8adb10162bb4521867f16b92dde0a68acf109a217440488071562180c93e92ef16ee0fcc1a58e2724560c1a5bbca8b00520e7c4324b5da55a33bc52e4b598bb20d747a481a10e0e1c247169045009e377c7f449ef87da10ca4d7c5db0ff71c1c42340fda4aa4374405872514ba290c162940f06ba201c56d80fd144e013c18981bf16ba413a3e2c1bf1f7e3d5a3dfc0ad15ea2be44118825104e2b945608a5d0f7e1c961a585cb1d462c543e28e350e491f162e58b1509323a8c0c594a48f7f02b457a880b0f8a02b457a8af901d6290c3df8ab1104e29744118ae5196a26ea3e2c0ad100e2bd23dfc0ad10122bd2392c7fb0b2e36422fcc18b167503ae07585f915f103ae0568af521a203ac0568af50e0e32d411192ac81d702b457a8707144e201c404802904462b6c5588ac1255a269c870870706960c1c07580ef244a31b22fcc0ad15ea208c4128ae524aa2b02241c71f15f245b42418a2c85b3202403e4265909227ba100ced913ea28bc1938a4c80fb01f4a9e8200846703bc5e5420184020534a07422d8c764dc45f988c720e5088ea418c00840301f40e280fd8e123d2203ec80b01fa01f40a3d1d91be101f607e81c500fa0b640a38f21215619448134147838a01f465a80fd0e12088c1588147044608cc11680fd0562053410082b704ca) (q (ReplayFast.packedGroup 6 0x29dc906925f13ee4c74537932314f2203c53485b519054c8e3918a77232e4f4a98ed19714f61c8c53b92bf901a4aa64448a78a4bf0d0c76c520da7ba465e2e091818c8a44b2899c72314ee0c748c08a6497ff24045ff491d923a35762489196923b1c8c53b8a6b123a0bc46ae913314f64604444888f14f229d4406880f0a9a29bc53485a7241a46e450a520d8e4629dc9c7886924194606178872314ee0c5c1919479146203a44fb51339aba43d671694a09abb29943918a7719e629e444d91a114ea29eca2686ce99e71c8ca058a76923b292c48e8a69101e357453c491d949629ac3918a770b4e43d453c8811101a29bc99c87fb19e624748998e2714e642749b0491da1ea29e4406872314ee29ac2d38a4b19e6389c1a1891d07de4b32894ca4b24ae1b3a87acd5d149542762a68b39204e2f1a6aec72314ee222487a8a7a99e7292c3fd8a150e4629dc4fb8337237229ba3fdc1fd18ee0d048784769868a211a391c7230ed220245348d5d0e0e1bec2348a75111629ec93e92a88e47202c4048a690e4627dc6798a6b0ff644a2679cd5d24aa201c537872313ee202453487fb14ce202c6798a308e471da42348a751e921c8a234c46914ca201453c909d252a520284ecd5d08d21c0484e446988d23574380880914d2202c7cc8a31108e201c899835d068a27dc8378a4a88d317542ec8468a2632f448b28bac88d327dc533880914d2202c51880b70ff633c423447fb8ff620245344dcb830e03fa5f9c1ab03a91fee40585630bfe357451887fb0e021bec384870714ea013c6e5953b17e635b62ec8d6d03420d745ac812b0cf64afc0c485270cb5372e6ae87fb0e0e1c042ff85c3100a29e43018a6d0c76231c33891810a9e141c9914bf394ca22643b447fb946217fc6ae87fb14d6170c86e880526e229ec53c860314da18ec5f988c701a644c45328dcb1496393c4138c849b97357407c80fb0be2372a898c63b0b864fec33a4dcf833e44aa3fdd13124be17643fd8a65100a29e43018a6d029a29ec412934d146227dc026857d0ac635745259137062a037440388432a76373c13247fba4be17643b489f71462180c536814d0ff629ea92fd1311462158c4028a790c0629b40a68a7b263a497a3fdcb930ff54c767a48847100e0d6ca9d5131946235742ea880514f2180c536922514d644c45328f4923b227dc403931d0ff544c6402913114f14d3617887faa44b12449eb51318c0629b40a692249abb201c6ae47958f2a39da894cccb146135764048d5c8b7b19145df91290b7939de2d6847d0ab220a42c58b9501b612c26aece77149644c46ae9437269a202c4028a3114f254ec6f89416a86f35749eed1b314f54d361a2880500ca50da73bc1c514da357453d8e7714de29a440582f114e2208c2a9867d28014c76899906ea26307146ae8a7b14d229b42a98a6f226229c4411867d100a29e440593dd146144c689885cb14960d2c929ced9149544c66ae8a7b14e20714534882314da154c537867d14d6201401487fb27ba29e26aeca69038a29b42a98a7114de19f4402802921a22e3486e8a6b19de1fea367c811101a203c4028a3114de29a453b86cf14ca0ca46ae801114d6520c2d391b91136285453a854d253d3576367880d14de201453b880f14d22044640888110fa35741788405263a2db45358e17226135766408881146229941948a4b080e44dc704817d14ce226c53a8bd326991b3e4068a6f100a29dc40788111aba29d49298ddf19025284a4f88810d9e21f2929cd5d14ea29a45188e2d002229c453594e11dfa494c50a54e18b4e28c46df8a4aa95706841a18436972f354c50a46cf94de021c5258a7316da14a4a708a6b172e2f044fb85af0d9d2e5e5378a730e92168c36789f70bae1744a5546cf94de29c43678b96a9c316642e085b914ce3b1c5344d5d900a357453b54a992022202a50cc811806527e82291a6a53f1c746b1513194ce299494f8a6514620ca40088bf70c8a53245d6913114e22efc36e8e6714d1520e5338a6b0b5629945188329253243d41d4889b14ea40f45d6922b0f4e192c50a8bfb237245ac53750f5a042320460190f511014a665348a6714e249ae36e8e668eb72e343ad91fda4d647f25c6ca791c860534719475b8eb64a6453d8b8d289a520a94cd1b3171b527c5c68a7b1cee184494c886f12660f04277873527c6469a5c6c72b1719527e3958763293e201453b94a114f62e368228b8ca943223c53a5225a44a29eaa4fc80514ee1d8ca41ca7511362992a26d4c90f421d8c5a692e72112101a3adc80514ed06f6372875b037a3392a20cd1121ee07e45a35437a82e29e29e3c3f327830d04218538f8016203c9c7400b8576153438e840b0fe61d8c3b88779126e24ec66f819f0a6a3b2421a82a100154e3e6ae8a7b26835214533888f14ea222453c938f25e21ba49a0538f94960c5ca3c832314620aec4fb83bf29b54d1e32380f11c31357640894c9226e292c518814d14da203c4068a6914de4d1c4fb8d5d290a169ca4e864514d535760d08553062e46e43488e09142a02ac53383591ab94d1e4078a692992292c4088a31062e44dc9a3534d93ee4d1e05b85b5029a29b42a986912683203453753398ff64c748d08a7aa63b29943fd8a77252a4a7e44d8a74a52b4a5452547fb949620143fd8d6b1b96) (ReplayFast.packedGroup 6 0x4524032854d241a1fcc23484271b394d068948e3910164afc55f885d094a37c4906846910822e8c86c520d9e4e4d922cace3910ba1d1c93b920d0932125c92f8199268203c40c38595235e19e433a854b268a42ec405884710124afc77f830f0b2202dc3148d951f4e52bc23453459c721d1c906849924be49dc42e932325414d0642e8e39264639344d99339911242ea991c3f7246d483642e87471c7249dc71290bb241a1682967d0272a8603e293bc6430c8e497a906ce390e8e48340c4864324bd483671c8747241a1ea4854520d9c721d1c906925fa04e003415987eaa41b38e442e8187246e4a82639c34718e534ae2ce859901e24d12607c497093249da332d0270fd9084692f821126ca34ac85d83211cd248341878e2725de4b3c1f981a12332303c33252cf842234ac951d0bb2543222472652958bae3f0255fcabf0e9a2aea695cd2b04224d94906925f25de1d1c95f8313065a39a485d92950e02389c81387e922e21b04292803ca52b084492f920d25de4d9495f832d21760c4c734880922523b6c87e804f1e8e071486c8c910c06493c55d8ad70b4a11f44bd88bd1c99493e3a6845516922afa894caaf0e9a2aaa87eca9d0e9a2a62108d20d24be4bbc75d8adf14560844523932b065a42ec76d8aa310121bb45bf8ab4842328ac1088e690642202c85d4211a5de0c3c92f920d0422522c07790fd03424662866c3ef07e200f2272d24f19f50846272821125de497c9068d2b21763f5c3a39129252a344486681df0a6a40b49515295a5de4a5495051298422139492f920d1a5642ec7eb80f322514a8656292ef0a86393494e830f1a5642ec0568af10e8e40b43f48ae92582001c86c862f192a077c692830aa2532b1497785431c9a4a741878d2b217602b43a39295205a1fa489492c1000e077c86c83050c5e349294ac535293944a69778af10e8e40b495044e5a5de0c3c92f920d0e8e0fcc713830509ca0224607c7ad2265139687590fd1106523433393a28423483410884e522522bfa272d25f241a4bbc1878d2b009e08447a38ac51c4e409c85d8ebb0e8e303c9668bc5060a00f4069820328fe125455190bb0b56483418792ef234e1394a2b8c7ba1aa4362607caa3158a16ac71390271fae2b7c92785450fde107440b8ab526fa3ec45bf830f18f50846027925f241a3d1c69590bb1fae02b45158211102e2ad2108cae91546303c10894d0a41b4a54515920d151d4a569b29295150a0ccc19291daa52b4d943a68a89241b0ccc192920ca4bf4a548d7925f26c94afea7b8a3ca52b28ac506925f86560cdc906c029217546be503874d1405469e90484330862067c8d0c2b900dd44ce6408882a2534bbc3d3887f25de2b7c3d3874707e64b7c734902d154644cc3828701225228ac85d8ab50b62412a899c7a70fd2149c5d651298e8e4bbc3d3902d15462b7c3828701145642ec82585ab158a43c63218cd0a0970c848dc502d8e06150c3f44ff78f4e27aa7b4cf690302004a7b4d3f90302053a668c5b914eb12642cc4a15833252da4c9cbc1274632023acc2b718ad1a7645d875903821a7248ed0f106090aa64c9891d14ce28544068a6f0e4629dc37488110b62158c8258a7b234229d42a992cf14da0aa42e28e0f25e129d68948a4b0e4629dc8258a7b111e29d48d08993123a299c50a880d14de11544088a310b62158c2b3856b0bfe02ac05b89f71c4e0d0c0d08f692332469c2a28e0b0c561c8c8258a7b234229dc7b48a6b03420d0c4478a75123a299c4c985b10ac633447fb80d3106240b2894c72314ee412c53d91a1132624742b182f12681412e4c9891d14ce28544068a6f0e4629dc3748811146216c48259128942b1c8c53b8a79245e225c4448a15226533ce2e2925e942b1c8c50a8a7693271c8c53b8a69101e29e44c993d28f371e6c5d0499399e629c4534881314de205c518880f14f22474533872314ee48bc44b929514ca36fc82285ab1326438c53550f58f4221fc43e873d0a5a2402679ca69101e29e48d78a7b21ea33ca8d7ca69101e29e4391888914ed465e3cf8f9112323bb28b9c7051fb5285644b888914ca43d453d491d923a45cc538491da41a217448e870b0e0628548d78a74a2e71d6c906880f14d22044518880d123a1b343918a770d5a001c536855322e629ec8d0888f14ea1c742a68a15065a465c53585c125e216d44fb925f293a42b452591370c8e549465e5197a41a2044518872314ee24748b98a7b111e29d438e8a15065a203c53486cd220945ce4078a690e4620345378811146229dc8cb912922e629aa906c91d0e4629dc53c922f112e2224381913394ca29ec9068a70923b1c8c53b891d14e24afc53d913314f248bc44b8a65241b41144c9887f10fa192448049938f5a264a899d20d14d64afc53d891d14e21c8c53b880d101e44a45378a6922664c763689104a57f4834535891d14e21c8c53b91a11112223c53c8a75102220344078a3114de29a436885a7257e242450a52bf8a9a361c005c86900154aa677e8ddea41b465c53d87232342465c53d872314ee4afc90652538342230a906d20d22662474538919714f61c8c53b8a6f0da24c8c53c880f14d24bc444785b514ea27dc2a690ad1296219c781520d8b82465c53d872314ee483418792531c1e2044954520d9496170448e8a710e46))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x66495086790fe61c9c5e985cd235e4a8e7149128a543217423a90bb0e8e38e40d288891c9a07848b68bdd001a0fdc8f082110a9a43f43e88bf7157d45b69d187af0a9a1c9c3f541e190ba11d485d88891c9a053486c8e390e8e07841fa93a3183e153431586450cce43f455f9265118616ac2ac8e6912ce46ba0f0c7471c72217423a90bb1112393415d8bdd034a00340cc83f7125210dc8d7830f03c2153487e85b712924bc20f0c85d1c720aec23a90bb0e8e22247268bdd001a06641fb8437061e32040d281e10cf2321e2d192f08d4b217423a90bb1112393471c87470d4a4d9415d8c8707ea0fdc5ee800c990f0aec08294eb0332152c9d1947300191a9642e8475217622247268e390d4a4ff473446a590ba11d485d81a5041e47844448e4d1aaa38e43a38c8722da0b3435283ed17ee2b5c178820f260240342a68787274644ca8b6c1a515ae079c10791e110ba08440568d5522da2afc17c86b50b064bc28b6c1e720260f4c80687872495321e42e8475217622247268c87034a1d3457181e7041e478442e8211015a355417c8d73201a303497883d30f0e160c9258abe990f06943a68ae310ba11d485d820f0422222472682cd0d4a0fb45fb8abf102e4c7489448ef8b5e320a42fd00d10ea35ca23ac80910be069471c885d2252071486c84751db6041c87e84551db60d742a9953d009e33748274475a35e497c234912910ba218471c82d719ea39a41a2806521fa37c44969364834b38e442e84751cd2069485d870111de1e9c7268861111a3ed4404880b1e9244a495f8cf5235d23be42e81a521764a843918e390e021d1c3f48809101615348948841257e43f486c88ef200e46ba477c85d034a42ec71c880b257e11d4734916d1c9a209c3808f491f6a321c47752a19c7221740d290bb0e0211d4734916d1c9a209c1ee880b257e4a848d78f491f6a23be47786c2a54321740d290bb10164afc404912908ea39a418a8ea8a4bf202c95f516d9c7221740d290bb0e021d1c3f5894f1a3d3e5e6b48d1f990221f20d2d13110ba38e468f81a49cb306643ef854b224506968b680851cb2217471c87471fb61fa4108854d034a43f43748f96a46f192c991520d9cba00f28b6c7471c7242a472cc85d1c721b343828703042243f472c8f9790ba22249788e4d0b4616ac2db8c81157e49448d74e5990ba39641fa92a09cb321749508e390f561c0c87e885d0e0a0844366924b157e1f462d592f08d4b29cc3a68a6e88eb217423a8e4d267239643e884a510161a926f9c8251be5396642e84751cb13406404884088eb38e43a3885d1f2e0fcc7da84751a013e5e5e88e389f171c140fe86c498f716dc97846a59c722024380885d08d237c47a4874d04221a923e8ce3921fa1f445b4c7a91f151f4687e8b691c721f442458c7b22263e5c0254c7b90ba38e424587030d821e9c95147d1a1fa31ec3e8834310ba3e5c85d9131912e3ed23e8c85d1f2e42ec3e88307061243348b68d749f2f0d2c4d74c7ba1fa2da40258e390e8e21742a68c7b1f2e42ec49585d5101200347e8817f24ce11ba7cbce390a9a1c0c3a38f9698f738e42a68b6900962174381874718f642ec7cbc7e910ba38e468fc7a7254131ee2a685d510123e5a3e8c85d16d238e438187470fa2123c2458c7b1f6a347c0258897217624ac2ea854d10122d447cbcfd11bc730d43384d1f81de17c4a3f4c7b8fa2123c0698d1f157e217471c87030e8e4334854854d0332062433b87f30cf248dc15c85a31c9a4dfc63d47d19a3e21745b48e390e061d1c6548de301de05ec0c381890072012c36086c70f4e0c048988703222615343e8802b08b210cc7f687f3234e09dc8f78f96a263217472cce4d111a3ed26f1ce39204e396268fce391a131c0c2488ca91a1203ec9674d09892217042ce4b699c7221743a38b6906823ed41a48d01912e42ea5b4c1fd23aa1c0c6cd8bcb030e00f481382932a1a417c26087ec9293370495e48bd8fd636bc3e4452795ae1d3457144c9901244a223ac70120421e9c5d68bd10fd210142938b6888d338e43a384750e0211a485444759c72217408391af101244a40e290d929fe180c40592bf016e41d42b685a3288a11247cc854d00963f420f0c6cd1b0e478205ac803059e02d20b1c7a72261041e4178e390bb2041c74681e0820f041c0b184751509058e083885d1c9a0d2c40481c521b244a456b8e391db643f40b18965157d041e1a585d91c723a34083447590ba0d5e4468e4c83c34d9442e82112176078456b8e391cd234040f3835d06ae4afc3fa84751c9a404c1e9903c88eb2a1442e8e69190e2fba0b1c8090bb238e40798e8d02c5078656b885d104643447264107820e1b346f18c26820f217456b93650422041c0ef81e10bb2347c3918e39101244a456c87530eaa27544a48991117a202c4238a85257e434438c830921fa034c0798abf0992169423a41079c722b5c6aa85d9108e434438c90fd21ba041c55f4d0190ba42ec56b8d5526ca084473481e71a1239342ec882b1016211c3fa86cd20260f4c680948e9a132b5c42e8e69217635549b28e392566342476d8c272019165615c91b0834b165455f885d0e8e38e485484692176153487e85ab1fb608440d29364a153409c854925e88d3165471c874710163d2440492bf235e44a49a090fd23b2) (ReplayFast.packedGroup 6 0x2f442fc8bac850b20bca0991de82ef550442d8fef0eb502d60a68ac929fe15642de8aba815f115450c40439016010c05a80af080610146408c03007902be19880b50baa173c2e185a3100e20140148285095605dc18a80ae8a43375c50644ab8b861a4c562428590e23bac0a6882f14a2293c52a8a5725d2424a0bbc8710b86173c77585d50bb2168c0a68a0113fa280c09b85670c06201450640afa26e2d9a021c3310e4621c42e185cf1dd617542ec85a300862a5455389ff015e294c4058a39062a3aa405b8ac5193a203461c40af8b86173c05a83310e46010c55385d913fe0fcc540880b147253e43444043900a02d40218403080a00f4640925707e60cc42e185cf0baa5504391880716ca053472392a7072202bc7d28526815f02bc44c8a9e815f02bc7f9896f120902be56c85bf15b5010e40385c310e2173c77585d50bb2010c54c8ad714ae3f3c50140438b8602d41e985cf0baa17642d180af095620143e588711dd60534802862b115635e402189fb149e35140144043a51e0a14802867d08fa1b4c2c584c922a2148471b8177119212c445b804314a238c4530404388fa194c6c78042895720144388eeb029a2a6c5568fa5198902be05a83d30bb202bc5028a591a8a2f5a057c3310e4605342d185c30b9e17642ea88711dd64a3c372912709560b34802862b0cfa02d41e991510a4226ac49c8a93152e27ec31880dd0b160bf423f880516c202bc84649ab996e3fca255c67d14a2293c22a847d09563fcc3e78c5486630cc405a83fd0bb621c42e185cf1dd617542ec88051ae11f561628e2a8dcb4dbc5604331816a10041ff803d190221f43d683fd1fde176c1e985d50bb2170c1988ac1141229746a2880b25b90cc62ea85db0b8602d41f6840107fe00f4640887d0f5a3fbc44c8e46816b21c42e185cf1dd617542ec85a31f7e02d419885db10fe249c44093510c563204324829b200a193e93691c8866302d47df954110e2170c2e78eeb0baa17642d1814d0e460cc43ea885d10161e543728fa50c9e201c29346e5a5aa20a4734885d2a820e5c3728a9d152627ec3a58603016e464a372c8290dca11f468589ab1dd139a654b86e51cd13ba66858aae8dcb1b9436c932e994f329c5564e6995964a345664e55a28a27cc18f8a2e9c7345c48994e318c063ba26bcca9d140e3f3c52d4331866235e43ca8ae49af3175454f85cf156202d4440862b130d26ae403896f15b10cc61988bd10b9e176405a814d159626ac5eb45278a4e21924d5c805067f2ba45568ba314090cc605a85c30b9e17642ea89ab06620cfa4b7c1071af90cc610787230b9e17644058807005235ac4b78e7906610cfe40280b50baa176402685cf029a0cfc6bc871b2a1a52ea6bcc8051456286c4f8912f25050cfe19f8349142228ac50f8a1b174627c24d5c8711dd6168c35690a3200902d67df85c30b9e175454a8aa70f2a2af43ea88070169255e0f38d78924f35a4a5d47d591aa1e568f894ba8d27170c2e78aa7029a2ae42ea8a950b46180c4038ee9187102d605a94048bb739544d58c80873f11cc60841c7aa5222020d2c0410f29041e42e869321761f5487e81c7235e176c0d281071c721c640f08fb51d1a211c014936506960e7c1888e6886af478c3e441c783c23ed442e835702061f5487e8e3910ba1a4c85d871903c206943a3854d0baa43743f9884718e2480a094c659201e40ec01e40ed8912123402485a301da04a409580bd032e071c4938956957f0124718854d0bae2dc426e8441017a51fc09449dd89124dd24bdc643201d237e32390e88fab217405a90bb0d27078489844c98d6a0a2c35840b5901221743ea90d92252180c293897b1cd220acaa088df0aa613248d78ced13aa06946aa899115b21d5405a44c9a4be0694083885d12f639a40f08fb509921a4c6d244c98a4e069408386d309922afc2e58d551c721a640df8e8d26c925ee4ee897a9cef01ac2a585151f5d277626485c3157d25ee2648abf094a38e44bd8e8d1d460d2c0798b15009e04ac298817f294925ee40592bf10ba1f5486c91af1012401c89444c990ba132486c87d5834a2d0a264c85d099239a4293847d034a35543ea8fc926c91f562ac885d099239a4293847d1c7254f46c791ae899300a4264874d13ba266473b83491c721c6c293847d105212940f08fb511be54f48d7804d0fa9132673b83490992149c23e857d03c23ed40d2885d020e46bc19388091dfe071464880b721b23e9c4bd87231ace393273bc527094a069471c87cb10ba4d9461392bd0066079492791af00824b3c56c89d5257639340a68e7721b14b3e0f08fb511be1d340df89dd1f41493e0d2857d020e20240d2885d22520714648924f0c06436295ec1a5094a309c293847d1052355435a44c98b4a1322959cc811fe94a8605f81288cb3195c32c516d85761a9262bd1b11cbd1a962a68c568a4f069429344759eea46c20f0c1a51c72217423a90bb111239340f0821123c245b415c82b319021a9487e92a1235e4a8c7339128a54746c46ff52a18d4a43f442e8475217606940f091e1042231ea352c85d08ea42ec4448e4d1c7245b41598c81057206940f091e10d4a4afc2a6949d235e4a8433891b125454a862e692a2a2db217423a90bb034a07848f086a5257e22247268e390e8e2f748b68c81001a)) (q (ReplayFast.packedGroup 6 0x2adc6968ae089a33d241ae81a1086e10cc938827700de05b40b4867b209e134402749278c5e2a0a389c37f07f60fe401e411f8baa137426d84410e25047638f811b8e32153408e811b00da145ca82411b823a202449385d50e32211c2a6811b1eda19c408f8197033a39c4889803d088224ac3be846e8237047440485d50e32211c493834b209a15344028019100e4e7c80a8441038a444c8d68d950236047c2ce8679128e02246a79240823b202449385d50e32211c2a68805227a3f4408f867b0cf214c44038939023a2ce4920803d0f3e190431480691faa541208ec7190a9a175442389271fa2047c33d8939100e44f433c853102360474404834b209a201400c81c5235a467c6ca862900d20584a8281dd1faa251c2448647015200f449192c9174e4fb24a3d2e51922196c6ce8946927301b428c9504924f153438c85d50096444c26e84411cee1c4e403880908dd036e2248e4481af036c06b8b1c845b08b400c8713124e4b0c116801915e62024405893923b2201c6994939900e345a493c22d00323a0a43ecc6921b51e2e43f916510f91c7e00c940e8e2708b43c38af9100a2bdc38990790b9d1c4e1168af910161e1c4028af71486405c52e83150b9e405c4f5872310123aa455844b981ba4282116c71f1eae1c7c0758e5b10e21c4c40484b910163bd49438873045a0d144038847196a175458f422d90e22174075878b20ce2104a2885c304591e2e4389287202e180c6658c2524aa170c403884706b61f1a38fc78b100a1c7a3e3c0eb13751c4e402871315da1c7e578888b12711c4e38f86fb25de1c2438987c715be3aec5158aa322ea3afa3e3c0190e3e1bec38486cd0f8e249c3c58a27203a2dda493c71f0df61c2451687c715f23d644058ef4923f3014575471f8e3e396c48f801918091c7e72d801915f11c4e38387130e3e4bbc4938adb144e2b9464b8b76924f1c1c72d89271273006457949278e0e396c3c4891f80322baa482cae915ee1e2457848d5a8fa2ba2455c82f03e120b6062857a90031e7c39f46e58d1e20bc73286d10a562baa349c693098617dc2fd852d00791a4e0a48b5a8d1303cc46f8ea5206619be321803c8ca70fcc1a181a1295610cc13b92628c9f1bd419b92f08b9f4da442e801925f916b623e85ad1cd9133e23e8a7c86631f4454042378b6a4bc20bbcc81038d02d648f94408033201c00c40438c8a166411b91c68033202c05a8177008600643d387bd0f761e546408521007900660bb8809005243442678c810f721ebc6aa954110e2437477580b510060b1c162872306622d7400c8a50899f21c486e88091dd6434446a80b502ee1e1c02188810542133c290803d0f6e55046aa8107223a2264a998ff518365002290c0871ff5133e0bb82a10f5a22ac01e95411aaa10142009400816b02d40bb852119021ee43de954105361ebc43d814d1012201401488d525de173c43284cf21c2180c44c8ace816b05dc2908c810f721ef46aa95410f5e437405a804310e236b440480291ad643447758803286a0b1452d45cf87120e5c1bf87228a4305dc29080431b5a053440488051102411462082a1007a15046a786711782067c02586290a2a1352290d0dd02ee010c4388881054220244058eeb0a42176c7f783fd08022354aa0803d0a821eb48fa80eb11322a1ca9f8a4c8a4305dc44082a107a6010c2e7864f0f4e1eec01e817d080a19d42ff880525de00a439182c721ba202c29093c90ca514860148805101620bc8498ac515e214846f289a28ca75504432464f8b9e55044048805101605dc44082a10086053446a8107279221942ff90e10cea19c444c817d0a82153440045cf80521c8c43890dd10123bac405814d24ae49f494788d51c664f244a38de504020b1c43890dd1dd602d440182df1c5e02dc78645bd85424e2219fc6450f5e1eb43ed803d0cf209a60be8bf682ef202c1ff80b5029a21c40bb826909562024402802921ba2354868887f10fa3bac7198c8107ea173c2de867d15962af419f8de5128d16f60a68e3310e216f22e7c14d1c6621c477580b519d62a6c5568fa516962af22deceeb100509a61ff8269226d0ffe43f887d07fe3202134c331199a1c8a0bbc5db0e4633340bb8268895741c48448e75007909a693e80b5029a202486e887f10fa32048108a5314a2295452d89a71c5505de0bb927d016a053440490dd10fe21f48b287091436289450e8a1f105a38aa0bbd27d016a21fc0bb802921ba21f4337826888d30c4c0144177841e0bc42be8177298239541898b59146505de014887f100a21f48b286cd0e0205da134c269158105de05a927d0bb61c8c9778d5317d63aea05ac4ab10fe12ac7df8ad9016a05345648177105e35ac86e8eff23be22043ca8a571576180c234862b19022b5c8b4829515b63ff436d8865140628841c494da8a4f066401e44ab816a202c51e804307a60fb41fa83f307ee44dc6408a57007a12ac6a78533034216645018dd7157512ae05a828587ea347a05ac0b5050a100c640887d016a0a142018405007a2a143d68adb100a519a142c0b511023204175828486630ff46b3945f10fe2fdc1a5864b1902192414d864e816b0a1405a89271f2e1eb4a1f40b5850a201456f8a57101605345648177147a010c86e8eff016a0ea455d882d1746280c74689470e02) (ReplayFast.packedGroup 6 0x14c03a805100aa04447c6894c9e5b16d431089c8864b1d243e941d59e5a07520d5c80d13d10446029807500aa01cc02880710356254419289b5022227947a589e904d6275440989c900a601d402a807300a201c40d5895104d62754196889513c2405486389c4a02b1be42a68889112e27b44e087a7246e2ce45e34f4b864a26d408889e5065a3b76029807500aa01cc0288071101a54540df86eb1db904460888d51900a27a2088c325136a20044e0820f1ace27843808111061e0cac42385d9135904466b389e10e0202340478f49128e20244d689c5139202dc2d98110900322346a8432590020c92449c897096d200625b8889112a225c4f689e113821bee3d38284896f20444f4421b8c3e118c2bd41ab912606ac4f4821b1382225c192c80b13c9086e40589e5111240520d5c89313d206ac4f0888b202a173a10bc495007907667068f68835706ac4da86fb00ea01cc038805500a2014c10b81d92a29085e3cf87610d56204c75b8b17096e1fa20ecc1d903be06fc048808d042e086c192832d06561bb44e089e5135a3b6c4e241d98df63e420d5c20f00ea01cc038805500a2014c4cb8f4b2a2a07640ee81ab04fa41e440089e0a0f3224c4f486fb0122024c3ab86e720f21b0a7a5c20f132e3d2c4f090938ec220027a5c89313d2225440389e491273d2c4f090931382226c4498d5113c9424e7a589e1100a27944479014a10320144f24f85902226d27a5c6fb041e2d5e3cf87630e7e1cf43f587e912320a3c2918507057a00f4499806f10de05845ab91968df701d4039807100aa014402986cd0df6545484089e51f0a20447a589b49f0b014c02a807100e601d402886fb2a2a42044f289e91f0a1c0c44a89e09f0b424c4da88171392014c02a807100e601d402886fb2a2a42044f286cd138a16c47c2509380a60154038807300ea014437d9515210227943668f4b865a3d2a840c6cd00521c043838805101227844e289e913921d5caa244198122023c1ea8418a0f31e1c3e9504d93da40ee44489e8a02b39b44f6500f8d96491c18446fb8df2278437d89e5200f20347fdc89513d13efe40989c88967023404984b29f6b2bfc96092609f4f066433694ee9f4b0d3ca6c4f578c8218f401e4f0d84ba0fa41bf4ef584ae0e125d7c4f7098e4c949bf41ff856a01ba08ec1ff023a20248ec88050baa4bf45d7811c9dd31704912464f8b6e193a75fd16d0ac23ab62e68fc09d4b17442e2941c9d1b048c09385d7009d3a0e0d094d91cef15146d787f11b6e512273ac2d7065a20ec18b8a4d24a64f92734c2bb2955003680f800c968b19145a28e689cdb1ec4142400d850a41143db800c9cd3441c72ad045007939360b685290ced391e84d91329c8b5234640490fa1c616e43eb890e9baf375c4d04e37983e1eb4860819900192c764d08959163938c656888971505375e44b897c93b71fa43f586c30d8215142a6894f13b6081a6c7c88312022f742a282b9084a46c433b4285850a21fa6bcd36715dd35d691b90a89ae31c447ed4baf8e362eba2fccd310bf135ae4fe8d6b0656286a6b5c397058e0b7c5c182d717d63ab49994d679116354600c89ec9a67411439b901f1a3d34a61968317065e26c44dc92311359345e15981a129b210dc2b08bb898ff01b40348628818f031c08e8aff15d62bf498691b1156e31fc6ba81a1075629ec1668d170cfa486a68bca2d03ce047457e86df05f21ad497880d30b06168c5638d17024d31fe8d88ab7018e2bac63f8ac7199a345e0b580bd00de14542858d1728da2a9268bc11d15fa431c5164c7f823a2bf451686df2209031e516811d15fa0cb452483331522031c904850b18fe17fc1d58389235a2bfc40a91a91c9a2192063ca2d023a2bf41908a63065a292419b8a0f06662a442ff8817156e34a468b80c70b62169c552920b158d345e516811d1a2e2bf263fc11d15fa28b42b0851900de05ac63f8d17861e0cb46668a4898ff14640378167023a2bfc5758afd145a1b7c6ba81f10c462adc63f87e505664bc42d185a70cf249a45634ccd85de20540eb4c7f8ac2047457e8aff15d628b436f8c7f1aea10d41e98ab7199a339611b8a0e999b28b457594d9069e0d0c5248a63196f0b146b94c7f823a2bf4516830f066610e45484c25996a0712602c34721852f5e79686aa974f16d45074b77a4d62a925b3d0c715490346068801528fe0c1a5aec807101a07c25adc11d145a0cb457e4b5994c60c845164b4b82922d5a4ddc0f3061a08144dd803c963f4b349cc83069377171446f49aba19a42023d2c27b02d201ba128c7a50e7e094493d49279502249c6a849a798fe280c52b8ffd1575268e8d688411c8525ce2ea897292df405c5588acf17462b023fecfc714191bce2a3846509b904e607b813883ff20244058a49154a201c3fe411d901228b43798af912de268c014880715c206fc3808847023a202c4028aff03fe0d2c7a48a631b4a2a424d1c80b14922bac08e8a2d100e2b843058cd692df04742ec880b100e07fa379d3110de63a0a49cca911cf22922379ca2d101629240df8757023a2a94379880919ca2ada241c1992245047601482d7023a1c64402848315fd04762ea811d12e63d243b489391491251e38385d50236153476d88070d42012c84e848b09ba4e7c8284939941e298c5168809100e))) (q (q (ReplayFast.packedGroup 6 0x27b44e0808d07da34ea046c419053a27140e989e11136270444a89e9111e27b40488111136226f4046808f135a0d640d084b7086607cc2a08bfa896f42b4313928a811f023c4e484b7046d02360e989e1111e274404689b9059a023c4e48553053a271444d89c1112a27a4029805500e201cc03a80510126545425b88110a8e18944da90ad135a243e2da80b70d21106604789c9053a27140e989e11136270444a89e9011a26e41c48933077e151c31289b5215a33d44d6408f83a6023a14ec1d313c222544f4805300aa01c4039807500a2024c76141d380a60154038807300ea0144049951503a6270444b89e91aa210620e9c1d313da0244487829d283d243e08889b103a627b469489c500a60154038807300ea01445e8925317ee25347c794f083a7074c4de809103be02344dc84b7015a3f0a0e9c05300aa01c4039807500a2024ca8a81d313da222460289e9083339544e241d3812202347fb83ed1b6a220443f83870a6a061487541ab886a1fc40cc89508127024c80389e081273efc4e681111362024c15d8711012227b40d589d903f61e9c91b89510fe106ae08889b1012627b469489c50b6212dc80540939382225c0d54091921e27246c789ed012227144b589d5200e2784049808d137212dc0bb89bd083204444d882bb101a074c4f489b51d5226b40d0835924a6536ca468e772779363e04889c5121e27244b589d5139b22240d5490f9026243a047c9e1112a023a487c091138a014c02a807100e601d402895150dd212dc40789e90fa227342dc888913da225c4e086451882166219fc5451b6e19c2049c091138a014c02a807100e601d40288111136238d4388951512d62724049894d0d9a12dc77289e9112e22244e089ed05761f444e68645168a16e419f8d8f24963f5448787e12222108c5e08ef09dcb02444e2805300aa01c4039807500a204444d88e350e223b0ea8a8e5592d6203c4e4496b8b6225aa71ac093012220bc4f090070e41024e08889b10e0a278444789ed1d86024a4a8c5450079251630f8f80864b065c33d4091822226c404889d9180a27b47728093128a2782049c89b138238b472a4091812201d4039807100aa01440498053180a27b46a889e11136401c36b89c12a2a0a143c38951203e0c924a8c9ed050a1e1c822809100ea01cc038805500a2024c029803d0f6e0c9619289509aa330144f6808d137212dc08889b102ee26f420c8d298e3a15346b18c81081645b415d87ad007a066450a85610ced05de7cb8d690f5a05da5a3c2bb168d30fe02483590342421c7f48189030e4a8c15a8928980b04444d888911112223c4e089e913c2002e005916c91271ddc49944199382224c4da838b08312d1e1ac90ec962701fc037482186b23dca259c305180a0c32046c08d1382224444d89ed29922782047c80f13d1023604784b725e201c4039805300ea014402a8111136235445a3808d24e6253438b83411a5238d44f089e90576305c8b68c3f25d90236047808d139a354408889b1068227140268f0913b207f4589882108e6278469484b2968f023c04689cd1aa204444d88b47138a3c244ec8b130dfe11cc27e84b31cd234a44f04f098dba11f42594b4783420d042eb8717210e012470a907d01de1bcc037816902d63d1401e85411ce231b2047c08d139a35442d38fbe811b04444d883411e5a27a461f8b47022226c425b808d011e0c1c8e58f08968f04444d883411e5a27a45a38c3f87e630fa796c80d1aa138d66a88111136234a436e89e1138a1dc48b64d51822226c41a08f4b1e5a38d44f08b47139a16bc4d681a11aa12d1e08889b123960c1c1828c2f135a03ec0fc8b470b6a42144e44e358b4604444d883411cd226b42da85b70b5e27244e289cd0e3a15344ee8e349e5b3d2c08889b107e643344f6888f13c2151444489e91e5a190c29a89cd081616ac4e24f2d8b462f043388f2d13593d2e029805500e201cc03a80512a2a12dc08889b125e2320c69486e913b227844e281fd18ee4754866496b896e00da05ac33b016912de1878111136225ac4dc831706460c744da89ad1382068425b82bb24a63e9490483bf13d22cac61fc88913d92cae2a5948d07ee320401e86770a3251ca25bc9e1112a12da4b5c30f12d626b41978335136a270459589e1022226c47a589ed07e63e1461f93c69f0b0efc7fd4f4b911e2782595d3fd16553b763888c1696572cac4f64d29822226c437186d713aa49cc4ec496b861e25ac4da83291382068408889b11aa2278415d925329b234a486689ed0a8a22244f489330eee462c7c3867692d7224c4e081a112d627846a8c88f232227b24b5c893138204444d88bcd27fa0efc82641119aa227944b5832d136a0444595c811207525ae0888d5113ca40ec7c28d511dba2792088c96b13d23d2c4f089ed00e201cc029807500a20154088894d1aa2279436f820f102253244068e7b165525ae6a889e5112e27047a589e113da01c4039805300ea014402a8111129a1b7c048808d27fa26e4190896a9e9735444f28ffb102201c4039805300ea014402a8111129a35444f286df041e26d41969007165535466a88f4b1ace2782614c0b718513d2e038807300a601d402880550222253410788011382201c014880b101254544e486d51e96271476d89ad06562caa7a5c07100e6) (ReplayFast.packedGroup 6 0x9363568261049a208c86889a8849b0984126898904ca09c44c886d30daa26044b694c51bca171c6d68db106aa00a41008be084e3201c130426584c2529c33e8f6a84c32684056824d131209844d483c905f625a42b8827113321a1432b87350f6225b41ac8975049a2624019803117c20be44b882cd04ca25e23d8c0ad0dbe529a39ac34307e63a6a32bc24d1312195c4b68321065a25d464589708caf09344c4827113321a140568df712ea0c5c4b880e9102a3704a53457192fa0bec4b489a1079209344c48261135200cc018923302ee25d44bc83d50ae10bee1268989134209844d48bf7134209844d483c9049a26241e982fb12ea1014201865916ca00f2279cdd713490bee4d0826113520f2427980ad006600c417d45eba2d219622a4c65728a909c63d0827089e70c8c19a897527fa25f21e4c261135209344c4899d113625f45fb86d7049a262401a83f3120225d488391c5133109c6883890110fd09961d58ff5280e1962130c265079225d42798969064609844b686df0a9109861918271132200cc01a85490dba260413088710ec220348b68d768a9302b40198031006a1ad43ff82f889e70f244ba8033006246144bc84f3061e0c5c18e832112e225f44b6852387562502279c031006602b444489df083326944088970879310641268989079212de32190f6883309344c483c90b8a237c20c803c893722444be4419911e22444ce897d219a0acca5543df8c8e512a1e4c3c912da25a419b86df25e225a42da89851112203c4d243c992d20f244b8888f111222444ce89a512fa002c9d489808793222414e4255866e0c8412a4371902a264214ec81113490996132899c84e302b4019803504e10996056826484c3260c4cc425592d233ec4ba424d806200d44148255131a156414e89a104c21b444c88829049a0b8e2be82e284c309544c68559105200c401a826113420a762c7862f00320472130c8290afa0dc44148033006a3034130425584aa2684414857d053a0dc64c282e38b4e427a14ec255134220a4019803510262644138c6d11819099601980350dae508a130c813132109563568b4284a315f42d2909e849b204c4c242238e062ce2103ca510b4e294a0f9ce3310b62b4a0d3d329152a16c4553409184be095c0a2813b09da01ba039c085010e1c4ca1640078ec620144088a45270601cc0d3809110de189400341d3870205060978f78800f1d8c4028811148a4e0c03981a70122001c39e87370e8621bc4a582b904e23e9c21c843522da2f4c1f88366800f01cc4028763102229149c181a7012221bc003919f12961d8c4028811148a4e0c03981a7012221bc15c8fa70a9a1fbc21a873707a6062c6ac83f117a64b8a003c763100a2044522938300e6069c048886f101e24c430e902f04a2001c2f582b9007a308c5a584bd028101ce3b181d310de18443b1879f0e7a074c437850b100a01cc8b98a290e7e2a849c18811148a203c559919f0d9624b40d782971416081c7138f0b09e6148ca3f8f75241e3bb20e9c0730f3e1d8c39e9173009e2014514873f15424e0c4088a45101e2acc1d8893307820f0c77684ed09d2141c3f786cb0566109c215892d0936098401e8a0b185a03c409141a7900a2a843b181a710de184440287631542069c4378811148a203c5598eb50aa6074a003c805000e3c0c49841d38bfe2a8457386d31566115433e856726621a640df86250c4e4a2c51441a7900a203c559845515ce204452281c1034e0aec66b8a288383152c49941a780a220141d88a771266088c75a885b101e2acc3b18811148a0b1c280838915ce1b4c22a867d0e5625644d081d30fde2bf498687870f361ac4359869908ee069c0e08e8b049a0f7c1b8409192661d8c4028549101a2b740398ae7012228a438e8d8680e71e7c0394091900a074c0488afc83a71d8c87a4091837e0244402880f076229dc163838903a62b0c16e81f311fd088e30d83c883e724cc2a48805076229dc1638389101e2acc3b18f2305c6282c05585c929e63aba0e9c80514ee215435682c7156615f464d41118e3a3f6a048c805189a19f433f8ae715de01ce38187631fb62d5a038c07323b201c2046d19f1bb901c6039880b100e37c4038808d00e620240148805100e04743848f490122340438a81470221024603987091e9201340388cb5011a0d6c404880b00522014403811d25e60244a158147911625ba048cf57012104465628fb10ff9024e7e28ac4812309940fb942901221ecc01e81990e6a0ad421c91cd04850246360933527aa3772046c807101601cc38482231be2023424c92f3007a066432385c3238d023e120824303ee4732046c7090d821ecc12a40738e1201cc03888051d6e4bf2039c80500e2202465a880b005204743848073040202346cb92fd1f22077c0478d012a3e024465d89f9150229fc8708cca8123294c4fa8a5117462952047cd970e46393c6af90731c5e3f0c872408d892e12640468071281d0236979803d0e123e440fb807581ee26ca039c0712a7a503a038c7090f621e2a02ac80b1475014e32c9250808f182473f401d80a20074795804680a301444f281111362202c02989e91002359c4e089e1100e051a029d08100a3014c02a807100e601d402880932a2a023437189e10dd235444e2408d8122074c4f0888f1136)) (q (ReplayFast.packedGroup 6 0x1d12424c1f71091257e201895e939b034c4db49c9922e409c8b8803c845b03140b74083845a020a4e2c9c500790ed61da84c2938b0fec5b949c195de290418b8a5a8107020c57749bd9046443418449b9819e17ea4dac7550ea622ea4d8ce7b1452462452f49ad87ee4f2488449a9915223224d2c35d0342536c1ef48a1914222ea4d0c0771175035e513888b145501460288b1c805f00bc02880d68d3b014434e41a5805e01440d2499d80a200bc8f4438d80a20e3223dc02f00a211ea4ccc02f00a23f9a0abc05102ad265602894769323014482440e380a2038a4c6c02f00a250ba02dc05100b512c6028802f0961262601780511d152616017901090db00bc028886c8abf00bc2af4021805e01440104063805e014403148af80a200bc457402780a200bc0134981805e01447d0497d80a23f324bcc02f1d6506d6028802f036925d6028802f1d1d22b601788ac800b00bc00248a5805e2292454c02f1151228601788a092e700bc0288b1a919300bc02888c880ef01440178076916300bc02888b0917f014445f48a780a2229a45dc051117525c60288ea092db00bc0288c5292d701445b049698e6e256a4a6c85322ed24c6a9e8edb023523fe3708b229003065c2ec812b108e1f6c0c486788fff42947538a208ffb33043d8cadf0e6b2ad475d8fb10d311bc63f78bb90579185e2eb86168ae315c457346bf8612372c18246578f42442c5d291328ae329dc546940d145114667d58a7689e71c7426943718e163e8a063c34f018e0bec408882f06e213960a681f085f706842e482fb1f810dc641780c7102206842e4881701d20d3c1b88c7f05f607c46908b890a8e48220f9c1f31719126e0ca80f1024d014ea98805283af279c0eb4419855610e21e4c06f01863332063c811018d09560a6834f07562c9c1f682551c1a10c40ca82b9029e004c05e8ccc851f0a3c6fd4255875627ba063c34f01d209540638817102a10640809159112a0ba66508ac0820320bc97886f1144e46e456d40c7902220bc0f8834f09e6204432b85470ae20f2427290ad0a1614642eb81a124ce19e403680c70fd2134c6a78b510cb6049c080879f1ca6005c8d4410185d247eca69848b0d7e06c405e40c78ae20d3c27988110cae151c856861f0342175c33c85ff00da126c12a80e90e061cd4055812701a6062408080c7136e0aa22b8c34f09ca204432b85470342175c33c90ad0a32187c2ff80e9075610cc1f5803d0a6a1fa4387857101561cd639a90d7156a222455b4735958e222456246578bae482440b84f3034203a41a788ab0a9a3f041e48629102a030c2b844f3905e13cca4e8ed48ae30bbc0938c9924ea0e12279c34f105e18f4320803d09ca20449f944e58bae06842a68d171f81095612a832109372044530834f093510660d0841889370684444889514c6297420cce4529390f7e21c82791a410f262eb81a11f822f0468b843305f632049ae818b0cb50dc60d0834f0cea0f7c85686430a8e00f490493cc86ab191433a42fb8a9a2f0468b82f98c86191c01e425581d220e2126c1a1252900d62a6840b204e066475f80319d9219e2017c031134200bc4d28895133a00bc4d2803512fa00c44d0824d132a222437d89a884a319146688053983e00f2017c80f005d00d6209802f0062203c279402f8062268402989a90936261401889a104aa25b402989a9111e22244ce89a5001626044068991006226842d8802f006a0942171c4910b82136a12ac25500622684375899100a626a44068889134909c67138261a04e48b212ac0531352261401889a104aa26242d392f111120cb420c425580622684126899504aa0c8419b832d066625d44b4897112fa03cc2728d11011212641018fd284ab09344ca80531352261401889a1111e431c978899d1302168c2da889109221c0c4b4897d0342153470d949d268e4dc47e093491869014e4c280311342014c4b6825512ea0c8413082e31312093417c899484ab0b8c4c4824d132a095417c898084ab0b8c4c4805312da09c44b8825505f6261212ac0311342095419983f312f90bee01890c7134109c6029896d05c6262401889a1015a09344ca832d17362f82130d0c71301014e1718989130a00c44d0824d132a00bc01a86451e6626042d880530d9a1bfc779899080a72614171898904e225c412689950c8a3ccc4c080311342014c4b4832f04c1014e2e28b2900a5098601889a10b620982138c2e3131209344ca827105f31914799429d8e1612442e48d2a84e3261414e814d131a154c01889a1130216c41388566853b05344c6860305390b8e4c28031134202b4171427188aa0dc2128c6e91de500ce9fe8652806309344ca825113021c1c0198989005e00c4138897d23b225cc2ea88091e9225b44b88769130a25a48a280b70b520432138c019100a26a444689a484a320240198989130a00644d4882504a1098601780311edd00ce405827112fa09844b6824d132a49544c0880713221bb4019426184e209844b4824d132a49544c0802f0062202c65a897110120804841898484e309344ca82710e120d6c6f7427192da09344ca92551302201c4c886ed04c225a4405897106563d32130c24d132a49544c0880713221c942e5880b12ea25c4132896d06260982132c7091f5109863768f4c806725c4019802f24dd) (q (ReplayFast.packedGroup 6 0x18ac01e892310f2445c9604055803201540de85c715ee201c56f92fd24aa36b4405881b15d223545158e032656291c0498a61068a3c84506832b043249840ef8473060a389432190cc8127079c234821880ab06f4404880715be006402a81c50e0e175497e880b1b5a3d243b4932b282901560de871f23b21c7c00c8aff00aa2b1457b8809156a201c56f8a2b1c06134450685a901262ba446a8abf14c20d146c589bc812720240de8019156a13445068807158a4df42d48aff012620942c3847300961c7c38385d50ed243cc00b8f1889a306f438f8ac506ba13444d78af7100e380c00c8aff104a2b7c57488d5138513460ef81bd0e3e0d74404801914562bfc0498ac5104a268c4d78ae911aa079c5308d25060909960a28380837b202c52382650ffa0d2c4038adf16ca013c99581bd09a2172c0798e9b162a3a8c184932122c5134639a84d110122ad4551801915fe2b1404988250b4a261c74b8ae908e64ac20dec80715be2a8c51586ed04ca1ff44048ab50032134402a85531f62257457b8b610e4a2b142d28f410d3242bc0de8683016215aa5b0c7fd0032202455184d100aa1764132834b156a2bfc574896516c12d9613287fd0696006426880551546202455a8aff196a2ba44b285d916c33b6456247fd9546201c00c880b148e202455a84d100aa154c7d8903514191cd65518809156a1ff456285a500322bfc26880930e6a28ac02a855304ca32d49df47fd8e6a28ac00c82651546201c56f8aff1016291c3fe87250b962c5440d8ae9258211cc36992608ffb09944038809156a3ec45518a0d196a16cc5b24735900e2b7c107873510164caa39ac80715be2a8c3768af110121ff2268c265154620244038adf10163094515932b0dda1cd44038adf101209946128a2b101621043918a4727fe2d84132834510120714403883f09a218ec46f8bb70b32433459a830489a320240e28b610e0209941a28807184a013c40588412a0206846b68e2709a204ac3079247266a43325b0c80710120994612880b1e9254023d8d1971d6e452c3a2426584ca17645b0426596c22e343d8826514551ec65c68a61100e20245518adf0dda00a40df8b91151e1ec438f87011f22077c18982c50032233457f4b9194c22d84014831306ba083c0278aa310122ad44038b9915bd2e364048ab50032071402a8553100e2b7c574867d15fe298441389a319de00a25b0c80710122ad47d88a0d154616cc5b08c3710122ad45b2c0b716c92d8661b8a61141a202455a880715be34b45158b61171301c403e4b61900e2a8c4048ab5141a02dc00c85b31f622d825b2c01910122ad40e28b61972201525aac86d11752afe57488d5157d2d2e77481c4965320ac6754b1b852e4d4a55fc67d2019294e0af8f68816302c405c88a091d3257c44048ad915a23a24edc47d1253162c1798c0c91cf0fdc49447cf9a7a1f3c5aa453d94fa2244552415b824a056c054445b891e150c26d41f580920d1c29e806f2192116c11f81f528fe4a8211fc23f04ea090229ec4630a7a1372417cad115062244a648ad490031c7455f43518e061e9c111924080cb006402aca53100e01547828b4b159d01561a8872314a6287c4038ac9105e3ad456980551506202c8658a3a80ab01544008acf00ca2d84565406586a21c8c41788011d6a2b4c1cb8a53143e201c56481bf10122aa4567867d163a29541a2806516fe2a5a400c8011d0121161ee8d729003222c08e4351823a239c569835113b60e245298a1f100e2b244058a3b037e239c56983ad10022b3c78287571f660c3c1958313140229548f383e7242652aa400c9db075e47bc1c4880b14762ca45298a1f100e2b2458d8845084e20045af898f0e022c74159820923ce295258ec1bf058a0c4c16e480194a601940278a97143e201c564873710022024500892d155121163b2854b14a6287c4038ac9147606fc3f787f30e6e0664687843706ba21144a28d38963747bc3b283eb07d2107439b848293b7202c51d88e715a6294c50f880715922d945c48a55163a276c3a38c9715961c044048f4929b9276e4738ad3101628ec5c48b1d16522c6c78689da9637239c569880b14762e2458e8b6516521cdc3cf83eb03322b2c21a82a51719276e529880b16ca239c5698a3b17122c7424182a5171a2b2c38088091636276a5c6c80b1476294c50f8b8914aa0c4c5b28b4b100e341456444838fde15142a5848300792e264738ad3023a0d440ecc34518120f9c0ec82e696cb239c8334b2980aa239c4038acd15a6294c50f8ac916522b3c5a5901c96c3294c50f88071592251c4048701152e2aa47a495089697294c50f880715921bb436a8a97128e2b2a594c8071592294c7ac8a1e963b2a0c4038ac914a6287c7118a549637294c403870120ba5392529c82f1d6a202400c811d15a62aa44458acf0e3654f44058a01147602dc58d8ab90b863e644238a830692294a58dc019023a2b4c58d8a9723b20d4258dc8091552006408e8ad3100e2b244458acf2a7a280440590011475294e04a8a5493df209c5f749ed932e456a087c0d3021d239e4178eb48f7f34dc86283ed270214b429887be83db232447381ec93d30c7c6b949e7a33200f24f2c77710dd26a60f189a8841b021c042849d002e08324f0c18b22c527663c388fe93ab03e47ce49d19932) (ReplayFast.packedGroup 6 0x47c40385630052024c0a3801b0aa225dc7b182d91871006e08485d9003a202c403811f0126006c0144093805217640388807020e00742b1860310c601944208723058e0714a7482c70ac60d7c04981bf1e4604dc34d41c58ac615447b18c3927be27fa0a3c02900e2201c083885d0ac600644d181c500ca21040a3401b8ac6006c78341c5805201c4403810710ba158c00c89a30bbe206c0a3c4670e45006e00d8ccb140504260388807020e006408e888b003a21742b1880b0212051c03281c51aaa309c8c381b106b507160a380650c06047c00c811d003a222c403880b02121c040148f490ed2136400d89a6828f217400c811d003a222c403880b0212047c03881070ac6268c0e288410e021c8c0148f490ed20e5c17286c10f523c6400b8107079a066432091350cea17bc0a342e58ac6411ca23839708e603ac0a3862b1d2e36cc55d8a1d05b334b44ff414791f617ca08fc80700e2006408e888b003a158c2e1880b023e071416c863b05ca04242cc8701092e1644423411f805201943018553003a202c2e18071100e041c00c811d111621742b1811f069604243808f490ed2051ca7680931a5a0d220a3c5530ac6051a1afc67f140e28944968a9c86b7154c2b181471aa6315450c434b86b61c24423411f9016170c6aa811f06b637c44238a9f15b61b3462a411f80ca202c2b18c27021206c489285530ac6134405b908d288a325c04940d7948202dc5034071900e202c0388019023a2234445801d10ba158c08480d7184e047c01481b114fa2a1450b92af150d06c62ec81c5009e0d7482781a102561a840c48471036219ba08fc5630032047400e888b00e2042406b81c500ca180c2a9811f0032047400e807110ba222c08480d70ac607140328553224a180c44681470ac60d7c4fd8a7d14320cac0df8cdb038a0d2a1afc45506be335c4f8434b858e0b141a5872286bf11542b181c500ca154c674434b91aa53b2084c7c71485035e06b8071003a006408e85630f3e1c047c886c1108e11cc48c85a30bb2170c0758b6f1dda2104032870d1e0d03ae1be93d481af01c400c811d11162174075835d068a04245218a0915b6297469680d6821303ac1a28071003a158c3cf87011f222d7c3608b1b0212467c5b741098f3e1c041a28f9116361cfc49f819f0ece21049bf810910863bea075c07100320474446801d0ac64a1c53e8a85142e03ac1a594be81d71c043cf86c116be3e441b085d9123201bc0ce8b1b0e7e2dbc8f9844526fe3bec69a407180e2006408e888d003a158c0e280650aa6180c075835f06b629f454285b3198903ae4058019023a223400e885d01d637c438d8a7d150a2a1c42391410b8643fa075c563038a0194301855300320474445801d01d6282454f8ced15b5027604e82f68b6727e42d98a7c8f6301b477b471f807a190c8fa47198e7e455c3f746a1825a19d433c8c7f02d6521a2eac19701de04aa238c5d91e9206841ae812b08e217549908189086e1f9c5e045d586ba06844f393a488e317640d0835d0256413c0438545274a2f0433d852d0a6211c40b58447185a51fa105c03d0a8a190c9c341b1834203cc15994d9086e52d40b4820b053206c41d2c01500f10b9632188c680371c7c04981bf069202dc195856d00360b9492c90b5074a26621a4c1bf0e3e158c4fd81370dda33842b68b7f215e1d7c3ae86830161051e5019445016e423208fca3d146a33b44f941098f3e1ec200ec8070baa006408e8563021224c438c884700c6046c1a4801d023e2234493411f9712071200ec5630212018c5a5801d00c9018e38c854d126247648a4811f0096190c32380631da5042600c8109250e0472084c85d00320424391811d23b200a444580d71e4e405a084c019023a158c42e884102121a840a380288e6b47642ea876910361c1c46a46a190821754498854d1016047c35086710cf247d463f949702ce05f483646a18baa24c438c88470d42202c42080190cb636740bf8ca31b2a3db2350c54d010e47d46db8c711ce1047e38c854d08d2452435085311d1104262b1884100ca175439a89310a9a1c6489f801d1b5a452402586471fa2018e08f803d0a2e24aa00ec0190ffa175438c8847061e00a449885631016180c2a984a5023a046c107888d149a24d454289f9058a02dc67a83a5074e15b49bd80d908ae018c453801d01aa23740c881088ffb175438c8847298a0d1408d473590ba006408e873523b21ff239ac5d5247e006408e92870052158c420885d00320474412873511ab0d141f381d9060e0c141d78f69259223d410448258052158c420885d0032047440d8735aa3a222c39a481b868a0f9c0ec8307060a0eb41d78f69070e0a5c63247fd911a4f2a39ac0eb14122b6c6968a268e3f008c00f856c8b9f35cc50b41c79ad254c432c81c68b9721742e745c7946a02dc4fd45a9911a04722c3c9eb068a517c8f38c090a6a443a268c9fd140619f4a9a41bd900a0152049d5171431015600c81bd00aa024c40584d11262251c92a8cb52a3d134602a8093037a11a68ec8946812706f402a871910122ad44038adf12621754506880b005202dc0498f990ed22e02049c055037a00a440585d50e32211c4988a0d0a9a202455a80191036268c57f8a8f02360d245308dbd19ea4d0c1c58a79190a034c221859b1366))))) (q (q (q (ReplayFast.packedGroup 6 0x279e3f38ad307ee2b3c149806515a2279c2a68a97144a1ba44f78ac8944b231c0328ad125e222242d58ad524962ae24f7c7e715a60fdc56789e70a9a2a5c149806515a21b7437a8acb143e22247238ad493cf0e243f38ad3118e0fdc567829300ca2b444f387470ac227bc564877d033e19ec2d1888925e22b5436683d90fe127be1fb8acf0fce2b4c463829300ca2b444f78a1f24a60aec2058a010fe22a5c2db8d6093df1f9c56988c700ca2b440828a3b0dd63eda4f5c1a11401279e1fb8acf0fce2b4c149806515a21fbc159913312551f9e3f389bd901a2b223f3c29307ee2b3c4d989bd13ce1f9c33387e50869279e4de83f7159e0a4c0328ad1197a21bc49b819f086610d433d830f0576168c8dc8a1e937b0fdc567806515a2041451d89330c4a152c3bb87e90fde1b3415d842b143e19ec1968c86936726cc49986250a961ddc33b842b0fdd26ce4d687e7126e1f946f547e78a962e1447287e728c126b665e886f19be24da4a4c88f15a9024612e8257012200f4274919b1625224e28991d0908f203c55441ff92662f54218819f03fd0a4e0328ad1020a28ec1498847062e0cb41978ad314aa287c50083f3219a2b544498948934f189c4a5862507824a2a449c2bb0a8a1fbc268c893023d0a4e0328ad1050a2b54210829300ca2b4426883f7159e1fbc3f88cbd126e1b340cf8c870cf50fde14283f715a9268e4378677033e2482268c28515aa0fdc567880f15520194568854d152e13442d88d61170925fe1f492d885270a1456a829300ca2b4448487e70fca2e142104949911e2b3a149c29312120a1456a4909959e0fde032888f15a10a4e1fb829319022b5415d8a1f084a01945688949159222245698cbd121219ea4a4cad500ca2b44406842191122b4a1fbc2bb143e1094210806515a2041451d86790cee168ca888ad307ee24ae4448ad487ef0f4c0328ad1110a0fb452a8d5f134e35cc8dc81df159645ac564410580ca2b44493888915aa25fc4958acf00ca2b44493888915aa4ff452a83f70f0e1ebc3d087ad159a240401e8685033204147ca8a1e87ef24ac567806515a2249c4448ad527fa295446389ad134e24ac567806515a2249c4448ad5135a0fdc4d193fd14aa079c50f82bb12921fbc3a3892b159e0194568892711122b549fe8a5503ce287c40a8ac90cfa34a454b83ed14da0b341e988c7015a0bdc06987d115722efc62a8aa8935b24ac567806515a2249c4448ad5118e44cc92582b3157225244d689af999228024d6c34f034252324d3c06515a202b41e983ed17d229b24d1c5450a9600f49048c1f07ea0acc9fa497f928e2b2a4b7c2bb069a10c23aec75d114d2526366892b159e019456887f11bda368c9048a971f4a1bd402684d9143d251e7169045050a24c63dd803c925701945688895124f204456949098b4646e247ac5472159231e423830f00ca2b4444a88891c622b3c56a93fd14aa0c8c1908a01143e068492982bb179a2cac9044847908e28ea0fac5d30e3a07d2344c5d10d11218e17c90f6908f0194568832f14020c5c52a832d143e0ca454181a100ca2b4444492651bbe2b52421c06515a2225c262c80d15a5130690580c687ff495c1ff8fad11021ef464044018b721914a518bbe86cb10ac21682ee85834d1c813420195920534570410b902a1bf42fc8843217a061c70c840107ee05f415087a707a6211c00c836510c608040ef810b05821314260867890c72b04561889b150108061008a0914ba35145214201a50a080486f924914bd211e37e8843217a05f40c385f9029a012440986fd2896175c379812502d620343144843902a474c37e86c1213647b40c383f7101a201c58381830916210c0558401226e2ccc4d682de908707dc0544825a04e45aa3fec3ef08691f1e0e486ff22f11da63cf87ec8e37097401e470d857610c45e68fdb02fa409a384c6dd16c51a864048a510d37006c0de466f8efa3dd2300c85b279d17665d687a717a23e2c298895e8b67219492e814d20ad1646914897f007913662a2854b29d648245e6817d033e2fec72b44d18b621dc401b8ac886ab17140d0835488e3068419e83ab07ce10ca049c09303790f6615987d922650d861fa83f7007a10742b0947286bf45b492985dc86b7431c54d4289858a0a221a5c54d0b9a4e8c6408c570cf20ae40cc8bdd007907d60fa8bb100790d2626f86010bc10b961ac8dc285b30ce42a58545219a469a0a3ce5b0f0e21c44028f0105ca543c0d0880f028e047c8c58c5b038a322418782d885cb0b94437834912650b9672d88051e0221c449b83c3101e047c4088c5b191238ec19682e48693396c0d081471f010b9672d88051e021e1c43881a1028e071416cd0c71a8107162a68cbd1f81051e72d8787028e252c3349316828f168c72d88051e021e1c0e287770a962e1474987ef0d9a38ec15d8146838b21c42eb8d410b46396c4028f01126623943b88949102238ec08f81479212322208fc2bb29b5042638882bb28ba3f6a049c809003901f61ec89ee80e32a9c70f8a92803b006408e95070037006408e801d111a01c44038107003629f45428a8900fa3bbc50b407d80320474446801d0036201c038928710ba158c03e880b2a7a4384a6f401b80e2201c00c811d111600742b1811f003601f44058df112de290a00dc1090bb2) (ReplayFast.packedGroup 6 0x354c0f081bc803b201c0de801b101200b438a801c805b06f400d880915560d1455680750f661ed4046880b005a06f400d880914360344420821d15621b9c3ab86a1146e4ccc18988991f6629fc1c4930a8237153c33b408d901206f400d8345155a01d43da87b3005a2aac50d80d11082087455886e70eae1a84147880b146e4ccc18988991f6629fc1c4897f1e7901d60688809108206f400d8345155a0874402858704be095c12e8b1b02361b0c046889300ea1cf4a37883f230619ec0bf936280eb13a4276802d00ea07622c3c1bd003620245558a1b01a221041a28aad043a2ac437386a1100a1cfc3a295190a1a47cc8cf89250f0a1c1c36582791526077c0148313113206fc53f89a51a2a27f210ec79f0e022d7c360821d0d850d160de8809003a06f400d880500320474404822b1556286c06886ad0d42202c0318a3703622a4c4fe80411621087658d919f0e8907667fc84a2823740a436040d19012210403287d9100a202c01480550036286c77f93331036046c53f834507ce161c8f38c09023a077c10180d3043a2a9c39a804f152607641d780d1209e4ee486a421d80aa006c392925513fa2a4c19580410dda087208dc81b10161f64402805500363bfc9998029113220bc4fe80550036286c44c8ab1082624f408d8a930dda2602417c05500362ac438092ac9037024c3ec884111aa206a3f3c087010a27123ecc80500aa006c38a80928f7b1c8c53b44e3823a2bf226fc4e309be228204fcde70e861cfca16852f0e25027604f809c8f730b2c45446599c5a19622f5ce2d180651ea2bfc1fd1c42433463b4109a20e407c5ff40538bd6254c029410586720c12032c06515a20414541889b021110868de894a883f15342e091f48213042452a8421159d04260848a3b020a2a0c0328ad1112e249a084c06515a2041454182f1159e107c084889711222b4c56a81770afe169c2da85b11572280454b8bf7002246ec5e9457f82122eb4565806515a236fc4de441f95520414541806515a2225c755435180ee22cc258413f8a9a0d42084c10515060194568813f083e2ae40828a8300ca2b442bf8a55063a042454b85ab25e21ba44218ac8821301945688c81021215341118acb253e287c36f8105150615fc52a831d083e2ae497888970b4e211c569457f821210860828065105d107e0828a8300ca2b44322813e86971c4c5298386852b203c64842938dd21f4209fc89115a90426567806515a2041444d8a82820b01945688293159e252409f8293159e04240328ad10c8a320455c87bd15961b5c08289af021204fc64087bd15961ee4566868505262b3c0328ad10dae0a5443d8787034252ac21b8a5506b2403450f4105821204fc640829510f6041451d806515a20c3c19789eb086d04fe0828a3b00ca2b441a58ad5027e0c5c60d8a54827f0d2c56a810912a6549c210810906962b54149841f00ca2b44567889515a62034564813f020a28ec60d8a5515961e1c162806515a21b5c0568c1108e6019456880ad10064bc42d1857f0b322ae2210cff523f9107e1a5894715a9106e1a18b1e86972424149c10905260fdc1a58ad287ef1f5c3ec8777126e24cc313819f086a19dc150818b0a6a00f21a5c10905261f640328ad111122b543d787ad190200f471b856114290a4e084806515a20a4c54b916d143e106c569834b0dbe0fda1a5c41b15a60194568810514760a4c54b916d143e0cb42a6888925e22b542d1834b13262aa42da8a008837041451d8293152e45b450f854d083621bc8568389076228044078a6d1e4a2aa220dc06515a2041451d8293152e45b450f832d0a9a0424310894b15520f0415c87f30d9a4bc42da85a714022ae40d0949d118e10d2149c10514760194568842115921ba41498ad312562b2c33e841b143e06fc20f862116fe2aa220fc10514761084564841b143e06fc1498ad313de21bc1c483b11a9629b220dc92b1596019456881051476106c92993a91401106e210829315a624ac56587e710de0ec447282bb02120a84512841f098a106c59589a7831610423f3c105147601945688621134e2aa48018a00883f10841498ad313de2b2420f87e710dd2896210829315a627bc5648109219a14d43f3886f083e13124f7c105147601945688317065a0cbc52a8a1f140239a40d089a7219a3e1c262492b8212041451d806515a2409c4958317065a0cbc52a8a1f14020fc4734492b8212409c0cc842105262b4c0328ad115921ba43f388e5190e3e023f3c06515a21ba43108e671551131670288e4852701945688ac90dd224ac08487a705262b2a210c10900ca2b4426286dd15961e9c406842115a913163f384c493cf0aec76e48c785420be206ac9b701b203544b547e782120194568829307ef2b2c3d3892a8527231c084806515a24bc444485ab15aa2ae432287ad2951042614983f7159e279c4f78109143e1f9c569806515a22afc5898acb0dbe289454b8b158a9a1c3c3f44b1387ee2b3c4f787e715a6019456886f9215242244954abf85260fdc56789e713de1f9c569806515a21df40cf843507b224aa4f7c7e715a60a4c56489ef157e289454b4abf87ee2b3c2058a1f13ce1f9c56988c707ee2b3c149806515a246e44448ad5249644cc55c82b30b5e27ac21a49ef87ee2b3c0328ad10dd21bac54b840b143d)) (q (ReplayFast.packedGroup 6 0x28cc19789f9015a24ac8da8cfd24ae05349198a891f5a47f4367829519a908ce73e892b046626bc67e84ab204224c2119c30f125639f4519832f046627e24d7d027217d17d62fa8064934b1d1c6a145fd8bfa0192012c71d176201242ea854d16e2009429985310fd23a7c59086710ec624ea4c0c71d1762546a4b4d0f705f207e44ab40638e3a2ec40314959948e17741948a8e897b168429284bd0939255e0798347061116ce57b888f0bb901e603c8b3e803300642d9495380323c021afc01906bd180600c8600929300644e0492b80322c1a494c0191361249e00c8f708f7f00643df451980321462028c01900a1249600c8ea4921300646bc48ef8032490a46ac0191e3903b600c80ec918f006485548b38032496a450c0191fd914ae00c852a913300648af487b80324db2423c019266d210e00c93309083006459e4173803205ca41fc019263520be00c91389037006485d4819803252e2405c01923ed202600c8c9a900f00649c048058032518a3ecc0191ebd1e8600c946a8f0b00649b447578032382a3a2c01925ed1d0e00c8b0483e300640f8473b80324c3239ac01926111ca600c93188e4f0064962428780320a1a392c01924751c8e00c92848e430064965470780324a4a380c01924b91b9e00c908a8d9700648d146a18032469234dc01920d51a4e00c8f3886d300641b44687803228a232cc01912b1195e00c8a8c8cab0064577436780320d9a2f6c01914bd17ae00c8af48bd3006440c45dd80322bea2e7c0191541170e00c8ac28b5300642ee458780322aca2b8c0191489157600c8a0a8a93006457344e980321c82272c01915b9131e00c872888d30064393439580322c0a198c23d06b20132137c5590aba178a075c0eb0d8107d636a8d5280371e840fa801b10fd07d669981772899006e0bb87a11a66195c26681f50032006c699920515cd07d60a68d37031632045fd829921a62f94222943c8037006469987a121c6195c94281f50d5a09bca08944d0662153400d8a5f15862a3453b85711fbe0e14505434b912e2a1200dcd3304de5044a26801b281629e200dc7a11a6609bca08944d21c60d2c3d081f50cae34cc1e9826f2822513419890e300350d762d78a0c803700642a686ad250a0d741668395150a006c2eb840f161e173a207c71d252d0e56166854d0d5a0c7444b89571fba28ac1c28a0c86bb0d7453043858e3a01242eb8fe48663438c198434b966e2b121a2c5590fa216ac4ed43318032053403281b1250a0d2c1a28dc1070a0cc453e43859b82487c3e8889715450d2e00c834b14c2297c1aec89714990d2e00c9285029a01941a58dc1063a2a1453e8a8108fa15642d58928869700640a6806503624a141a2c519158630c456e431b8032480452f831b15190c4e00c8a5f256a2b0a137c7a120e108ae00c822a845f00645618a45072a2b72115caa1156635f456e41f58f422d343438d1e83e7517c640808501120ff40a690a723920a6c1a541bd8d5620544f641b1836239440a6929c836306c48d681bd2a4e411400c81b1235a06f43d08065109a2bec9cb8c0083c347bc1c040918e7e024439e41bd836206f40f0887f2359078600c81b103e64e6c8d641bd836207cc7cb91ac8363053472181b1029206f4067825f03c21d144a18c75229a13d44bf9471081d078600c814d1c8606c40a481e0837b053472181b1029206f400c814d03e251a439b84a083c31cdc0f841bd8032053472181b1028617b4263893f03e106c60d8814d1c8606f41c2825726fe1a4a0dec019029a390c0de91a323de13bc5ba860f137106f600c814d1c8606f427a873b070e25fc8d141bd8bfa053472181bd1a324dfc4dc41bd84ae0e1413f8742836313dc2fd814d1c8613dc0d88bb5029a390c0de94d726fd06f69bf9421175e095c13f82a1070506c60a1814912d20064272405590a617a200ec01915f60bc45068a8f066a1764574801d0a9a40e402a929f0f5a1952049d24b0a9202363d7803c80c7012438e8347029a15342eb8c810baa19e433884dd02ce14540fa862880ab12ac530401d958a16bca13401b80322a344fc920111dd006640581e1100e202440280550036024c00c87011e92018c51b801d011a1c8a031c063094a024c4038df0823b416455d40298cb217aa00ccb43005206f442e85c301261a6c03184a51012006455888071f3206c408e4019837a217400c87cb045d047634d801d0e4606f451b80931562201c7cc808d9ad62aaa014c8050d3600a40328019023a1a6c046862f0ab2364c03184a5012611f470f85a30b1e034c40493b903420d740958807009e37c411540639012018c34d8a9280c7006440388090126018c402822f80aa006c9d641d98e8e3152068c14d00c902364048aa6805b1e1c6bd402990122ab200ec029037a006c01680d10d420b14046928f003a5504404884119224b4440141ad835a09ba07ec22f01f90236402805500360764403802d10122ab450d8aab0daa07844028055038e047400d81d9005a007406886a11012023210ec82b19dd078640280550036202400c93ac83b320243ec408d955e2ab474c8a1a805b202434d802c80eb0b14743402d837a006401685a914fd00b601684690e2a202c51b8a1b003a2abc5588f591dfd00b64058a930e2a286c00e8aaf146e201c555867f0dda) (ReplayFast.packedGroup 6 0x17b432c84e30e8a0f741ba874509c61cbc2ee85190f7a47f42f68655025e200c39883dd10c20dba5d7c5a32236210a5d0c711175d2c2e904854b270d04be5c085870bda138c3a2872f0bba206c0f481c30a321d1c5d0812e93d327a42ae412f8aa2170c31d812f0bfa17dc307861300de111415c85a10b32308c2e2866916164ddc7ba412f8bda1ef41ee812f16812e862c387bd07ba2e825d7cb2b0d0d2e9618a855c974315442e1863b0d1e177440a91db24e204bc2fe8445131316642d085c501a634fc2ae4445888a3c7a097c7bd025e4b6a405c63b0be617dc0af912b179216842228099093213ea397c1c303d214643de91fd1702161c2f686550e8e202c46a898916a62de4068861109c621bc1c4836f1b321cbc09788790c5617da5a9c74500a61c8a4c4c3d307ba40f4271480b90ba47721eac68d003d0dd62a9855510061a34398898906e9070e0e181e995fa2bec8ee41c3966e24ac2b887bd0cae2e042c3865516a6206c2ee86cb03862d9440241c38eaa1a3c1c585ed07aa19645f781df151a152440581e9137e02e40e18da496a71ef432b8b370ae20e2c49585ed0a3247f45c085870caa21745a980d10e8a477c3a78751174a2e845d6c1b91a0d2e9616f8570974315c42aa801e96a714648fe8b810b0e19542a98b530a9220146bf4b5396a62e042c385530a3247f432d874510061ef432b8b370ae20e2c2f683d50a3247f432a873106dd2d4e59b8571101a1a1c3de8657071617b418884e4966f205459b48e181ba2d4a0e1c1c311c226525cdcfcf0a912e6682987bc97230f4c21a843103420d9a5c6c11f0e220aec6b8804d117a0a7c11e4b898df235d25c0c81316e3203c40d4b6f9aae170a5b2c6f902c52d2e2fe85f70a16301a567c03d0be214dc5a54651959e194461d44fd9d521572198c1fd256d020615d83310101002637f87290e8a13f40fe89c901f600225b1c711117a1fac1508be696c320544944b4d8b7e170a5a5c0cf070d2d0e16287bd03e617b25a0c8150ae12cae36686f916552cfe70f85ce967b204c2c3423187ce0dfc8f394070862376c1184b379022206a05ec14f002602f2595ce990a912c6e04281ad00e52c4e8a385ec961b05241c046518ca21eac8b846518ca2193401e497992f2200a584c32b0ab926864288b788e8720442b84151830a05422f2c5710e861a4c85f8686871b0dbc1ba838d161104c642887970f321cb42f2813302622682584c13312e52c1e407858688ff11fc74b4b058b5646e2581c95f0f76426257ec6550bd61d242724afb8caa1d2c2f547938d0a1e4c5d04af58dba1f42577cdd324a624a2573c5c500852b7649483f5055e2b4a56ad2651bbd2b4e1878de11ba524763d6888486332c342f683190d0d20a61ac843902d2049a412cbfb104910360a3887883db1c0c48e414d84062472031ca9700790096519892b1cfa0cbc4fc8829125639f4519832f13f2053418781ed14fa175c01280630d9508ce0ce86130ce507b6495814d299208cc54386cb152207b42d58c6310e63fcc86743798c2200f42a28677033a24dc43785f7060e0de420641ed8aa2156453f80d1101e1b2a001c6b5099207b400180e2899f11cc91186a9099e2a02414c96915010d160568344834b20a40d2470d8e0a1c3232dd4c924550ffe2a9908c812331d404840b190ae02c20dbd09b036d0ff61fe83fe8c5301a45a045df8bbe196a2fdc5df0c51004e2ef8012829f177c0a741538bbe054a27fc5df09fd13e62ef84f882a3177c0a840658bf601922f9c5f300c917de2fb806495a34f6403240cf819e0192278c4f100c9185630a80648c3b187403245ef8bde019209ec13d00c9050e0a180648293052403244eb89d6019230dc61b00c9194632880648c831904032463d8c7a019231dc63b00c9184e30980648c231844032460f8c1e0192306c60d00c913d627a80648c9b193403244e789ce019227bc4f700c913be2778064959f005c24b8f18868b1b4c1a241a58dc206920dacbb3036903b61a980ec8e1b0d3438645d38ba630fa566c73b1f69127e69a849e84e31c0c1384ac380d63d6a4f1c3431b0526660b694ae9003278c2ee43499372323a058c5530691007e00f80b08c2f0ca473a4073a61601ca017c61709a50006000802e8a43062c290479b90461e6a19ec33d100106de99e81b6905720ac7c142ed8e160bb2011c0231331212e2eb884a93bb0fbc8bd410b9586042a20dd0cd08350ffe0bb83fe88b71c0c22d487d8e1621f23fdc70b0ff5209e4138fc28b7716ec4ee4acb8672522a564c7a920591f162b087c48dfb1bf46374ac38e1631a255fc5091a912ae61a68ee686071bf41814ab38b9a2ef2554c5d11c7d13f637f84fc954301b49c546c99a121b2254bc5c1227d2a363d3916a8a7b14f42e74207840e17b2372c6e509c5231e463878495074d542f54a77926e4442295c01b0a5529b6944857094bf4cb42e1463f8c7e195a52ad2050a91294e62f8548948b44642ee4a3b9c1e1ef2514d1590bb9289691787bc943f46342a44a15a6be1952505d17d0ca9280679885ce93df4e4c27248fd91fa161a4f6d4850f7927ae99f84e293b74c1c32a49c5a7d2138a4e0d1ff0ca926f67eb85dc9373399427149b1961217b241cc8390d0d24c60be939c907720ec343429588ba3e7a0a6c23318be))) (q (q (ReplayFast.packedGroup 6 0xacca55855d020a034404981a50b85041604a80b30e1e1be42a48711009e10b41f782b3295604144098842820b02cc36686f90a92138c32a8393012a1774059870f0df215243888687009e10b4333863b07de0acca55855d020a15c419581810bfe204c6358586830315c42ae810f03021ef2333c4e30e5a173c32a868511fe170a216c5cf0c5602543a38c8105f2138c2e189870b0e10b401e85450c7a14d47ba8e1f2362168c70e887a885b190470f85a310f60d0c2ea40b38bba025432a8747085a15243d090cd01661e1c3c887eb09c60acc89940b3812a1d1c3d090cd0caa177421685490ea61d540d8862b0cb21d2c01e82b329561fcc3f5855d0a9a0b6432f86670f5e173c2b8810f24ca466421a84e30e761ef4343830f07121b843c9887912ea02cc4df47a18a8a14d43f4474b8a92021c042864b0c82191ca6984e30b862c542e78e1f13c621ea216d0a90bf202140c28189178a36442b8881322ba2dcc7138587061e13f43de42a38a8a337a0c0cea91679043e04a874707ce526c40d810f03022c34173837f02860a8c03782b9049e120c01e8535025d0a8e1f3818106fe2c342a582df007a18f4131c4e70be506060f983e723de152c131838702920604861863b085a17cc25e84e7007906062a58307061a109c21484bd054619da087c7472936025440d810f03011c062e185cf10f6387a087c1f3021e49cc38882bb13ba22f2087d1ef0a96526c40a85710bba1574087842d097a0be433885a30b72274c2c344bd85660a7c3f7442da3de152c1f391e7061a10a47c085930ced043e8f7854b03e6138c2ae85c30ab218bc08782b3272a305c2a4870f0171043e40a85710aba1a1c19591ef0a96526c0f985dd085a19dc0c78199085210ac08780ff181110b68f783e70546109c6048e4103120e0e37c90a88547152c60b87ef120e1be43e44263a3de152c1d683e705be098c15181af0d7e0c3421480ff031219da16fc2b305361fba151c3ad04c60be40d786770852479a0c0c0950e8e526c40d83e70aba1954173837f05460ae415982631bb608c4186842d0302430c01e82f917390a8e1f38435033e066400983e708620d04343830f086a06640cf818f021e0b7c3f7854b00de093c1c182a3029e077c18086670fd61be438785490b9e1a147e584bd0b850b7e04490eb05360c341c1814f27f1043e34383e7090600f43d485290a6a36bc10486710e1e0c342d1810f0b9d02e676f85ce812b02e440a80948323183c30991a10e0104be29785f2812b02540978191017220342ee8afb0bda1d1c2b882c507aa0b7c307861323de01bc15c87010df21c442a4868703ce2e4480947019b5e1fcc4bf94608def052432085f68a1f151431e867685bf1d1c09780950172064440685dd15f60f542f6857101a219543a28b810b0e218416f43d58ae217b449483150e220aec2ae8daf12fe494a16fc2c5101a17743a9875501a2138c4288cf505be15740d083d519de154449285c30c7619d21eac68b07a902e604a8191025e1d1c40d86112935025632a819101a2138c42887451702161c2f687470cae2cdc2b8892b058a025440d84e511aa18443a7875110de0e241ce82c50cb222ec5d68978812b17b459b892b0322034432a84e30e8a2e042c3868f23ba15c4162865710a219643aa87530f4201f404a8555035202e44c64375902a206a0c8c19106ea477457e4375825e06442ee8b810caa203446a817710221d1427185ed0b0e15c416289a0843f09b4156942c83c70ec4437894b05722e143f98daf1cb219b40e1d36b007906462f686550e8e041c57d81c309c60dd43438701165606440cf8199215215240f38c9513061b8423985cf0a9a1fcc01782b9286506464368701082619543a986590eaa229c46e8afb0bda2e040978587020e070c271874506ea1a1c4da8b2b0e8e1cb428790a902e2064442e885703c6173c10f85c324ee1bdc2ae8c29168105160a2818c8def0fac9c385c50a9619d44cc85fa843f154c31785a510f2418c1f1807683c71c0457d86550bda2e0409785870aa6041c3aa86030386138c1ba868710da196459587470a1e42a40b886ad132a238c45b874d0e96215c252854d16c21bdc3f982a517621574022949d043e18ac0f1899d0bc12ec62c3860323b635742c2cccb0b85143e32a85ed09c61a1c59585490a1e079c8f7936b192a260c37085cf16c22c543e485351a9e52742d185c10aba170c31785848a1f152c32a85490d0e138c3f987e90566534c01e85350a66143c01795030b9d2e362a68cae9713161c421856890db041c1ba8b810b0e19543a685ed102a476c49482c5074f0e9c765472d95f6041c32a86590e8e1e1c4a986f921521fac3f481710572152c436806f02aa26d2380c1c30e010dd61ba85c315f6041c38881c310ba04bc3968e5d122e00f436587318e220aec0cc8c1722451cb657d81070e22070c09787470e020aec8b68c17117a47bc9b58b8d033e4c4a1bacafb020e070c2718b810caa18bc1ba872c8e5f0f4c929472d89c618bc3a285870c06215c40a85711996157443c83d324a61f621bacb810b0e180c2a9865510ae1cb42f041c395f605dc097cb810bda19543a391fd0a32070c0f4872f103617740978b890a921a142c380d10aa63592097c6550e5e17743a987550a321ef48fe8b810b0e) (ReplayFast.packedGroup 6 0x1aac4098c3c8a5f10941ba444399961572079c087088603cc20f4141a1ee210a098c7530262197c31585ff0166195c32a87470b0e050431d864505f2191c42b84e306ea252c15687ef0f0e409c39d852e86eb02cc3654141812a532432a80950166195c098862b0b0a215c2b185870b86154432f85ff0e8e138c39485df02e2062c1ba894b101a23541b181410f7a0f5c16382d505a615c430c8879050e1e1c3cc87970fd2014438184850b9d06060c086568ac704c432f85ff0166195c2b1858581a218440c084e28ac719542a487210b0e170c31580b30cae1d1c42b842509c6177c4a9808529a61fbc3f489650b9e1c7415e852f828215bc3de4425a9920252098c095026223a4271438380da01a42fd4131826220341bac5dd0166093e4468656830322342ee41318ea6161c0c085c30bfe02cc32b80950caa196440d84e5299218444a5874f0ea2138c39488570c5e05043de83d7026221e20a0c65510ae025440c81411f7506063a980b3012a1d1c0c0881b299206944a5824f11be534c33485c10fd21fbc15b8468849f43dc2c386110aa613942ff841f0413173c4218cc4834b161c30885530bfe34240b990f71086159a0c0c80d012a02cc47486ca829f1be44e440b38166161c40780b306ea161a097c787021f2c8c2e140b3816602543a3812f029e21bc2ee81810cee0b642a28571219a10cc18783430aba043c75487bc830304bc3a3814f10de206c34785dd016602540cc81a10aba043c3de838303020fcc1f78425117a1c4447f91da83031a3c8ed81a10aba067c43785dd0ac60e5c0c086710cce14bc1af4181834215740cf818f0a9a152c2e7806f18520ae49e08686829f04bc2b180b3012a19543a385ff030218444a586270aa60ae40d2858503320684335866d0aba26b4813875508620c3c1a083390d0e15c405b8b890e1e13940df82e1058e1ef44c590410026053c127820927f223c23aac199204e532439d878709c60f4c5b6885710f218bc2cc85c28b0b06044a582b90c22154c04a85ff025e02cc21a8c93087243342b883430a8a157433c80b72a2506963f98daf0cda06920c0c5ff025e158c05980950e8e206c2ee81810eaa1be485490cd0332392c2198343067215742b8858503321be468480fb1876364461e81d50d55060640d812f016602543a381810b9e1f7c9fe88db12ea1fcc45e866d0ff925d62b182bb0572013c48e8f470aba210c4ba8b4091b71a3c2b18711009e3d1c2ae884311b60ae448e91db12eb274c2ee48db8e221a1c2e7804f1e8e1574020856310862d0405b832b11fe1ef41f388db086923fe2ee83970ccd1f7e32a85490d0a170c2d287df11fe1c4434389d9110a3dd42718e1f123b183c309806e8fbf152c2a2866d219a10d415c87df00de22143098e1f09c523fe2a485c30caa1a143f987e905761e1c47f86868303206c2b180b3012a1d1c2a6870f162a52743f982b30302170c143891d27fa1f2248ec74722da15342ff853311bb439c017435789b614cc7f241818e1e15343f982b322da52740258b1527fa17041ab412f816602543a38181025e543c40d88dd0a9a1c3c2e087f3085619e246ec16d0a5e0e240278f470aba23741d683bb0f7a199c2b848dd8ac605b4297804f1e8e210c2ae950f0bba01bc30788150e5b274c2b8452fa1ee0d04388916d13ce0134708806e825f02540c0856301661d1c097872d0a5e34244e483f1033203ec01d8677178a364461d854b03aa3e4a297c72d030202cc04a874727fa237429790f706820aec471d16d009a543445e48dd87de107445e486d9a1a00f2297c12f0302025474e810f0a5d1cb6097868f03020e2404a87110e1e1a1c0278f470aba043c3de8f2523b5199e79286868a5f1ef42ae868707123c945a0412f812a06040598747103613941df8933098a15c42a58199034224c4214842b0ce215744d987f30b46170405b90270b9e11a40268c2f193a47342a98239025e43aa0c0c56301661d1c0c085450e5a199c3ab867710365274498842b126630644d993ab0a5e146a396c74701660604043872d012a247427185c302da1d542a4895311ba21b4a87881a91bb15146d787e905760ae4299806f0c1e1454317802f116f261c2e7486d8e221c3c34387af91fe173a3aac5450e8e1ea465e87e90df2206a396c65511aa1a1433f85490df242a48ef41818302161c40b85870e5a1d4e31083748e5b161c39687470ea623941ba4753901e49c23a5c199204d1cb605991ef075a187c951810e86eb204c40d4181812a4ff40c08571077e0dd2333c6770eae10ac657418189c6170c059809503021ef48f786670aba454c08746678a96106c0d08bd30a9219dc2e789650c1d060616b85c30712025486680b30e8e0dac16381811036199c2ae81a1068652ac8cc82b9007a0f3c0778e0d0319199e7f88f23085b1c4434341818ac60e24499854b0c4a19dc33881a106be157479186868167025432a87470166206c46a94c909c6214440788110b0e15c40c085c30e5215441c983b11a9a1ef21c9c86f1296198432f8cbd057214d40d2d0cd0869060617c83ef05660604762886e830320442b8880f0b0e0fbc15994ab0aba02dc1c483b112661ef42a584bd276e26fa082c0d31a3902ce40687cb012a195405986f90e221c3c2a48687009e173c216808507de)) (q (ReplayFast.packedGroup 6 0x17b46e9892b06aa08f644789ea8383023c52c85ed1ba624ac494832d038208f2196c92912560aec2f68a2f1ba6298430b81a11cee240444489ea811f17b46e9892b034217b4494892b011e0abc56982d7810a022459d408f811e00fc07e8a010bda27bc3748dd3125224ac187832d15de0aec73b803d246e062c4f582d706ea19dc6ff853911fa115425a43758bda462c1b4c88914c10b5e2f6830f0b4616c44d882d7093615e4528432d925617b497083018bda223c4a38a62811f17b4494892b061e023c15d841d25c2223c3ca8a6285d704ac98a867485af168c4d882f90ce90af692685ec853f30b41d240fd8bda03f46e94113968e1c7415d829f02261ea417642758e3a0aec04485430cca044a07ec929125617b415e830f04ea03f42a381ff249a4b8215ecdd304ea03f4494892b0bae0c3c16b82bd13d50b5e6e9892b15ba32045e042bd8bae068421b82b5275e09064a5867a81fb175c1878929009224ac0d0812d1816061c7f482bd0482135416b864305f22fec157926701f90906494892b061e151c2a0803d055e2fec07ec24104721e9407e42d78bae012463684db09aa05ac2bb8717002a30d215ec9290092175c187892b0342302c0c38fe9091a165c01e8bfb055e090425f867884eb374c494892b15de527435489e1168d08f615d8d870eee24dc49982e4846b050c032422985ae0cb441d422799de17b20f4c91f15f1016e02d81e883a318bc2b741ad8c0a159a0c0c6110be504862ff8ca50c210466966886c81e7257c5fb40958b82173a02dc0950166016c079811909c60bac6404119901a0602079c0950166016c40685dd049e03cc271410f819e17da079c88109561eb44af406da2ee170a02dc05b0a9203cc05980950e8e206ca64886f09c601b4044880f0b0e046431e85350c86064c08741198a8a022404394c909c619dc33892390232048425b85d706f2043e2e189650b9d01b640d881100b61d1c059881b01e621bc036809529921f240c9880f021d064e2a687ef0fd209dc38e82bc821f016c04a881b299201b43e4803d09c6254c3a380f30caa139443785490166195c2e786d3035a043c0c9854b1b0a1fa41fd823504520c120c9c277071247ac037823d0602064c0b4855d044a089c7f1410f8e8e02cc02d881b01e621bc27285490b9e1b4c04a94c900da1f2427189530caa0e2434286570fde152c8f5823d0aba218c087406d80b6025440d94c909c6254c3a380f310de13942a480b30caa2dc408b81ad10220ac40fc8747022e173c0368587010a5324271885110de0e2432b857103a20c048f583b91032152c8328275060a18ac1a389871f5e164c2e143018d0a08f42ae8957021d08f62b887bd058e3d942c341d187121fcc3f5854b054247ac3de82c717b2170c8e58584835b139432b868708d21ec48f583c70f7a39e42b841178a9a2ee40d686a50fde0a7c08b41ad8a9a2ee41588291022f1534408830d060a0da408b8f5280db1b5436986870b9e0ac4352405b8e8e0254059805b10361be4036823d060220540e885dd06ea02140d680870d0e15c434981b30e262e0c3de430180da0254059805b10360f2c180423da04e42fc8b8803d0a8a36a43f6406d80b6206c37c80b3012a1d1c355881309fe053c1e2806d047913fe02d80b3012a13fc91086ca89ff016c05983cb8f4e1b2a1bac05b103602cc04a8815079607cc1ba43c58df2409c9d39171178e3df2180d0bf22d620545f9423d8df2409c85f93a722e22f1c97d84951659016e02d8b0682cb00f48138f1680b703cc3a3886f0166025402d85530aa2170c31d85f721ee525c33b854b23d6202a02dc0f30e8e21bc04a86ad0166016c1db827b078a09dc3de880d0ae213940ac86870dce1a94382823b047a0d1c02641599cf2195a02dc74701e602cc4378131012a0e2442e865700b6152c03791eb078e057c0b281690f7a15c4163815906021a1c34984fe860315c41808d9b0b7a42fa180c2c70c3105662b882c70cae15342e7885d02b20c04184852f0c330d1c2c2cf650ab914be18785710d0e13fe67391de860315c435686e703fa0bfc7468205901a157449684e482b30c34183820503fa0da401e804f024a198c0c6405b8e8e03cc04a805b0fde1fcc81386bb081219dc0c5909480b71d1c05980f310de04c404a805b056200f40ac818b031231f20acc67702f605f463e405b8e8e02cc079886f02620254a6486550d0e541415e86f90e061f740428bb9040a13942e7874f0ea209d402d8bcf1e2d016e42e86590b8616942ef88110ae217946628cd302b2016a13ac6770ce248e4090950a826302242a287a90fde1fa413b8705057903ce05980950e8e17fc09885450a5e1884308894b0c4a189c2c3855301e61ea42b18ac90fde13940b985cf056e09dc13a8687060210965a485c28603161c04482f9118a126427f80c9096e16842ae8f51060224b4177857083a735342b840f3812a04c429786550b0a109427186110166195c2ff86250c42161c39d895303a618bc2e180f30aa621748ef85cf0b0e204425b85710aba210c05b8c9c83a721442b787bd23d621e41e981d28adf21442b745858caa109427189530e7614bc4a58851026202cc32b87470c56241c136827710f20f4c1eb837f0f79158e04480870f521be48f693a7267a1fb424a82bd04ea) (q (ReplayFast.packedGroup 6 0x1e342e786d909d2141c29f840d0b8611f468594250ca910360d087bd10aa17148e3862b05f20abc21b935b081913a60d08bab0ced06de4958929052a01ec16b811a82db092c0478571058a38ac4f7412f8496046c2f5807b1256092c2e782951252203416b894713de20bca8785490cfa0d5409782848237092c2e785eb125607c427f894909d213fc4a482951256092c0d081f10b9e17ac494830f0f7a06dc219843724e20ad4157806f226632040b68513023506de12584ff12920a5449581f10b9e17ac40381b70a2719243dd85290a924e1c5a641b7849607c449584ff052a14bc0f8824b0bba24ac40386490ae213fc4a4829501a2173c2f5808f058a24a429285131bfe0d5447e85c30e4638ac2df84e5036e1522289c05b0a260342297c8070c92177402d81a101a219dc289c5ff0c0113fe495824b0bba00340f844e987da251c5fb8b4d0a9111ee6e686b30d6207ac23d44bf8b8a044a25ac603167907260e481f704750706315862f0b8617140e094d4895b19042f9437589ea18a41ba4467a06231d439e84f509ee13bc4bf803d083b47bc13243798f660de21e3c7051b5d0bb64448a48814706842eb80a284eb0bb4043827485af536c43782b5129507be39e84a109de01ba089c2f912150446089811082d3224c120415f8c2221ba06fc3a502d101ee04781ef078e24ac494829501be13442ee830f02be0aec15289ef0342494ca6c83c50ac20a6447e82d70b46249403d83cf12fe159c04dc6030a1d01ee14a830f125624a40af89ef01be023c2b882c5078e0aec15284d124a653641e2829911fa0b5c2e285c30b4615840d085cf03623f5403d841d0cee14e43f0809b17b200fc2a48dd9095910763158663130e1fc4382854885af0aeca6c8561078a494c0d082a50b9e13443a38f810cea19ec3c191ef03161f84699841105ae152433e8d5a853315840d085d1128a4a8c33d806f0f0647bc0c587d7018a34cc208857b05323cba1e3c30f12520a540af80df12560aec152844902e60684a6c85d1078a25142b0882d00dd0c5e6958c0f0b350bf6382891716750a96024871d013609f41214295811e374c5d285708337190c53a410982e61a52070c1a10b8a066c15e40df85fa24ac494810901be1714070419b8ede0a52070c1a103e20f1414a40df82121d144f5815f05fa226412585cf011e17ac4f78747125224ac18785c303e2066c1e281a1052a252c2d185d1124a23f40b9869511aa1a04341876d00ba07fc21c83d3054a037c3c788790fa618ac29c89a281bf418c0288ecf21aa18ac7b085f280a3038406f80508213092c0af892b062e203c49581090e4603440af82fd0496023c2b882c513de1d1c47e8e2b0caa1efc1158548821303440af824b011e15c416289ef12560f1c47e8029100a152471581090ca90f1e40783178bba00343bd42fd82be24a4495830f062e0bf21b4c08f0ae20b142e187231aad0c5e02481a10bae0f1415e8b4505ca51bc17542fd92520124125815f12560c3c2eb82bd0e6a0b960d0892100ba0b944338c43055e0be417542bd83420bf43bd419b90a2215442986550f7a248402e819b0c3a0af218ac8f7087e163a17ec3c50efe144c12042bd82864eec0b780bb09ee019214ac94b04822b0c289806e8147012470a8dc70f8e028c2458294853f303c695424b83de023a0afc08f02be07be18b8b3282d3172402483f5083a04b401e829f02d23d120afc747011e24a44958571062a157423387710eea1df40d885dd023e0e242b0815f10ca07bc31592a311fa180c2fb41ef8e8e119c3b885dd078e27ac187892b12520da42b8808f058a0c543a2877d0ee61d840d882bb0aba066c15e8949023e0e2443288c312fe1ef40aa8659041e21e4415881311fa14ec3cc82470496366430186091176235c46080a103de0bf2233c3c716b9107607883f58b92371a1e3c80d12560da44038929061e0f1c15d877325d90f1e4958369100e023c2b883150aba24a418783c68797012438b8cf8878f068421b87c5055e00f4640944b0cee0e3e289854e86d31d1c047892912560da41c780d116660c5c18a855d101a06c42ee864903420f1495188fd0c060f1c44183ed08ce1ef21e3c6490f6e14a43c08676878b0ad413f94da874b012438b85410bae38547388dd4871f2d741b4c08f125224ac18782bb0e220da42b883151d0615721b4c92912560aec1878e831ba50af61e983dd085e47bc3de408f925624a418785ed1ba6023c15e8a5d05761c441b48a6311ce02343b8877325da0fd4741803c811b0aec7ed8daf01190de627a873c86d317b41b4880d011d0af6047880d05790dd648e832d89ea08f631e85f2838317149b8408f8bda0704970823d12560dd453085ed03824b8404789ef1ba624a418781a1128e536c21982b507da252c89b832d14950dd62f681c125c2217415e41c1811e17b46e9892912560c3c4a040fd89de17ca047c5ed145e374c494892b011e03f452e870514b2185c0d081c113d60c041b44361911217b2180c93307860ec449b950f0a964d745dc943b098907066e9892b03422b7464089010a8a0d8433b40fd811e03f43e584e9060224aa047c5ed13de023c0e092e1249a24ac1d891371496543c196c37514b219f41bc832d14bd0de62f680ad100615f4407897686eb216c42a838e865b) (ReplayFast.packedGroup 6 0xc06315949484db161c113cd7d0b9d087602d8eee834b1cac02d86210b0e08742a4880d09ca069438287030d0e074677785ce834b2034136821d0a92184431085870aa617fc0e8865f0a9a173c0b981a508490746406826d044e1ef410e854912961de431086110fe61fa415c87870cae074415682f90349074643885c30e520742136c80d044e146443887450c2218842c3855310a21cac46a8802844f087430886210b0e154c42888710e56203440888d50ae209b43a2822685e71b343828d530d0d09b64a58779101a18948f585490c4209b409486870dce0adc38283c70fe6206432f81a509660e0214ac4b7103226ea136c7030a9a2b243f9826d0e2508764a58779043a15343ac8687101a1394395805b10220a5210ec6210e56016c406822a80db1524036821c850335f49c1421d901a01de2e784e50da61cac02d86850d2a203c0b9406d8a9208742ae841310ba1f2c395805b00161534343806d05021dc449b83f709ca067c66f81c51d5a18ac2d185c10b0e170c2a88d470902227c4868b6b269e01da14acc970ae10a0600586871d2620342b88c9709c901b62a4821d0016012c2a68791104621c4395805b0c22252ca878cbd05721de4a6987f3101a1b34272806d0cd60a543e4829b183a0a0214ac4e50e56016c29980db09a901b62a68851086a0f4c5dc803d1a9e1704036421d90a21a1414a85cf043a093214ac68510a20bcc499811f0d0e203c2c381a1043a21bc14a87710fca151427289ab162508764078587034218448c5855306860d3c2f6821d0ae10a5633b82950cf50bce407858703421ddc3128f811d26526c2e285710f7a45542e142958c5617144c385c284f702ac4df425f945a46e4570424b89ea17ca11cc3e704060c14186834301fd04a602d86550b9e13947778586822315144c78b7504be40fc1d7852d1f7a19da054c017131e2dd403584f8811f183c48e920905721d9c7d38438811b08e411d871d009901ee0a18379131e033a00ac08d002a092c2e180a900f60a54494892b061e45b44a085cf011e17fc48e860d04f623f42d28cbf089223cc0b9408f849624ac054830f12520a544a081a1011a03449298301022247bc9ae807b22da173c4f580150e46170c3e58103011e083c09491731fb635c42a486cd13de11f4606867d1fe61324179879b12a60de423583510b46169433a85870c8215ec9e880be86a30d4431c858c825324ac054830f12520a544a081a1011a03449298301022247bc9ae81b107a627ac00a87230f0e0a8443c803d0c56060c2fb41118c1e49c4287897e811b092c00a892b015202342ee80071292044442b83688223177400391dd11a90236125808d0f7a0444054824b00f60a54494892b061e250492983d506ee25fca2188d48223092c0478571058a0054391884d16dd023612580150b8624ac494829500f6023c2b882c501521c8c426808d13d618bc2ac83dd10f21e1c20591731fb635c42e785490d9a27bc23e867d0d6a0bcc2c7408d8576006c473808d0e2223545b74015925602a40298111125224ac05482bb011e092c2b882c500f60a5418789eb0e8a04a400381b10bba06dc2a4894124a60e241e9801513de08343f7854b0a8a47bc1e183790c7612744c443c38b9e1b4c33e85710f7a0f4c2be82c5020604d42b887bd0f361964393853b0266091423d87410f3a13e4464843b11a625ac0729184826b04d45fe420d8b8a494c4a082bb0e6e1e8c2de864707d6126c2cf938724e21e9410687db047500562e29253034206dc15d87111ae2204c8818e830e6e16f417c849b0b3e20a400a849c86f313dc39e4129861e24ac494829500f602a409481b78e0a0aec9298fdb1d06409c2de86471fc104a64f5894910a2092c054892b016604440478571052a152409487bd036e0e5c0d085c5105618ac47d867486ab0c0492941b7849602a449585dd1292152434280b30b9e203c40691df025f05cc6ad4129925224ac05482bb00f60a540d092530b8a25fc1f48d4f09050446494892b015201ec08882948153092c14a892912560c3c054812f036e138c09482eb81a201240d085d71c2a0d541758fe902d617ec325854717810d562eb81a11c2a0de41aa4129849606dc27180a9052a24a4495830f0342174c09482af29110de60b58150836f092c09785dd111617aa0b6cdb5169d05462e4804922420fd2097c92b12520a5403d80a902370b5ca8790ad0a8e24ca054c24b0bd601ec14a89291256046c0978745036e0b5c49983b106f2203c054816d101a2afc23640a98e8a27ac125892b12520a5403d82d707621ef442a837909fe17142e1862f0342543c499880f11fa023c1ee830f02da20340b980a90cee4cec44940a98b8a168c2a981a105ae543c499880f07620f0c33181510a3614b427685df0316062421b85131e9e02a2289cc2d2766212227fc29500f624ac0d0892905ae543c499880f07620f041e1830f0cea0904283853f02da4f8c8d4803d185a0624093416d9292203c406816d11f90de64958929052a01ec16b83b1078224cca87885d0496203440791df105e05cc007805b11aa1a52007c37909de46a403285f3030a003a274c257264a25fc2f79280881b13d44bf41b7849604bc3a289eb0236023c03d8295125224ac18781b712660ec43de83dd2a1e1ef442a85eb0a92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18fc06591b9142d032e85f80cb07f6409a065c705217e07f472e90270d8e0c3441a84b308122d447dd894b114102c618783291cfa2f2c07789ae8143203c4488a7e80fb1c140fe90b7139101de408880f0c2218cc81390bf00ea21bc1db91eb026252d42a587b126b2059437886bd18c21c94275851a80eb18cc308893710d2050c26186170bed004e477874500ea138c3ec8013101a17b44088571058a203c2c384e500aa152433e807708ae2de42f688110ae20b14347880880ef139433e88110ae20b14336885316f1015640885710ec6195c3cf817f0e7e1ef422b824507160dba009c80d00ea19542f684e30cae23bc009854912a601543de807706a2170a03bc7bd10a206942f680cb06d201dc2ae862b0a9a516202ac0750a92138c42888ef034a1f643a280550b8601dc180887880ab01d42f684e309ca451c34388510fb21d1403b88790c5e198a009c07509ca2354271865510a21f6440785870cae1d1447786ad0026146402a85c316f214f202ac5190f7a21442f68055102215c400a838b190a01f47668e7907c20dbc0d480a104923c6c46c40558aa214643de88510cb218bc1b480b10f2e1e641c682470e6625b402a860502662d52009c07511aa138c32a88510bda1f6440785870cae1d1447788110ae20054162839d0b862de4009439d902215c416284e511aa1954428805b05e623340ef86c30f0e409c43c862f0c6501d6477880f00ea0e7440880150cce20343508a9115d62924570869314f603b673c80ed14591a4e57086d1156e4bc46dc85b5154a1a4c50746a191de01d4333839d102200543b1880f112229fc5428a4d150e28cc36882c51c1229f42a692f10b6a27e43498e4f1ae6285c38e87592432252c17c94948d2717043b19379152e044a333c8ef073a20443b18075101e1e7c0bf902b0e7e203415491970e0a199c57089391459199e00a889114fe2a14237cdb914f903b64078ab711de2b846dc8c83154a168c2da854d0e3a283c3548049091203b426e846f186a118229ec8110c2218ec0c085f708c21114333859888c336144f2439d80ea23bc407880d10220054230896115222adc5708a6315e62924162853d15d61b447048aa51b7e475c646839d0a9a170454b85b5114e283c45a8113008a2c44516871d00921aa415884dd09123064237453d88c223bc4068ae110222924531880f156e01d470481a3154911864778811002a20343a2880f08c21a84599889114fe2a145268a871c121e4436891470a7a285c60892f108e616d435489f88d1f184431d81810bee525404c85bf0ccf16842e2855a88c323bc408880d00ea203c599889114fe2a145268e090a7a068e3818d5c802723bc308863b0c6617dc2308143019e004c2a586710cee17140d14075901a01d44088015101e199c55b8ae1158e1b94882466780ea204400a880f11222a1431f866711de1d8c3cf92f10d9a1ba43f4854d0a7919b63b186110a7e53ea0bfc79f0ec640c4250894b10de47ac2a58b5f0e0a1c6203ac80d0e8a203c0bf8d5500ea47f43338eeb14c62c6453d4667901e2244542863f150e199640886d109ff0054978407582fe203c408801500ea2adc5708ac7263a2baa03ac811166605fc27f8745101e22443508a85149a2a1c8a380750cc6285a0bfc8ef09fe1d1440786651c9e47f40bf8ae11dd62b1c5318af3119e29ea0bfc7030a9a203c44891b315022934408801514662fa4829807503be27e430886c30bae197c33d817f204d199627f88ef0e0615343a2880f10222ccc00a8b69167200f4319864b00ea2adc5708eeb14c60b1434891b9016e28b450785d700921aa40cb84dd09164e7c33d407591221a844298a7f150a29342a980748cc723bc38e854d0c2218cc491865f0c7a00f41588c190fe247ac5f3465f8ce219dca4c85f68c97168c14381970cf219ec4358d9c8c67184437b44ff901e204400a81a70a7a13fc00a8745112241dc542462da3960fe443146218cae0c9c349855d12d21a1a30ec32912d239f228fc8530c66147c2f045bf8c7616622cac5950ede16fa30cc70b1ba1185e31e803c8c13124482f82f91e65180600f82e08bdf19fc598409f84ae027a2e4c8430b3d16fe30881810b2a18ec2fb824b09ee0edc12b8149007a033c1bf82a127a1167e79a855c8b2f19f47f9847d0f9d16564a5863b030217dc277814300dd164e320803c88af21543ad43318aa6115c79d403b8dfe4cf401d82a10661060631d81808b1f53f40528fb88b1b232c97845798ffe4bc22bbc76b19063d522bac2c90f7115ae39188028a8739e4343453f89de019403dc07b02921cda29dc55923c914be552829315c10ca601283350ae90a9e194802484a7216c3ad401380de47ac129801306fe18ec15384fb0be5144e5088a3f14823a1451744ff806e2b8223cc4790c5a37a2278caa50dd22b82039c6d115c1004e1298be300e6004a276c15302dd08f6278823c852f0a5c6fc44d595220ccc516431986322c3c32b44c992a63fcc2a444b7834217444a2421b8b9a0eac8f78f13043511ee1f381a1295617447bf894505721f049fb446d849a1654a5544258e9a19fc271869704d64bc40d98a2d0b5616bc15d8aa5141e1c7487743f584061afa1ead4c915e5035e06b856a86ef2dec2c343698bda21c43a291670f790d460d280771056) (ReplayFast.packedGroup 6 0x15dc97886cd23c24b5c02485d70a9a358c1ab840f2266021c2034165854e05661ca92f081fb004c3ca85db099a03f42d181590c8a438c008881d0b7a101c70c852082b303f440880130bb605642d3927d0d9e2ccc153880f0c7e081c55d838b137e0c442b28a1d0cb61c1a0acc013101e29fc0ac881d217105664078a7f0026176c0d390b90cb604fa0a0c89925e103f6009814124fa176c4088b33054e03f432d813f0af103f659982a701fa2a144278a8a81fb03f406891371136154c8fe80ad1d0e2bb20a0c80f155629fc00985db10222ccc15390b92372196c50d4133a2ea173a098cec70b9d045e2d18013101e2fdc91980f30022101442185410e3d03f6542889b15b503be8db8a4c81db2ac444d8a7e819712ac3ca87bb12bd02860d98d4a813f077c8b540778e06124436240558cfe1d448ca40258c3603f2009c80f11de004c012865709c6161c03b880d102213942b88055013e1ef4163838b014239e434389690b09028640885710f7a0b1c22b85490cfa202204fc8ef004a138c03b80550e7620343b1880f0b0e004c9bc809f10de47ac2a580cb0b8602842d2864b0652173a065c86f23d6152c18082f921ee059433b9239126210240bd9065060e08943f9409f91de01dc3b1809e8143170c3b193790cda01542a488110ae2203c32b886f071247ac2a58b3f03261e1c39b81710142175c19240a18b0e15747b285c30c5e214c32c82cb059221e41ed897d1be5015640885710cae05fc3de83d7058e015203bc80f004a138c32b801311de19540d280770b46032c39d8953014203b43de81170c5618bc33885c30a9a0502076c02509c6032c4a985490e7601dc407801311de21748ef80ef0602173c42180ed228503be4778013004a138c06580a100ee168c32a81a5101e161c2e182870b4a173c2a686710cf6192c0ce85df126e022429a819310dd02864a98655034a203c2c3865701de02843de40cb80ee009427188ef0caa0694407801310ba032c3de81311a12210c4088c730ae21a1c0ac91de8263168c2c385c3050e16942e7854d0e0619ec0cb819d204e24dc3f440cb80b6161c42e880d1022477c46a857100fa170c2d285cf0a9a1c0c5b48b390c9600f203bc02509c6195447781a500b6203c2c38657002601dc3de80cb0e7615244a980ef022e18ac31785c3292a0a042e741178ade1952077c655102215c4163838b01de18ec87b858481df0b1c2a4868510a22022065c02500ee1ef44778655101e161c009885d0196154c077811723be34242e7815908aa1a1c639859e822f009440785870aa61ca442c938281df00943a140cb804a1ef427188ef0caa06944088461004a23bc40684e5102215c4009813102b21a1a03bc02509c623bc32a81a500b6203c2c3801310ba20348ef88d500ee1cec2a489530142032c180917f0b9d03b62399222819720442b8885d23be195442881a500b6170c3178ff30b9e032c43791eb21aa21e406983d3060e0c340ef8c95192e1b3434382251831032e2e1862f0caa214443490d510f2034c1e9830d06fe06bc14b40a18a9221748ef880d026601d412386330b9e21bc2a581651fe6170c31d862d247219da03bc02511de20442b8880d11aa21748ef84e30caa069402d880f0b0e004c03e80cb00ee1a1c43791eb0f621b346a9407d8d5a34242e782950aba24b462a86870dce1b3403e82c3103101de4348779101a01dc408857111aa21748ef805b101e170c06586871be611cc6a986cd19521b046c487a90e250096009880f102220340128ae115222adc52480a10b4e16d40778ac7141e29ec4b494cc814303b4012880d15c21b944088c2a804b20344088013101e028408b85b10b6a06a40778891150a2a1c5328a33004a18fc4fc867d0da20b1c4b48a17037e0d4697c869881df23bc076876301de027e4a5886b013d03be3b193790b46203c07743298e6e064a0d4c8ef01da2034408801302fe41845ab8703055228d454c8a7d1d82286208bc80d102206a4477801301da20448308b571cfa3582077c86f23d60ee42a58faf0cf619c40cb82f90e6e064c0d340ed901a03bc4078ab71522004c4778ae106522bac1a885a30b4e16c45638aa5022e29ec40889c501da29221a8c0ef15c20ca45758811138a320a194c0ef101e2adc00988ef110e26e426a824525e105563a389370d2a055401142458b4e16c45638d09154903be406801311de1f2c40780ef048a224449a8a7f15122a145438a650da2204451980251cce32347ec8ecd25e2327c45385b5116a23b44fc8045099e285c0df8220848b03bc00988ef101e20444488a7f150a2a1c01282451906168c2d8811714f90c062e0811791be153454b803d07f20c0433d8117126e21a46d34301929621ac97f42498aa618149f3401f8bfe252c090856704ce113c00f4071834e01c455642478c2201d4a7d42458c7e320a0d4c891150a2a1c0128c8282cb11a43d841338c2201d443791eb0a9618cc32f863d022e00f2077c8ef002604cc07780ad101e20444488a7f15122a145198a650aa62162099c0ef1022184423081330c76060487b85f7088a525c2d0850f01f60592099c0ef10221844230880f026239f44488a17150a18fc8dc41318c221c140fe90bf0d8e409c22284ac81df204405080b111222a140778d0908dd03be40880b1101e)) (q (ReplayFast.packedGroup 6 0x18a2161d0cd163d0af600883e720810a561978a06849727f41978a3683d302ac55c40e58bfe17da03cc80d03d20394008880f156e16d42d38a0f158e33cc0f480e5101e2adc2d38ac7002216d450785b1154a130452481a115f22b8437185a30236092c54b811300f2543c4a5886705564b9c21a407980222a5c089808503420a5451688f50cea24cc472863b0e8e24841ef8d530cfa2bac2488ee1260a398408a84ed00f1092e0f480e50b46203c55b85b5141e16c4552811b145a169c5638011098229245708af9139e2bca08dc01106b2012408d82e5057907a640681e8848f2ac42d88a9e83d307a40728011101e092c6798246852f168c14388430513237c0314247911e2a0a0ffc28100220d0412386710c4a07fc80d90cc850300444ee82f8848f00441a085410a8e091a129c5031075091e86681fe83d307a40728253048e0a044478288852b03cc3218d4f084219d2144c80f14ba2b945138ab10b622a7c54b80f309960aa2140c24701ca223c008880f0b462ac454185b106b22a7c02482e50235091e0f48247111e2b6c52e8aed15ca451c5134247901e039444785a300222ac454185b1057a046c54f41e981ca07a41238253111e168c008819b101e2ac454185b10342044c54f87b50922491473093c5103e0a4439f805d0869094e407824b81ca223c174424181e61ecc2a091bd0481091e0f480e5101e20444478015124e2b6c52e8aed144e2ac4521867f037e0b141a840f3802225fc7009041129603ca11fc011101e168c0d382870092046c1ac82e483d3039444781e8844b18440c0863b0b7e19c4283844482f7168c00881a702f60a1a0f4c80f05d22ac454185b1053a2a7a072c80d01c906a65b38a2c81470d640514193904e384c6f9417980220ec41f380a7208221bc1a0828f032503ce079871a82e3004430881810c7606bc2fb84ef09ee3d840b2c55b1e7d0566429859508ad03f63858d5c81db004430881810c7606bc2778f330a9e24cc4d140e581ca004407680fd15c2056457588111492320c0a0cb5b065e0504507415981fa2b8457c86e301da03944088a4925e22d6c1978c73141d03f60ac888f01da0394407801101fa2b944088a4319060cbc1148a0902830684932886281fb2ac44088a43028203f40b24141865e08a46398a0881db03b45708af90dc605c2076c88f01da2b6c3328ae481db223c072880f00222ac452e8811002a290c16280ed01fb154c31d8f33028103b656d80ed02810396407801101fa0e5440880e5156e2be45638ae115d629240bc92f116b60cbc4ee8a0f1c4e00f42cb8aa50236150443390ac82f306a452440e581ca03f4447801102f2204456d8ac114862b946418229065e27745048e27007a06bc6f990d5254a034c84341af8c220cb20bfc39509fd039607e801101ca2b1c5708aeb03d23fcc55288111492320c5ad832f02fe283a0d4cdbf14c5039607e880f01ca20444478e5b1aaa0e540088adb25a62b045218ae502ca08a41978a0916462a7c0bfc5d702f70af408d4179872a05c640884fe81fb004440880e502e22be45638a4902f203f41878b5b065e07f430c8c77141e0fc486681a1260a403c29885251eba19dc4cf894a82f32be457086e31492203c55b8af30cfe1d24978830f16b60cbc0fe8a0f0d2a182c2f7817b0bfe22ba0b8c0e51022203c008817902e205fc447830f015a2ac45608a430c5e08a40fe8c7707e24a6c807417f81ca05c4408880f111e004456d8a4302fe08a4197950f12963b8c50441939bd624820b2c165156105e6072881102e205e40c9815882f31844008802502f208a4599419381ca05c43088811101e223c0bfc30f15624b4c5218aed04520cbc33f81fd141205ec44c82db153d05ee008870b11ea012408d823f0efd05c60ac80e51022203c447817082f30d040fe87f918ee277480790cd16a2092a0b8cab125a605965218011028203b40bc8341020105664478ada804b009400841178aa6381a072c0e51022005444780fd909e2b82072c0e510220054407801115622b6c52e92d314860b1407640f380220ec41f5886f070204ec49040258c8200942fb88e5027a2482076d1b9144e1a4405580b7090e2822072c811002a0502008c80d0021032e28484f8812b154c6774013914a23444b980e50511004600988111666203c008858709ca03b41fe94c924ae032c3de91fd072a235416388090026495c02d80cb299212ac9a8880f0b0e191491980f30a52315404a91f481db004c068880f0022161c2a984e510222ccc2f682c501da49f47f78549100a094c67540ed80260344008865510ae23544088b330bda0b1440785870aa603b4402880281db004446a805b1022004c068880f0b0e139459987950bb60ea4076864521c620742de8e190b9e226462a40ed8caa215c46a85ed058a154c2b5401180262044599880f054e0044a6480cb072a4bc408b80ec802300442d18013230203f400881591022168c59982a7101e069c14380ed0a9a059420794c70b4e2ea20b2d025002505662d18013101e05dc8e180ed8c7e03b42d39226802303f4408801316660a9c008801b02b1004607e881100262ccc15381650c8a2fdc871801102e20ea4203910102fa4bc45e192d682e3004c0b280fd10222ccc15381c702b1059607e881100262ccc153816502ee) (ReplayFast.packedGroup 6 0x1c408b81a725ae35541a0829515762a5414e8a3905470efc95c429d85b64bc214ac80f0236092401d824b005200440058281023a47f41a0862f10220a2603882bb026e1cbc43c428180220aec1a081ab001600a430889dd007a151431e8756849720c40084249836e00ea08ec01106820ec41f3892e8237004401d800711aa203c08e811a83a706841aa811e83033ff42ae411b805200ec00880070236195208ec03b00220d0408e8cb90a910476008803b000e1ab4036403b901a00ea041c55d10f6259a01dc0790022020c01d92a909c500ee40780790052170c2c384e50076152408e865510a215440088083068219f405387bd1022074a08ec02900f2170c2f5803b0a921e340088083068213941ca80a708ae270c0ef8c4507a6433443c862f035d020e03c84e50076152433e80290b8617b40418655023a138c068855910ae20446778570823b203c03c808309ca00ec2a4867d0caa00a408dc8110bda04742b8408380f2020c407802900f2139401d80fd0bda204400a811b102215c416285c30aba0a1c06e90a1035e03cc85987bc81fb01e42a485c30bd6173c45180838602138a01dc01101061fec03c8083113200ec0c080110b9e07f41a0894709c600a42e1880f0b0e16946228e27219a403c87d81ae807701e4014855d102215c401d85c28107020c07e811b8bae046a07ec079113203f40c0c05b11aa203c084c10909c903f644c801101060d640d0807909ca203c0b980fd0c2206bc012803d055e10e421b805d25cd03f603c80290b86004440785870aa220442b885ed058a251c2718853100600a403c85c30022251c271862f0b9e203c2c385a506b2068440885710bda0b1400a80fd076203cc21987b307a6245207ec02900f2170c27185cf0b4a15440088359034217b432c85eb0f7a0f740d680fd29b610cc16b82af26ba0e3c4339161082103f6008893321f214044c2869c810701e42f688110022251c27185710052020c07e865511aa203c08ec8510b860b14656858681fb157440885ed002a00444a384e30052170c1b8808701e62e62041c0790b86157401dc80f0b0e05cc7e340298106047407e81810106004401487450afe00ea07ec08300220aec5a981210e761c145f680fc8303020c05684e50fee004408e80290e8a15fc5f6880f00b622642e78c550b0d0476008873b0203015c4024083902220340414095a5ae4bc2041c0830202203c04a41018022068426883590b8a462c7c088e4812b020c008800b012a048408e81ff02010486029801082030404271411d8242020c008800b012a0aec08e8341050206ac1258611030217dc04c85a113ba092489582a30079092e08e8011012a020c005812100da210c1448aab155a092c641428980220aec1a0806d001604da124c011076208c209bd2d71aaa210c9788b9f051204dc56b8a03147a4ea454c41378f96083c09b8a35147e2dfc64a81b303be023209bc84306623f64124832f114e27ec09b851c85130a54520411d812a020c008800b02420474036c01100da1952090c0830022002c04a81b7024107fe5248aa5141e4ea457541b780221d8c15d834113ba06ac39b8bdb007906ae0cc83f1086d04860088007023b4b5c42184fe812b203c041812100220aec382800b01fa005404a8843023a2aac01b8a92823b004401481ab023a2b82070c70501c22fa20d5c0830022002c04a82bb0e0a03f400a8029023a05ee6dc8aa4824300442688359036d047604a801101060aec382800b01fa005472e891705f200f40cc8baf097e04c408e8a57140628f405b816905520f7409084c507ee0dca0b4c011076205664bf843481c341bc0ef80e0826300440cc86110bee131409e8936823b00542a9811d146a171c52782c50d21047600a8db881af2a7422a80d6812b004404182bb0e0a002c04a80fd868231cc0268c48812b005404a85ec81c306cc0404095802200a4271808320d219540d287050576397448b82f9007a066433b84c50a960fdc43491230d8606ac3de81df1bf9020e408880d0106025408e801101fa068407085c505ae54dc49983c1260a05a208ec0790106203c2c3809501fa15c4076883f0aa6172204ac011010601e4407858709ca15c404a896913ba157414b80b7023a173c64e85530c2200940d7803c823b1704144409580f213942a4867d0202138c041880f0b0e05642b885ed012a05c2041c079160e047403c865509ca17ac0418bed0261020e08e80790202138c32a8851010613942f581310b820a742488f330c12167431582f90c86156c2de905506d1047603c865509ca17ac4078587023a3b1c2e785c103fd047603c880f0b0e152408084e30caa214446a84e50ae217ac2f682c5171611cc76385cf16f218ec70b4101802215c4068880d0602015c20084e50caa17b43ea858680f32044406807900222ccc0bd8229023a015c329880f050e040208ec079166605ec1148011128e047456d8a5d144e2b9416281e702fe46e440782e882ff2fdc1e99012823b004403c8947060205ec59980d110e20b2c407817f1dd6081c16293c310ae548c2d3811c859701e41808011128e2fdc32290e302fe310488085a31df105ee0088079255201e440782cb060205fc2d1918102f50c0600882e5850a4114a9342cb80f2251c0084119a19a0462164c4e909ea))) (q (q (ReplayFast.packedGroup 6 0x4443492f10d9a47848138b84812b1844008815f07ee24dc0cf850f219a10d44d982b30b2501de0058011061e08a40734071a372015630880110b460894143824d034d0086005801100422ccc114807700aa28b450d8121128e01c450e407780160084599822900222aac5708121128e2aec038c5a700e901560058021166608a4008805500e22bcc0908947278601d2038c2c5001608a400888570cfe01c455b8121128e3bac6b28aac80ab002c599822900ee01541ea8a5a80ef004455b93fd14a10156375801125e216d42d3805502d205dc5318cf3158d01564fa94c9141d0086008800b10e20084178801500aa28845088a1b058a154c7048a190a9a243c4f881a1049a175c04a950f0c4e252c65e89370572353c3e48bb90869015601082f1002a00440058055147a2b64555807714de0ec409b81a126d6046c55d85a700ea02542bc413780220ec4178801500160d9c50194070b6a01d408e85450f5226b43158643157603748b7411d92fe00f40cc843280ef002c1ee8e8515ae01dc04a87ff1cce2a6204ac5d7012901de005804b140638a436687ff0a9a35141718aba80ab00841788015002201540d0807706d60ec49b58b33023604749e191b8823b0b140df86eb0022104c42e867f00e224f46a9874f02ad046e00881a10b8a12fc17c85451a9e26b203bc011004201540d082f1002a214c03b8a7307ba46e42d189db293a0714315933a80ef0bc489b801100aa068400a800b00ee06fc0388a691d0a2ab48dc85a3012a013c04bc9b7012e0b8204ac011034209342a68703038a252c1fb8f0280ef0bc400a8871146e28c404a83dd20962fa42d885a703be28d451c82c100ed0156178801510e200440058367023a01541d89407023615348dc85a3050e2a5c17c803d135a2c94a69411d955e54e4520405585e244dc005804b002a21c402a8071208627f47428fdd02362ab4553854d0e060b8a02aca3713e616d482540218016004408e81a100422884509883b14360d0c8c5824d1b722862010c011023a06840058021147a295c55582290686462c12690c715310086008811d0342002c375802107624dac02a8229026e4bc452885a30b62081c0898a97149d04de1a1823080ab0044517834301cd0086008811d0342002c0108aaf1482296c1148343231609346dc8a9c80431bac008811d0342002c0b4830f002a08a48cc918b146e28c409b824d0aa628d422a81ad1c561154008824d03420b4c16a8e27007a151433b852d0cfe004402a8c8d0d32055401088e50876447a0b4c011034246e42d1813702d229441a191992316093433a82f9034d05a603885b10b4e44dc1638a6729f2051e1a182fa826f00440d08a2f146e0d0c2d8918b049a28d208ec00b0022094c08e8a211426284450d89f10aa616d405b86912986262c15e8c83144604dc36687ff03c614dc5b48937027600f209bc00b046e27c208ec00b04a6047456c8aaf028e281a08ec11d0016094c09b89fd13e6280c4fb82c700e104de0058253009604dc51e8aab0aa616d405b80751c521ffc3648abb1be611cc659802a826f002c129804b0dd6046c8dc85a3050e16d43649333155a19fc64f869908e6112497a411d80220ec40058253026e27f450189f50dd60af49788417052e153408e41378016094c09b8a5714a2051e3758236826f002c00883e713160af409b8a3d1556051c2a68e290d9a478459c81e30d9237e48618d90828f2aac00587ff1c5104de15e80110762002c129811b0a9a46e414b811da6d60b7c0cf89368237002c12988432371035e42b8bf8805300a42f5403b8076195204ac513149101d68f0883c80e306fc375867f06a24bc201dc5490d0a0dda014cf590ca9002e008802900161ca44a387208017203401d8029002201c400580751022005404a85c3158e203c4a380d6812b01d401d8011001601c40148015012a046c08e8177101e251c89b813701af069c06b413789ca19547158586823b005429784e28237004400580071a6614ac0a381fe812b01d400a803b0022002c038802901a208042718aa51492203c2d5809480eb00ec038824b299206dc6aa811b102200a403a8ac6800718c4001411b901e0a0206bd2d71079025655b8eeb14c60b14271803b00221a4405b8c831b72283c5758aa509a209d203ac03b023a47f42ac80f5100501c601d8029002221c408d80710016051c43d8811002a025440785a900ea04dc08b80d71576320c55e413780220aec3828e5d03c604dc433833e81af18bc43d900480eb00441d8807502bd0256038803b0022002c438814710220054014887b0236025455d80371529025604a862f0ab2035c8fe803b0022002c014887100e2051c43d9137100644ec33f899a812b00ec4388071028e0044005811b057600a44088611101e00542d480950e0a397419f803d02631904098414783a6004204ac1a7012904de00883b102d225fc6d0803c81af01c4008803b10220054834811b0052002c11f809480e3046c008803b057600a41a0880f023a09248fe824b1aaa002c96b81a70502045c03880d715ae2af454d862f052a0a240a38136852b0a8c00840d7901e046c124803b049600a4008800b050201c408b81a725ae35541a08871052a3b5c0a387911a820a8c06b4295901e046c124803b049600a4008800b0502) (ReplayFast.packedGroup 6 0x1c20fac0eb0469078e7318a7c838b16e40e241dd800e2984400872f05e9074e3388dff0cea125c2a5819f08d63ddc2bd41c58e0a4dc43cf8eb71d72018491e82f901ee166a0ddc265007906b638285cd0a9a4e44a9081ad0c1106de0d0936b097d06c6a5982f8835f1c0c0bc854d1e0646c20d6cb8f01ee409a0d2cead0e96102a0cdc5450327067c01441798e06173412690510096409c22d8da302e30acc01e416f95a206320b4c54d0e061fa20afc9470b95056680e865482af39343e1411b8ff6046c13a4011802201340fe89af07e220d20aac71d0261054e16382c50f7a423c2f641378576102c1a081ab011a07e487582f9203504ce08d916c82630f9c8b6840b05760d0462287c503560cfc8754121858e2d0a08dc2bb06b20a9208ac00b19d503f62a2890081e72ccc3fa82c703e629ba076c093177200f203dc143127e01ea073c1a12332218a057c5c10a9a525433d869f05f1026e2ff809a814f002c90a407d928e2a1203cc7a700361c0c2eb854d04461fc43f48c8104f224ec3384077911214aa038c63b0b3501b600385e880bb18ec7994029875e0562012c79f0e0615346d18b5f12320acc037891d033e337c28785928043052400fc6f71f762472008c2bb0e0a312a005c1b1000f20444068007015a00842ae8025003e001c00580110e76194c40240258022251c0038745015a00842ae872919e60042010c007015a2c1c00380ad0ae2002c3438c5109c9007e4088007015a15c40088b5300161a1ca64873b0e52203c6848587009e173c7a38204800f2034003400180024352007c6f51c51001e408880f0022002c00380790d0e15c4010800f061e0054195855d0342007c02e83de803f00447138cf300ee029c03c84e5001621bc47283c111ea131c07e814d260a03ac8d4400f8042001c03c84e50b0e15c40058927003e00a42f6800f0aa2170c0768170801f01e40d780f30f7a0b1c18084e308ae002c34385eb1652152400787471aa61a0434182c7037e3d040dd8600801f18440129305035e00f4079801111ca4f6c0074029835e1844012803d00224334014834329560a441824029835e01e407987bd058e002c34381bf00da161a00fc021000e01e418084e30b0e154c429801f0f7a03cc014894b10ce095ca21402980220ec403c84e50ae2002c0bc886f0bda24843b782c51652067c690854906ce00a42eb8240805303cc3d98011076221bc490819f00161dbc69084c70d3634c429289a2803f001c03c80210602138c42985870aa613942b8800b0d0e249c2f582c70052252c4338267003e168c03885ed16521524073807d015e170a03ec2c706d6214c0df862f00fa1a0c3408f410c01039e2d1894b0022543c005828710860d9c592866108320be2038c94b0022543c03c800b0d0e06fc03b829700e20aac609401f90ce252c163800b00f20c0427188530aa61a1c0df85eb19b6157403b85ed1652152400f85c30b8a02be0cd84bf012b1ed49ed401f86d6214c2a9800b0d0e18bc03e86831e82007a03ecd530f9a0da203bc01110ce543c00581a1068610e4219828f28864332014c00700f215c4163836b00420c0427188530b0e154c00884e500161a1c0df802900ba1db4490876f033e348403b85a31586310c33d854100e217b41b38b2900fa15247708491268e0be408a93c502de2f940a984f880e301c42c34077802200840148921033e017400580070ede34840ee80790ae20b1c1b5830109c6214c2c3855309ca1a1c03b85ed06ce2ca42a480950b8a2b0c6218ee109224d1c17c8115278a3a440b7815327f1025603c84e30016170c03e84c7032501f6008800b215a175c2a08c430bbe021415f8ec880ef0b1c2c381bf00e30d0c036ccdb0ab900a600380790ae20b1c272800b0d0e06fc04a4021800e01e42728571001600a434340078022002c0108d330ec6001c03e80770242039c5108a11143601b42ff950f129601c471482b913e23e9c21a92e70822046c7648a1d293a02bc9c2406d80da0042073c01100420484699800700ee1d8c0738a3d155604c4a87894b1c520ae45018fa7086a4b9c08d9105157504c6008812100db001c643806c82430044003800b0d9a2d5c8f04077801608a403b8a4881cf0084008800700fa1d8c699800b1666039ca87894b05723e9c21c843525ce01c49ae841106ce12fc764949d034e46e2038c01112960ae4a8787631f4e10d4038839307e219a439b89ac81cf01f415482c7037e1d8c04accc310dd01f60088763293603cc4a587a3237901c600883930cf21514866406d8ec6004443788e50a963e0433881990d3e10ac483803c80ab3e9c21a40218042139446a865500b6161c2b8800b0d0e004403684e3034a0154195855d049a04ca036c00b0d0e00444a381f50a91015632a805b00161a1c008806d034a01543de83b129360fdc49b819f26d601c46a982f30dda1b0436185cf091e25fc7f5407180220ec449b819f26d60fdc02d83e713160af403e89b3030a08e46fc4055837e0b1c7588cdb0b9e09342ae40218016008402a8131012a01c441d92f080e3008402a80d1001601c41008b3315e608a45c380e70e8e057a04ac6cd23c242743ff4071804201dc09880550c2200440388ad901ce057c04a893714ae067c742850f15ae00f415984351ac22cea073c1310016)) (q (ReplayFast.packedGroup 6 0x168c2d585af154628342a6871d00924a7c1ab87f119020adc62b40fd800e28ac5478b331cf229e40f98a61196e1054188404580fa00d4599804500a603f4694809d1906168c43d81a106b2494ca468901190215145e040fd8036041c04e805328a605dc05680d10ab219f43688b97001619f46a64045800e01f401a8b33013a01146948aa319064ea42d18163141a2b140d092530c8a03f433c4045800e01f400d8af108261f2c0368035166602743688871015a28ac9958c830b4622744888913117223ac0228ac50c8a1664239929124c229843c38884808b001c20987cb0b5616bc5518045141a08841268267236102760038a1f000e2954a2d809d1a52494c54d92d718f6281204ec00700362b8c574826b144501f600388ab000e1b2c04e8a49047206bc03e806d1906168c1038ac702262a949d48a0f0d12047c929820514c644dc1c483d304010276444809c84830d048668d2f086108fe3f784830a96097422f4239813a00d44448aea846b16e449f8623033e0ebc0d88674835f01b40d785b9006a02744448aeb0da229246aa807d015a08d455293a9141e1a2408f9253040a298c1c483d314f61f8c069827b242d08d603685b9044a112472441ff8b7227740ff42258a9a102c68184f2835f00d404e888915d61b4457981af1491081e2d785ab141e04cc5524205823e12dc8f74171800e01b42e6854d081645b409984f30af614cc7ea89cb09450276003807d03e21b2c04e800700da05c40898aa3006a2ba452380070b724ea45068689023e494c530838907a60b14100c7e301a6371490b41c580da044c15d83410d1205e404680990366246c8df8b7c82f316e42cc82f90d3e49920b8c007006a2ba45628c8302c7001c2d785ab141a04cc551409d800e2bc401a8aff25821b2c0f88ae90da2291c03e806d159a11cc0b181b7013a16e414181fe813b02b436889c303be05e423985b9013a001c36880ad0f262a8c2a6916d09e61d1c22491ce813b001c2be80ad0da2270c33e895d116223e40b88aa3275211dc5068689023e12dc9298a61071247bc1e9896b14f202744df41b78b7216fa0bcc00b000e18d443c83d307ca31145304171894a45b421e8cf682c7001c239803515d219f4368806d28ea17342a6916d134a13ca089c0af23f245b205fc5cd0816414439b407d800e00d403691e100fa02fc08981f10d9622245758a2d0cfa320c2d18163158e05c4092804f154a4ea45078f4714c60d242548b1082e31e1c39b900d11be298a0b1c5ab0b5e2a94507854d293a09348d887671eea1e1c39b900d031611b4531415f8e6e1fa43f5854502e1044e176807c817f01f4176888915e609ac516407d800e00d48f0806d148e2ba45158aff0cfa07c4365807d02be29e405f8c8301922a8c0898a612556129c7e440c9815e46c430f8767057203247d391230e6d02fe0038ae90cfa28ac5628c83017e2984162885e82bf001c51584cb190629842d180bf158a237c39b8113024b02bc8fc80c88227001c0278aa31e8e4672064c54d08ea02ba05fc0070b5616bc5518a0d012f5274126846d236243343b382b9120d01f600386cb03e24cac01a806d000e2bc457f8ae9145647847428a6100fa16e4566847319fe012c506864f15464bd42248f0e80fb001c0058af115fe2ba47428a61258202b45628acd190651d42d78581141a21e41e9846c806b001c01a8adf1112225c03e8ae0806b001c01a806d24fa07c4365879f012e102c2958889038a2a8c1498ac4812f001c01a927d03e21b2c0368031012e22245248a2d154a2fac53d8b05158e43c48dc85b70192283a04bc03524fa01b40038a2b03e21b2c57f80311546013c04b90f1017e29e43278a0d019312dc08940bf800e16e48dc85b7141a068425b8ce314c243c425f80850b721e7c41389b703be034c0648071024a2aa427c80bf127e096c3a04097800e2a8c5828ac4806b00d404b817902be1c140b14179812e225c01a8b3300da057c0bb8179201229920bcc177246e00c43ff92f102f2094450e8beb14d505e62d58a1917d6299a04bc007006a025c0bc89470f0905e600380ad00da05dc9d085d9040a15f4100952d02f2349c0ef883282f305dc89b87051a5207740ef8080812f001c5788035166601b451589bd012e3d6457b4097800e28ac0bb8a7927fe001c3d3803115461f4456290f125be492a018c5cd006100d6003806d03e21b2c04b8889149205e415d81b70dd22a942e68034836f05e43828af3036e2a9497885a30b5616dc5638a0f0342230c18b864705f906de0d681af884a2b1a0bccaf3145a26e480e4113a3de06da04bc0070d9607c4056806d15fe3aec04b883114c2044c3748837154606b40d2811b158a183425c8a0c8227001c0f886cb106201b408992f102f22a8c2db8a0d023e068446183c5053105e6003806d035a046c1ae8ac48227001c15d87051fb645b41e387ab15464bc42d185ab0b6e2b140898a0c812f001c57f8a470d9607c4036932b137a025c34b40318e0615340bc81af236209fc13c87f1204e06640184097800e28ac3a381af1546013c978864f0b4616ac5068ac5034212dc8788f47022629841599279058a025c53c4205800e10045624201800e1c143d387eb02d21fa41588aa30a8a44cc37487d1007a061c5df8ac483ff0be42cc41f9853e) (q (ReplayFast.packedGroup 6 0x19642e7879308ee03542f683dd008a373441581350c6a004a06ac06d0b720aec3448341009a166404682f90c860fbc78a824103b50326a4a854d08161c7431582f90b7620ac1508368817300d4272854909c607c4003826b0ae201b405c868701922fac3de80d90bda0f9c09280d524fe0152092c26b0d0e2fac3de804f08f61c0206cc67d163a21846a940d58b9a15347569051049a397c0cf804b0bbe14c449f8e3d076103262dc80d50f7a08d4064846902be066432383eb00aa19d206ac5b90d0e13942a4826b072e2c7464b85ed0e8e237c39b815f024a11a205cc0350a92138c0f8800704d60aec06a85c30c5e036405c893f033e0ebc21c8341045e0d8206cc007006a170c2ac84e50cfa15c41b987bc81ab07c415d806d0b72035411a808912fe08fc39b8e5900aa41ea044c0890f46120a06ac03500da07c408985cf0576152427180070ae2139413586590f7a0e5c0d285ed008a157425b835929b6494c0d7820d26ba15841c74045904e07ac33e879b058e036406a8973089a1a546fa8044835f00d43de826b0ae217b44db80d3072e01b408985b90576152427281a1096e0d646ff925310520834321893f071d069601a806d0b7213942a4867d02f2237c23987370d6a01f60ef81c4800f00d42b884e504d6001c32a807d073a00fe01a803f0b8601b4306857104d60aec3828831034a17b40b887bd0dee409c8548ded0fe2081c2a2827312fe40dc01e4171858a1c1415d83dd05ea0bdc7ee81df01a6157404085d1096e536c3d2921680fb00d4003805b0ae213942a483ad000e00d44a9803f00da183403e40bf807e01b43068ead1cbe45b40b8819f0c7a118c037897f165d01f601a85490b86235402d84e50d2a2c8c22481710b9d00fe03681d3035d001e036860d006a15c4272826b00fa06dc19685c30f7a00fc2a4802507521e7c01a806d05761c144189173123217b48298006807f00d42b887bd0b861394036867d0772325c34382bb017e00fc2e7876708fa3fcc35a887303be03fc2f685ad000f1574a6d800724a50ee601a84e504d615c43de8747075200fe01a84e50cfa15c42e193f1058e196403682bb017e173c23e8ff30d6a1e1c43a887303be1fbc29c80ff0bda26dc2d6899101a6157422685d1181600fc25740ff85760d0486694ab011a0c2c21881ab01fe47321dbc3e706fd066e3cf82bb0e0a45cc3f8819b127d0eb664b8686836f18340db4055a3620ae41d68054817300d42e1855900da08148b680b90ab90ec62e68e5f0a9a3ab4828824d1ca6067c39b804b1566240a0e9c06d0b72183431d805d0b7e074c038407d8b72183431d807d0cea17dc6e7859a87532fac343439f8ab20a421ced01d0d0d0da69f585ec853350c44ee94f48373114c34b8695117e06e4226855f0aea0a42003c0070531002e00583688727002c5b74135801604d21c1c00707050e3e00583c2841b001c10642eb800e0baa1c6c0070bf50dee003895886ef001c2d9426f801609ba117c00b045d0076003801c86e7002c6a64019801600621b8c00b1ac90846003821086df001c463436b800e22ca1aec00714d90d5e0038bf486ab001c1ff4351800e3ec21a4c00726f90cc600394388653001c9764325800e3aea18bc00714a90c4600394d0861b001c1bd4307800e2912182c00710350c060038a2885fb001c51242e3800e287a170c00b10110b6e0038a0a85af001c35142cb800e1e12160c007258107c600381f0857f001c9df42bd800e4d2a158c00725dd0abe00393b08557001c9a142a5800e4f82151c00713790a7e00386ca853b001c69342978016360214ac0071fa90a4e00585548523002c4014289800e2572141c00b0bc50a0600585e084ff001c578427b801621e213ac00714c109ae00385dc84cb001c547425b800e291a12bc0071419094e0038ab484a3001c57b424b800e2ba2124c00715fd08e60038aa28443001c5624219800e0f3a103c0070f0508060038ade81fb002c43240f3800e28aa04ec00714f101f604e807b12fe193403e40458ebe1d7201ac007008a2b7c01a889515b500d6003804515be0d2c005804501fa006c01a8d5501e6034405682011aae2aea100c05301f907868b691f9017d06de03d809d081a01920d7c60d0b7206dc31d86750ce237fc72f819f0a8a2fc424e89cb0af5027604e807b03c103f6003804515be2224570409d8c2a1d9429f407d89ea17f2022c007008a46d4022806d006a01f4599809d0da202b407e8201035e19142dc8bbf0b32034c2398c0d1822077c3c3889513ae220c6678a5c835f080407e807d008a01b401a8b33013a320c44a8ac126e616ac0d081af153d080600380fd00fa011410086451fea289444a9418840303f4022803500fa2ccc04e867d0da2320c44a8a2726e606fc3298a5d058a255207ec00700fa011403680351666027436880ad01fa08043228b450b721664482839e8403001c3688ac50fa22a8c64185af141a06840d7cad50ba503f60038b3315ee28ac99580fc82c7001c16382c514f207cc53040fd800e02b47ac8af124ae29840f38218808b01b401a807d1666027400d804501fa041c0b184010cfa1b4464185a3112e2a040f185af0a9a1c7434a89f9081e112442541638036225c484826b142d03f6022807d00da00d4599809d01fa10040038ac51906) (ReplayFast.packedGroup 6 0x173c421855d0dc202dc020810d1d32325406985ed03be23c205cc09b007e001c05c829f156e2bac0228029145a1b7c88a8ab7017e2dda05cc05901720a7a06dc54d070902e605c8889049502e6003809b008a036c08d88890171046e01f809b000e011401480db01ca0a1c4448115a80603ca072d49d0342093431e8641123a2a8401e40458ec20dd44bf80450e6e1bdc30782c91239036e04d8007017e03644448257275208e2014c9e70e2200a48f786130efa064206cc63b03424e1c2e286750a96151448e91ef12fe3dea04dc03f000e026c5758a4914f60a7c55b84e3049249ac552870f072e02fc56385a725e226fc36f80b7145a2e0c50782bb036643ba04dc03f01b215c42a485870f7a0b1c14f811b0b86154404d81150ca9026e2c385c30aa215c400380db0b9e16942a4847d0b16034c4c3862b20c60b1c43b8873013615742d48ccb0bfe19d40c78199185210b4041409b8b0e173c2d285510cb2026c2f68d7313221a1c225871124a6159c041818301c9026e0d0847d0b4a09ac1a181250d0e3a3437080ab0d6e32c40ef809b219a0c2a092c711057606ac041411b84d615c43de8397058e161c2a480070236195409881250c7606842e28ea30cea17b448e8d73104e2e8415c868703be0d64908411b8b0e18ec00385710f7a036c1358397058e04c409280070ec215242e28ea3023617b2098c63b04d60e5c16383dd0bda43dc092cc5d0ab9046e6b986870e223f6c1ac820c81b70b1c2a480bf01b6195434282e081b300fc06c811b034e2224125900b0471046e06c803f053e001c444825b04960d2404e82c701b609fc08ac6850521036e387854d0ec2020c5c681990c820ae448e867681b30a7c00380bf019700fc44480ca817f18eca4a80bf0c261df204cc63b065a17cc04c84f70b4203ec76880f88197092c12980c9a4d608e205fc63b292a2e3415c891c8173092c11c822105821c2413f40938dbe1b7450c409184722bd411040298576279c8f78b630efa067c287802881071d840af401782921f9c00b8b4a80ab1be43cf90930ec2119c39e899706fa1aac58b80ca808b01ec964873f0e7a07bc1bc825d09ea0ebc0dd403f9026001e03680350ae21394003803f02ee1ef400989470cae150c00985d908021c8a009c721100a16e491988df01260fcc2018012807f00d413584e3049e001c3a2873b0e52342401a84e309ca01b4008809100a9001e01a8571000e006c46a812101a201b42008392800f001c01a84e30ae213940368083053e024441880450bda1ef4162819b01b623541c9803e808b00d441885ed022a01142e140918d0e00c437685ce8107001c366803509c615c4272806d0a9219f436986d50b9e1a1c14f840b22da04cc2ae80830bda0b1404887bd03c202fca6980b9072646c4597897b12fd02e615d854d0b9a0364338833f0bbd02462b882c522da1d1c205878704d60e5c1ee827b1fba18ac2e18e5f022617fc68d8654810745b43a3840b057600d42b8826b00da0d0403481ab0f7a1cdc1cb8655010617fc68d4083806a01b403487bd08160d0415d81ab0e6e19542e680c9067e01fe87580fe80d317340984007800e0a7a009c9510e3d001e01a84e30ae2139403681f1000e004c02a85c301721ef403f85ed012200c40278083034212dc08d91ef00d20ae45508435224625fc813854509061fc43a3893f11aa0bca041c5c30ab218bc041411ba362068425b91ef00de2aa493a822c81230b143de855903362354148407f806a138c0f88007002602e43de80550ae21394036883107ce1a1c01885cf0236157402081250f3e250c048896304ba15cc09a893f0eca1ce49fb807f0276085c2234135837e3af411f412589ca056413540918f3e12848d88091127e1d940cf93f70cea19ec09d85450bbd02461f3823f01224fdc1c0842b1289046e1f381a1096e0d0c1e840b9806a01542e1857109ca09ac05c85ed0752045601a857120a61574036811b02e102e601a826b0ae2139441883a880ab00d42b884e504d601b405c87bd01b61a1c0ac85b921e225fc11a805520620be408a40db80da43c44bf85b91062081406d81150b3646c42ad8fba81b71c1415d82f9026a30ca05cc0350ae2139413583a9008b00d4135806d0b721c1441881ad0bda26dc41380d303be166c04082f924ee311ca964013806a15c4272826b017219541ce803509c613942a481f1000e15c403680130b8618bc2ac80db0f7a011410285ed0aba3b7c2e785cd02a9036e01a85c30ab213942a4867d06e615c2009c03509c602e44a9865500b613942a4867d03e2001c2b8826b0cb201b42dc80130f7a08142ae80db0bda0b1409291b10c46099c0b685cf1bea06e20b6c2bb0a9a45b438e8a77165e0f4c4bf90130c86077c211823a824b01b42dc8bbb12fe01b42dc820501b2013401a80db05761954272826b022a0be409a867b024a05b459782070a2e48d4261416d80da47bc214851702da48d41c341358a9612ea092c5b9040a045417c867b05be12f41bf82bb085202340d98cc0822b2eec33a8671033e06642a5803d23de54aa06dc1ff07ce0a6424993ea81b308142dc82bb08161c74a4a833f05f225fc14d837f04360e1a022c2c50229004e03685b9006a139433e801301b60892009c03504d615c464f8473192a077c163857d09ca))))) (q (q (q (ReplayFast.packedGroup 6 0x204c180824b022a279c8b68131057647bc3be819f087210d41a083d3055500a6045870f00520174064804b05f6026c8f784270a21032601485c110261c3c2a684db0de612341c6803d0566064a04dd49d03424dac17c405d8052170440989e70576102c1c6819f1a9e064a00fc29f00ba1ef42b8854909c6007c00b80070136173c06485c312ca2cf2064c199058e15242718647102604cc2e2938701e204d433a854b057620a41c6409b83321ef41358571058e152404380071026022c2c385c30c06332c2ae824d293a036c1c1818903161a1c42285ed06863a34219816b0431017614f801f002e001c02e8aeb149203d41248aeb010e1534409808b156e2b1c30185a719964bc450786df0bae103c516405d80ba0162045c1990a9a011202ec01f000e204c444824b04a6032440988890332153402283010442094c125805d0bfe026c6588ccb0ec202ac12b916d0bae527407981892812049c1a1827480bb06642a6804504421c3c129824d1f8219dc02e825703161d847e3835f0892012c26b86ab2382022a022c6470b8219e200fc01f0f7a0a7c00380170ae203ac2e782c70a92138c01f858712ca170c09981350e22011209ac687009e21147a385ec8267161c27e826a821f016c07e40eb858e1c3c409829f008b020c01d401f803e01141258239007e0362022c01f000e2224087401f800e1c3c409801f008a096c04d8083053d026e04e82c701360922022c2ed003e001c409870f008a17fc00b888915d62b1c55b8ccb0b4e0a7c50792f1293a1b7c2ef8bdf1459007e00380450bfe03ac5248a7b053e09241cb8813156e26fc05b8a0f01fa52743a3801f05f103ae00380450bfe005c444825b053e204c129855304961c3c2a6808301d620dc36f85670ad203cc22480b70796095a075c27f049638a464f825708e6051c35482bc808b011400380eb021f2bac07acaa524d636ea075c045019503669358252808b0a7c022800710261c3c041824d00ba033e02c8a4880bb017412480b994f6027e7378a0e80bb017416388890137092c110825304fe1a14053405d91120272022c007053e00a62e0854d1f8219c40cf82f90efa007e1598b8c802f001c01486f9008a15c4271805d019e04cc09a80f50b86195c2ae8641172617b400f801680bb01142b88007005201742ff836b04d61ef41cb8041016603f202ec09f0c8201143de84e30ae209ac02e855d013600fc0758586813709ac2b887bd072e0b1c04d85b918ba161a04dc8df00e227342f6405d808a001c0148571013e0174271829f000e1be405c8197102619043de80d90eae17b42a5882703be45ac3eb85f70be604f40c1932717ae01ba02ec7bd00ba204c2e18587013617fc665810e8137204c2c3805d0c8209ac04d855d01d752b432b81991141027e022826b0f7a001c01486f90286027c309877d21520daa04fc029204e011427180070df2027c2f69171007a001c37c891701d5027e04f88268287409c3de84e30df23c442e1922d0bda414c087c55d0137026c14f4045800e00a40228133053d03d609a86f9204e03d40878613123a1df40a181590079043e07a9027021e055209dc1fb29cd043e06786f901d718f407540f5a04e04cc37c854d01ea24749da82ad056e54bc5b4882481eb1534087804b060603d2087d20d23aa18f411e81f7021d04d609980cf0df2204c09a8641029204ec37b85fd0c263d74993877d0d560b5c75b8b1a8277065c0a48641010e1be42a685d70dfa08cc339877d0c1e24747dd83fb02761da427d85fc826b1be48138135028600f40aa8613123a1df40acc2ad0fd5055681386f9007a033c0fa86f90efa253c3f541438266033c37c85450c7a03ac309891d0efa4ed42b1813b84ee087a075c0eb0be504d62a685d70dfa03d65b480f4826704cc010c3eb004104ce37c90270266067c09a41338df2409c09981358efa1fa43f5854b234104ce30983af0a1e070a098c9e723de047a067c6f90c76245c067865101ea052437b8b4b0c261e7c3b081ee81eb1be44128ace819f1be440989170c76017472e803d02921bdc2fe8613123a4c9c3be94bc808b0a7c0228249149229ec1cb80f5000e033c50788130399033e0228007005209245248a7b0df2204c04d8ab7154a431c516801124a6298c1e98be903be3364040404580b200a4022829e817317140fc4045800e01144448221019e08e409882570c9e03cc00880b8826322240038045007e094c06782390142046e86380f281b30d0c0d0850f0585028604e82c7000e1be4008811f071207740ef80a10101033e37c854d16d22ce401e81990c8219dc309891d0efa3c0a05cc275055e351204dc54d293a09343208613123a409c3374045800e01044448007008a09d402e82390df2204c12989170c76431c07982bb1cba00f425f819904ae33d41c484351ab2060c24b8b4a808b1be448b863b1062053c8668651033203ec6c8816e80831be48cb9092805300a414f401f8ec201ec1ba93791032007c01e4029807e02e42a484e30ae2026c00380450caa254c01486850d0e01042e187af0b0e1a1c02085c30aa2011432a86850a9a1c3c072855d009602fc2f680cf09ae11cc06c40cf88ca11748f793f7076e050c9c680ce81b30f9c07282870b161ae4069907e817f0b142824041808a19542c380bf01b2) (ReplayFast.packedGroup 6 0x140048007038e010400787a7151a492c0ef8b030539003e0028b330012010413281c7013a0e2c0b1864501a2001c125802904a626fc93580b704720b7412b870f292a2f4c0d98383033a003a020c005038e0024599801700520102022c54d083e09a40224041912e29fc5328ea913f100a62008004802f001432285c52259003e3be8dab00dd00260028b33002e002400785c30bda251c06885590a9200a42ae8b9b017e173c69486868053152400d865500aa173c69180510d0d003e0048017000a2ccc007822104ea00a437d824a80532bd411c8d2900aa03cc05f8256801f001437d8009002e001459980d1007e00a40208287001e2af45568a59140a288c16280b701ba38a466d82150219003e14380592806003c50d80b70c06435a02cd40314390106020945b155a288c1ad81a10a9a175c12689930ac20f6421a404180aa069c0204055834215342eb824d293a264c2b0864919022404a0d4029807e002400b800516660344694817700a200a4653929880a3516c929404181264bc2014d1370052156454a93a913fd00a643d92f10dba2a5452786af13f5007e30180fc802f4ff4002400f940a500c4f8400980a6001614f80050e521cec0038745029e191c37c80ad0012204c02e819907e230ec0338010800b0a7c00b800f007e00141248a49156e180ca328005002e003c01f8ab709c62b1c0208007003e1be40988a2d005218aca4e8b66805328b412484e30b4e180c6f490c708e62a942a688dc800b021401f800f002e0014014826b0ae215742c38ba30b8500a6014888910ee088412982571ffa09d2002c041010a005c007803f022e007c35680070262015400285710b0e170c2f68655058a18bc02c85a521aa418c24282910d1a014414683e304f5016613582c50b8618bc30182910d161a3402c827b05ee035c3cc805080b31a3434585c30c5e0f941f1805909c20a0202cc051062a2322002c1170d5a2224144825b04420c04129827501e609fc00290c70471001616284a5049a17fc05385570d161a3400288f91be6147c21f4041810a00fc007805900820a7a02cc011017244dc44480588083001c00f8041010a005c007803f0df2020404f824909c62b1c55b8a2d0b4e180c8638aa50a9a52743158de908e6237204fd137022e027c050826b0ae2173c34387bd0b0e170c2f68655072e0f742d290f9074e0a4c22881b48143222411c811b04a5027e12685ff013e09ac2b887bd0166197204fd13711120a2412d809d04420c0412980f3055e09d413f8557014e1a2c34688272122035c4d44081800e007c0429137002e003c01f86f90146047c929838907a6027c5248a6314f62fa40ef8dc90101027e00382bb0df20d640e4925307a6028c1078041226e045c356809f0cb215c42e787bd0b0e170c2f681c10caa169487c8363104e121413d868d051622b204fc00701462224050825a810b0a7c01f800f000e007c37c801710620174042819907e202ec2d4809f019226641c6927f0a96145433c81bd03123642064c1991f0222840c293f6813f02ec01f8007003e017441882a90192092404f8a4881930044444823901e6193c12b40bb800e007c007803f00ba02141f8883100961be42a68303017601540a58d91029a430c1738f8927ed02ee003801f10620174007803f002e02ec05cc2490172292205dc2a9019202ec13540c980960a1c44482211be611cc12c8287054902ee2b8855d1d52161a042c6f9204e48b48b893a70b5200f424a85311b1a19c433c87e902ce1df202ec83103420d0c8cc805d010e106a02ec6f9204e00f436193a70a8a080c24a87e928fe1df405d8e8c805300a4444825b058a09d202cc249055e00a6444822104ae3f7413a400f801e0a7a008c57102661ef2007c007003e005c40980290116017400785870aba210c396826a801f001c00b801f102600a402e808b001e09245248ab7154a283c7548e2914f61bd43988a2c801f016400380290116204c37c8917002225fc39880c9111208e412980f3001e095a033c0fb1b220512008c0070052022c40988890472094c04e805d04ae431c0798011055e038413a405d810a1be448b84be80531be448b9027007a053c1e68b3b0be23c44aa186c316720acc72e94910a96013c3be832900ce0d9c2e28c0f02b5007e14f805d0a92138c00f8017000e00a42e1862f007e161c45b80cb84d6161c30185c30ae2110c387854d0b8615642a48571049a52740d0813101d60fac0c281270caa534c34280cb0fd1049e1f5870f0ec24b240ea86ab08ca117420e40eba93a093438785c30ab2138c31785490106177c32a89530f421a1413d83d301971f141a180cb0bd900a602e854909c615c4135801f002e001c014803f0b0e03ac2ae884313a5045683a826a81d700a42e78153211e04c42f686871ae61b8474c83d30caa03243b093790415017602e829e81b71c3c2a685d701b61aa402483470a661bcc590806f033a0e92065c2c50521017600f8017000e01745758a4901962b1c0758731145a1b7c40980f5a20a2ada075cac715d603ac57a8aa481d709244098ab70c0651941248813156e180c387854d158e527409885df0a62524c01740cb80ba2bac0038017003e00a407a40c98c8e06642e280f1270e19d40c6854b02c20e3202ec0cb003e005c44480070052)) (q (ReplayFast.packedGroup 6 0x92c3688041000e00a202ec88915c22bac3688041158e001c07a4041800e010414f805d049608041298067800a320c93585b50472031c12b405d853e0104003888915d62adc5708059800a320c93585b5154a031c5074043800a18ec0d0834f0b8a023c33a4041800a001c020824b0402094c368829f03e20ce4073823704ad004e00280150672004a020c29f000a001c01f833903e222240738ce5156d00fe1ca91e125ae27740458062806b001416c83390356007e3a394ef020d005600285c111be52c42df4013811e0262008c07315d5001e40b8005800a0b2c00889470022001c0808720800f001c2a4801101a215c400a85c30ab2004c0f985ed058a007c14b8654802700440688007002600142b8826b0f7a0e5c00f8afb096a03f200fc00700220034135401581a20014003857104d600745a287bd15f60e5c200801f0b0d004e00385490022034400285eb0ae201b427283950cfa004c3de81f3003a17b42e182c5073d004e33e80d1058e0e4c3228b450b721664a278654800f001c4a38011800a07c2003c005000e096c12582510dae004400982290069004e00280070022094412586d70026005401ac035102600a618092f08027001c0088221000a094412586d704b60d0401481a104ae0cbc6644011800a07c4003825104962d1416d801304ea004436d80f280230014003825104961b5c009801503e24bc401a801104ae16d44098252802300140d085c50022010a009c00500ae07c2008c8130021001e003800506ba2254504832f006a07c4068801305fa0074560881317462ac2009c32f1d523cda003c005112a07c4171835d000e004c1148a270ca629740f3800506ba1b7c44a8ac103e202b44ef92f10b064d5c0068aec802700140f88895000e06841ac8029002a00d4009858d06b2204c1754029800a07c41b783f303e6319c9328433056a44cc6408028800f0014171889503e248cc00e801514ba44dc0038a2703ce05fa003c00503e248cc00a8035112a0d64409800705d61632014c157043100761f68bf6802f1bdc196803c80230d640d080108027204c1744007800a001c1ac81a1048e004638b80df02a1001e4098a82800b0014003801106f6004c32b85e50f4e22342714013800a004400a80b1000d00460038005002a20c441d80110a062c242b84011800a00540038831061e01740d0806d233200c42e884b7009e04b42ea80c5204e00f4037854505723dd433d856129b1001e0028015000e034400d8b3300220a9c52986570242195419386850aba48cc39083928023001c00293fd0029001e0028015061e004c2b880110aba0cac19386870cae0aec003812513ce1c44471877d0652067c8668e770871001e0098571000a00442ae83270cae0cac34380070b861524271873b09ca19f400b85cf10f6132427285c308fa1b4c0368005002a387c606860d03be0cb407f401780da15c4002855d064e195c19586870576170c00a81e10816173438e80690caa28ec1638017067e18342ac8362802f00141878015057606ac03f4011853e001c00985c30a92138c39d8005002a0c3c3e580111076005c00e85cf009e00a42c385510b4a1b8423e8e9720c618e443986b703ca084c2584029834246642e884b70baa04b401e80c50a8a353c3be8902803b001400a830f002e004c2b8826b049a17fc00e87bd072e043c387949d22ba020a00ec0171026004c003873b0196039200bc1a10022001c00985c309c61cec0028015061e01b427285d1002e173c027846909921754096815f018a24fa00bc46d293a025c1e9862b12a609ea009c0cf000a0cbc11482a70022283c002832f04520a9c00b80118576001400a9253023e06848668e770a8a1c4403685d11a9e19ec2b087ee8013389c39b40078e76001400a80090ae2138c3108571000a005418780e70aba0cac34382bb0356001c38889e70026204c02688430b0e543470880b705f200f403781150a8a247466f40078ae20014187801501ce157419586870a9201b427280070b9e1b4c0088655193e325423981df01a900460028015061e039c2b8855d06561a1c03680070b9e152427286d30021002600480ce800f16e42a6811322da001c09b84f30a2e09f41034009800a0c3c004801501ce0cbc0a080179112095a009c54d0b8245b400381370d4e13ca008c2bb03561cdc0bc847300fa3032004c61d0029001e244848d219a4faa002c007000a002400887a70df22a349d380130e464cf471c83f3080a0bfc09f8591093d004e00380110df200143d38009015a245c00b801c802300240568005100a07cc0148013002100a640292330e410026002800716ca002200ec1772496004459d8187177d0026004800500361954599812101a215243428393000a002400b817700520042004c009000a1e9c00386f90f15003e3d3813f0a9a042c11191328013003c002800916660344003803f04ca08840b1824b15ea08e42a688130602094ca0180f3253e32040208257003a3d9420a82aa8083204c387854d0bae01245e986710de606741c6403f801e00240028b3301a200fc020889706ae533c53f4041801e0024020800502ee175c2a68067007e003c002800900b2103c3248f4280cf00fc0078009000e016406d804080b3225c18b863f2806285a020c897062e2a0457a8a7c801f) (ReplayFast.packedGroup 6 0x3a32017c005001e0c3c07085a7049a06845e9862b0bae010416c80ad0e8e084406f92670a163a5c239802f0fba1cf2070c24d03422f4c8cc81ab29b200f42b0890681bf001440b9209234e0e3486680c32886326417740db8182003c06d80ce8143001440b82b30572033448e80a1261e1d5a06dc00f01820c3c06a80ca80bf001406a805d05660ae4066891d00de2284048842b007a139c2fa805f014a333206ac00505b206848cc80cd0cee183c48e920905723e92066c63d0b25030600780cd0182001406a80cd102a00fc063888915d6298c5638ae1068a2a9206ac0cd001e035406040d9940a0c8c52c40d7800a4824a758bcd26ba0a8429340d5800a033401f800f061e031c40b925312820ef4904860f0a961d5c3208411177224fc4448cc6819b001440a82bb001e0c3c0568035019a22245758ae10cfa1b440038ab71afa2a9420587870d66077c689808c819b001440a82bb006a03a440b888915d62b845528d7d156d0186002805d29d6018431e90cc807f003c01f80cd019f22245ac40cd807e003c67980cb91120312064c00519e6012c00385c1011652c497a80c907061454904838d03ae532a064c0050b82022ca588cf300964bd4a4a8bbb05f2433478a91a708b22752062ca2d066e283a01fc00f061e00fc05d80c19112487205fca51064627f205dc0050b8a068492989410176062c20892090a96345c7c040bb800a2c2c4a0403f800a205415d800f061e001c01a81ab007e2774031888915d62b843058ffe805300144ee802905f233cc003805d013e17fc30781e919e1027e02e826300c3001455c80a50bed00de002808f065900c62fe85f302c2256a014c00529ea2b2a007c03100c2027c110800f059600a411c85ab04a21bbc9784029800a01cc12b85af102a0c1c978400f80c200c404f822100520274007823916ca00da007c0ad128e0994007813f00f2025c12b88e104e9027e0148061013e02c64a382ca813f018440e802880c3001404f803100c220541108239006f16ac01b40a3800a205c0d08253024602ac1aa409f808200140188061053e00a41108249013a027c13a82af018e0b347ee8256813f080400383010ff646e40794061806207c40148041034608e40308037806e0802030c0050b62205c12940318082027c2e580a3013e00c403087ff00521e9c44b80b125e102de3d38b03249502c687181e280c3027c0188061112e02c2030c007013e028c0688061005202b405b85d9121202e644b8a8501de29fa04fc09f014502de01889ed25e101b6303806c8167001419c8309178a16841f88b34816329f43748a84814700c4003888915c205ec55b40a1800a0d3c7d281a105660ae42878433007a061c32081230eae030ca434077819a425a030c02900ee018400d829e80c300a40308077a4fa07c2030c0310052018400381a700ee15e204ccab70c16453c56340618052006c018800701420264002893f0f3e1c1472e891700c2550c01e80c1027102860038029003600c404c879f22e5026644481a9156d00c601885cb0132027e4a38028813307c4018c00500521c0c2a680310132006c3d3813f001e088c30481690fe221f403c8c81226609e462b840702fa24ec450409980620a7a04bc00503fa0cec0f640318052251c0028029000e00c406388470346222453d8ac7141e298c04b804115c1025e00282cd209628b47ee834d08160aec1e990b1204d024e38190272152368c14a82b3057201bc01e85171ecd02460cc8641114101d6002840b0e962f32018c0290ff634241388031050e0104444825e808b00143818339029a3adc5b48261091600e4565402980ea02440148221008a095c2d78092805301d40488257008a00a411c85b70127094412586d725e100a603a804504a200a4049889b04c9024e128824b0dae02b45a286450b82092c2cc847306610246014804500ea092c1658073010a024203ac005102a01d2042c1a115cd01d602285cb00ea0114003802900fb034444a8adb15622a7c123930280eb00a40398895008a0e540038a8325e101ce00280c701d200ca022c02900e6092c03e808501e6024c12b8075013203cc0228813012d01d6039809304ae0214079807d005201d404cc64f047101d612b80ad008a08842d7807481270104039824b010a01f4014830d0402001c919830119050216039807d049600a4049804104ae08043688099008a021204cc2010da2095c66482208127001440a8073049600a40248239000e0362024c00506a6153438e85d70d52012494f84dd0882463c6408c571bc501f6039824b0052024c03e4097850e500a03ec0f30dbe01f412b8cc900a60882049c005049601f412b88151a523704042cc7b047101f60028051102e014c0798301280501ce020807300fa020e1a586d1062d01f60148073000e01f4040c07f008a210c97840458c8a011203fc28725e101f6003802900e64bc444b8a8514fe18fc6dc923314fa19147a18645003603442a6949517a60e0c49d819701d901ce014807323c234a496b4073800e00a400d8d5501a202b40398a71155a154c9fe8a59059a0a42039c00700524bc4029828700aa069a036c39b01f901a600281a1069e1714095405f810e18f402f85f480bb001419c806b033e184c8d3850f219900a60148041902a0012014c05d0402))) (q (q (ReplayFast.packedGroup 6 0x19e003808900fe0034125800704a608040078066811300341bb824880cf02640334081811e01f401c808880ff000c03e807f07ce03e203dc07b1dea005a017c0f301c246e2006c00d010202c40178081817a222457081f1053e00340078007018603140408a2c818b000c03e800f0e0a03c401c82bb052a163ca03811d01821ea46f640bd83e22224006800f0a56031400380c325e102a608880a880ff003c00182e7076e02b40528c99010d01460568076801b000c0068051017a01fc2e583ed01d60a14440853505361f0a03fc007001e0034001805103e639ac0e3807e817b225400780030036172c1b782e3144e007452e9373281101660038059001e222405e40599112003c02c40bd945a2b84040c0c5237101665d38ab680a3001c006800f11122adc50780c5046d00360038059001a172c0038059001a003c00181f306360202006c003001e01f401c80c707da029407580bd010e01440068d8910fd016614f8007001e000c03e8715111207c407c8ae115d60f9c90e8058811302cc15d811d033e24fc044408f87d20974075402d80820c1a007c02d001e0b2a002c08f000903fe1b2800481f325bc00240f589b20012078c70d000903be16c800481db11c400240eb96020012074d0190009039e1e4800481c73e9400240db8396001206cd1a70009033e19e8004818f2c9c00240c3908e0012060cab9000902fe8c78004817b4bac00240b9a412001205acc15000902ce5e68004815b0ce400240a3877a0012046c0c30009021e1778004810b0ecc002407d87560012039c3bb000901460e7800480730d340024033869e0012016c02d005f05dc0014017923a005a016c00f053d005e002807b00ca005c27783b4804f18ec2f9400f800a2054001800f004e07c4002834f0756034459383ed1602326414782ef085e030c0ca80bc804f001400183ab004e0fb4410402783e2003e0028003004e003c0168471014500b60028003001e09540138471019d009e0078027009e1ffc97880050006205c1d581a7034201a49b580f10415009e002800308e2031a007c00500060d3c2914003800a2054001802d004e0b2a001c003005a003c132833504ad009e013802d0006001c00d8107001e02344e0867f01a202b4a058897126a00cc53f4003800a2054016800f000600bc2e5800f005a000c017802701a202b400d8211000e0304a058897121224d4542867f0067180c2a9806d01fa0a441cc82d505a60db426f85e6800700b4165800f000600b406d802701a202b400d8a15000e02e4a054003805a0b2c00280b5102e00cc0d3802701a2045c178820f020602b400d85d91aaa4b5c01c82390442092c23e82bf08f2000c2c54039805a041c18b8897150a29fc6be8a7c8067009c0168981059500b6013802d001e00cc73580e127fa225401c4033808200b4013800f00a200cc0514051805a009c007803300a222540434051801e00b40038027006602cc03980e70ffe006c10888390642295c62c8a5a805b0104007802d00a2026403e8895240d01f6013800f00a200b498f8099000e02fc00d89471a52041c06c8d7d01c627ea028c041000a01440748007005a009c068889900fa0804129827506a208e40428221068a092c73682b1064a1a5203ec00501d20144003807d004d01460288026805b001440a8005004e31e49fe83952032077c77e83f3015a0b8c1b79133005a0b6a060c0c114fd039e50c8321149d02ce9f78a1a810f29741908a268073282419b8a26804f07c414f8039001e02cc0438039004e003c18780e5243a222404c40e5800a0aec38280e9102e494c4a092090a9637b4288902703161d5a071c323149d021e01c800f010e02ce5ac8889014703cc1908274810f0014013800f061e1c1402082bb010e068c02684d90276090c3f887f305f21e7c813829514ee46aa04cc2750646095a043c039001e0c3c05d4039853e001440a8007004e003c1878077106200e412480c5156e09c406a8245013100e6013800f1062028c44480e0805700140228093010e0fc456591a700721164245802a8147001c013800f061e01dc418827101aa069c02788890442435406980a280ef001408c87a90932190c65580b300ee03e473991a681c303cc19b8256804f009c14f40db84ca0c7413a40c18666286a046ca03066a2a12017c265066603ca013c005001e0c3c013824b005e095c19b832301e609d440a82010da2030404640cb8e6e24fc3f7408d800a205412582490472001c12982bb03560b6410080cb04fe32540ef808d03660c42065c73720461fba060c005004e092c007802f04ae0cdc079881504021b4415d830f015a45b420587470f0e02764e181df183a023201fc5891386367c13d402f800a009c04e824b001e0c3c056802f04ea0c8416680f3102a080433e881701760d24148402f804e092c007830f005e08e41248cf301aa14ec110402f800a040c124824b015a031c074804105e203cc10088170982527412680d504420c041a4862b0bfe2e5413790d5269e038c0ba8282804f003c06080cf001e0304065800501b600fc40b8027102a069c4448098804f001406d803f102e0684060800f061e02b45e98041049a18ac2ff888915d629ec5168ac715c22adc2d3847f005e038428080fd073609bc01340e1800a06841c680c3020a) (ReplayFast.packedGroup 6 0x4c2ae8019009a007c3438021002e04a2010c0030bda0c7c5cc401f800e00043828039057603d405f87f1123a02448134019801a000c009855d0022170c00785ed01a2138c000802500321a1c025831f012600843de8519216500660008025002600440038075081645b4039902712760242009c00d000600442728007000200cc07286870026173c02786ed0142038c05180b90a96183c3ab8641003e032c46a8108802700cc2a6949d049a345c0664011800600040d185cf00261a1c272800f000e05cc2c380270006004c34380070002004406181a30b9e18ec3cf803109ea13dc27780b9003217dc48e82b90ece025406d87ef007a19a407b80708033000c2ae855b0b4211cc6b740138002068c008804d0c761c1401c82bb01ea02fc3f987f1123a409c0cc90c0802318ec01981a10b8a4e1c33a854b123a02e415c94d8801f00340018007000202b4008805d00ee03bc06a883107ea017c343804b0356032c01581288003010400040058f7a0e4400c400180060004068800f000a152400d86550d0a016c27280070456004c0248287005a17b401a82d1059e000c00685870c06195c00c83a10746008c794403580060b842c3402f989e0032016c0030002001c00d805b0a9208ac00284e500261c742a68d632a35004e00180d10b0e195c2a4865500b61a1c36a80130f7a07cc2f6831903ce000c00685870cae152400c83a10746105480982d1059e008c6274013801a180c1c880fc801f003400180050cae00040e387bd0722006c02d80070031001602080048013161c2a98290800b000c2a480010036016c00287210b864ff42f6800704560154694855d0d0e03740f3831f02ee000c2f6905b0f790016029800180820a7c00184e509c61524002800100121a1c36a8007001e00bc32a8013005900be00185c30c5e161c4c385cf002617b40c08029811e153403e8033215a527408e83830a6a14b4054895b00d6039a009c07d015a0f9c07683b705ce10c42198c99014a03fa007c003000a001c2c384e50002002434384e3001e173c0098027843a1952009c003001a161c2a9860309ca00a403e81b1011e00cc9c385450239003e001854909ca1a1c36a807d0136012c0078655005a02b4064400f8b82022c2a6807d011e06c4057803d0cf20e0c246819f00de145497a4009800601f4271873b0a92020407c805b12a60f4c4bf800700122a5c4a685c28013000c1364001800600142a484e50cfa138c3de80070b0e003c34380130b8618bc4c385cf004e0004004851905c1000600184e30b8618bc2a484e50b0e154c33e873b0aba0a1c23f8d4709024d3c14882d3000100262a690ad00125272013c003001a152427286d50b0e1cec32a805b00760b541698e95189e01b40114009801202b4013893f0f8a158404690cd010e14b44e84027815a037c285873c8027000c0078687000a001c3de854909c61cec00985ed07ba079c5f4830f063e46142ae80d305f6013c03440138006003427285870aa6180c05680c919e600a2007c003001e003400280070b0e154c30187bd0a921394271873b00720aec00985c30c5e261c01385cf006a06ac067840b050e1cdc23f803b05aa0b4c454804701fa01b41cc88be8027000c2c38013004d00a600182090b0d009e001855309ca19f400ac5190521004e0068003057600e42c384e5006a06ac4ee8063044d0016001854909ca138c0038005002e195400885ed0026451c34340138006005c4a9865500fa13942a48039057602cc08f80f9280e067c4bf80cd0026170c7f985cf0e3a45b4610858f0be6183c0604013800600342a484e5152e173c0b9815c8023005c03e80ad0461001600180070b0e1524272867d09c61ef400985ed0a32001434380110b8615441b840118006152427286d50022000c1ee804313d1001600180130a32001c2c3854909ca19f41708003000a016c00980070a92139433e8015025e173a00ac63b0816525430780d6800b000c0098519000e161c2a484e50cfa0b8401c8005017618ec01380370bee13dc0b24013801e000c3de80070b0e1524272867d09c61cec05680d50026195402d895300521a1c36a80150b860a1c2a8803f0c7218dc64a8f9b12e20b541704015800613942c3801503a100a600180ad01aa139415d80290b863fcc04e85cf0d9a45b401780610a1a016481990c300c9016605682bb03560354066809f007900be8b6840b015a0aec0d580d501de017430787c50ac203045b680b31ea24e7c33584d28053000c05680d50aba161c27280150052173a009c0ad01aa03bc02e8005127e004c04880cb0576017a016ce990bd9004674c8654801f000c32c400d84d6000e0068011005a000c0bb829f00820044001800f00fa003415182010dd201d411c4011808200440068003124e05dc02c8011805e00441658947001d00be0f880118082000c0bb829f001a004444484f08023000c007807d00e9003e020800d001e020c00692d723c20e54694800f11120044006400f801a0804368824a801b0104007800d04ae001c12985b5000600bc0f98088805f00bc14f4017802e021403d402f83e2003403f8067001e095c00382530b6a0804017800d000e094c192800300fa080403a80f103b208e2044c09925e101fe0f88003001a003c12b800704a616d41008081005d)) (q (ReplayFast.packedGroup 4 0xc00580070b0e003c30180170006003c00985c30c5e002c00880070b0e154c1898003003223542a68001001e004c2e18011000e161c019824d0706345c053893b0a322b2403e811c8033000c00780130b8618bc00885ed000e161c0c080010f3e1c0c5af8033293a17e406c400b801a000c00985c30022001c2c3800f0002168c06185a5006606842e78fc10e06527403c83830c56138c00c893b215205a40c58787086601f400540198006001c00080c30066004c2e185870b4a173c2a685a303423f0468b8079293a1c0c0728011001e1e7c0148b5f134e0362009c003001a001c2c3800f0c06000400981a3002f05cc79440138006003400880070b0e003c30185530002168c06181a300a605cc66e81a10002068c019812d0936013c105925307d202ea008c00d0006001c2c3800f0c06004c2e781730022170c2d28f288023004400080b7053d004e0088001012e04fc14f40118006004c00885ce8027003405680010e0609c40a6802b0ff6012a008c0030026195400884e5000e161c0008eef10621a1a009c00d0006001c2c3800f0c06154c0009061008a013c0b98f290ada168c06180ab1efd00460068003000e0004182804502e6173c2c3800f0c0600444e385c280230144000400f81a20a7c00180d109c6001c00780110b86) (q (ReplayFast.packedGroup 3 0x10400180010a92003432a8395001200140038686800b001400192c70bd9001e0058039000e01f4a0392b2800f000c004800b01a2001c2e185590e42152400686550d0a0052004c0010006002c0038721072a003407481df1081001e00080050006001c34383950a92003432a87890d0a002480685ec8013015c00540078012001c0008003072a1394006865502e600ba004c0030a92003432a8685001603440078805003a14642008008801f02d44ee80fb00c50036172800b800207c2002c001000617aa000c041001a000c00380010cae0014000829e800b006c0bb805b00090006001800100161bec271400b801a) (ReplayFast.packedGroup 0 0x30002251c005400180020b2a001c0010596))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  intro h64 h112 h122 h181
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u128 := (R u64 Z3264 64)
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
  have u148 := (R Z3508 u206 206)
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
  have good : Claims4 f s2477971 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z2928 57),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z937,Z4023,Z937,Z937⟩,Z1576,Z2334⟩,⟨⟨(R u71 Z309 71),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1105,Z4092,Z1105,Z1105⟩,Z1763,(R u57 Z2496 57)⟩,⟨⟨Z526,Z3756,Z526,Z526⟩,Z1356,Z1905,Z2678⟩,⟨⟨(R u71 Z723 71),Z3955,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1477 u89 89) u125 125),Z2175,Z2803⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z3003 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z977 u148 148),Z4041,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1618,(R u112 Z2367 112)⟩,⟨⟨(R u1 Z379 1),Z3317,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1156 71),Z4110,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1797,(R u122 Z2581 122)⟩,⟨⟨Z572,Z3901,Z572,Z572⟩,Z1384,(R u7 Z1978 7),Z2694⟩,⟨⟨(R u112 Z784 112),Z3973,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1496,(R (R Z2222 u105 105) u123 123),Z2834⟩⟩,⟨⟨⟨Z161,(R u122 Z3093 122),Z161,Z161⟩,⟨Z1002,Z4058,Z1002,Z1002⟩,(R u65 Z1670 65),(R u112 Z2412 112)⟩,⟨⟨Z453,Z3376,Z453,Z453⟩,⟨Z1213,Z4128,Z1213,Z1213⟩,Z1832,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z613,Z3919,Z613,Z613⟩,Z1406,(R u112 Z2042 112),(R Z2750 u125 125)⟩,⟨⟨Z863,Z3989,Z863,Z863⟩,Z1522,(R u112 Z2254 112),Z2854⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u64 Z3173 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1051 u69 69),Z4075,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1725,(R u112 Z2465 112)⟩,⟨⟨Z493,Z3491,Z493,Z493⟩,⟨(R (R Z1293 u58 58) u154 154),Z4152,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,Z1866,Z2657⟩,⟨⟨(R u70 Z668 70),Z3937,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1422,(R u57 Z2083 57),Z2780⟩,⟨⟨Z902,Z4007,Z902,Z902⟩,Z1550,(R Z2297 u173 173),Z2897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u122 (R u121 Z2975 121) 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z947,Z4028,Z947,Z947⟩,Z1582,Z2346⟩,⟨⟨(R u71 Z313 71),(R u64 Z3265 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1127 7),Z4097,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1774,(R u57 Z2503 57)⟩,⟨⟨(R Z548 u140 140),Z3866,(R Z548 u140 140),(R Z548 u140 140)⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1938 70),Z2682⟩,⟨⟨(R u71 Z730 71),Z3959,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1481,(R Z2193 u171 171),Z2807⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z3013 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z984,Z4045,Z984,Z984⟩,Z1625,Z2380⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3321,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1187,Z4114,Z1187,Z1187⟩,Z1808,(R u122 Z2587 122)⟩,⟨⟨Z577,Z3906,Z577,Z577⟩,Z1388,(R u71 Z1994 71),Z2699⟩,⟨⟨(R u1 Z806 1),Z3977,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1505,Z2227,Z2838⟩⟩,⟨⟨⟨Z187,(R u57 Z3106 57),Z187,Z187⟩,⟨Z1019,Z4062,Z1019,Z1019⟩,Z1693,(R u112 Z2416 112)⟩,⟨⟨Z468,Z3385,Z468,Z468⟩,⟨(R u57 Z1225 57),Z4133,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1838,(R Z2645 u123 123)⟩,⟨⟨Z622,Z3925,Z622,Z622⟩,Z1410,Z2049,Z2754⟩,⟨⟨Z875,Z3993,Z875,Z875⟩,Z1528,Z2258,Z2858⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u122 Z3202 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1076 6),Z4079,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1741,(R u112 Z2472 112)⟩,⟨⟨Z501,Z3505,Z501,Z501⟩,⟨Z1312,Z4156,Z1312,Z1312⟩,Z1881,Z2661⟩,⟨⟨(R u70 Z676 70),Z3943,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1427,(R (R Z2140 u58 58) u170 170),Z2785⟩,⟨⟨Z913,Z4011,Z913,Z913⟩,Z1562,(R Z2302 u173 173),(R Z2906 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u122 (R u121 Z2979 121) 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z953,Z4032,Z953,Z953⟩,Z1586,(R u112 Z2358 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u64 Z3271 64),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1142 71),Z4101,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1780,Z2557⟩,⟨⟨(R Z553 u140 140),Z3891,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1376,(R u70 Z1946 70),Z2686⟩,⟨⟨(R Z763 u48 48),Z3965,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1485,Z2201,Z2817⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u64 Z3057 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z992,Z4049,Z992,Z992⟩,(R Z1635 u128 128),Z2395⟩,⟨⟨Z431,Z3328,Z431,Z431⟩,⟨Z1196,Z4119,Z1196,Z1196⟩,(R Z1823 u164 164),(R Z2615 u179 179)⟩,⟨⟨Z590,Z3910,Z590,Z590⟩,Z1392,(R u71 Z2002 71),Z2707⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3981,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1511,Z2237,Z2843⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z3116 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1034,Z4066,Z1034,Z1034⟩,Z1704,Z2421⟩,⟨⟨Z473,Z3424,Z473,Z473⟩,⟨(R u57 Z1232 57),Z4137,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1844,Z2649⟩,⟨⟨(R Z630 u69 69),Z3929,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1414,(R u57 Z2067 57),Z2760⟩,⟨⟨Z884,Z3997,Z884,Z884⟩,Z1533,(R u112 Z2262 112),(R u64 Z2868 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3211,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1091 70),Z4084,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1745,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z507,Z3551,Z507,Z507⟩,⟨Z1322,Z4160,Z1322,Z1322⟩,Z1889,Z2665⟩,⟨⟨Z686,Z3947,Z686,Z686⟩,(R Z1451 u157 157),(R u122 Z2155 122),Z2790⟩,⟨⟨Z924,Z4015,Z924,Z924⟩,Z1566,Z2317,(R Z2910 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u122 Z2998 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z973 u148 148),Z4036,(R Z973 u148 148),(R Z973 u148 148)⟩,(R Z1608 u160 160),Z2362⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u64 Z3279 64),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1150 71),Z4106,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1789,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z560,Z3897,Z560,Z560⟩,Z1380,(R u70 Z1951 70),Z2690⟩,⟨⟨(R u112 Z775 112),Z3969,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1490,(R (R Z2217 u105 105) u123 123),Z2821⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u64 Z3070 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z998,Z4053,Z998,Z998⟩,(R Z1639 u128 128),Z2401⟩,⟨⟨Z440,Z3357,Z440,Z440⟩,⟨Z1204,Z4123,Z1204,Z1204⟩,Z1828,(R Z2620 u179 179)⟩,⟨⟨Z607,Z3915,Z607,Z607⟩,Z1402,Z2011,Z2736⟩,⟨⟨Z854,Z3985,Z854,Z854⟩,Z1517,(R u112 Z2250 112),Z2847⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u57 Z3123 57),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1041,Z4071,Z1041,Z1041⟩,Z1720,Z2427⟩,⟨⟨Z480,Z3445,Z480,Z480⟩,⟨Z1277,Z4148,Z1277,Z1277⟩,Z1849,Z2653⟩,⟨⟨(R u6 Z651 6),Z3933,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1418,(R u57 Z2076 57),Z2765⟩,⟨⟨Z895,Z4003,Z895,Z895⟩,Z1541,(R u112 Z2268 112),Z2889⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3237 u191 191),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1099 70),Z4088,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1751,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z516,Z3651,Z516,Z516⟩,⟨(R Z1346 u155 155),Z4164,(R Z1346 u155 155),(R Z1346 u155 155)⟩,(R Z1900 u69 69),Z2674⟩,⟨⟨(R u71 Z714 71),Z3951,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1457,(R u122 Z2162 122),Z2794⟩,⟨⟨Z929,Z4019,Z929,Z929⟩,Z1571,(R Z2326 u125 125),(R u57 Z2921 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R u57 Z2929 57) u58 58) u185 185),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z939,Z4025,Z939,Z939⟩,Z1578,Z2335⟩,⟨⟨(R u71 Z310 71),(R (R Z3261 u125 125) u128 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1110,Z4093,Z1110,Z1110⟩,Z1768,(R u57 Z2497 57)⟩,⟨⟨Z527,Z3795,Z527,Z527⟩,Z1365,(R u6 Z1918 6),Z2679⟩,⟨⟨(R u71 Z726 71),Z3956,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1478 u125 125),Z2179,Z2804⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z3010 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z978,Z4042,Z978,Z978⟩,Z1619,(R u112 Z2368 112)⟩,⟨⟨(R u65 Z396 65),Z3318,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1158,Z4111,Z1158,Z1158⟩,Z1798,(R u122 Z2582 122)⟩,⟨⟨Z574,Z3902,Z574,Z574⟩,Z1385,(R u71 Z1988 71),Z2695⟩,⟨⟨Z786,Z3974,Z786,Z786⟩,Z1497,Z2223,Z2835⟩⟩,⟨⟨⟨Z162,(R u122 Z3094 122),Z162,Z162⟩,⟨Z1003,Z4059,Z1003,Z1003⟩,(R u65 Z1673 65),(R u112 Z2413 112)⟩,⟨⟨Z459,Z3380,Z459,Z459⟩,⟨Z1214,Z4129,Z1214,Z1214⟩,Z1833,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z616,Z3920,Z616,Z616⟩,Z1407,Z2043,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z868,Z3990,Z868,Z868⟩,Z1523,(R u112 Z2255 112),Z2855⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u64 Z3174 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1053 u69 69),Z4076,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1730,(R u112 Z2466 112)⟩,⟨⟨Z495,Z3498,Z495,Z495⟩,⟨(R (R Z1294 u58 58) u154 154),Z4153,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,Z1869,Z2658⟩,⟨⟨(R u70 Z670 70),Z3938,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1423,Z2117,Z2781⟩,⟨⟨Z903,Z4008,Z903,Z903⟩,Z1552,(R Z2299 u173 173),Z2898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u122 (R u121 Z2976 121) 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z949,Z4029,Z949,Z949⟩,Z1583,(R Z2353 u48 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u64 Z3266 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1129 7),Z4098,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1775,(R u57 Z2505 57)⟩,⟨⟨(R Z550 u140 140),Z3868,(R Z550 u140 140),(R Z550 u140 140)⟩,(R Z1373 u123 123),(R u70 Z1940 70),Z2683⟩,⟨⟨(R u71 Z732 71),Z3960,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1482,(R Z2194 u171 171),Z2808⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z3014 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z986,Z4046,Z986,Z986⟩,Z1627,Z2382⟩,⟨⟨Z421,Z3324,Z421,Z421⟩,⟨Z1191,Z4116,Z1191,Z1191⟩,(R Z1820 u164 164),(R Z2590 u113 113)⟩,⟨⟨Z578,Z3907,Z578,Z578⟩,Z1389,(R u71 Z1997 71),Z2700⟩,⟨⟨(R u65 Z821 65),Z3978,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1508,Z2231,Z2839⟩⟩,⟨⟨⟨Z188,(R u57 Z3110 57),Z188,Z188⟩,⟨Z1022,Z4063,Z1022,Z1022⟩,Z1695,(R u112 Z2418 112)⟩,⟨⟨Z469,Z3386,Z469,Z469⟩,⟨(R u57 Z1226 57),Z4134,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1839,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z625,Z3926,Z625,Z625⟩,Z1411,(R u112 Z2051 112),Z2755⟩,⟨⟨Z876,Z3994,Z876,Z876⟩,Z1529,Z2259,Z2859⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u122 Z3203 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1077 6),Z4080,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1742,(R u112 Z2474 112)⟩,⟨⟨Z503,Z3519,Z503,Z503⟩,⟨(R u122 Z1313 122),Z4157,(R u122 Z1313 122),(R u122 Z1313 122)⟩,Z1883,Z2662⟩,⟨⟨(R u70 Z677 70),Z3944,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1428,(R (R Z2141 u58 58) u170 170),Z2786⟩,⟨⟨Z916,Z4012,Z916,Z916⟩,Z1563,Z2304,(R Z2907 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u122 (R u121 Z2980 121) 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z959,Z4033,Z959,Z959⟩,Z1587,(R u112 Z2359 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u64 Z3273 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1144 71),Z4102,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1783,Z2560⟩,⟨⟨Z554,Z3892,Z554,Z554⟩,Z1377,(R u70 Z1947 70),Z2687⟩,⟨⟨(R u112 Z769 112),Z3966,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1486,Z2203,Z2818⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u64 Z3058 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z994,Z4050,Z994,Z994⟩,(R Z1636 u128 128),Z2396⟩,⟨⟨Z433,Z3351,Z433,Z433⟩,⟨Z1198,Z4120,Z1198,Z1198⟩,(R Z1824 u164 164),(R Z2616 u179 179)⟩,⟨⟨Z596,Z3912,Z596,Z596⟩,Z1393,(R u71 Z2003 71),Z2716⟩,⟨⟨Z845,Z3982,Z845,Z845⟩,Z1512,Z2238,Z2844⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z3117 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1035,Z4067,Z1035,Z1035⟩,Z1705,Z2422⟩,⟨⟨Z474,Z3425,Z474,Z474⟩,⟨(R u57 Z1234 57),Z4138,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1846,Z2650⟩,⟨⟨(R Z632 u69 69),Z3930,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1415,(R u57 Z2070 57),Z2761⟩,⟨⟨Z886,Z3998,Z886,Z886⟩,Z1534,Z2264,(R Z2882 u184 184)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u64 Z3219 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1093 70),Z4085,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1746,(R u112 Z2483 112)⟩,⟨⟨Z510,Z3602,Z510,Z510⟩,⟨Z1330,Z4161,Z1330,Z1330⟩,Z1890,Z2666⟩,⟨⟨(R u7 Z691 7),Z3948,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1453 u157 157),(R u122 Z2157 122),Z2791⟩,⟨⟨Z925,Z4016,Z925,Z925⟩,Z1567,(R (R Z2323 u105 105) u125 125),(R Z2911 u128 128)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u57 Z3000 57),Z35,Z35⟩,⟨(R Z974 u148 148),Z4037,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1614,Z2363⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u64 Z3282 64),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1152 71),Z4107,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1794,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z561,Z3898,Z561,Z561⟩,Z1381,Z1952,Z2691⟩,⟨⟨Z777,Z3970,Z777,Z777⟩,Z1491,(R (R Z2219 u105 105) u123 123),Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u64 Z3071 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z999,Z4054,Z999,Z999⟩,Z1640,(R u112 Z2409 112)⟩,⟨⟨Z448,Z3372,Z448,Z448⟩,⟨Z1207,Z4125,Z1207,Z1207⟩,Z1829,Z2627⟩,⟨⟨Z609,Z3916,Z609,Z609⟩,Z1403,(R Z2035 u48 48),Z2742⟩,⟨⟨Z856,Z3986,Z856,Z856⟩,Z1518,Z2251,Z2849⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z3124 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1043,Z4072,Z1043,Z1043⟩,Z1721,Z2434⟩,⟨⟨Z481,Z3469,Z481,Z481⟩,⟨Z1283,Z4149,Z1283,Z1283⟩,Z1850,Z2654⟩,⟨⟨(R u70 Z661 70),Z3934,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1419,(R u57 Z2078 57),Z2766⟩,⟨⟨Z896,Z4004,Z896,Z896⟩,Z1543,Z2269,Z2891⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3257,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1100 70),Z4089,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1752,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z519,Z3690,Z519,Z519⟩,⟨(R Z1347 u155 155),Z4165,(R Z1347 u155 155),(R Z1347 u155 155)⟩,(R Z1901 u69 69),Z2675⟩,⟨⟨(R u71 Z717 71),Z3952,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1462,(R Z2165 u105 105),Z2800⟩,⟨⟨Z931,Z4020,Z931,Z931⟩,Z1572,(R (R Z2327 u105 105) u125 125),(R u57 Z2922 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u122 (R u121 Z2973 121) 122),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z942,Z4026,Z942,Z942⟩,Z1579,Z2336⟩,⟨⟨(R u71 Z311 71),(R (R Z3262 u123 123) u128 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1116 7),Z4095,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1769,(R u57 Z2499 57)⟩,⟨⟨Z533,Z3823,Z533,Z533⟩,(R (R Z1370 u89 89) u123 123),(R u6 Z1920 6),Z2680⟩,⟨⟨(R u71 Z727 71),Z3957,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1479 u89 89) u125 125),Z2185,Z2805⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z3011 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z982,Z4043,Z982,Z982⟩,Z1621,(R u112 Z2369 112)⟩,⟨⟨(R u65 Z399 65),Z3319,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1163,Z4112,Z1163,Z1163⟩,Z1799,Z2583⟩,⟨⟨Z575,Z3904,Z575,Z575⟩,Z1386,(R u71 Z1991 71),Z2696⟩,⟨⟨Z792,Z3975,Z792,Z792⟩,Z1499,Z2225,Z2836⟩⟩,⟨⟨⟨Z163,Z3098,Z163,Z163⟩,⟨Z1004,Z4060,Z1004,Z1004⟩,(R u65 Z1679 65),(R u112 Z2414 112)⟩,⟨⟨Z460,Z3382,Z460,Z460⟩,⟨(R u57 Z1220 57),Z4130,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1834,(R Z2643 u113 113)⟩,⟨⟨Z618,Z3921,Z618,Z618⟩,Z1408,(R u112 Z2045 112),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z872,Z3991,Z872,Z872⟩,Z1525,(R u112 Z2256 112),Z2856⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3183 u58 58) u190 190),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1054 u69 69),Z4077,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1731,(R u112 Z2468 112)⟩,⟨⟨Z496,Z3500,Z496,Z496⟩,⟨(R (R Z1295 u58 58) u154 154),Z4154,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1879,Z2659⟩,⟨⟨(R u70 Z673 70),Z3941,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1424,Z2132,Z2782⟩,⟨⟨Z905,Z4009,Z905,Z905⟩,Z1553,(R Z2300 u173 173),Z2901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u122 (R u121 Z2977 121) 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z950,Z4030,Z950,Z950⟩,Z1584,(R u112 Z2356 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u64 Z3268 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1130 7),Z4099,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1777,(R u57 Z2506 57)⟩,⟨⟨(R Z551 u140 140),Z3887,(R Z551 u140 140),(R Z551 u140 140)⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1941 70),Z2684⟩,⟨⟨Z735,Z3961,Z735,Z735⟩,Z1483,(R Z2195 u171 171),Z2811⟩⟩,⟨⟨⟨Z88,(R u57 Z3015 57),Z88,Z88⟩,⟨Z988,Z4047,Z988,Z988⟩,Z1630,Z2393⟩,⟨⟨Z424,Z3325,Z424,Z424⟩,⟨Z1193,Z4117,Z1193,Z1193⟩,(R Z1821 u164 164),Z2594⟩,⟨⟨Z579,Z3908,Z579,Z579⟩,Z1390,(R u71 Z1999 71),Z2703⟩,⟨⟨(R u65 Z824 65),Z3979,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1509,Z2232,Z2840⟩⟩,⟨⟨⟨Z189,(R u57 Z3111 57),Z189,Z189⟩,⟨(R Z1027 u5 5),Z4064,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1696,Z2419⟩,⟨⟨Z471,Z3390,Z471,Z471⟩,⟨(R u57 Z1229 57),Z4135,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1841,Z2647⟩,⟨⟨(R Z627 u69 69),Z3927,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1412,(R u112 Z2054 112),Z2758⟩,⟨⟨Z880,Z3995,Z880,Z880⟩,Z1530,(R u112 Z2260 112),(R u64 Z2861 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3204,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1086 70),Z4081,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1743,(R u112 Z2476 112)⟩,⟨⟨Z504,Z3546,Z504,Z504⟩,⟨(R u122 Z1315 122),Z4158,(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1884,Z2663⟩,⟨⟨(R u70 Z679 70),Z3945,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1434,(R (R Z2142 u58 58) u170 170),Z2787⟩,⟨⟨Z919,Z4013,Z919,Z919⟩,Z1564,Z2306,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u122 (R u121 Z2981 121) 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z967,Z4034,Z967,Z967⟩,(R u64 Z1591 64),Z2360⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u64 Z3275 64),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1146 71),Z4103,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1784,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z556,Z3895,Z556,Z556⟩,Z1378,(R u70 Z1949 70),Z2688⟩,⟨⟨Z771,Z3967,Z771,Z771⟩,Z1487,Z2205,Z2819⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u64 Z3059 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z995,Z4051,Z995,Z995⟩,(R Z1637 u128 128),Z2398⟩,⟨⟨Z434,Z3352,Z434,Z434⟩,⟨Z1200,Z4121,Z1200,Z1200⟩,(R Z1825 u164 164),(R Z2618 u179 179)⟩,⟨⟨Z599,Z3913,Z599,Z599⟩,Z1394,(R u71 Z2004 71),Z2729⟩,⟨⟨Z847,Z3983,Z847,Z847⟩,Z1513,Z2239,Z2845⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z3118 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1037,Z4068,Z1037,Z1037⟩,Z1707,Z2424⟩,⟨⟨Z477,Z3427,Z477,Z477⟩,⟨(R u57 Z1235 57),Z4139,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1847,Z2651⟩,⟨⟨Z633,Z3931,Z633,Z633⟩,Z1416,(R u57 Z2072 57),Z2762⟩,⟨⟨Z892,Z4001,Z892,Z892⟩,Z1535,(R u112 Z2266 112),Z2886⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u64 Z3220 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1095 70),Z4086,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1748,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨Z512,Z3613,Z512,Z512⟩,⟨(R Z1344 u155 155),Z4162,(R Z1344 u155 155),(R Z1344 u155 155)⟩,Z1892,Z2667⟩,⟨⟨(R u7 Z697 7),Z3949,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1454 u157 157),(R u122 Z2160 122),Z2792⟩,⟨⟨Z926,Z4017,Z926,Z926⟩,Z1569,(R Z2324 u105 105),(R u57 Z2919 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z3001 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z975 u148 148),Z4038,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1615,Z2365⟩,⟨⟨(R u1 Z370 1),(R u64 (R Z3288 u48 48) 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1153 71),Z4108,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1795,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z567,Z3899,Z567,Z567⟩,Z1382,(R u7 Z1965 7),Z2692⟩,⟨⟨(R u112 Z778 112),Z3971,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1493,(R (R Z2220 u105 105) u123 123),Z2824⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3076 u58 58) u188 188),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1000,Z4056,Z1000,Z1000⟩,(R u1 Z1644 1),(R u112 Z2410 112)⟩,⟨⟨Z450,Z3373,Z450,Z450⟩,⟨Z1210,Z4126,Z1210,Z1210⟩,Z1830,Z2630⟩,⟨⟨Z610,Z3917,Z610,Z610⟩,Z1404,Z2038,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z858,Z3987,Z858,Z858⟩,Z1519,Z2252,Z2850⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3158,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1045,Z4073,Z1045,Z1045⟩,Z1722,(R u112 Z2462 112)⟩,⟨⟨Z484,Z3470,Z484,Z484⟩,⟨(R (R Z1291 u58 58) u154 154),Z4150,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,Z1851,Z2655⟩,⟨⟨(R u70 Z664 70),Z3935,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1420,(R u57 Z2080 57),Z2770⟩,⟨⟨Z897,Z4005,Z897,Z897⟩,Z1547,Z2273,Z2892⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1102 70),Z4090,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1754,(R u57 Z2490 57)⟩,⟨⟨Z521,Z3696,Z521,Z521⟩,⟨(R Z1348 u155 155),Z4166,(R Z1348 u155 155),(R Z1348 u155 155)⟩,(R Z1902 u69 69),Z2676⟩,⟨⟨(R u71 Z720 71),Z3953,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1468,Z2170,Z2801⟩,⟨⟨Z933,Z4021,Z933,Z933⟩,Z1573,(R (R Z2328 u105 105) u125 125),(R u57 Z2926 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u122 (R u121 Z2974 121) 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z945,Z4027,Z945,Z945⟩,Z1581,Z2339⟩,⟨⟨(R u71 Z312 71),(R (R Z3263 u123 123) u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1124 7),Z4096,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1773,(R u57 Z2502 57)⟩,⟨⟨Z537,Z3854,Z537,Z537⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1935 70),Z2681⟩,⟨⟨(R u71 Z729 71),Z3958,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1480 u89 89) u125 125),(R Z2191 u171 171),Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z3012 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z983,Z4044,Z983,Z983⟩,Z1624,(R u112 Z2371 112)⟩,⟨⟨(R u65 Z405 65),Z3320,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1181,Z4113,Z1181,Z1181⟩,Z1801,Z2586⟩,⟨⟨Z576,Z3905,Z576,Z576⟩,Z1387,(R u71 Z1993 71),Z2697⟩,⟨⟨(R u1 Z795 1),Z3976,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1500,Z2226,Z2837⟩⟩,⟨⟨⟨Z164,(R (R Z3103 u123 123) u128 128),Z164,Z164⟩,⟨Z1013,Z4061,Z1013,Z1013⟩,(R (R Z1687 u105 105) u113 113),(R u112 Z2415 112)⟩,⟨⟨Z463,Z3384,Z463,Z463⟩,⟨(R u57 Z1223 57),Z4131,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1837,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z619,Z3922,Z619,Z619⟩,Z1409,(R u112 Z2048 112),Z2753⟩,⟨⟨Z873,Z3992,Z873,Z873⟩,Z1526,Z2257,Z2857⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u122 Z3201 122),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1057,Z4078,Z1057,Z1057⟩,Z1733,(R u112 Z2470 112)⟩,⟨⟨Z500,Z3501,Z500,Z500⟩,⟨(R u122 Z1310 122),Z4155,(R u122 Z1310 122),(R u122 Z1310 122)⟩,Z1880,Z2660⟩,⟨⟨(R u70 Z674 70),Z3942,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1425,(R (R Z2138 u58 58) u170 170),Z2783⟩,⟨⟨Z907,Z4010,Z907,Z907⟩,Z1561,(R Z2301 u173 173),Z2904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u122 (R u121 Z2978 121) 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z951,Z4031,Z951,Z951⟩,Z1585,(R u112 Z2357 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u64 Z3269 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1139 71),Z4100,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1778,Z2541⟩,⟨⟨(R Z552 u140 140),Z3888,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1375,(R u70 Z1944 70),Z2685⟩,⟨⟨Z739,Z3962,Z739,Z739⟩,Z1484,(R Z2196 u171 171),Z2815⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3052,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z990,Z4048,Z990,Z990⟩,Z1634,Z2394⟩,⟨⟨Z425,Z3327,Z425,Z425⟩,⟨Z1194,Z4118,Z1194,Z1194⟩,(R Z1822 u164 164),Z2604⟩,⟨⟨Z580,Z3909,Z580,Z580⟩,Z1391,(R u71 Z2000 71),Z2704⟩,⟨⟨(R u65 Z830 65),Z3980,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1510,Z2233,Z2841⟩⟩,⟨⟨⟨Z190,(R u57 Z3112 57),Z190,Z190⟩,⟨Z1032,Z4065,Z1032,Z1032⟩,Z1701,Z2420⟩,⟨⟨Z472,Z3422,Z472,Z472⟩,⟨(R u57 Z1231 57),Z4136,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1842,Z2648⟩,⟨⟨(R Z628 u69 69),Z3928,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1413,Z2060,Z2759⟩,⟨⟨Z882,Z3996,Z882,Z882⟩,Z1532,(R u112 Z2261 112),Z2862⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3208 u125 125) u128 128),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1089 70),Z4083,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1744,(R u112 Z2479 112)⟩,⟨⟨Z506,Z3548,Z506,Z506⟩,⟨(R Z1316 u89 89),Z4159,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1886,Z2664⟩,⟨⟨Z682,Z3946,Z682,Z682⟩,(R Z1450 u157 157),(R (R Z2143 u58 58) u170 170),Z2788⟩,⟨⟨Z921,Z4014,Z921,Z921⟩,Z1565,Z2311,(R Z2909 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u122 (R u121 Z2982 121) 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z972 u148 148),Z4035,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u64 Z1607 64),Z2361⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u64 Z3277 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1148 71),Z4104,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1786,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z559,Z3896,Z559,Z559⟩,Z1379,(R u70 Z1950 70),Z2689⟩,⟨⟨(R u112 Z772 112),Z3968,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1488,Z2214,Z2820⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u64 Z3069 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z996,Z4052,Z996,Z996⟩,(R Z1638 u128 128),Z2399⟩,⟨⟨Z437,Z3353,Z437,Z437⟩,⟨Z1202,Z4122,Z1202,Z1202⟩,Z1826,(R Z2619 u179 179)⟩,⟨⟨(R Z602 u5 5),Z3914,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1395,Z2005,Z2730⟩,⟨⟨Z849,Z3984,Z849,Z849⟩,Z1516,Z2243,Z2846⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u57 Z3122 57),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1039,Z4070,Z1039,Z1039⟩,Z1710,Z2425⟩,⟨⟨Z478,Z3441,Z478,Z478⟩,⟨Z1269,Z4147,Z1269,Z1269⟩,Z1848,Z2652⟩,⟨⟨(R u6 Z650 6),Z3932,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1417,(R u57 Z2074 57),Z2764⟩,⟨⟨Z894,Z4002,Z894,Z894⟩,Z1538,(R u112 Z2267 112),Z2888⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u64 Z3221 64),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1097 70),Z4087,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1749,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z513,Z3645,Z513,Z513⟩,⟨(R Z1345 u155 155),Z4163,(R Z1345 u155 155),(R Z1345 u155 155)⟩,Z1895,Z2668⟩,⟨⟨(R u7 Z704 7),Z3950,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1456,Z2161,Z2793⟩,⟨⟨Z928,Z4018,Z928,Z928⟩,Z1570,(R (R Z2325 u105 105) u125 125),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z3002 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z976 u148 148),Z4039,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1616,(R u112 Z2366 112)⟩,⟨⟨(R u1 Z376 1),(R u64 (R Z3290 u48 48) 64),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1155 71),Z4109,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1796,(R u122 Z2578 122)⟩,⟨⟨Z570,Z3900,Z570,Z570⟩,Z1383,(R u7 Z1971 7),Z2693⟩,⟨⟨(R u112 Z781 112),Z3972,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1494,(R Z2221 u123 123),Z2833⟩⟩,⟨⟨⟨Z141,(R u122 Z3092 122),Z141,Z141⟩,⟨Z1001,Z4057,Z1001,Z1001⟩,(R u1 Z1656 1),(R u112 Z2411 112)⟩,⟨⟨Z451,Z3375,Z451,Z451⟩,⟨Z1212,Z4127,Z1212,Z1212⟩,Z1831,Z2639⟩,⟨⟨Z612,Z3918,Z612,Z612⟩,Z1405,(R u112 Z2039 112),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z860,Z3988,Z860,Z860⟩,Z1520,Z2253,Z2853⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u64 Z3172 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1048,Z4074,Z1048,Z1048⟩,Z1724,(R u112 Z2463 112)⟩,⟨⟨Z490,Z3472,Z490,Z490⟩,⟨(R (R Z1292 u58 58) u154 154),Z4151,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,Z1860,Z2656⟩,⟨⟨(R u70 Z667 70),Z3936,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1421,(R u57 Z2081 57),Z2771⟩,⟨⟨Z898,Z4006,Z898,Z898⟩,Z1549,Z2276,Z2895⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1103 70),Z4091,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1760,(R u57 Z2493 57)⟩,⟨⟨Z522,Z3749,Z522,Z522⟩,⟨Z1353,Z4167,Z1353,Z1353⟩,(R Z1903 u69 69),Z2677⟩,⟨⟨(R u71 Z721 71),Z3954,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1476 u89 89) u125 125),Z2172,Z2802⟩,⟨⟨Z935,Z4022,Z935,Z935⟩,Z1575,Z2329,(R u57 Z2927 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477971 ok2477971)
