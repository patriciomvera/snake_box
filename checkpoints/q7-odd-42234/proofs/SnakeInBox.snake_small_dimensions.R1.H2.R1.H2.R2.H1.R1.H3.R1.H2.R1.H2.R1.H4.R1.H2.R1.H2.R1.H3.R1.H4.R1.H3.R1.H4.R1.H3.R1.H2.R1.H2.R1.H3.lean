import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s1095404 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 100066832859176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12617973908) (lf 53332287234073) (lf 141304359002361)) (node (node (lf 1712273) (lf 139651399532616) (lf 1712273) (lf 1712273)) (lf 16980123837) (lf 9371954918371161129118) (lf 3359031)) (node (lf 12684861589) (lf 55531042054213) (lf 136905372803241) (lf 3457393)) (node (lf 89464347790445215167578120) (lf 15906480325) (lf 991317) (lf 12483354682))) (node (node (node (lf 1122437) (lf 105565330604086) (lf 1122437) (lf 1122437)) (lf 104465886920854) (lf 1558296054712582170) (lf 9482770506746634698944)) (node (node (lf 1237015) (lf 131955757547606) (lf 1237015) (lf 1237015)) (lf 96114251527134608856825886) (lf 123710025179345) (lf 3547567)) (node (lf 14966841503) (lf 98530627489893313900199942) (lf 68727060930637) (lf 3408255)) (node (lf 837765199746654370) (lf 62127843418185) (lf 2089213) (lf 16644104312))) (node (node (node (lf 6198790635083801870468) (lf 117660227125306) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 106115288719513) (lf 139103322218715) (lf 3195149)) (node (node (lf 7896026205551422750854) (lf 136354475212896) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 96718788228421268288241696) (lf 130307497435301) (lf 3359063)) (node (lf 2617548835) (lf 128107132035269) (lf 69826572574827) (lf 12483338298)) (node (lf 4228259887) (lf 1761367) (lf 17249050813) (lf 14362484822))) (node (node (node (lf 1695889) (lf 12885737536) (lf 1695889) (lf 1695889)) (lf 33539064422427) (lf 69825364451415) (lf 3490073)) (node (node (lf 50031738724379) (lf 138554169589866) (lf 50031738724379) (lf 50031738724379)) (lf 9445602264933595545776) (lf 62129454243913) (lf 3539297)) (node (lf 56627600613411) (lf 120410416439491) (lf 62129722695729) (lf 1089638)) (node (lf 35737416605737) (lf 48934106603593) (lf 70927023841345) (lf 92369177608216)))) (node (node (node (node (lf 1204359) (lf 11274977320) (lf 1204359) (lf 1204359)) (lf 1499191) (lf 123709622509721) (lf 141304358969537)) (node (node (lf 10134659219) (lf 15301640276) (lf 10134659219) (lf 10134659219)) (lf 1564735) (lf 53332689952801) (lf 3506487)) (node (lf 2214846491) (lf 125907840344261) (lf 1925227) (lf 3252619)) (node (lf 128104447402149) (lf 5302214727) (lf 1675407239156629588) (lf 1106004))) (node (node (node (lf 73735) (lf 119858981978166) (lf 73735) (lf 73735)) (lf 66524816023607) (lf 14967070875) (lf 3195139)) (node (node (lf 30238650343447) (lf 123159932829786) (lf 30238650343447) (lf 30238650343447)) (lf 140200686117047) (lf 141302345474265) (lf 3211591)) (node (lf 35736342732825) (lf 963883583311200390) (lf 139104127639781) (lf 3539327)) (node (lf 3288703013) (lf 101553901350691461298487312) (lf 2089195) (lf 10201735192))) (node (node (node (lf 1286289) (lf 12483084346) (lf 1286289) (lf 1286289)) (lf 12953526441) (lf 1135030266232520908) (lf 3326221)) (node (node (lf 48930482233367) (lf 128658162139236) (lf 48930482233367) (lf 48930482233367)) (lf 106115691421881) (lf 129757741613220) (lf 3490135)) (node (lf 11476967587) (lf 8560226109437932765320) (lf 69826438324327) (lf 13422862408)) (node (lf 11879702695) (lf 1540279456911376406) (lf 1720445434923434078) (lf 15301640209))) (node (node (node (lf 1433759) (lf 138551351017536) (lf 1433759) (lf 1433759)) (lf 1414164371814563866) (lf 69825364418591) (lf 3391779)) (node (node (lf 837756402579759250) (lf 139654083887216) (lf 837756402579759250) (lf 837756402579759250)) (lf 1597507) (lf 57731273269289) (lf 3424615)) (node (lf 56628003266595) (lf 1053955576194228418) (lf 111225898279995991998988336) (lf 16643981317)) (node (lf 91882494649641645491191824) (lf 66526963769431) (lf 70927023743073) (lf 109961363914776)))) (node (node (node (node (lf 1597587) (lf 125355600674856) (lf 1597587) (lf 1597587)) (lf 1396146674501730326) (lf 136904298930377) (lf 141304224686305)) (node (node (lf 1220629) (lf 16643981396) (lf 1220629) (lf 1220629)) (lf 69823350956091) (lf 70925010214945) (lf 3309885)) (node (lf 10805829787) (lf 1630279) (lf 1630363545428901930) (lf 3473785)) (node (lf 8560118009301034123428) (lf 13893198023) (lf 141303956185273) (lf 15033491552))) (node (node (node (lf 1122439) (lf 128655075131446) (lf 1122439) (lf 1122439)) (lf 66524816023593) (lf 53332555817037) (lf 3416479)) (node (node (lf 47830836371475) (lf 131956025983066) (lf 47830836371475) (lf 47830836371475)) (lf 9371810785588751548574) (lf 9445746397716005126304) (lf 3457353)) (node (lf 87045020344130017658339344) (lf 99135754527527676485877828) (lf 132507057823917) (lf 1187973)) (node (lf 11611234469) (lf 8265082710607389065360) (lf 1925307) (lf 12215001142))) (node (node (node (lf 1417349) (lf 138550948364346) (lf 1417349) (lf 1417349)) (lf 16711622825) (lf 1135030266232406172) (lf 3326223)) (node (node (lf 84628054252200188107210760) (lf 139653278580836) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115691389089) (lf 1612349146718330918) (lf 3490139)) (node (lf 15369281699) (lf 1663051) (lf 140203907735759) (lf 14362386518)) (node (lf 12819226795) (lf 122609976533143) (lf 1720444884026638398) (lf 15704662122))) (node (node (node (lf 1187857) (lf 119860189937736) (lf 1187857) (lf 1187857)) (lf 68723839311931) (lf 123710025195679) (lf 3375401)) (node (lf 4093911069) (lf 1450199766641705027) (lf 66527500509225) (lf 3391851)) (node (lf 100617059377319) (lf 5436448837) (lf 9445818464107210014928) (lf 17046683653)) (node (lf 7084346957107568115856) (lf 66526426882073) (lf 70926889590849) (lf 123155503644696)))) (node (node (node (node (lf 73733) (lf 136350717116456) (lf 73733) (lf 73733)) (lf 104465954168998) (lf 1117015867454455960) (lf 141303956250817)) (node (node (lf 10268876947) (lf 123159664394326) (lf 10268876947) (lf 10268876947)) (lf 69823216705591) (lf 106390194929471083827036192) (lf 3440961)) (node (lf 12819095707) (lf 56630687899719) (lf 62129722712165) (lf 3391869)) (node (lf 1400875) (lf 1712209) (lf 140754200363192) (lf 15704580202))) (node (node (node (lf 1122313) (lf 139650191573046) (lf 1122313) (lf 1122313)) (lf 12416639145) (lf 51133398294557) (lf 3547567)) (node (node (lf 118209782161559) (lf 125359358771296) (lf 118209782161559) (lf 118209782161559)) (lf 35738356162593) (lf 13134568226422339960868) (lf 3375445)) (node (lf 7084274890716363292816) (lf 99135754527527676485861384) (lf 139104127590573) (lf 11275378728)) (node (lf 15906218149) (lf 6241820741) (lf 8389500989) (lf 13422960712))) (node (node (node (lf 918828892453732484) (lf 117660629778496) (lf 918828892453732484) (lf 918828892453732484)) (lf 136901614182553) (lf 53332690034719) (lf 3375385)) (node (node (lf 119307280490633) (lf 16912449638) (lf 119307280490633) (lf 119307280490633)) (lf 141300197728441) (lf 62129454243941) (lf 3440993)) (node (lf 8412490009117514285188) (lf 113813212455107) (lf 1974385) (lf 15033475168)) (node (lf 1450033) (lf 999917878962077846) (lf 2105473) (lf 16644186232))) (node (node (node (lf 663569) (lf 128656283091016) (lf 663569) (lf 663569)) (lf 12685107357) (lf 122610245099727) (lf 3506473)) (node (lf 12684861595) (lf 111063963566275) (lf 136904835899593) (lf 3285391)) (node (lf 819750800901554310) (lf 15906480331) (lf 9445818464106941382832) (lf 10201653272)) (node (lf 12685090965) (lf 66526426865737) (lf 70926621089889) (lf 131951596797976))))) (node (node (node (node (node (lf 1204357) (lf 102265856147496) (lf 1204357) (lf 1204357)) (lf 12349374612) (lf 66526963769369) (lf 141304359002305)) (node (node (lf 1204243) (lf 14362001492) (lf 1204243) (lf 1204243)) (lf 16980091053) (lf 9371954918370892693662) (lf 3408183)) (node (lf 14832345237) (lf 97926681115943859833552900) (lf 136904835670185) (lf 3482023)) (node (lf 89464347826474012186542088) (lf 8707854109071898132676) (lf 1024101) (lf 12886007872))) (node (node (node (lf 1220741) (lf 109963377180726) (lf 1220741) (lf 1220741)) (lf 1515577) (lf 1558297154224209946) (lf 9482770504547611443392)) (node (node (lf 17044108140563) (lf 136353804124246) (lf 17044108140563) (lf 17044108140563)) (lf 106115691405495) (lf 123710025179297) (lf 3391811)) (node (lf 1318945) (lf 118211393167559) (lf 68727060930605) (lf 3441023)) (node (lf 1053944579064430763) (lf 62128917192781) (lf 2072811) (lf 16912449543))) (node (node (node (lf 7379382255801213173892) (lf 119859250413626) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 136902151184567) (lf 123709890977949) (lf 3244301)) (node (node (lf 1253401) (lf 138553498501216) (lf 1253401) (lf 1253401)) (lf 96718788228421268288176160) (lf 129757943210180) (lf 3408215)) (node (lf 2886000675) (lf 128107668906181) (lf 69826572574823) (lf 12885426181)) (node (lf 3154468903) (lf 52232775720983) (lf 141304224653501) (lf 14630920282))) (node (node (node (lf 1302663) (lf 128655746220096) (lf 1302663) (lf 1302663)) (lf 11584834534455803985946) (lf 69825364451407) (lf 3522841)) (node (node (lf 50031738740763) (lf 139653681234026) (lf 50031738740763) (lf 50031738740763)) (lf 9445602264933595545760) (lf 62129454243881) (lf 3375461)) (node (lf 30239724216359) (lf 129206509461699) (lf 62129454063665) (lf 15704563818)) (node (lf 62125695672361) (lf 66526426882133) (lf 70927023808625) (lf 100065759117336)))) (node (node (node (node (lf 1335431) (lf 117659019165736) (lf 1335431) (lf 1335431)) (lf 31339772698647) (lf 136903762043081) (lf 141304224751857)) (node (node (lf 10403094675) (lf 835668) (lf 10403094675) (lf 10403094675)) (lf 35738356244535) (lf 70925010329633) (lf 3522871)) (node (lf 2214846487) (lf 918844288368394372) (lf 59930564976683) (lf 3375481)) (node (lf 128104447402121) (lf 7449731147) (lf 2039929) (lf 14362001415))) (node (node (node (lf 188423) (lf 123157516910646) (lf 188423) (lf 188423)) (lf 31339772715033) (lf 999920078253801626) (lf 3219847)) (node (node (lf 47830836387863) (lf 125358956118106) (lf 47830836387863) (lf 47830836387863)) (lf 140200551866551) (lf 123709890961569) (lf 3375433)) (node (lf 53328528777241) (lf 1646665) (lf 130307900350669) (lf 1105925)) (node (lf 7315267629) (lf 132506252353743) (lf 2089179) (lf 11274616849))) (node (node (node (lf 1417361) (lf 128655343566906) (lf 1417361) (lf 1417361)) (lf 12953526425) (lf 1008927827197264028) (lf 3162383)) (node (node (lf 48932092846103) (lf 131956697071716) (lf 48932092846103) (lf 48932092846103)) (lf 106115691421857) (lf 1062977070777794724) (lf 3539287)) (node (lf 93469629776035) (lf 8560262138234951729288) (lf 61030076833871) (lf 688133)) (node (lf 12819243183) (lf 12617996333166656798742) (lf 1720445434923434046) (lf 15302008932))) (node (node (node (lf 1695903) (lf 139650862661696) (lf 1695903) (lf 1695903)) (lf 1548349) (lf 123710025195735) (lf 3178789)) (node (node (lf 1286173) (lf 138555109113976) (lf 1286173) (lf 1286173)) (lf 4765294659) (lf 57731139051561) (lf 3457383)) (node (lf 56628540137507) (lf 1053962173398221003) (lf 111225898279995991730552880) (lf 16644087928)) (node (lf 106114751783081) (lf 53332287348761) (lf 70927023743041) (lf 10201235480)))) (node (node (node (node (lf 1597603) (lf 11275124776) (lf 1597603) (lf 1597603)) (lf 11437260579666835849238) (lf 136904298930329) (lf 141304224686273)) (node (node (lf 46730922074131) (lf 16912449620) (lf 46730922074131) (lf 46730922074131)) (lf 35738356211743) (lf 106390194929471084095537232) (lf 3277119)) (node (lf 12819112095) (lf 43435608825923) (lf 15906726091) (lf 3506553)) (node (lf 8560118005452542083208) (lf 14966972619) (lf 141303956054201) (lf 15301640199))) (node (node (node (lf 1237127) (lf 131953610063926) (lf 1237127) (lf 1237127)) (lf 66524816023577) (lf 68725987057755) (lf 3449251)) (node (node (lf 47832446984211) (lf 136354072559706) (lf 47832446984211) (lf 47832446984211)) (lf 9371810785588751483038) (lf 9445746397715736690848) (lf 3490121)) (node (lf 87046200935750735069642768) (lf 99135164195684672269221896) (lf 139104396091597) (lf 10200743941)) (node (lf 11879686309) (lf 8855378520966094717072) (lf 1794235) (lf 12483436602))) (node (node (node (lf 1417373) (lf 139650460008506) (lf 1417373) (lf 1417373)) (lf 16711622809) (lf 1826911) (lf 3391763)) (node (node (lf 84628054252200188107194376) (lf 15704342630) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 141300197744825) (lf 1612345848116068390) (lf 3318163)) (node (lf 11611218085) (lf 58829979623499) (lf 1144046262788374734) (lf 14630469637)) (node (lf 12819226791) (lf 122060287959238) (lf 17249067199) (lf 16107044881))) (node (node (node (lf 139273) (lf 123158724870216) (lf 139273) (lf 139273)) (lf 11658900736126696652828) (lf 123710025162959) (lf 3408169)) (node (lf 6241394717) (lf 13356277955) (lf 136905372803301) (lf 3441003)) (node (lf 100617059360931) (lf 7315497029) (lf 9445818464107210014896) (lf 17046741118)) (node (lf 8855234388183685070992) (lf 53332287332425) (lf 70926889525345) (lf 125354526933016)))) (node (node (node (node (lf 172037) (lf 138549740404776) (lf 172037) (lf 172037)) (lf 104465954168982) (lf 51133398212635) (lf 141303956119745)) (node (node (lf 10537312403) (lf 125358687682646) (lf 10537312403) (lf 10537312403)) (lf 69823216705583) (lf 106390194929469984315408416) (lf 3473729)) (node (lf 14966579355) (lf 56630151012419) (lf 68727060930667) (lf 3416479)) (node (lf 58827831877675) (lf 53331750412361) (lf 140754200232120) (lf 16107044871))) (node (node (node (lf 40134926082057) (lf 105565599039546) (lf 40134926082057) (lf 40134926082057)) (lf 12416639129) (lf 53332555767885) (lf 3383707)) (node (node (lf 118209782145171) (lf 15033221216) (lf 118209782145171) (lf 118209782145171)) (lf 70922862567473) (lf 130307766132933) (lf 3391829)) (node (lf 8264866511433774596240) (lf 128106595147973) (lf 9298240007368015970476) (lf 12214255621)) (node (lf 15906349229) (lf 6241820693) (lf 14020102025498287898684) (lf 688145))) (node (node (node (lf 9961593105864873607174) (lf 119859653066816) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 9150449853405433495704) (lf 53332690001999) (lf 3408153)) (node (node (lf 119309428007061) (lf 17046683750) (lf 119309428007061) (lf 119309428007061)) (lf 141300197728433) (lf 57731273498697) (lf 3473761)) (node (lf 1368103) (lf 120410416455883) (lf 62129856946257) (lf 15301640197)) (node (lf 35737416622121) (lf 122060220711062) (lf 70927023841401) (lf 16912449553))) (node (node (node (lf 1187977) (lf 131954818023496) (lf 1187977) (lf 1187977)) (lf 16980091067) (lf 140202699612375) (lf 3522857)) (node (lf 10805813397) (lf 1613893) (lf 136904835899561) (lf 3375473)) (node (lf 1384489) (lf 14027432133) (lf 9445818463007429755056) (lf 11274616839)) (node (lf 12416491669) (lf 48933972287513) (lf 70926621089857) (lf 136349643374616))))) (node (node (node (node (node (lf 1335429) (lf 105564391079976) (lf 1335429) (lf 1335429)) (lf 12617810068) (lf 66526426767385) (lf 141304358969585)) (node (node (lf 1543675923) (lf 14630469716) (lf 1543675923) (lf 1543675923)) (lf 16980091037) (lf 9371950412022486253726) (lf 3424567)) (node (lf 14832607389) (lf 125907571876035) (lf 1080992018976014504) (lf 3506545)) (node (lf 89464347826477860678582280) (lf 5436465227) (lf 1024085) (lf 13422878792))) (node (node (node (lf 1351813) (lf 12214501430) (lf 1351813) (lf 1351813)) (lf 35737953558569) (lf 14967087323) (lf 3162371)) (node (node (lf 30238247673875) (lf 138552827412566) (lf 30238247673875) (lf 30238247673875)) (lf 106115691372719) (lf 141302345490641) (lf 3260741)) (node (lf 35736342749209) (lf 118211393151171) (lf 110016824881924623227781164) (lf 3473791)) (node (lf 1417261) (lf 62128917192777) (lf 2072795) (lf 16912539772))) (node (node (node (lf 7379454313395251101828) (lf 123157785346106) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 136901614297257) (lf 139103322218701) (lf 3260685)) (node (node (lf 13745439023113) (lf 139653010145376) (lf 13745439023113) (lf 13745439023113)) (lf 96718788228421268019740704) (lf 129757943210148) (lf 3424599)) (node (lf 1306066984232058915) (lf 119310502109321) (lf 62129856897103) (lf 12885991488)) (node (lf 91277957943850287122169894) (lf 1540282755513507910) (lf 1153060608667254972) (lf 15033171985))) (node (node (node (lf 1433735) (lf 131954281152576) (lf 1433735) (lf 1433735)) (lf 1414164371881812010) (lf 69825364451359) (lf 3211553)) (node (node (lf 50031738707987) (lf 136355548954736) (lf 50031738707987) (lf 50031738707987)) (lf 9445602264933327044768) (lf 66527500755017) (lf 3359079)) (node (lf 56628003282983) (lf 129207314768067) (lf 111225898279995991999184976) (lf 16107044869)) (node (lf 62126769446957) (lf 48934106603545) (lf 70927023808609) (lf 102264782405656)))) (node (node (node (node (lf 1597575) (lf 119858042454056) (lf 1597575) (lf 1597575)) (lf 1396149973103861798) (lf 119311441666201) (lf 141304224751841)) (node (node (lf 10403111059) (lf 15704342612) (lf 10403111059) (lf 10403111059)) (lf 35738356244527) (lf 53332555800657) (lf 3391803)) (node (lf 4228128799) (lf 1026930679425286276) (lf 1630363545496281162) (lf 3424633)) (node (lf 128104984289445) (lf 14966989007) (lf 13872528070709319761976) (lf 14362402902))) (node (node (node (lf 319495) (lf 125356540198966) (lf 319495) (lf 319495)) (lf 66524279136297) (lf 1810525) (lf 3227907)) (node (node (lf 47832447000599) (lf 14630568026) (lf 47832447000599) (lf 47832447000599)) (lf 7084410014100092207262) (lf 9445746397716005191888) (lf 3408201)) (node (lf 53330676293661) (lf 44535120453641) (lf 130307900350637) (lf 1187845)) (node (lf 4094009381) (lf 132506252353741) (lf 2089147) (lf 11275477032))) (node (node (node (lf 1679505) (lf 131953878499386) (lf 1679505) (lf 1679505)) (lf 16711688377) (lf 1135030266232520860) (lf 3211535)) (node (node (lf 84628054252200188107210772) (lf 136354743648356) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 141300197744829) (lf 61029808136231) (lf 3391835)) (node (lf 1351717) (lf 8560262142083443769480) (lf 61030076833839) (lf 1089620)) (node (lf 16040468655) (lf 122610110881943) (lf 1720445434923302974) (lf 835601))) (node (node (node (lf 1695919) (lf 13422461000) (lf 1695919) (lf 1695919)) (lf 35738222026797) (lf 123710025195727) (lf 3195173)) (node (node (lf 2214830107) (lf 139654620758136) (lf 2214830107) (lf 2214830107)) (lf 5033730115) (lf 66528037642281) (lf 3506535)) (node (lf 56628540203047) (lf 5436448843) (lf 111225898279994892218925104) (lf 16912449541)) (node (lf 132504104607917) (lf 66526426882121) (lf 70927023611969) (lf 117657945423896)))) (node (node (node (node (lf 873787397950718084) (lf 128654135607336) (lf 873787397950718084) (lf 873787397950718084)) (lf 105015777091735) (lf 136903761928345) (lf 141304224555201)) (node (node (lf 46731190542357) (lf 17046683732) (lf 46731190542357) (lf 46731190542357)) (lf 69823350956087) (lf 106390194929471084095537184) (lf 3350935)) (node (lf 14966595743) (lf 56629748359235) (lf 1071986469458493610) (lf 3187075)) (node (lf 8560118009301034123400) (lf 14966972615) (lf 136904835801273) (lf 15301927012))) (node (node (node (lf 1368199) (lf 136351656640566) (lf 1368199) (lf 1368199)) (lf 66524279021593) (lf 53332555816989) (lf 3482023)) (node (node (lf 47832447049751) (lf 138553095848026) (lf 47832447049751) (lf 47832447049751)) (lf 9371806279240076607646) (lf 9445746396616225063072) (lf 3211601)) (node (lf 123708011454621) (lf 99135754527523827993837576) (lf 139104396091565) (lf 10201636888)) (node (lf 12685025453) (lf 8855446076609906966672) (lf 1144052859522465978) (lf 12886089792))) (node (node (node (lf 1679517) (lf 109964048269376) (lf 1679517) (lf 1679517)) (lf 136902151184553) (lf 53332690034775) (lf 3424531)) (node (node (lf 119307280507029) (lf 16107044966) (lf 119307280507029) (lf 119307280507029)) (lf 141300197744817) (lf 13208364209916567142438) (lf 3375457)) (node (lf 15369314469) (lf 58829979639883) (lf 1144046262788374702) (lf 14630821978)) (node (lf 16040583343) (lf 122060287959190) (lf 141304358756543) (lf 16107315312))) (node (node (node (lf 270353) (lf 125357748158536) (lf 270353) (lf 270353)) (lf 12953559227) (lf 140202833862871) (lf 3424553)) (node (lf 10805813403) (lf 13624713411) (lf 132506789388489) (lf 3457387)) (node (lf 783718705347707014) (lf 13758980293) (lf 8892402629997261095088) (lf 1187847)) (node (lf 8855301943827497320592) (lf 66526963769429) (lf 70926889525313) (lf 10201382936)))) (node (node (node (node (lf 303109) (lf 139649252048936) (lf 303109) (lf 303109)) (lf 101167352037526) (lf 1558297154291458122) (lf 9482770506747171700928)) (node (node (lf 10537345173) (lf 14362132566) (lf 10537345173) (lf 10537345173)) (lf 69823216705567) (lf 123710025212121) (lf 3506497)) (node (lf 12819095703) (lf 56630687883331) (lf 62129722712141) (lf 3359103)) (node (lf 58827831894059) (lf 62128917192783) (lf 136904768684216) (lf 16107233392))) (node (node (node (lf 79790579942186610048679940) (lf 109963645616186) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16711622839) (lf 68725987057749) (lf 3227913)) (node (node (lf 118209782210711) (lf 128657893703776) (lf 118209782210711) (lf 118209782210711)) (lf 70922862469153) (lf 130307766132901) (lf 3424597)) (node (lf 8265006124671624773776) (lf 128106595147913) (lf 1957999) (lf 12214902838)) (node (lf 8707709976289488486564) (lf 5704818709) (lf 17249050861) (lf 1187924))) (node (node (node (lf 1302673) (lf 123158187999296) (lf 1302673) (lf 1302673)) (lf 1531963) (lf 69825498701911) (lf 3424537)) (node (node (lf 7969822190145161576584) (lf 131957099724906) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 141300197728417) (lf 57731273498665) (lf 3490145)) (node (lf 25841275035683) (lf 120410282221763) (lf 70926084202577) (lf 15301910628)) (node (lf 62125695688745) (lf 1777753) (lf 70927023841393) (lf 16912621692))) (node (node (node (lf 1319057) (lf 136352864600136) (lf 1319057) (lf 1319057)) (lf 12953559213) (lf 122610245099679) (lf 3522863)) (node (lf 12684894365) (lf 46734143692867) (lf 128108474212521) (lf 3408241)) (node (lf 26940786663433) (lf 15906513101) (lf 1024121) (lf 11275395112)) (node (lf 12684927125) (lf 66526426865689) (lf 70926620958785) (lf 138548666662936))))) (node (node (node (node (node (lf 1597573) (lf 109962437656616) (lf 1597573) (lf 1597573)) (lf 103366442385556) (lf 136904298930391) (lf 141304358969569)) (node (node (lf 1234000593027235859) (lf 15033172052) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 9298023808194401632412) (lf 1843297) (lf 3473719)) (node (lf 8117414157133615939732) (lf 125907840311491) (lf 1117024664621220008) (lf 3277173)) (node (lf 89464347826477860678565896) (lf 5436465223) (lf 827477) (lf 688135))) (node (node (node (lf 1613957) (lf 117659958689846) (lf 1613957) (lf 1613957)) (lf 35737953558553) (lf 14967070923) (lf 3187075)) (node (node (lf 47830433718291) (lf 139652339056726) (lf 47830433718291) (lf 47830433718291)) (lf 106115691372703) (lf 141302345490593) (lf 3342661)) (node (lf 53330676293663) (lf 927851487757353094) (lf 132507057873125) (lf 3506559)) (node (lf 3288703019) (lf 101553310987325458780586000) (lf 2072763) (lf 17046757502))) (node (node (node (lf 9887797121271134814212) (lf 125356808634426) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 136901614297241) (lf 139103322218653) (lf 3293453)) (node (node (lf 31338296188951) (lf 15301656676) (lf 31338296188951) (lf 31338296188951)) (lf 96718788228420168508112928) (lf 127558718357668) (lf 3473751)) (node (lf 11208532131) (lf 7969930299079227113608) (lf 62129856897071) (lf 13422362629)) (node (lf 11879702699) (lf 1540282755513507862) (lf 2089087) (lf 15033573472))) (node (node (node (lf 1695879) (lf 136352327729216) (lf 1695879) (lf 1695879)) (lf 1414164371881811994) (lf 69825364418639) (lf 3277089)) (node (node (lf 120407194837147) (lf 138554572243056) (lf 120407194837147) (lf 120407194837147)) (lf 9445602263833815416992) (lf 66527500754985) (lf 3408231)) (node (lf 56628540153895) (lf 981897982156300482) (lf 111225898279995991999184944) (lf 16107217008)) (node (lf 62126769446953) (lf 53332287348809) (lf 70927023808577) (lf 105563317338136)))) (node (node (node (node (lf 1335443) (lf 123156577386536) (lf 1335443) (lf 1335443)) (lf 1396149973103861782) (lf 136903762043033) (lf 141304224751809)) (node (node (lf 84672462880915) (lf 16107044948) (lf 84672462880915) (lf 84672462880915)) (lf 35738356244511) (lf 53332287299617) (lf 3440955)) (node (lf 4228112407) (lf 1026932878649892996) (lf 1630363545496281130) (lf 3449251)) (node (lf 6789194545579406164104) (lf 16040730831) (lf 141303956185305) (lf 14630838362))) (node (node (node (lf 581639) (lf 12214648886) (lf 581639) (lf 581639)) (lf 35737953443865) (lf 53332555817045) (lf 3350935)) (node (node (lf 30238650327059) (lf 128657491050586) (lf 30238650327059) (lf 30238650327059)) (lf 9371810785588751548590) (lf 8302034753247350751392) (lf 3424585)) (node (lf 53330676293657) (lf 48933703852041) (lf 139104396091621) (lf 1089553)) (node (lf 7315365933) (lf 132506252353737) (lf 1925339) (lf 12214255633))) (node (node (node (lf 1286277) (lf 136351925076026) (lf 1286277) (lf 1286277)) (lf 12416524441) (lf 1135028616763637916) (lf 3260687)) (node (node (lf 84628054252196339615170568) (lf 138553766936676) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106115691389105) (lf 1612349146718330950) (lf 3440987)) (node (lf 10773348923200854310916) (lf 8560262142083443753096) (lf 69826438291535) (lf 14362001413)) (node (lf 11745452199) (lf 119311441649815) (lf 14093889002892771967038) (lf 1187942))) (node (node (node (lf 927837191354318982) (lf 117661166649416) (lf 927837191354318982) (lf 927837191354318982)) (lf 35738222026781) (lf 140202833862875) (lf 3227941)) (node (node (lf 4093878299) (lf 139654889193596) (lf 4093878299) (lf 4093878299)) (lf 5033746499) (lf 62129453998121) (lf 3539303)) (node (lf 100616656707747) (lf 6241755211) (lf 132507057856689) (lf 16912523388)) (node (lf 132504104607913) (lf 48934106505241) (lf 70926889590881) (lf 119856968712216)))) (node (node (node (node (lf 1089541) (lf 131952670539816) (lf 1089541) (lf 1089541)) (lf 105015642742935) (lf 1008925627905540248) (lf 141303956250849)) (node (node (lf 10182728842672787832836) (lf 119861129461846) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 69823350956063) (lf 106390194929471084095471648) (lf 3375425)) (node (lf 10671579287) (lf 56630151028807) (lf 1941613) (lf 3219847)) (node (lf 8560118009301034107016) (lf 8781650092566125297862) (lf 140754200363224) (lf 1106022))) (node (node (node (lf 1630343) (lf 138550679928886) (lf 1630343) (lf 1630343)) (lf 12953526455) (lf 68725718605909) (lf 3514795)) (node (node (lf 100615985504407) (lf 139652607492186) (lf 100615985504407) (lf 100615985504407)) (lf 1581121) (lf 1876069) (lf 3342673)) (node (lf 123708011454617) (lf 99135754527527676485877768) (lf 139104127590605) (lf 11274616837)) (node (lf 12684992677) (lf 8855446076609906933904) (lf 2072701) (lf 13422362641))) (node (node (node (lf 1679533) (lf 12885590080) (lf 1679533) (lf 1679533)) (lf 136902151184537) (lf 69825498701915) (lf 3178773)) (node (node (lf 119307817394325) (lf 16643981414) (lf 119307817394325) (lf 119307817394325)) (lf 141300197744801) (lf 1908841) (lf 3408225)) (node (lf 15369347237) (lf 58829979607107) (lf 1144046262788145326) (lf 15033171973)) (node (lf 8781505959783715651750) (lf 118761685827734) (lf 1153061708313116862) (lf 16643981329))) (node (node (node (lf 401425) (lf 13422608456) (lf 401425) (lf 401425)) (lf 12685107373) (lf 123710025162911) (lf 3457321)) (node (lf 10537361557) (lf 13624729795) (lf 132506789388457) (lf 3342701)) (node (lf 819747502366670982) (lf 14832738507) (lf 9445818464107209818288) (lf 1105937)) (node (lf 12685090981) (lf 53332287332377) (lf 70926889394241) (lf 128653061865496)))) (node (node (node (node (lf 565253) (lf 102266795671606) (lf 565253) (lf 565253)) (lf 855785096552431766) (lf 1558297154291458074) (lf 9482770506747171569856)) (node (node (lf 702645114753925252) (lf 128657222615126) (lf 702645114753925252) (lf 702645114753925252)) (lf 69823216672799) (lf 141302345490653) (lf 3522881)) (node (lf 14966579351) (lf 56630687948871) (lf 62129722712109) (lf 3383707)) (node (lf 58827831861283) (lf 53331750395977) (lf 1153058409375531192) (lf 16643981319))) (node (node (node (lf 110512261243017) (lf 12482936890) (lf 110512261243017) (lf 110512261243017)) (lf 106115288719529) (lf 53332555767837) (lf 3178765)) (node (node (lf 7895918115861830975622) (lf 131956428636256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 96718788228421268288241712) (lf 128108474179749) (lf 3473749)) (node (lf 1335331) (lf 119311039013061) (lf 62129856929895) (lf 12482723845)) (node (lf 3288719399) (lf 12544200349672429617172) (lf 17249050845) (lf 14362001425))) (node (node (node (lf 1433745) (lf 125357211287616) (lf 1433745) (lf 1433745)) (lf 34638710399003) (lf 53332690001951) (lf 3473689)) (node (node (lf 7969822190145161560200) (lf 136355146301546) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 7121298999747529801888) (lf 66528037642343) (lf 3514795)) (node (lf 30239321546787) (lf 129206375243971) (lf 62129856716849) (lf 835589)) (node (lf 62126769446959) (lf 53332287348821) (lf 70927023841377) (lf 17046839422))) (node (node (node (lf 1450129) (lf 138551887888456) (lf 1450129) (lf 1450129)) (lf 12953559197) (lf 140202699579599) (lf 3178801)) (node (lf 14832378013) (lf 46734412161093) (lf 136905372803273) (lf 3441009)) (node (lf 89464347826477860678582308) (lf 14832738501) (lf 991333) (lf 12214919222)) (node (lf 12617973924) (lf 66526963769417) (lf 70926084087873) (lf 139648178307096))))))
set_option maxRecDepth 524288 in
private def p1095404 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25862a785c887870f0c2adc55b0e850f0e2ec874f0192028400f801b00320f0c203840b0eae1d2c3a3812f01a6196c32e865f0c6218cc31a86bb0db21ac41df843d0eda182c3b283a509320ccc229895d86220f6a1e1c5d90192007c00d801907861dc430386050eae1d9409780d30cba197c31986350d321ac416281e70e6e24f44c384d70e8e0e9419c43c38e9e0324050874b0bb20f0c48fc7570c1a19ee2c2876c8bab08f42ce43c38036006409780d3123e1962065c2f3064d032606483c30196266a0c0c6390cf5032e1ee80cb0e8626744d040cb83021cec06585d48ceb1c3c33a45d587ba25d2065c1810e761d3c06580a1135625742ea877092bf04840e982b292bb248411e83dd0b3a135c0ad85d9003a00644b58737030619c448fc63b0e3a25642e641818e9e25740c0828b052a260a0c0c3dd0142247c3b8898d0ebe1d2c1fb83fb0eae1d1c2cb847509fe140c1ec87650e6e0c440c0491f87ba165c48f85eb0eca13fc4c9491f81960f7448f83dd12be264a4aec74f019603244b08295130a1dc20c0c01d003225740f38181122a134a4b0c5d907ba25843b886070c0a1d7c3ab876508021d1c4c4801d003225740b3896c92c31d7c4b58737132e17644b086170e3a1d9431d81e70d2e0b124b5c3dd127a261c27d87470eb610043ab860d0b061db229ac5330a691ace111801f003208bc39b89210b321d7c26b85030e8e25ac18c86b30dd926ce2cc84d70a0614043af87470eca0c642a184ce837306e40ac496b89ae056c281875f0e8e0c6426949638446030c355892112d20a942cc896b0e56005c4b1496b89ae007c00c850312d525064a085ca936311742e6871d0c761b5424a843d0e9526be2a184d909a126b618c83c492df007c00c8921047a056c2cc84d712de25aa4b9c97312d1264622e85cc878702b439d80a107ba0fc41f583ef0786032c3b487570e8e25d44d585d90c36185c30387430eca1dc42e6871d0c761a5c4c882c493570a244b449a98b92269e49c86d4934b074c03749a38d7a126c31986d8933b26743a545d58baa25a24b7c01d0032135c281896e934309342cd498b803e006426b898b06720e943b2499f88d60f5229ac53500b11c4e38986618dbe19822adc60f0ab5254e00d801901a6254c32c499d87fa0fdc3ab861b0ed1260e4c18770930b26143b48607132d25b60c181e70cee25b4162499b930a1da24ccc4ff0b2d257e4ca85cb0b2e1d7c27f895e932f1d5c1fb874a932b1c8c319868504191a06340871f0d2d26361ee8597131a264e3a383fb0e951c36319870c9323079c4c445d587ba17541ea498f8e1a1c3c34c498b8a02262c3af498d8ebe140c4c5c1670e6d262639b89878a0624f24c2c3fd0e951d4e2d28752930716b439f4981852a08324bfc40707a9247e2cd891f04a21cda4b5c96b0e8d25f6121872b054a0b342c1875b124207fc0a8815502e925ee280876492f3090c30785990e5a005c140892103fe0b9c0a38189036607cc279815892ef0a0411b82e292eb08f42cd49738e56005c490823d03a616643a585870eb613ec0ba800f028e07fc1018285013d25c6306855a92df060c39b496d8c6a1a6a4b5c33506321d7a4b4c23d0435259e31a8676929b16843b649478a72016249fc2550b311c6638d8718925f101c371c61b0b2d156e3b684b98b0a1d2a245c01d00320834340863b0ce2122c39b892f0305122e10686870c6a1bac340863b0dc61aac00f801d00322534268893f0e860954245850309f614043a3875b0eca0ce42ad84b8927f04bc49f875709f6251c3ad496584861cac00b892112ae074c4b1c175001e051c0ff820304fe027a489c9130e39256e4ad8757025e1d0c12182a9043525862ec86170b96257e2a18764925f135c27184e90eca1d1c20585970c2e1864497495d89ae138c27487650e8e1814205859692b7101c4aa495988a60f524abc2370435255623a83d492a718ec340820c92a311f41ed494f849207fa4a6c4d7127e1d0c12a85990b3a1864205876509c21d1a4a5c23904392526307859a928f101c2c1876d04a22516306859a92871c6c35d448b803e00642ce8599080e102c30486190eae1d1c3b88765074a150c19c848b128324e4355493f825e1d5c203893d84a216720c8c24902aa064249dc5e30a8616342e5870b12731c7c38e493782aa07fa49ac9210e7524ce1218598926309342cc46b3866a18de31b86b2924f249c3b4492f8e8604bc3ab492d8ba224ae362870f0e4524a612686190b31122e2e585d10bb2122c2cb84070ead249e2c0874a924b15242e5492385020b9a490c23d0439247e0b3875e923b1c7c372491b8c0e104c2cd4531898e13141c0853100b1246626384c507020c2a48bc5190a1d05fe0bf89158dca244e38f8670922302d405988fa921f1a1c486c7030dd5242e0a684c8921302b4107490782ce0832206c40d07ad190602381330c821c5c332464d8c9a18ae023862b0c81241629f84d08c4b189400049038002011c31287150c7d240638f868091ff1b9426748fd8532172a47dc16b02da23e6000862980b618a438b864c91ef026410248f38c9a016a114c8f3045205544108231100123d644584df111d08a6479822d0452055440248f3844607fa478c8f111e6220c1f4888691e70fd41f1889891e3224445183df1181) (ReplayFast.packedGroup 6 0x1ec43d487b50f5a0a542c387cb09f213cc3dc87d50076150c4b989130ba12636391898b8e1e1ba24c4c5810f79261614c85d09307012439880b90176027a4bec6c90dbe1a224bdc06100ba01340248425089e168424249798b0a1f724b9c4d709e61f3c3ea816712e3079c0c2496f8b0e1f2a4b6c0ad078d25ae2c087d892cb079c2b349638a8217224aec2510b311a7e39482c10c7318e434f495b8a92133a4aac45d0b91254e2a484d0928308dc1734937815a24d6145820e924f1694242491f8b0e1ef247fc7750e5a01c4049809512051936326805a8ee302b4108475f8126033a3abc71f11fd1d4e2a484888527049c14982c48c7f09440cb46278c7e011a312c6270c491d1e0cd819f083e107407080e506ae0d4c481440d817210323a1c37d06f6130a39fc37f06151cce45c840711351b063608873080e21ba360c40b0822226235fc07d01021f043e3840709651ac63588817100e138440946b18d6213bc27488d48d6321ec271887689d71f542f487de89b7136c43b84eb1025136e26d84dd100d19ee2d085a511da115c45946738502080231dc7030d6118be22a849489230a644c84489852a172a063c2530b31007e3b484890922088c06387330142007c00c85990b36135c1ee84150826103c3a587470eae1d3c2c3875b09e61d943af83a506320ce4355863b0dca134c0ad820b126912e60ad821c892312243b484b90bb202843a585850b0e1db43ad860b0c02183430784f90eca1dc43ab87430e8e1d7c33983f3092112e62ec8223018e1ccc050859d07ba19ea244c4890ed1122e14a85cc8913031c39984b9091618bc24486968d7711744c886b392560f12356c70f0d891a5e129859a8d2724540c1462f84a60f742cd448b8972031c39980a10bb218bc245867b882a104c3a587470eae16143b6860b0c02183c3b287710cf61d0a245c48b097218bc2ec80c70e660284318874b0b0a161c3b6875b0c16180430784f90eca1dc434987428c63094c2ce462f8e960f7c48f4489818e1ccc129859901421054209874b0e8e1d5c24487528ab71c7c36044898d761afc31886350912156c39d44b9818e1ccc12980a10e9e103c2cd859d0bb218bc25c876d0c161804306860f0eca1dc43ab87430e96161c3ad84f90d271d1c33dc75f0ce61242328c1e7030d18be3a780c70e66094c207859d0b3612e43b6860d0eae1d2c1f985870e8e13e43ad455f8c9e1be4349453382aa13dc26243c3850a0a0c1e144ab8632133a1e1c53300b10cce13a81fe818f031c49341b980b618bc32840c98b9e0b142af8498818f028419980ad0e760f0c11180c9018e19ec359874312c618ec2cd871d0dca030c00b89691242166415282a90ee226cc34b875709721db4140897903fe12ac0a385c5097a06e234bc96905521dc415382a505121cb424389910bbe1db41408979040203ec09d467b8bb225a449082890cf61d0c30d860f0c121d5c3b689b10ee119ee0ad8223045e1cdc3af848b0512176425c876d0c1618043b287710a8611744c8871d0e4618ec31986970daa1ba43a5849909a2161c2b1875b058609ac49b46778dca1c7c35543c3866602b439d80a101920f0c061874b12e619ea2adc6770d6225ba1e1c3c3091725c43ab43c38e760f0c09787430c1e1db44be89568787176400d801901a6196431d871d07861d0c3048771135626421e1c0190036034c32e86330d32196431d871d12d2176414482c113221dc430082ab0eda09c439f43338e9e03240508333018e0f0c111859909ae254c3a1894108161d1c3a584070eae030c00f801b0032156c1df86bb0c621ab419c83a50eca140424549538e96088c11787370b3213ec4a949418446166a1e1c3c3080e102c3ab874b0e8e25543a18227128226ac39d49558bb2007c00d860f0c3225524a0c3c3080e1d5c3a5840b0e8e256c3b889410ebd256e2ec801f0036180430289558eda1d9421e83a5129b268c1df49418bb212443b2860b0cf5124600f8019074a13842a1894106710f0e2ec801f00360f0c3a1861b0c1e1d5c3b6874b087a0efc35d86310dae256424a448b8e6e08ac4b2873a87871cb43958227045e1cec39b8969124205c41eb83d5072a048403743338e9e0324050801f003600641e1848b080e102c3ab874b0e8e0ccc14484910e8604bc33980d3129a1dc2248c7530d7618c4248896a8ea7007c00d87528ce70a244b6433388161d1c3a584070eae0ccc3b889850e86007c00d89550ab60efc35d86310922256c39d4491926212263568673003e007400c84d71316060c19c8737074a25ea199c4070eae1d2c2058747130a1d0c00f801b00320ccc4aa855b09220efc35d86310d5a0ce426b89308667101c3ab874b08161d1c00f801b003225542ad83bf0d721aec31d86310e3a1ab42e68453091225741994955803e006c00c898289170f0c24589a10e85122e3a780c90142007c00d80190e96122c3b889550eae04bc069894d8cb618c435d83bf087a2532245c0c90e9e0f0c245829512ea1cea4a9c5870eb5122e2cd823d04a21cec39b875f02ce122c4a94985803e006c00c812f1307034c32d86310d761d4e1df855b887a10bc3a9876c8787156c064801f003600641e187710c0e18043ab876d025e034c32d86310d761d2c21e83be87870f0c14480a112db0a544b5c9690e75)) (q (ReplayFast.packedGroup 6 0x18b4333478f8f1e1e44454846111311e4622b845d112d1e3e46288a708aa22da33dc67b11810e361c6839506991e361d1839d0c990e4e1ca839305f11e2601b803307ad1e163fc87f507861fa23bec2b10ef91e0e148829910410ac62e6877905611e063bc883312c620c23bfc53f0a191df641d848b103d1de614c85cc8eef01a4241476f804a008c101476392fa08423acc7590ec60ffc20287f08ec721cc20187e88eb323043fd840110f9010e03d80428eab1d5440082270fc11d5611782250fc51d463f780ad10511d2605d821a87d31b441f4870e8e83080c10081b702b11ce61458225057d0d961b282f88e6b13e42ce472f825e08bc163472b851608940b3820d0d020afa38dc4df12751c5e2ef8954802b1d9c00a470f8ea21dda384c74d0e551c1e3a2871a8df31cf438b46df8ede1c3a368c7590e111b363b587068d931dcc37c46a58ec61b7a351c7490da11a8639a86cc8d2b1d84364468d8eba1a9233ec7390d4501be3a086a0808b1d5434a40318e5e1a32010c0210061005e00b867c80870084022404180420102014c02100850066039802900310036006806e8017002c0374009801201ba00ac79d00291dde3c680148e571e2400a471b8f06005238bc77f00291c3e3d280148e131e4400a47078f42005237cc7a700291b7e3cc80148da31e1400a46cd8ef20052364c79700291a963ca80148d471df400a46a18f02005234ac78f00291a363bb801480cb019400a406380c6005201bc037002900d601a8014806300c400a467d8e560052033c067002900ce0198014808f1a54023405b8df2016a316c6f90c5919be37c86a480031c24000466d8e1219ba31ec7090c7919a638b866c8c8b1c3c32242f18e360bc20a2c71b0289021e38d80868cc71c6c36646558e361a320e2c6a10389194e35086628c9f1b7c36846498dbe1b222c4c7070b110bc635182f0838b19f40e241458cd20512043c653010d191632a808680b7193c02d40478c92011a321c643008d18b63228046800318b400042a18a860a82488c22512e523ee01589108ea700b447d43c38be6278a1d4c52f07850e9e2f38752848313ec49f41e984b227f205bc241016d053e03b81e8826301d4098413380ea04ca00ec01d029d0c860178320807b01e41d34019803200f204bc0790751006e00d8096935713e44d54333849a0cca1bec08106f925ee207897a819700dc065473f804e1cfa1dbc081076d0ca601b8328864f00dc193430d804e0c32022c03100890ec604083b0876b02041da43b381020eca04fc023013d07ce03f81f283e301fc0f8413980fa04e2020c0310081010e0188042827701f409d40bf806602fa060c03301810c2e013830a83eb01fc0fa413d80fa04f20bbc03502ed05e601a817882eb00d40ba430f804e0c3a0acc02502b10da61ba8368942313ec2ce4a0f8a561312506c573071e15ea381c96d0fd51bd638186f48de31c6c37846d38612132a325c64b00b50c0e2be889285d70cdc19c82eb0605191e02386d30c8d282e23083c4941310cc4424a078bba0e944d98954940b07640cb47018e021c0c36d4a03882a167a500c5030b31146628c888c93ff1c742b349fd807e105406e455f815a1faa0b5c16b09a10a862a2854700b6157c15049fb86f214ea4fcc5490b911c7e27d85988d8b1c3c36283c68dcb1c7c37249f78a0626aa38cc7190df927d618484c285bf09d416f49f38b06224a4f8c54311151ba638786e909a127be47e85cb05630a4441042af856201a415749ed936623f24f5c0ad07de0f224f4c6eb0b95279e26a86e90e1e1c8c2e540cd819e0334097880f007621ca223c445088e016216cc2d9059a08624f2c1210565278e1d2853f09c2146c2b249e1840607fc080809e816f0a9c05b821a93bf212c13888629233246401384c686fb0df41d849dd844a0a2c10649db8a0225724d2c0351349266620589988e2b13cc265464b8e2a192a1b4c2f506d10f0e3ae83c293b318142cb456d83ce15b235ec70f0d791976387865c8dd71bac39249238c1e248a4ebc6090b3527564bc87bc8d5f1c3c357468b8d421a2a0c7c155031d1afe01d87ac8d372434363449f939e1a6a227c3e7093d012635f8049009a113a35fc5bf0d7e11d4040807d00920134259844a93a726cc4b149d18e4a15ac4e7c7030e01273627084aa938314bc040807f0c1625be279857a8d7f11d44e08487095225bc35f89cb93121f624e4c2910b9525be3de896f13121f6402680491382113c20887b908261ea425483dd0f86248c3da89bb08c227143d8823d0b3213cc3ea87cf0bd6271e2a183190d6617224e2c0ad044e25b414a897d041d248e03f807d049a248a4e1c20f12220832314c00102c618a24e0c049009a112a4dfc319137b0f1436386eb8e061bac26749bb8b421f7a4dcc9a709291b7636f86dc936f04bc4b68495136b156c36a49b38aca1c7638e871f8e3e1bea4bdc07d00f602e431ac24701b9127629f84ce88f71bac31a8687041911d6026804912f6127423a847b089526c62078696893b12740268049084a112a319c6e90c661c8c2e449ab881616724d1c12f092926760b384d093270fcc24fc3a5092512763ef87bd08a6127424f89890fb2166c2cb89930f9d266e2f58295132a122a4cbc7230d0b1c3c3424993844625d434b89a104a2) (q (ReplayFast.packedGroup 6 0x4b421f84948da3241c44e46cd86861cfa301c1e50c99000e0018a9c8a6b000c54545318006251a296c0030a59137e0018a4680cb000c03240638006018a019c0030065019e0018066888f000c3c44037800600da1f4c003088d0d9e00189e08417000c29a41ef800614c202cc00300b107b629f89be80df11842e4404586ea0d9a01ac003006a00cc3b3821d03de180c364860f0d9a18542ec81ed0df2169c0378299008906c60d881a0808b000c36486d1002a018c019803700ce16942d1804509021a9422b83db12c61c3c1f4869509be1c6c39186ad13160ea410589528ecf07bc30a86d10c061b2430786cd03da0054111824b046e1a8437c84030ece169c037476785321d9a0f7c00303da0a0403281ef156a092412581f300a606cc04f8204956b07bc0f68281000601940ff81b303e606343848599156907be001803500662b4410e800303de018c0328acc95a3000c0f7806300ca08dc56641ef850207bc1704acf8b0e1a32566c5a10b4e0ad20f6c1ed03df093456386cc83db000c309828100c600d40198065159e07bc0f68ad10b8a169c566870904020b8c081809f01ae268455a4ad18a5e05640ff4acf8c260a042d382e1159b168410e82b4831f09240c74acb88ba0f7c4e24ac988ba124a55cc4ff156f10442cb47738046086a3b7c46112c51dae22a83c4887323cc21c862a8ecf1c6c34a476183920b923aec2a7017d12e605084b88e9b11841e3474581420a2410d473d88c217321d4c455078d01463048598809f183c2cc4027817210244cf40258d360f22011c1d302e9000e55b876b0006008c012823d0405001e2fb80058b421b7a001c0270006001c002873d15721d14145806f052a1d32013c76f15721d14028804f0046001c0028003004a0ea410280270dbe0a1c2f0874d8b5a1dca013c76f0752001c001800515721d1401380150bd616843b94027956e009c3b5473187ca25b21d4cab90e8a008c0038005000600943b086850d322adc3b58203040a0944135867d057e079c3b38027800e000c0028023004a081439880270e9a16142c386df0eba0ea438a4761800e00140018761156e1b32563c5810e111d8639e820d0046001c0028003004a080c1288760958b079c561c3a50ad518f60d482be803318f400c4ac18a82172a14fc29f0152083a164c2030592081255fc68b04212af612b891a957724041084ab9800e000c0028ab90dbe008c012828104091dbe111876e9573008c012857d0ed6093410140f1858a03c415f444f88aa113a0b8c171054a087a3b0c7610cf92ade2c0874c956b1604366476182ce1d82559c4071563186c4d04aaf880e2512556c6370d392aae0c98197039207d2554c2590b352a9e258858f095d1ce60f38738954b0c6424e4aa387ca27124dac9ad136a264a550c5ed08ba1df2227c5ff089d14b6296852b00b12a7e1e4869b09a519de18c84e90076134c329c677066d0ae60b380ad063213a401d89eb0d8e1b2c4b386530d16061406882b904252a76141828500b12a6e1d7834c86530bcc1944a9984e21e4254bc15509892a560f384ed0ad52a4e08a813895231f1c00580090da12a3e11e8218951b182451d4a5f8c32297a545c00b001a00ca544c61b14b52a1e2e489630a86234a525c61b0822292a4a3c537128d11d6543807d010211d425a4a8780fa02042594a858b4a225a541c03d008e1ada540c22f14cd29fe117812f058929f60b084d094f70c64198463d8c7a190a53cc6390dc1156e2ad833094ef105439a4961898a132427c830a8dd7153c18b86eb12c129d60f185230acd1e3603c878c8ab7156c3554a73881e167251fca3f0b9518d605c840f0c6929c651f85c894df0a442e646678a4e130a316c4350ccd04c624a8493021604c41d1862c81e70e9422780f309310e861d0851d0ac929b60b388ba8ccf038420f436f883e0dbc211405b8262016c3334a37841a059c46b4391946e23ca17bc2f707220c9a535c529099129a648684d4853b150c46b429b853a0a6c4794a6785222996138812f0581282621e8a0894c7002c33e4a6180161b32042c085078d297e279893294bb199447981310736126252dc2430b35296641287eb11061ace2078a3088cf119c359896094af28ec4134095812a034a52ac45d078d256645f854111791a0e3418721041e1734050895894a721ac145883894a31ec43d4897b0f81293e432854310c1293646585411191292e27c85969477095c51d4a4988160d3a523c00d001200d2522c20d02ce2362521c03b067129062a488d8947f150c46c4a3d82ce266a51dc40f0b3528e627988bb0a8622fa51bc43f087618aa1cfc43b073d28d61d28401092528ce0ae864a946302e41ea4a2f82ca058447c439f873e124a516c743076128ae0f382be945302e410d4a2783ce1cba512c16712a5288e46e83a510f1288627989e3074a235250fc6dd09251b3e34786cf0e8e099250ec5431352264a50dca1b110e0f844394a1b87be0f9c4364a199256172250bc6390e51285627984c494270a6448349fd82ce21824f1c4f910ed25ce12b859e927f0a64107493b92da20ca481c8c90a92231a3e1c29d053619323d3c54911ad1e96123859a8f430394481479d82460b923ccc07900ea12623cbc8b91136115445547958f860034004800b00891e460f3872a8c5b) (ReplayFast.packedGroup 6 0x2b720d0c5fb152905c61f9839e82c313845524149847e05c2079c14903610326024800b0012003434a40818092002c004800d0e0d01ee02489a480c3002c26f405f912623bc52a88a480bb091c53b404993962b9431f87ad00920ce40b082250f6101264e5804915c9012e05d82788093272c19c805d0e461c34024898b0d5a012c3dc816100be1ec43e78061081610543e087a901e625b2030c33902c21ec431f87ad02ce012c3dc808100f60d3418884d280bf1f3c31f87ad123e1f2c3de84e30faa27044bc404980961ee448f87cb00921f1c26b84f90fb217f42c6405d8f7a25ac0d0891f0f96012c3dc87bd00ba1f040308a7700be1ea2030c7c104a61ea43de805f92f2247c3e587bd0f620ce402487c713821f544dd80ad025e11740648a5480bb247c3e5804b0f7213e40d087b100921f1c02f805d00c2102c2cb89d50b4a18043ca89270fbd0ce602587b9123e1f2c02487c715b21f643de83df07ee1f043d482531355068602587b9123e1f2c0d083dd15b21f6411e873485bf17142d086228343272c0b0c91f0f96012c3dc80490f8e13e431f823d0f7a16643d689ab14ee17643e087a9025e058436c86e10d5a18e42c287dd138218043ea87df03ce29543a28a7e82fb003c0a8836682c301243e3805f00ba01840798495087a10bc1a787dc81e701243e3845d02fa1f7a026c65d0cea034425c81828097275402487c700961ed448f87cb009a27043ec85fd02c2017c02e80610b4216942d387df0f2a1ecc22b8a6f0e461c3407984d709e22a5c3d640f380921f1c02587b50bfa0ffc0268161123e1f2c2c682310a661eb2038c5c10c4101361b987df00921f1c02587b50faa17fc1d287bd07e6275402487c700be017403085a30b4a1f443ca854108ae10bc4d48492809701c4195804d00960c2a03fc9a71591012e03f837300921f1c025804d0a2e058416f87d50a761f441d287cf09c203ca03fc9cb00fe183c4ea407f86e6272c038805f00c201fc19c855705ea004c02f804b0342145219cc0490f8e272c03f87d5074a247c3e580710f7a0fcc17d87cf08661384198833906321f0451d82410d7e1ea2219c3730fa201243e384eb0faa1aac35789390dfe2b8c1e187dc80ff247c3e5808100fe25ba1b9c5a113a9077622b8433092501c602487c7123e1f2c03884c302c21f541d2804b009a0b7c29d87d10a2e1f3c27085a101e71f5429f80490f8e017c02e80610fbe13ac2b286fb12722b8203ec03b045e061a038c91f0f9601243e384d700fa1f041f389890fb213cc27d87d50f5a1f3c18c80710fbe05f41e286c7121a03ca0d0c5b1034105f602487c700be017403084550b561e52079c0710fbe2a942d487d080e30c6402487c7074a0f9c3ba80710e5a17a422e85430eae1b5437d86ab01e612642b58565066e0cc40ee81e703c60dcc01d817d0c56135452e890d021a1c942e742ff88ba258a16fc91f0f9614a44ea42ab85560862149c92b132101f603e87d5123e1f2c27989ca835f02e411d821c82c3247c3e5852f13a901f626b891f0f9626243ec84fb00fa1a6436c86ff0e461ef43e787ad123e1f2c02487c700be06bc3d888ff047a25ec488815102ea09e410c89830512080413581610f6a17fc51541af80921f1c3de83f3074a0b7c3d48ae5045601243e3877500e21cb42ff81e7025e15b42b58293093606bc2a2854707210b7e20786970bb20b7c3da81e70ad614fc56d42df881e1a5c2ec8253151a1f7c2a185cb11fa0a2416f87b280fb26243ec87bd123e1f2c27d87ad00fa23fc11282fe91ff1ef43d683c114a208bc17fc7b502c3248c4bc407d89ae26243ec891f0f9613ec1e086af0d0a19d432e80490f8e1ef41f987cf0f5a0e9403e87b114a208f44bd803b14860bfc17e8911029a05440c3818304f2078c0b080a111fe033a488c36715a2003c13c407d923e1f2c27d87ad00fa1ea401d891115cb1ed449189d480fb247c3e584fb0f5a1f3c0b3807d00f6094c20780dd01420842571c5a10fbe01243e3805f00ba01843e88ae192c6115c1a74adf89e624a256ec2710e7118fe48f87cb09f601fc03d81550c7d253e0aa894e95b7150c3e885a90fbd2b6602487c707ea1ef256bc2310b192b564c685ce835f06ac0d782c695a7115c2e44a5587be295226ec22509ba059c26886ef0d162602362c6c50e451ba60b386e8924f17b422b848a81930a542f686cb0d5a18e436c87230191012602487bc8ca3091c2ce460383be180a234c0a112d102ae0558469078d11d601d822f0ca101264bc80490c1a272a220c29512110126040807d009212c423a805d00c226243ec84070b42249a024c44100912b46101808906cd2b36217879487db0fb44df4ab5825e26e24f0c4e113c107ee0fd84c48183037c06e808901810d3e2d2879486530d34194834e85bf01fc03e82de953b140412285988ee7207c4298a2510951cae0f3872b106220e429f82910b961ca431c82be84f31dcc10e41bb82061cfc008809e8203080c0ff8101037509de13b827900b12a2e10181ff098a131c0808381037706ec02c4a4784a2094c020464f8c9e1c9a4f0c3ef137d03d621585b3022203d407449478a3a0d4c28647898f62002c004800d0df11d9e35088690bce23ba350c5db0be221aa21dc7a90016003400486a087470e8c21d8ac8887f)))) (q (q (ReplayFast.packedGroup 6 0xabc2358a811241023e2d58545011a048408c82b30396074c0ea806d055e1f6425f828909ae07d4047823b0406026403283050aed0c0e2c08302811f046415981d300da120c15784290a8a12fc14484d7155a0854047857795ea15dc3ee408f86860d0427a83050c3a01943a2809b011d15de2be8af483eb1514157828908d606bc1d8861f0aee2ab411182390eb221a446188eb10361ff40fa88e6955b2b4410e4759855e0a2417d84d7042a08e43ac834306760f5a3acc4190eb20f5c188857d1559023608c85a501192bd647688df10fa228c46b8925063226344ad4aad90ce21f4460881911ca1fec01d86d1155a0cd2579ca930b0a2bba578c83b1082207c41e884910060ae43f24aef911a220c412886d11161fac1e5888e95db16143844aeb90b22154430816110c904660358369023102362d582af0fb20acc03681d306d210ac575808d12421f7a575c2b300da0da421580e98dca12fc0744ae98b0223b2573c585107d2b962c288948d431b94074c6a101d10d3e0b3834e95c7265c2e84ae181760c9401b4a6d94da29ba520ca4111c125ae4b588650bee22fa1d8c34106f60ec256ec3f311312b6e3ea86de92df059c48242d392de161c2c088cc85a30b4c16846e581161b9256cc8e710d217fc46142d185a212d24c1c98311de239c2f488c2950301a40368a81079a120a56ac34106f60c3a564c1cb03aa09f4166837b0aed2a8602a8057050d2a5647788e70bd621a2549c87f11c2236445288e70ffa20dc1e5c0ad07952a2e0f3885e95030a9410a86210b3529b650b833894cf17744bd4a5d9022231c464882d124a085e4c68a248243085c3ec84bf024216bc1b44a098b9a172c4f485431411048652e8119824204642154a5d801601ec0e8814a8dcb03dc074435b91de238431988d8861b058437283c2842f004c18684bf042e0d6c4d4c96114c50e5e33b880e842f0c3425f85b300da01ac00985ab056a0acc53184f312c2090c02b839708a611e423685af0346052c0ad82170b4a13e427d804309e6135c0ff89cb130629741ee89a513521614532c88d0c66222a4d4c9a9114d298e2d287de94c309f411b81fe872f01ac009800f0b5e10ac21980e900aa0c2c19d8341072d297616580dd02f91a8607c8204861b16cc036806b00260c341a185ab056a0acc3508a5b0c1e155a3ecc5a50aad1a862d287d8859f0b4c16785768a8b1a842a24a518b022252523c5811115272e43f89cb11cd28be12881fe945723bc452845d1185282645d845d113927a647488a108ba22fa4f0c319113d275650b86d0939723bc45288e11186236429d8160938322844ddc8e911aa23744c489af8a9226f24d4c8c51102225446d843d1369269647488d50c6623724c7c87f11ce229447088d906e61ff24c4c8d5063221ea4c1c98311d2177c45f49838bba17cc462497b91d2178443247df8fbe248e2be858511211f6649187d892f307fc102824f013d25be444857f1121155e4918557119d25ae2fa85f310b9248e2c185851111247e48f89230fd60fac443492387be0f943f8491f9132220c1fb87ec91ff161444148a9904620cc418882f078620aa3efc8eb0fbb160444947d991d615fc46747d58b061a323e8c1650a9a13420d6c00b03591a8635088670bc223b2096c05904fa09fa00cc12d025e00623d0c0e10f411f3e2fd823114551b26364850c8f970ff41fc87e8817b02f415382208d930bec1a882f883c3161c44a41ad801200343644129835a07840c34095825202523e3c2a700f608dc15284b904391f0600e866d0c851936092864c8f5303f409c470f801a0024005870e89d7146c27541f5880613b43d486d0836706540c981b303e912be25787bd8206027a257c09f00aa03ec25747b9850e015407e8105095f0ecc25747b586ce027c02981588e2708d401d858d0e26033a3d9c1b303e51ec60a882028f5b055c08084c88f53263c2c644979352125a3bac1c903e50e7e2a4839e84ff0274100427d84fe09f402c4767848e09140204757847204023a2c4b5152612b2396c5a50f1d1b462ff86d08c67152431989528da3079c53f463d904e1b44405416f82de141a0d6c1ad0c791c1e112815f13011afe460842f116501260248a468203012408046ab80922a2a001c049000514c602485308a5b0124296400b8092002a004c04900110036024800c87d301241f4420b8092082a0f7c04903dd010602480408053012401440598092016234dc455135908ce11983f10b191a56024800d14c10e060248155152e131c1c081008cef29b441541b183ce061433a8699036118fe2a184e113d1188e30b899884ef012413b456d80920034531439b862e0e6c19b455b8ab60f222abc587112515562e7898d09a1154e2a18ad5135d15163b388ea8a771bb432483e708ba26b229ac16709d2134a1e5c31907de058434d83ca89bf045c26f44eb939e159a272c40707a5020e041862489270f7c22a849289bf023407444b98092002429a44379412221c21b88a8889b0124005800d00121b7a030c04900c10ae61f782b888930adc5504441844e110217fc5e905fd10ce2a9806d0aa90fb62248055089904c63cc81308573089415c402d805a28ba1cfc4e507d90dce29f89e0869f0fbc33b43398bda2a0211fc5f714cd01d62fb8a6480b701d402d41b18bea) (q (ReplayFast.packedGroup 6 0x20942c28836931f16944c741e183c22342579c117017d1dde036877694f7150c26e423f847e23ba4c7c0b70aad1f76416829914b902de2d280b68e7317c44f787230e5218e419888d51026218439c882e86631abc4c581f50662256c4a987dd12c3262445047dd93161abc53d8add02ce0c64405478584560a644ca88fc8e8b2a5431f46e5963e23ba26fc24d04fa07fa16ec8631062234c3c88814847f214c46d88e9103a21ac54c8838816f298c25f85ab004e25842d780b68223186c2cd84ad04ae114c3ee40b786f6015c02a84f915021cfc27d84f3097e135c11f824d03fe080c05b82dd0b1e137c04f808b0856114c0888ab31306075416887170e8a2c7a088c111082d137e04c80d705ca07cc0e381c902960192088c6c502221b94215845315e50b76558898303aa2c7c16e84df08a61c5c16887458e461c944c589cf0ee60a6445444df89be0f5216ecab11306075458f804305ba027c045842b08a61c5c16883cb0e4a0a644e788a8816f093458d80b7122108fe02a84d708862a84591820503fe026404582230b2208f42ca8745085607542298b1f0efa1c8c39287291316273c31c81f50ee622a458e8785047e218451288048fbb263c57785dd10f622841f089c085bb093434b82dd0182045c06e46c588262ac205bc24d040625a405b80a101aa1f745588453130607544e58a1b138223fc3628a86879720f442483cb10992b7643c896f100d0f2e42087e5103e0f2c4254ad990c20a2c417496b92d62b6250dca1b10de2b744414b05960a2362591c20503fe094c04f4b218a862722587c9dd161e1a1a4eec16713b92aee55d86b8949f29bc52785c8963f0b3c4c68af6963b212c47088bd10c6205419c87f6963728a44884b19907a0a4442a4b158b9a2c544d44b1780c212e410f4b158a92288a1cac3d5072a0c9a3c0c51b0acd1c5e3c0871710952c4e04882049623212c4a9884894a7294c4294a2390920a444304117823e045a4aac2951075045e08b842a822311c4088842a8e2f258c42644b192aa272442887171089044608884b093c308e40ff433191a621e451189e10661289e44f896d0fed06ae2b581ab0ac9176e3f58809144e215a1f8c3f1114622441f287fa87e3176c44183f10fd529ee411882b104e0e9453d4b0f921a14d2586c823135a20ba53dc82314f620ba3e2c8bd120a22ea3ccc7990f892c2e432828b10652c1e583882495172a2c4084b09811200ca583c28b10ad2c1621e88ba9607211c47e882c8ef32c0c2a188330ef22132581c8490ef220ba580c83b052a207a57fc3d70112111a4aac86b10b2255442e421b913e22f44d4899082e7086c10c803302e612e257ec29910492bee46087fb07ee224257cc851053220da57bc85111b2238441b854911f92bd6423829110bd2a56428829110d126a6425829110c5009e2d980268be317c42a1854111a517c646a854911b917be2f788c311d617f443445ef8bde219c2fb88c08bdf17bc2f8885c804f16bc01347178e2e21024bdc6810da1023630489a0804f023421280268a8b15142bb88bf0bd621722bbc5e90bda21922a2c8c511d217fc4354215934e264a013c7d9097e02341bf89a900220c142d585a5004e298c27d8214888725ec54a421585122b942288215055e08f448886b308261e942ec84298c3a161443f88a511b2239c21488ee8593223457b8894804f26a404680110b4a16ac3ec830505e612fc1bf84d709ee13cc57a8443004e0abc10ac2c904fa027c12581fe804f2bd400980230512151401383db042a2ab22a2ca610a8a15da57bc92511152bd62288ae5820604141024ae191c221fc45288d902c2239a4d4c7d9097e02341bf89a89593160441f45db87fa0f8c3f643b1918223942ff886686d3223c44385ff10ad0ad611d820283a7074c46185ed10d1074e2f085df10b9063e0068009089a048600587d4811b16bc2d9808c82332634492408d8b4a16ac04687d9097e048426b8ae1031e13cc27d84f903a6114c08c82b5051209340ff827d060e0194164809905a211ac57942d1930607542e687230e4a262c4e782cf11521614446888b144a2022167c8e1106e2364512881a83ab2b9447741d382320ad4036836915e9063e09087d9011a16ac5708af702320ad403684bf03aa063c1a1834106120b3c13e848305a207fa0c7c1cb03a612fc2838249031e07fc014827d060e019404c82c8859f12fc1a1833b060a111c1eb80890591075622985ab02322b8415a806d03aa02343ec84bf0512135c27a84f7159207fc12582cf07320ec4235857715f2176c47088ef114a23641cf887e95f321f446b8819106a228c1a787fa8bb7176c5284af782320ad40368369097e2bd621586e505911dce424877310052b8604682a50fb212fc09087df09f605d4121892103fe244410182cd01aa1e9230fc61f11292a061ba82f50615299e1ea8ae107a5137e26f842a8fbb298411b837504061b9421541f5917e22ec45e882b12de203a047c27d040902362d2808d08a604642d582b303a60abc3ec84bf0512023c27984f903ea1f724bdc97b14ce17d443547dd924208f41018aad01aa25d42ec8759112623bc45288e710fe23641f089c68eb3161430e461f91020f84453461d912a21b44478883111610a618c863e83db238c44088e9114e07b446d41f583a6) (ReplayFast.packedGroup 6 0x2ee16e88ef1676239c2a18a630aae13ec40d84f910fe224c503845109ae08f435987190ffa05f40ab803b07f609e405d86df095e260c46183a50ca60c441ae8869152a275433f42dd940e16bc531855709f613e459d84d706c2085e0ea85f106e22acc27284430622085c16e851b093a24344c587250dfe27bc46942dd85ba212a1b8c9830be2085c1b88ae70a3617c42c28825066227b21b8c5851119085e46e88171066085c1b8436194c6281c2ab84fb09f22cec11e86b30e3205f40ab8279017612bc1b081d4895f1acc11e8ab3080e299c3dc84af04010d86531855709f22afc26b8b3b14c6155c27c84fb0b5e08f450385f1134a260c359817d04f202ec019871902ae08241e084510b0a221c41f888d1012296419884eb0076100442b865306220d7611e83d305f2163c1b0835d0f8e016413e80fd05c5194e32984ce940f16bc531855709f613e459d84d7140e239c44988a510fe23bc4708ae113960f8418c86ed0c920f240508aeb106e116c4f586c50ff92bae11e8a9904f2176435d817c940f16bc531855709f22cec26b8a0703aa26942ee8a90940f281c0ea4ad5814209e2503cabf10f226942ee8585164a20fc446888305120a4454c8319151e215c050815b15620f7454f49bb82fa09e243cc1d5137621e45038abf8b0a21b2503c51b0be216144438a0711052a66490896902b60a2408c89049377286c45089e913752a462c285fd0c3929964c584ab11051c6611e871886030c0444049df882225d24d2c585111d263e44385f3111d25464478809104a2a6442b49038dde08ac0568abe8f971174536421393d602b411582130d951aee20987a487df0f841f787ea89630c6435d41738f8e05ca10dc21b0a9212c238cc6b3122117f657e883e8b77240c468445f911a152444a445b90a221fc40d88690f9620da1d0c85710da20943e58808872317ec2fe88be81d303a442e41ab84e2259438c85ba80330fcc1d288d70a7e1f5c3cf8769114612ac18c86ed131626f431b86dd0dfe117c22d83370ad60e840d5801903be0e4424d48d390922134425853f109a200c4b2883a917b23543fbc8651066277440b47cd91a6218c41889dd102906de45e812f0fed03e60db80f900b10b764ef82dc8f5b1eb446b47cb86322c3a3dbc30f041a20923d6c9dd106901ce3e680730f6d1d6643a8739918e26b444d45d7909221044d6883c8aa3222c44184ab10d90ab6035806d0aa20ab42eb46f59022217c4ee882c8d6f0c3c44546a18e461a14220469f8d3e2492201c38715050ff620183fd110d1a561cc856a8cff239c4348b2110a103f607d80fd0401084e345821280f30034548407380f201cc3df8319066d153e2a7831f099d15b6004856c8c5320444ce882c8b23028406844eb9392079c275872489bf1f2c3f5840510d912ee49c8b2c896b015c3d6447b8eae2a844f04371909a23f441943358dea1c920dcc09d040d025e0dc86b7066a0cdc1b8809688a312ec0134429944a059c212c29908f50ffe2f885ca8583238424e88e6825b092c096414f80121a52082c64b0cfe053a07ac15f0c5102de1ff83f51661009e2d285570b4a16ac531802706fe0b042d980b7060a0bcc00884bf01ea0414572842504fa2c8a212c4430852075454a858510ae0a4441f40e781ce05d2082c4e507a611442ca8103020a081a1d9c78314a50d06405889d133a209a198c887074a21b2187c80902ce2092160c4f309fe0c3a0e7c8db103a238c435883910a625bc48789dc837b2024445882502ce299208bc81711aa20cc0b389a4822320f440388771046277442a40f5884a009a074c5f910c9039e0e781bc804f009c4c7801105ea298c2d785a5022210ac2d985ab167203a42ab898305e60bd400882fb09ae12fc18284fb060e07543508b3701ce045c591895112d209ac4e58a1b0e722b9a074c5b3085603d4553834106f60ecc56a806b01d104462d585b3167a114c4c785af14c6009c198806d00d20444241855709ae12fc18284fb060e137c16082d1847a2c6a160c1d513061c5c391898b0ee61e0c16841118aae11ac198806d08a60bd4009801109ae12fc18284fb060e07b41d982c10bb2110c25a8b2b022112d61218a5b04f2104c57942c180da0ecc27d804308d6114c26b81ed00d22cb43918729131618e457084df13c60b04547815b16220a443ac42c19656135c3b9878304e20b042c884a716510b0625a869702461d54160433188a62bac58283310aad2cfe0ba8a8e960b11e423e800c8663004c27d817513062a3c1984aeb88da11c400649e395d6218a198c1d5165a1c8c39386dd0aae135c4c581f505f60c1450d833111aa278c4458b051325074e0e988ef118a17dc4354b3d8b4a2cee5318b3989e6155a59bc27d0d4208140ff80e70496027a1ffc86d07fe221a3b8c8250ee21faa58acb150b912cd659a88ed10ce17b44604b35966a179c2f2885c966b23142fe886a96670c641f089bc837b07240de4b3187f221ca597c6d90929187e4f9888883db187c0f649d193a2172243cc8d311c621e444f88bd0be214ee29d84aa965b17c42e449ff92c615044ff4b0d961a209a4c7c5b3131d2976416885f052a2972595c59508260d9a06dc20501b607fa594c0c106cd2c9e2c2888a8ab70c642ad4b2583aa17c430e85cb0b0a1c8c4c58ae0963b))) (q (ReplayFast.packedGroup 6 0x15e411e859d14ce29dc3e5821b02aa0d1423d87148af3224c42b889508a6254453787230d0a01d441289dd1012047c53344838a8627321bec57906fa15ca0f4c58510a1047e20a803f0a060e34241811f022a07a2351c009001a002c35146fd84b21c7a2fbc53f1119177e27f841513b113c642b85f7110d124e2e38a088097003c0254405880a124a1d1c5e9074512c6271896e86c315641b041ab8bea06aa1f3c3e70961119e2ef8a6c836308940d8431f87e626d20b9c31f08cd041611b817280ef01dc082449389e21c4a1d1c3df074507762ef81dc889310bc249425d84ba112234dc3e113590ece1f3869a872309741d940e9872203a217ac2370ce5011617a80448a8f18ac31388f30a8e18922a6c5290989151e2a3816909a105b62a6816d09a11b9622e89f88047169401146d384a629ca34fc25305aa29dc436455f91b6073c271881c8857170c369800285b7247c45087f913d224ea07cc88310ae1fac3db88248177035413c40338abe220a011c0bb004600cc27284070b5624bc18885970b3a0f542ec86170446028411e82510b5e08fc2f880f913de1c8c342893f163903e6424883b109a207c401829502ce138c4f340338066093407c41eb910e177c44a40f983d603e42d5862081f300cc0f585d9047a155c05d86050b5e03e4428886911de2bdc4cb8a6481f300cc0f5860504a2094c11e80f883d7008c05d8597081600cc128823d0b5e16ac0e981eb11b2085e43f86e509d2206a0f5c033047a16ac128825301f3088c59380f78856161407c40338046155c05d859d1356166420780290bb212d42d5869f0c3216bc0ea821711b2239c43f88e109c207ac16d8a990e32012c1e7803302ae03dc364c4c313f60be20f5c1eb0dc9085e59385af042e10ae2c28886842f16ac01185570176166434f8619096a167420789ab00520f740ea85f1042e0b6c13c89c300960f3c01989a50b0a1b2207bca81060e09f402c820101ee040c21546c98fd621b444688090662146c1e186ff0dfa1abc37886c914850b6e0aa89e105b6065a10bc5990c32167420789ab005207ac10b89c3938613a42708816938721ec271880683d712d40aa8197032607ac0bc469f8b56008c2ab80bb0b3217642ce840f13560f742d789c310a22364461886911de1ff443f8a41025e2724391868514ca0e0438c869f1035299646c8a7b140b20dc4ee881a938702ec2ab8023135616ac2cc85af0bb21674207802912af161410d470390562774407469f829a13a4117803b0099086e41f888b110e215c3f58895111a117c1388291139204bc34f8729045e18e440482c302aa2812011c0bb0046086c355c61b1261084e4458883112a1fac41285fd10da202418783190425086e05d85570046093425a80510436260c38188d91126230c45288e711de28ac25783df0b92271c391887f0d5a017c0508957106e24cc355896892af224c46183df12da29dc3fe47038176155c011821b0b0a18f61268051130612d4445888711062254447845d0a86172439186ad05aa21b431e8b1d1266017448f83c70142255c355c279059b0b34328c15513c118f653b8883123e1c0a25ac1510d550b562a184e114c9086e05d89290045065616a819481172274450880b09c618f2011c5570176008c045885111b2229443485ab11de086c257844313921c8c342898b057220dc11e859d082216bc57042b98f6e27743fe881b082624f210dc869114a236430b821b126e296443f88370ffa29ec15c881a8953104c4e1408b8046155c05d8aa1152208f449b86510b3a022c20884a908562a042d784b513f6130a548c557004616ac55084430b0a0754548888b061a10444c34aa18176185c10d893714b229ec57883a1926e29ec2c2888b0742220a53dc15504a21aaa52cc41304a6167a328c4130ca1270e12c859e8437185c55b40238aae086c42888d91126230c452886907be16ac0e988ef14562a5453784b10e4621fc34286ad078a0c7418f8023138620da011c21b118616ac46c88a511de21a40e98851145629bc39186ad00be028444983df152a12c443f8557017608f402e8969124205f41c0802293871f6c3d1876d1546270c3fe822314ed086e59385ab14b2286c2d78a7b108a2104429845d043624ac2eb4a7b94b216ac2c28a6783a6286c443888310ae22544368291096124660a8891894b302ec2ab85ab0b0a296420a863094b3074c443883f00ea1f2c11e8380940f094c53b46818f1a126a03acb07104a215c3f58227110e220c42b88250fd601d434087b692e7186c2098972926f08f42cc47b7844e24da19cc857160e281c41240f9867220fa045c08b0402080c55080f88437074c10d408b811603dc04f43399126225458388090fd6215c3db86810671281e11380748f97224c44a880911061fac3e5885693db161c41649df89d2204205dc5a50175275620a87a492a3225444385ed10ad234e2c388c68aa3161c2a8484b8c1a277a3dcc8b9118a203c4158a7b10b902ee05d86b3964e236233fc28908d118f61a0890f0c79194e15281f289d71af41df44af91ce150c4774371960623421b0c5f10a7e238a153c069054e2cfa05dc5ab01750b7644682dd10d90d762c2830d92a220fa16ec887061a220a05dca630aae13ec59d84d70b5e281c16e88ef01762c7c4c18ab30885) (q (ReplayFast.packedGroup 6 0x207c39887e484af095c42b446d841a20ca09ec0fd027911ae44385db111d114625084a50b2d0f461e8888e887b1dc44414427949a234219ac50d066a172a1e8c54111190f364ac88c481f316ac01140c184a6246a02fc6170a0212a2011c05f018211ac2d980228183017c06085b301f2186c12681e90fb10b3e27189648293110c46c88ef11ce21a440d883711c205244c684b084b320842f5883284af216441087310fcd09560b381d78a861dda060c05f018216cc4d280f882f3136c0bc8874833306640eb417993be231a060c05f0b66008c07c846d08e205e43ec805f01f2008c23884530b4a030401487b90b5e2a4c2c28212818325cc12b81370826030427d8042847f080402c80fb81f60b9a10bc413155214142cb41bd914217ac42c419590f617ac42a41498be21222082c2591421017e2d587d901ee017c10b85a5020a155a08bc7dd108d041607b8adf0fb216cc2d7805f0046114c07b85a5020a06f408b410581ee017c2d9802308fa11e412181490096041403d83cd07a21674213845105f105261218a11048213ec20783cd0052052458b80610329085e12689aa837b0954508840f119d045e4c186b103aa2cb439187250e4e262c4e786dd03ea0b3c4548117037903de2d9802308a608fc02f85a5087a1c542ab84f30b5e1b4c07b88bb10c2236c40987f51092119c46c40f783a6085c11180f711de1c644cb877c842f010427981d31356255c10b4703908a1c0c42e471990a228144344715887a08fc2d2805f0a0224f438a8251081600a405a8556887b08fc2d2805f0b66008c23e8479087a155c11e84f3096a16741e68278887b140421e893c8e2b140449146678af615c40e681f08ac72ad42e6435d8c162a72158c2b110da0fdc3f442b187e610043f5423f8b661c643bc88ff047e199c158885314a6236c43588e9107220743ff897b13b90ac63bc8719047e23fc2d9802308a6151415887230e521a1431c883b100622f211fc7790e3216cc2a2823f0ef21c6402f85b30046114c2a282b10e461a1441d835d081613e438a43b587ee04bc24c856305890d2e1a6834b06f60ed21aec5b30ef223fc2a2802308a61c6415887290c720d7445e47158e2a165a45ec8bb10c2288c40986d10fe90d762d987190ef2151435885a50b5e0d7458f483b917a2132401c543100620ec2c386f4907717f4444830f0aa5200e41d8803108e137440f423f8b4a08fa47fc05f081e1c5434b477980be23fc20589868b9f083c49f895485631de41588b010b9d248e12c8a7291ff1c642d288ff00521ee42ab48ff8c421bf42ab48cf80521ee2113c8570fd6089c41247b989f6094405a47198f7216942d9802300be1c6420783cd0aae08f44dd47b98b4a188443c8556852f0a5c3c6407b80f6248221ec3cd129601ee03d8968836701840d94117822e0b3c21e87b890f3091438f45918b220f6a08cc11912b51f2e24c89a713f11ee64c98add10ed1dde4ca85ca8ec3055451747018c0a276a333c8bb0f7222fa31ec8c71196234440884e314b9187e12885030365017e2c585b300bd0b76445888f05ba224a0f7c05302ae07ba251c4fb14f5127e27c8a028923094c501448389c22b0a237ca1b00ba247a1d0ca7909350c76440805d10710c3618e84ce85ab13cc33342cd8e02159215cc567093e0b1a095c12b09290486004800d024107a620884f90b3d064e1f0887a82f3093430d8a890f8e08642518761162d03e607c8776823f08944c040f98fb216943598179004611bc22981930886293c39186ad131603e411e811f03d20ae434d893a8573161443f41e99106223c241886c81f3064c011845302f211bc2218a4f0e461a1407c81e91275086e27d8a9683d3110c52787230d5a1a1434d8585163a21a443f84f9057103e644980f9061a104c0e4c4fb1279064e011846d0c2e13cc49b8193074229ec10d41938c2e10441d7859f00920ca20bcc02308de075208fc4110e6902d60aa84b5016901d62d188de80bf017c03a85a511d502d60cb8193039205e203ac92300bf017c03a40b38cfe173202fc7cb0b4a07a42d285ab134a260c0118453016602d446188ef11ce12bc2e487230d5a262c02f80a112d22484144815b0aa6134446784e3125e0b3440d40b58b0a169430f88790c7902ce2d285ab134a260c011845305aa229444988c30eda1f6c47788e7095e20dc57c83df0b920f9c0b9872310fe1ab44c5805f12da0f1405a80b30ffa0c743a9811f09a2138c40d42d591fe16ac4d285a50aae16142d28983110e225444788250c7a124427c872305aa21b20f4c1e9107d26962d28adf0aad24ee2c288a4925f24dc43cc4d709f216bc43c89ca80eb01d43e5c88b0b4a161446c407580ea1dde41f85a503d11c664ba87158b4a1882389c7230d5a2952149c8050962208203ac29300e91a7e1288a008af31fcc416847b92da25f43db4293804616ac2d2877713ca074c23d89690142161445288c311de2a54149805e88f7074c229847b0af2047c2c288ef10d220dc40d82b1132e27722bcc39103a6161445288c311de0f9c43f447b923e161445288ef10d220dc4e287fc88b712e403089208437116c45240758b56169442b88950046114c4a88a6f0e46224c10d8621111e187c16a886d09f224dc34f80748437008c4f988890b5e13cc4498951110e) (ReplayFast.packedGroup 6 0x2c006800706f61a8c064870f08ba037401b8021002e172426b872306961ab420a845b087625b43c4401780fe1c3c0d6845d0b921c8c4c5807f0e1e0c3422e800b0012003406e8031002e12e403085c902e61c8c35683c709a223ec09b437b80fe1c3c0058009001a001c00a80c909c20dec0d685430a750dee0058009001a001c00a80c900fe1c3c2d5879507661b1c4868161066f16a4352407f8b26002c004800d0e1201fc1f1867c80ff01fc203807900160034004870901f21e54217845b0f120324350840f0876102c3518007002a0374115833701020dec3ea45938b261a8422d878900fe101c03c840f0876102c351800b001a00243848007002a037406480f90f2a10bc47f856d04560cdc47e808091ff002c00680090e12164c0038021036623f602788f48b2701fc0058009001a16542c988fd12ba19f247ec24d0102088c350807f080e01e4207843b08161a8c005800d00121c24003801501ba032407c8acd066d1f5601a86de8d43002c0068009000e005403f840700f217cc36f85ff088f00d404043e389f62b3a10fc2a9043d0dee0058009001a2bb203fc00d088d001e3ea845b0f121c3c005800d001200dc010837b0d460f8c350808100f20374384807f082a10ec56581ad0b561e542178455000e26da03fc00b001a0024384803700420dec35183e300f213fc350808108b61e2406e834d073203e44ec8795035a10bc2f6807f124d1f561bd86a309fe002c0068009006e00841f184b9081603e41ec89d90901122e245856c8df311544db437b801a002c0048709159e002c00680090e120cac35084f314f623d4279860b0a5e130c185837b00ae199a350c00d0016002401a844d125213cc3ea448b891203221f1c41111fd063e01a818e826f248437c40dd87c60f74005800d001200dc01084b900c21c24350870f07be0f841f280790d4610ec47f801511fa0374091813700f6187c040878901f203042b681e70f2a06b411284610bd60a542458a17058923f60058009001a0f8c38486a10e1e0f9447e48ff89fe2a6a47ec253087523d62c2844c8d4300341ee84478012002c22343e38016002400683dd088e053c0058009001a1c3c1f187088b3f09342cf41d383a6230c21b87e4895b074c350413d8b0223d429783028227094c31a8a29022604f2194c37f15ca112a0b8c4ad02e20ca41f28809111628f444743298fea0ca43f044ad9016227451e88a082e327140b887f5065328f43fc41399072229c44a87ff10d6214c07fc3e508f501ae194806b071a12b425980ff027123e64d58049149123be440840111d2236c40e822f066e10bc44a436f899e134418b8315005a23cc072836f0c55133641c84cd08ae287c39348cf90461f8c415840110021d5419b842f1049133641788390bd2150c569433783ce13841d2803b025e126c36c86db0cea1abc4e78971066e133424148bd88c2271a454c8ef08ae22d20dbc1b710c51a8635087fc9007217441587f10f6e2112350c8690d4220da066c85d101e03343f847ef8fde216c40680cd845e0332350c8ef14561a8424547e58ffa21a441b889311de22d409783f708ae26e449347dd9136161c441425d88f62094097847b107220a42f6825d085e26e21c8ca5307222c023bec5cb0ba211843be47d98ea2225a3dac8ab0b0e22120fcc1f90f4b027c08185c48eff1fb444c89a310b11df645285e110b11aa61c8820c8aab185c203859688ef11dc4bf448d8b52238221ac82b08ae20a2218c9ef1602172a1f5c633135215521d4c2510b350c8605683eb07510b5e31a82d71451069e0ab80588257130c2c785c4810b0c5418b88f8805f10d40954001874a0e1c24686ad086a10c448b877f0286069c177841b0c56190c3c686a900020c84042802e8d7f1afc4484779911222ac21788b8886f10dc45a88c3085e224a3b8c2b110e60fec3f8433d867a010a3a0c9650e3a27ba1b8c42706e11cc602c853113e91c5644988a5116a10bc317470391ca235c48288de851b076c1468a7e8af7104c474855f0f4a18340ea433f8f1e07b20e6c3f9098601b40e6833f0ae10fe62618a0d0af60cfe19f8a2c82ff08940b3817f133903de24388a70f1e0c7a06fc17b00860fe44408895090e0adc57480f70bfe2ba427780df0db6273c56288db0b460d8206fc3a50bfe121c4c9849b0f1e048c09787ff04a618d4207883901be037411280910142236c1df816715750fe6440889507ba0fe41fd83f311da1ffc462825312890436086872314a217c447e8ac8821b291c4c5858109622022085c10d0216083a180c89506022342352c00d0012002c352466990c221dc562881287fb0bec1df43f587fa1fac1fa87f08c8b1c0c45d442b82aa10ac4f041e583ca147c2b340b18f1a15aa017c0b10c8900ae017802b07921e2a0f1c51f03c6159a24cc12f0fd110fe2d387de82e31f8423d8800824f10fc1d2817109060c5c09384988333159c28781d90331180e198888e8bb7220c447886d154a222a2d9c8bb110e21cc34d88988b231fd43f1896f0fc115d62ba81c7838e03ca281c1570989136e28b8a96876319a4479432d86220cb42c84127824e180a074c0e9076112a643087e710b221544028489104112962818596894318244984489863214d40b3890288fb18342cb44798f6a1d02238c841107e))))) (q (q (q (ReplayFast.packedGroup 6 0x19c0ca8b190aa6063c0ad818d81422482033c25105020bd40ff818d03120b840338920854717fc1d28020847f17442d185f083bb225444388850c0607720bac4c30a2e08f425a815500d209e40ab85d5126e176405f8063079e03e417c85bd06a2144c1bc86c906d61814036817504320a240ea86b3047e161422f8335111908fe520833511c101a611e827900d2047459f4203896a080c13c80d515a101c6277817b0cea01c42ca840f0fe200ec11f885d045e11d44b8814d12220e5a11fc40f0fe205ec4c586850cea156409d882b072e08ac3e28183029a0ccc422820d053216a4462413b881e16540be80f90b1e012c48882a704f2018c0ab84bf079e0be407e813b055208fa09dca8f0eea0b9207ec0fd027508fe15187c7054a0d8c1ac87b30b6a000c11f4071865605ec02184ef13160cdc4628a3900e209344d0833d10560b5c1a5815b043a086416c87c703fe08040a884bf16120c941c983d28697093402588bb118a28e43e284d5062224440a884bf054e018c17c836507a60d8c240433d917613bc3744071866e231451c88bb09de262c33a855910ba079c038899d105501c642e832b02f6010c0898975047a1fc403e814d00e207fa19bc32b02f6010c27786750ab2023442e83371056044c4ba823d0fe200ec117897102b6174c10c433782f6262c34282090c8a16c40fa42cb85961ea2171c3f515f5096626f87fb11220fec43e425591a222e422b88aa80cf02243ae40658c1e24c2031c06300ce0194002407b80f61fcc1f2889a845b2124430882f0f6e1fd210fc609126506e611e824d00f504c63b787270dba118439086630c5a1bc432a8541053209a4098841b0a2104c6098851f0a1d06ce2d085a50b4e168c3df8841113e225c45186970bb2182c30688a10f1e22642a08ac111061c84393842f0cc61bc436e87471326245c4378a07113506b623087a70ba1062e11d8a2882e717bc2d08b34829f14bc299400b944a243c005413784960a0417140c99046209407c8829026e20ac30d882f1072150c2708173029e177441b80c90242209a0b9c3fb07c2295c3f1414f904a03e44148137105620e441788bd104e032458e413790720e942f4842f07e61332090c461166503fe30680ff09e614bc0f784c50b320fa40fb85c481ff1694414860d107220bc41980dd0a86292c1268ab31046166c41384e107ba11844df40dd907220bc41985430c1a169c410839101ba1c8c4c580ff0b4620c44128a59024200a441187b902c203243aa808a8243183455b40ff8b4e20e441788330a860374391898b09ae13e441184ab104e2094064c32b0b42101c06440dd84b210c2064c8390c1a166c111859709ae208c41780c9105a13cc27d88331002150c2d3881f049a26c441082590fc627bc3a087230cea262c23a8a7d01ba168c41840dd8e761ebc284872b04de09b428e87c0819312dc4f6409788c226ba040c40708f901fe2fb888e80f7226c42f8579108d01e62af88e88067221444788250066150c0c74061871a0d2a01bc24d04a2201411e822304ae1b2c34587e71042216405689fd042100d641e886f0fd221b407f8822806312f40dc4021825e100424d40178da6103c08981af0172062c19e83d8802b1464444400d8076025a005c22d1425002629f82ce800b002c0068009000a2b1c0a7400787d21712002c00b001200340038015002e00140d685dd0dbe17ac22340058042032400b85d9001600240068007002a257400284e30ad9008626b8005802e002c004800d000e005401080810bea0012010c4b900f61e2403f870f0192005c0058009001a001c00a80dd011a00d422685f300f22af4208843b0e121a8c0568173063215b41e48167069e1b1c2ae8a68802f00340058009002e1a3425c807b0f1204dc0d680370102001c00a802100c203242a184dd0cfa187c09086a2802f005c03c800b001a00240d986df0c1a04dc0d68037010212e403d8789052a01fc38785a50f2a1cf43918685088210ec129849f00621a8a0d9c137035a00dc04084b900f61e2414a800b0012003400380150b6e06cc2b68225043d06ce01b8007001a002c004802104a206cc27d8ada843f09540644137802e01e409b84110d46104c21d800b001a0024384807f0e1e12e403d8789091605ce25c807b0016002400680210f722b3a09bc01700f2181c006800b001204dc1d4867c826f002c004800d0972018409b807f0e1e005c03c860702e602b434b843a82e703240b38037010208940058009001a001c00a84e304221a1c4868905066d00de01b808d006e005c03c861b02e6167a0c7c74d08c228620b9c00b0012003409086a309f2063a090c1ad0063032403f870f001600240068007002a03740184037806e04842ca807f0e1e002c0068009002e01e438484110d46104c21d8007002a12e4030821f0f12032418c89eb0d8e24340b086a50b4623d2090c0170d5601e201bc1ad00fe1c3c005800d0012005c03c84110d46001c00a80dd019200c607c88bd0f29005e00b837b0d46121c003800b001a002401b802100620d2c09084a10101048600b85ab0f2a002c006800906f61a8c384842f082a10ec03f870f08aa037425c8061136e04da018c00d001600241bd86a309f2005c0908004802f002c004800d000e00540d680c90a8601fc24381ad0012) (ReplayFast.packedGroup 6 0x221c15887ea838f0a442f084e90c7e150c18a89c90e461c84392898b0caa273c53e8267059e29d429087a0808b069c4368809111613a42d4888301f2221444581a710da168c02a80f304fa215c13b883f0aae224c44a85e105220acc1f3861d0a7a221c29382d509e6185c02282e0834f01542d1855701e609f413b883f0946202427c885704d6224c50387eb034e221c0e389ab0b32220c48f81c90c0a03e444a878f08cd07263f58857110e04bc44984f108d6188434e85ab0dba221421b862e838f01542d180f304ee20fc2ab81f705c207ca0d3c5a300aa03cc13e88570aae09dc2518809140e1fac11784f9082206c42ea8597112a0e442ec81c681e7168c2ab81dd034e03cc20881c903ba168c2ab81a701e613e420881b10dc6215c2ea8825112a0a5444985e1044e165c0e3c617111e222c412830f03ad06c63038596834f168c2ab805504a609fc0d381fe81e716c441f80f303ba084c447886d0b46155c3b0880909de1fac02a8247029a071c0d8830a848f224c2ee84ef01f2222c44285430566220c559885708ea244c4e441c78b46224c2ee85570ec220240ff84c9047a093428b885713e21d020d8c1dd0426223c43685a30aae1d8440484ef0fd600ec44982f3038e07fc11e824d104a215c35b81b0838f2a04109888f0b4621b440484ef0aae130425f85af110a21b42d185571126222c123854308a2071c27288828427168c2ab85270a6613cc30b89370b5215542d8821283bb168c2ab889300aa221c138815702aa016440481dd01f209fc44287eb0b6216a456f883f112a215c158c45708cd077616880550b46155c138815700b20554443827f056213e40ee42b18b4601542ab827102ae016413f82d102aa221c2d8883f03e6080404d82f703bb0ac4404888f10da13bc30185a31126263c07c888b0b5222540ee854305990bde2d1855702a2018c0aa87eb1012221c18289ab01f2222c0ba888505cb0c3c412822b104a1fac441843d12fa0c82168c0550b46155c13888930a2e16e417b85b102ae01640a884c304fe263c4478155101220fc17280630136080411e824d104a0b4442b42e58fd60bec44788870b5e0c144368603056213bc1728a4285ef168c44980550aae09c40ab805902aa20242c184d709f203e4301886d0f76223c290874b01d6148c02386a7110e09fc3f582b100760bac172c63b0db616a40ee427f84a609fa138c5a30aae09c4170c527142909c62d88271107d0b6627d80b51422131c1a2802884e3168c0ff81f3847a093413841cb85ce072c0f942719126215c1388825131e223c128880905a31e4444542cb93662722153cac50e3a27220dfc86d09d21764305860f0c1a054c447860310ae079c2a189d080ab168c02a405b89f21cc202ac5570a56015418484f9098501562ab852b0436202444980f9110a222c3c3886d09d2015450784f3111e0a9c44384370c06263c2d488950a86115c2e486eb092e1c8c39087250e4e262c33189cf0dba134420f8ac5090628d40df80ed0212016a153c5570a56086c02a8a0f09e6223c43680f311162024274889301f222142a185dd0566220c5598857050e172c391898b09a2056c187823d035e2442143c289052a0b4458e40558aae222c15384f3111e01542a180f38b52225203ec6490766221a02ac557054e13cc44784bf02a20534445852b0436202443684e9112603e444285a90b62225441f85dd0566220c03e806d1566215c148863f06220be402a406d87da0e0c1db806d071e03cc28a407d911603e4442886d0aae14ac10d880909d216a444a82a709e6223c44985dd0566220c2d88151029a0d441af82f700aa221c21b8457083a193c2e440559126177441f805700aa2acc203828710ae2bfc10082710522079c03e42b38956263403742a78aae14ac44984c30e860dd4123c88b0436202443684e901f222142d485b1112a20fc12381c711061b4c3f582a707ba101c44381eb08ae119c2e488570e4e2b7c36e81dc854f16742cb85d5044609342ec8783104a0c3c3bb41c7863211840e389bc848f16a444a85b10a7a150c28a8575111d071e1ee863107dd01f61118253057e1fac34c867500f901162b88573075601140e38514802f091c51481af12be005a12fc60d0d7507b630781ed118a24c4095c24d05022ac40ff84bf097a055c1f4812a83db169445b84550782183c2d1825f1102090440e88db07660c6427486c703da243452f85351071097e30784f912610786487899c832b21ac0f3812f07ee15642438545116e1e3c24a86d70dc2198c31c841f0e5e097c36841398b4e121c396813881ef03dc21788b68313234c46888cb143a21d20a9c60d0c02221c22b8894823b140427d811d0b46009620983dd02a6232c43a88c70fe62324416831902c202b4012415381f2104c2d085870782225416c8aee823b03e4209848709f6163c12883dd041216840a98ad1031204740ca887482a70f0427d85a101f2140426b83dd12d20a242d181e10be20b642e887230d5a262c2a88758823b0f0403380f90a0213ec26b85a704a22ab4547892102a60a24050811d07d20acc05f85a300da0224242820105962a9c1cc82a5054e0b6623087b4854f236c180855a854b0f040f683c70be224b20cac5010b1e0f042d383dd10e621ec43b88711046220420984610a86)) (q (ReplayFast.packedGroup 6 0x222c442801500aa017c443806700022254046840b082a009410f84f9005f16842ab400180be221c4458015101200cc44784e301f22214022888d0bd2115c319830f048600bc4d5840b000225d2017c045111600cc03f888d002a2024447805f110e17a427180f9110a115c4b18725139e078c319830f02b6220c017800108de2484050818e805f011444685e908ae258c391898b0a9e0c3439086f1128e1c9c36e86ad0e961eec3c38a5b13aa0f743f5818f005e02ac053854680cf224402a805f110e00cc07c8885008a21b4033888f111622342ec860f0c12224c44a83c308ae12ec37d40679122222c00a8033111e011402a805f049a2024271888d0b32166c2828067120a176c09d830e80cf22440198015111603e4442888f008a01fc02a805f110e0cc412685990a0a12dc2cd83dd10da2024271888d0e961b9c376898b0de218dc32486ff128e0ecc1e1888314761fac01d82eb0cde162202fc61b049a017c208859a80bf017c44a80f9110a2acc44184610066223c4458045111a21b41b986c50fd5017e30d888b002a2024019888f09c601144468abd0fd616842ab824d15622acc0f483dd00fa220c43686ed09120c643248b1d07920aa42344055912200cc44780151012222c022888d10ae015441284b10dde1a2c02f89dd00cd01564488015101200cc447885703ce222c271804500fe03e4446805501620da405e8893086e08f428d878103561bfc41f898b0556056c48240bd9122168402a40b18066223c05e85f5016102f6303888b002a2024019888f09c6011444680bd00121bfc4c5807d12e902f6019888f008a223428d80b18b42224a02ac015101200cc447885703ce222c271804500fe223444a85eb00aa1bfc3918781139201dc44940558066223c42b88950bd6005440481e71116138c022807f01f22214446874b0f0e262c3e8805512ea0f7403e888708ae258c4ff87250e4e1ca428f89cf0dba18e40588ac50fd6275443640b188ae17ac09787cb005e0a5c368407d8822101c2ed40778b4e20fa02ac015101200cc447885703ce22542f5888b09c60114446898b120a056c03e849d0622015403b407d911600544048033111e138c022807f111a224c547878105121bec49c82c880ef00cc000888b002a202444784e3008a01fc07c8885111a06fc0a9873509f2258c3b38725069a273c34a4055911600544048033111e138c022888d13161f443568857112a17ac0f3807f01f222143a5878707ba0154443862108ae06fc4b189ff082a102c39287270a3e1fac44189cf0dba00bc05580b08067005407c88851116011444680330bb2182c30286190c2e155c44a845f10ae221c21b84f308ae27e439187270d0a1b7402f85d5047a0f7425a849504f204bc05087eb031e1b4c441405f90122094187811e806700cc00a880911160114446859b0b2e088c26b84f30aae168411e85a7049a2254412830f107e289448786a88067005407c888511160114446805f081e101c4438077007e168444a84570066243439289f900fa254452f8243009624440a384788067017c203888701f2221403b803f0b42225422b8015101200cc436840f0fd600ec44584e907ba0114446895302b601f4391865d017a215c117812f031a034205ec03f1266090c02582f5050202f43de85c501fa15bc173407d808a117c44a85d105122a3a03bc05f080e221c20787eb002a2024445803310da13a41ee80f9008a2234412822b00ee289429a88950b42224c2ab843715be215c278812f00fa1a7419c85ad107d01f633086dd092a126c229832c80ef0054404805f081e1fac412822b11160c3c019886d0076101c44384e907ba15643c386ed0dde18dc0c0868b073606140c18907042207040d4810f00ee0a2c4c08067907e16b444a405f806621b400a880901f2221444588830632017c41284890a6a1fac376841300f9017e022888d01f222141ee8883002a2024445803310da13a418c8097112a168401fc55709e624da019c01501f222144458411082a102c27f8887126e00963f582e51011005601f8557002a1404305895c802b019c01f82511112155c44580f9008a223c000801509b2168444a802501e60f7402f89f7082a00cc44140f3807e00041d44025911e17ac2f48857110e26842088025080e220a033c03f0aae019c2d0889480cf00fc2ab835d00021a7c4ba89371116222444784d9008a005402f85eb0bd2215c4438217080e019a02fc86d008a222c03f888f01f2221444682b31106101c443860308ae274a000c88b1112223c26c8045002a01fc2ab85a7107e03e4442888d0e961eec3c385d90c02183c3068153112a215c527888707d627fc14882cb0e461c840ef81190cc61bc448b80010e8d01561ee85d90822181c203886d112a22f4441403f807e091427d8380807f209427d8251016a0554508803f0052015406c8206807f09440aa84fb016a00fc16c405589f600a402a80030a6e086a02ac6d3110621b407c888511160114446889300aa017c380888703d622541d9892b0dc90156369888310da03e4442888b008a2234447807f05ba05840608973121a225442b8725052a1df2022c5a30aae128c07c8885111620240d3886d0b460154079827d10ae09dc41f826b0aae224c3a587bb0f0e01142d48895038e223c27985550da6) (q (ReplayFast.packedGroup 6 0x230435f800a80cf00042c080470b46237c2d088ed0a92169445981211146169c427814f1032176430886130cf6230435f8867001729bc31983f300161c9c0ad81af0dba268c3fd4033800216042d38047109e169445985a311be1684476814f10321e7c3b487d70a5e13140a680330bb21844309867b11821afc4338a6f05221c8432a8663083a107c3a3862d06a60d5c1aa80e304ca09b402fc7a10c4e28cc0a240338a5e13140a684c303de00042c085a7008e213c2d188df0b4223b40a7881900660a0403e85c50cf60dfc02c810305ea080441a82230532235c2a48ae3120d00ce00085810b46168440c85a500de00cc46b4047829e14bc56f860b09e6165c0f7806f07f207340f840338002160443388ed166a00042c088df0a9223043cf87690fae161c2c288b30d7e115c4fc87210caa198c20e841f06a60d5c1aa85a7109e0a443a380e501c60994016826d028a011a005c8ed10ce20d40b3822513021a1439189270b4a22ca000c0010b160b4c181805f09ae298c4428033110e02ac44a84570bca002c13d8281107e215c53787230e1a019c44784f709ea202405b8ad680cf00042c5805f14c62214181800b04f620fc05588950502215c148826b0066221c22b85e514de1c8432a826701ca038c13287290c721c8c4c584d711160b4c3a587bb0f0e150c3e784cf09a220240e1814309fa0214436400b9116017c26b80ab112a002c44785430066221c00085e50b16298c44284570b921c8c4c584d1099e1c8437886630caa0b4c181857d0e961eec3c385a30b4e223441f89470c5a029c05e807f056e02c40338651101101fe315829b0c8e1a44139826701c601fa05ec3550636144421181430f41029e28f819b0a1d01fe31386470f86192c348819d04e6099201cc947099e107c20e874701c603941c48357014d002e0198887000202ac44a85e50b16017c531888508ae135c44582d3060614bc27b84f5101221b42d185a70162223441f885700160e7c3198613104a220c0ad85c5046e0bd40d7804b0f7900ce00083030b4200042c5805f14c6221426b888b05a60c0c3a587bb0f0e225403f803304d609ec140883f10ae0a442f385cb0e461c84394898b0caa18e426884cf04ce099407280e30386050c042886d09fa13d440487cf111d00ce44a805f0002162c1698303017a03f442b803913c22024086852f0065043605e800100be0c0c2c582d301fa215c01c81ff04761fac10288950bce222c03f84d7021a169c2e281f9107e004404489c909921b3439f872306761c341eb823311050436000805f0606162c16980bd01fa215c01c81ff04761fac4f088090446222c03f88950c22223c0f380010bce162c531888509ae222c181874b0f761e1c2d385a3107e223414889c902321c8c39087250e52262c37889cf0c721f444a381a103ca03c416283870c9900e644a80010bce0c0c445807f09ae162c169814d02aa12f40ab84bf10120fa411885a70b8a168c41f8611111a0a444e4888f0a0e046439187250e36079c1888675139e0f742b58187073200e41a340fd8c2a08dc079c1ff000f12f40ab8006817b0004181888b00fe225402f84d70b160b4c41280670b4622342d3883f0016253c404407f8b46117a033c82510ae0a5400085e70b160b4c114805f09ae222c3bb85cb061e1c8c0aa84fd0e1a07fc2c6824f09bd017e44580010b160b4c181874b0f76019c42b805f0a2e14a42978537027a223403f888f000617ec2d08895006620240aa875702022094114824f0fd60e9c14a87770e46046419a868505de0e24107829f014a1d4a02fc06700be0004181888b10ae162c1698a97101201142d0806f016322542f3823109ce162c2d185a7111a117c41f82911392002c08c8723104a0c44386858d05c623c420680b680df18441f486670b8a0eb4001405f8002222c2c582d3152e20242738303008a019c42b874b0f76223c2fd80ab112a150c2d185a50b4e2234442883f00be0a444e4886d02321c8c39087250e521cc438686f1139e18e4075894703ca06840378402815700042d08302811b079c0bf404781c21e8402383570dee149419a4067911600042c582d30606019c04640a78a1e147c2a3408d80fa221c2d085a30b4a169c0228a970986131444a888d110a20fc40481510bca115c273800b0c6620940ad823705ea087404880a116120c1c182812d10da10143f5407d850218542e2804507d1019e00083030502222c2c582d30a2e14a42978531027a2234447807f00fa169430a8135110a16842d388950bc6019c39187251316273c482856702b607640c88941061d01f600083030b160b4c29c8537025a1fac294888b0a5e01fc447888d027a145c44382e30bf201f40aa84c1101208d42c687110e162474020849d0622273c2b283990692180a03ec88f0bf222341408a6103fe209412485a10b4e043203bc09b040901be2fc84ed0462079c0d0858d091e0b12033c001060618542e5806f051217f44418977046e0bd40c581350e92027a02fc5e30afe08c40f3829113921c8c39087250e5219d438686f1139e18e42c6894703c606840788643065e19b40c381850282007202ac09b00c5011629c850280670004181858b05a614a428b888f0bf613b41e889650df624e44e48076804b08f4556401589de2b12000c89101f2) (ReplayFast.packedGroup 6 0x2c52c893708fa24c42cc84110722088c1ee800d08c2216c42188af0fb220a42f58ac1132e24d2006c5a7001600dc2f580350b9a1c8c342800b138e08b2005c0010b0e16142c0800b11ca232c47385a7109a003445f85a50c1a168445885a311d2005c45084610036296449b87f910660f9423d806510c9006e45084d709f2064c4e040178b4223a430685a30b4e0204559840709ae13ec4ba88d5107617c440b81e11065003600085850016239c2c088e5001a03e44588457008d0036243800b00021614473858111ca169c4268587119600343fc83f70036135c27c84fb11aa03e440b88b1085e00fc00b860f0b42168c47489c111ba166c09d883302ce0a641158a25121e11b200bc00d0002002c2c088e50b0a239c3fc83f701f222c421785a7109a005c023c5a111d100fe27c887b09f6205c01d88d509ae169c426879b0fa61d94111824d047a168c432883316161fdc46e812f02ce011a00dc001001600343fc83f70b0a239c2c088e50b4e21343cd87d30eca006c43d85a311ba235407c88b1085e00fc111824d047a094443288331616205c35887f7025e059c01d80478d0e1a2434289670dba1b3c0c282bb092900fe0278599002e1804474401b801600042c088e50b0a239c00687f907ee00fc47485a7109a161c46580f9116210bc00d80170d5a183c3918937047e0a64419403f8b4e21343008597126e24c4205883310ca11ec450401b8ff2121c2d3884d11d2005c126860f135624dc16d40178aee219455a8a6e801b121c00580010b0a239c2c088e50b4e21342c388cb001a1764307860110ca23a453787230d0a1ab400b86d311420f7c1e28a070da6258200bc4f909f6235443d883b0d36005c450400d8002002c2c088e504a6121c2c288e70b4e21343e987650b0e232c2d285a31362127c45888dd1436228443d842f0e3e031c40b84d711aa262434d89bf0d861b1c2a58663121a107c20e84d301c603941ab802c801700042c38581001623342ab85a50c16003445c801b09fe26643ee8797007e12443f9403f87be161c2c088cd0c1624dc41685a7108e169445580c3064201ec0dc86ad00a2168c39188d10b76261200dc0010b0e155c2c088cd0b4a00343bc88b90b4e182c43a83f3007e276c00d85a1081e234412a87f3008e24a41268281009a171410081ff02061ef4225800f00ae0562026c281041615bc07d8200808f217c57a85ed0ac5006e00085870b0223342ab860b13b6204401f800d117221d41f985a50ef2169c42388ab0f921e4c3ad87dd082e1e5c06180c709ae231c39c89bf06321b0c36389430cc6243420f841d0c5a134c07180e507160594325802d0cae0bb400d83be807f00042c3800d1172155c2c088cd0c1625d430588c7105a169c42385a51156276c4d0885f0dea1a14391892700671684468400d8002161c2ab8581119a169c42385a51156182c24388c70b42168c4ed88d10b762ae443a81790242226c39989750c52243455986870de9002e00085850b02002c47584f3001a00cc30b862303d20ebc2088a59049a01240354033800216142c088eb09e624a40198b1d00021614461800d0b0223ac07c88b511b221a401f86050bbe1c044cc87fd0eaa206c4528167015a1d8c190403f80021614019800d0b0223ac07c8a0703a500ce0008585118600342c088eb01f222d42798a5f0baa24dc02e886907ba102c2ec86050ffa229451581d5025e1c5436c86d50d5a24e4059874c801b00042c2858111d6236407c84f310fe00342ec86170c321814461843703aa0fcc4548033094608f425a85d510d2236440d84e90406053413c80a1007e229420787fd025e00ec117804d165d00fe18c83e7153e0a240ad821880670754000858510d216044758b1d0fca0a5436983e711490036000858510fe160447588d901f213cc01f8b1d018e1ff401487b9103600ec2748489045622942aa8adf03a6003434385ad0e3100360b38967121a06144ce81d90a7a0df423f85ad0559002e29780010b0216842d185a50b4e053c023881911da237c459884f0066135c27a88d710fa152409088a300ce002c14085c5001a19ec037841901561ef4007808e81570bd43398835044610a204ac90f120d023e3de801101120e5457f406f89ae092c0ff820102ae054425f8099025a018c1bb82f90622133c48687250ba20a2414c8a2910690036140844507d2055c04784c903fe092c0dd400b800216042d188df0b4223b446b85490b4a22cc43e81211146169c42788670522002c243806f124a1744229800d081228c41e9883506222c3a006c46508c6114c14880010b02152443e812111461e7c3b487d70ff60964117803b001a1f444ad8a7d01560c44042865b012a0f6a006c6ed0dde18dc058800d033a05940ed81c481631bbc0c086ed0cc200ec1178311062a0f6c05080cf01a2024c15e802d030902ae23284530a921f444ad8a7d062202141ed80e501260284043406f852200042c088d70a9221f409088a30f3e1da43eb87230e421974342898b0caa198c3d6895312b6056c1888315062e06bc3fd8259045e00ec037845308ca0f6c016809581421d7a037c22f007602543e8806f005a0dbc072826d0336098a037c12501c6034c1dd841e801700042c088670b46237c2d088ed0a92169445981211146169c427867b02e6)))) (q (q (ReplayFast.packedGroup 6 0x11dc1ea83d70b2211cc18880cb000a133c0cc88130a2e242c23a404d8016218c4308805012a0a4a00fc00d155e007a01ac00b0ab2171c2a283910099007e00f8034809b002c2ac80010be20ffc39187250e4e1a144c589cf0dba19140888669132601344ce8434806b13ec27c84d7001a169c00585a10b4600ac140860f0ce607fc0a684bd0b8a00d4216808900aa1ffc46d8881103a20e401d822b06c226740b3869280ab002c2ac80550bd21fc44158845101e19dc0fa822b0849015600585590be201543f8882b108a203c33b878480ab03e400585590002032402a8717009e1c8c43b898b15b90156229845707b6210c45688af06220a6408c404f8ab2085438b404d80160004409880d100e115c50e402b8b46168407c84fb09f2135c2d3800b0ab200042a2839100560ffc2f887230e4a1c9c342898b139e1b7432281110ee619a43e684830b220a4c0f382a3085e203200fc00d01f213ec27c84d70b4e002c2ac804b04f2244403180a1097e16842d1801f12ea04ec1e7854505f20d4401585f1009a21744228873101e005c0388722809b002c2ac85f1000200dc01fc84310b621c4153880c806f10bc22b8b150c9e1072015c54509f613e4015403583fa1e9200fc5a30b4203e427d84f909ae00342d3800b0ab21764307858f0b820804048801f00571ffc45b88c511de21aa00fc0010ee2002c2ac85f1003e114c1e983110056197c32c890d1272133c51183fe8057033422b87ee803f002c2ac85f100021dc458a87230e4a1c9c32e89cf0dba03343f78669085e287424a849910a90036006801f047a00ac0be803709f213ec0348279082e02fc4ba8089006900de00f823d005605f400689370baa105c215820302ae016c1428201006e026c2608174806f130c02d830500a900ae00f823d005612d401b809d013214c4031804509860c1c02c4037847a24dc01ac5c1040100ae00f805d006a171c006800b0ab200dc2a2846f047a169c00084d709f603e43c7803f0f6209e405085a3162a17c439187250e4e1abc356898b139e1b7403985b300560f1c4f186690e9e21bc09384ce807f169c0068035003e08f4237803700ba13ec07c803f0b8e1e3c26b800b0ab215142d185c1162a17c44ba87230e4a0354356898b139e24842d9815b09a219a201fc5c70f1e002c2ac854503fe08040a88279014203540058559000216042d18b150e461ab44c583c70056175c4f1874f052206ca01bc23d0502183c49982f514b609040ff84f902a202ec20b401f8016156400f8253006e0a04307806509f6252410080db01ae055c0e58136806f00dc00f8a07006a171c006800b0ab2151442c885d10aa00041ef845d0016271c4304037806a171c2d38391001a002c2ac8545000203e4249878f0e461c9c34286ad0dba00dc27c84fb14362c342d985d70222264c217880d13ba22b201bc00d006a171c00585590a8a169c1c884930e4a273c391898b0d5a1a1407c878f003e094c01b8a070b4616cc2f8803f02aa1bf408280b501b2081c2e1821a807f002c2ac86b1022219a44df8340806f094c1ee859c803f00d401f800b0b4e003448f801f009a11742e385590a8a0e444c887230d5a11c412b80f904ba1f8c01b825102aa0b62026c5c7072215642a288030d0a1c8c249401f807e003448f80350b8e169c00585590b4a168c3c7801f079a1fc44158845053224b44b6401f8b8e1e3c15b891f0016156400085850b0217a438b87230e421c9c35686550cc61bc436e802b14aa11c41d18799003e1d44217862d08920e742f8804d1062029c03f404d8bd225b45138747026100fe01a85c7001a169c00580010b0a1e2c3df874f1132210441385e9007e0adc2d285a3150a1e3c44f842f12c61504023c7210caa198c378862d083a029c4a3835500fd00fe2d38841006a0a64005800d113217a448f85c70ab2000407c84930f1e225c393842f0dba1dfa01ac0350b42229a01ac00d001615640008035007e168c2d085a7118a07b403c86fd027100fe07c85d90c1e180446288db01ee04e45038880806b03e4006800b0ab200d427d815510f210ac2a68601067e220427088da806b00d42d081ec806b082407c800d0b4e002c00080350bb2180442988c5103a22dc46d80f7085e0c740ca87fe806b003407c800b0ab2168c49b84d709f2168419f400d8b4e002c2ac85a10b46128c006881d114e238c0f6857b10d61ffc0f3822f11b6157c271823d10962444440814d02c200ec48a8186801b002c30685a3001a227c2a085a71082128c4058559113a138c01a882706820a64486808b0e4a2b0411181bd0b320a040794035801a128c405800b113a138c30685a3113e15042d38841090e25d412f8937047a244436087ed0256053442c80170037244c23a400d894618342d185a10b4e002c2ac800d09ae13e400d8461025600d42cd83dd082605f401f827901420a945118b1913520c6404b403f8c1a00d42cd8413001a04ac00d846109f2128c2d185a10b4e002c2ac80ff079612a401bc75502e100d6006812b0036118427c84a30b4616842d3800b0ab2088c11e825301fe0f2c0b884a88037168c0058559001a17c427c85a50b4e00044218871115e22b41f0831902c21bb448686490e4a0f2400b885b05021b1407e87d8802f17ac4e4400d8c1a168c2d085a50b4e) (q (ReplayFast.packedGroup 6 0xf9458e84ad0b5622d421b86f8802b00042c2800510d20f9400684f9082217540d88b1d03aa271423080231169004e00280010b0a1ff4006824d02fa004c30d81e88027001400684f9049a01440008585114a002c2ac89831456001400684f9049a01440ea82b700020f942c284a31036004c58e80150e461ab456a83c6802b001400580010b0a29c2009c00107ca16143d187db001602b44b6822b0d961ab43458723127e0a7c48485c905422362006c0010b0a001400988a5001a21fc46c8015126e2c7406387fd005212243dc881a802b00042c280f9116a23641f0800b0bb222f40ea8607118610dc22a831e8027003400280010b0a21fc00585590da600a40098869002a206c1288155016a065c02481b513c1005600580010b0a236427080f90da61ff40bd801b002a19e400f86dd118610dc151401f880e06c2009c001000a161443f800d049a2acc02888d901f2007a006c0050002161443f800b0ab2135c27d88d9103600343fe8013002a00841268ab30c12275c461813b074a2c740b3802509621232012c22b00760fec37686ef0cc218dc0c0868b1486061410683bd03b20a243ce80d2804300042c2800509f6206c46c84d710d2006c338891d000a135c000858511b213ec40d8869003619e4330867112021ff4117801500760fec3ed876d00161564010823d009605f4031827905d202842d480cf01a223841608093024a241418b802c804300042c280051036002c58e8719096216c4470401b800216143fe822f0076002c23a8971029a056c0b380251639005600085850ffa206c07c88d9001615640ea84af003e2acc4348443002a13444ce815b163a2a3c11e89110512053400d85ca802b00042c288d901f2007c5598014803f075400585590002161446184371306008200ac90d0e4a1bbc0c080010b0a23640058559095e075440d8869088611d42e5814d050d004e00080050b0a21fc00687fd07f613ec40d88d909ae002c2ac88a509120c6458e823d02fa09e405083c90d8e243457084ab0b5212ba006c0010b0a001407c88b509f6206c46c84d710fe002c2ac800d114a0f8418c80130d8e1ab448686d90956134c29a84af02b62c740608a8f118610dc154844f10d1004e000858501f222d4505876b03aa0304461400d89f6010c07c80050002161446c84d710fe002c4d885d9001a004c00a8b1d003e2acc54688c3086e0754010c8a91439007e13589b10bb213ec40d88d910d21e442d88850802b103c4d882530c6a02e416b8113094e0f52009c9b104a600042c288d90016238400a82d70026044c30381d4802b00042c288d90016238429f89b10bb2206c2ac8b1d003e12c413a898b10d2052437f80c1002a230a006c9b10bb200042c2800509f6206c07c88d909ae002c2ac800d0b6216b447081d500262c740a4816715660d6c45488c2802726c42ec80b91531003627d804300021614002881b01f2236426b800d0025007e000858511c2206c46c800b163a2c7c25881d50dde2a3434587188027002c000858511c214fc12985b503fe0304546814d022621a40468b1c801b094c4d885d901f20014000858511b221fc0058559001a004c264815702a216a4100827f03aa026402c806306be01b417c861b06221d12009c0310a59003625f81fe800b169c006802b002613ec00280f9008626c4307860d0c02044c2d1801e802700ac006800b0ab21b4c0148065007e08f4009815513c20a0c024401381f200fc49b86010bb2175411e800d00ca00ac00986d3000202043b885a70b46080c025827902ea028417d85c10402024401087230d7a19741df80cd085e1fba010c00b0ab200841e680548043002c0008021085e016c40e80df10d5016e22b8a8680ab21744628017108901260aa8aaa807f0034369802b00ca00fc2cc86010052169c2d1808101f21ee400f402b801a169c005855909f2281c4d5840b0102088c1268049047a094401585d90c02008c02683110646168c02a80a107aa120408d811509f2011402d85c10b7e16f40fd810680ab0e440058559000201e42f883ff0e461c9c394868513161b7431c86450b9e1f8c21a882f10420ed4267404d80c20f4a01fc02b0c02008c00680050102169c2d1802b0c02094400f4035892a1b6436b898b0cc61bc431680388057003400285970816168c2d282510102169c2d0801e8043210c45b885b10e222bc406854109de0a9a00fc00b0ab2151400086b100aa073c2f88035085e00fa009c0131231001600685a70016156426b84f909f60014009817d0446093411e85950b4616840158391039e037402685eb07fe1c8c342820f01420f541eb8473064d00162d3800b0ab2007c111824d047a168c00280210b42151202ac645121e07d2010c00109f21dc407c84fb09ae002c02a806700ba1dec3d58737100a200440787e1102a2034403853f085e0e9401086d90d0a262c107849d02d605b405480a50109019e2d0839080bb135c005805d009a208202ec1e700ba059c48386870d0a243434c8905036e0b1202ec8cf1051015627d88bb10921fd45108861115a204c56c812f0da210bc1d0400589f6007c11e81770b4616541268223001a13e426b85a7001615642d080dd07220abc0e784330be201342f583ff0d061c8c39286f10cea1a144c589cf0222083c3b980a10f9a) (ReplayFast.packedGroup 6 0x237c2a0879f0ed21f5c2f58017066a1c8428f851d0cc61bc4288819d003a108c210846508c610e200ec0050002160400688df00161f7c2d088ed0a821bc4288819d033e1e7c3b487d701c603843d0862705e2192c18d88d680371a1400280010b02004c459800b0fbe0b4c2d088ed001a237c2a0879f0ed21f5c1ab835506a6006c00e814d02aa12fc40c807d10ce0a4400b87210caa1bc4053801f04ca09a4077802581c6017a00fc00b0002160400287df0b4223b400688df0a82005c39086f1014e1c944e7865503ce0a442f5835306aa0d5c243879f0ed21f5c0cf850b0f42159c2b4826709de09bc541401d800a00042c0801311661a1400d800d11be0d4c1ab86bd0fbe003c1f482fb00160b4c2d088ed0a821e7c3b487d7098a135c00e805906120c1c01080230e421c9432a86f1139e029c00f819f0a161e84133826b0b8a176430a856710ce079c13788190c4e020c4bc40238a82005c56088670bb20a042e2401f80021604002879f0ed21f5c1328269003e09ac3d08259027e23dc03140218b4223b4148829910ce20d414080fc803f0004132826904d6106c58983be803b1a1400d80050002160400688df06a60d541ab898b0fbe003c1f4800b0b4223b42a0879f0ed21f5c07582850b8a18544338291002e1c8432a86f1002a029c285826901c603942a388d6803700140008581001a237c1aa8357001e002c3ef82d30b4223b42a0879f0ed21f5c28b85370a62130400180150e42005c4338a61106a07fc0968299044609243fd893f041a206414f80a501e9005607580050002160400688df06a60d541ab800b0fbe168447685410f3e1da43eb86630de2029c2878627033e067431287a10c96119420f83bb010e028c05787fb106a027415a4013800a298a008c36d070a2a0a007c0010b0200143ef82d30a72011400780271165003e0008581000a1f7c14182d302ae14e402980570016011400785c50c2a219c00881e70029004600280010b02003446f800b0fbe0b4c2d088ed0a820a0c29c800f0b8a185443380170e421bc44a387290c721c944e786630e46262c342815703fe088c14882050bb2011426b805300ae0694243879f0ed21f5c2ac856b058a03c431586650d6a004c04f801106160cac01e88d70e06118c05e81188027088c0008581000a030c11d8133021620d2007c0010b0200143ef82d3008a135c141815705f6002c2d088ed001a237c2a0842d0b7e08140ff80910446007440c800f0496219c00b81e70e46006c275400f8002160400282d302ae1f7c141820503fe007440c8091085a14e402982fb001a237c2d088ed0ff606ec04f830506760d0c007808901ce2bfc45183f108c2004c1df88350d72088449c82890359007627e824f0375006e1ee80050002160400688df00161f7c2d088ed0a82005c39086f10e5218e439289cf0cc61c8c4c582910bd61e7c3b487d70ad60b140788399024612cc229803911ad005640c84fd061600444bc400d800a168c3ef4005800a155c2d180050aae0034306801c801b002c00280010b0e003442f801511a217ac00d88750aae156400e884b0822129431e401d800a00042c388b90016156400a84270aae169c42388c9001a217c46880170e421bc405386630e46262c3948af50bd61f243c9875b118e03e445582550ef2251c01b862d0e8e107c313835706aa00e428780e30f42192c2b08169038900360008587000a155c2d1802f11a2001400085870aae006c43a88c70c1e169c00588c90d3e01944d084d70822102c45c87dd0bd2003408b80a11531006e00280010b0e155c00585590656006c3ee801d0bb2008442f801511a217a445c8065003e2682010c01d000a155c00580010b0e17ac019401d800a00042c3801d005e234200fc11d0a090076000800500361f741f085870016007445588bd118d00762e3802280370cac002800b0ab200042c3801511a2007455988b90bd2006a00ec0050002161c00a88d10782155c2d3800b0ab2217c57a85eb003e22e4399860d010225d42cd89b109ae20b411182510fe6204454580210b4a22ac2328463003a168c1b8401d807617ac3e487930e461ca433a86850c7211d40c28707025200740b183b0804300042c380050aae007c45c860d13621fcc1e087330b360944408803b044625d4416808109ae002c00a88d110be17ac2d38af5108e1f243c9875b14de266c39187210e52058c0af86750d0a18e423a8935053e04a400e80a1014a19ac4cf85a30c96189445588c906aa0bf418982f0803f002c00280010b0e0054468885f0bd60cac2ac801b890e03e412a877903110056002802e802702b4115896d12fa24fa006c71305fd00160068a070002161400284a31036003427c80131356102c111824d047a165c4348b1d0bb2005400f81d5052a002c000858500361a143918a3e80370a545224015801a13e4009840b0b2e176400289ab047a2c740008585049a21a411184a300821ff440d800b0ab2230c02683f7025e236407c831109c6059c21b84d30dce1bb437789430dba0604345849b12e208441cc80c507fa23e2009c005000216143fe84a31036003427c800b0ab222941f2801310d20054461896b025e006c49b86210b5622d438a84550db21b843568639078e19fc368401b801615644b580010b0a230c43487fd114a))) (q (ReplayFast.packedGroup 5 0x168c33d84c911da013c184887c802300143ef85a7000a1f7c2d080010b020014427801105a61f7c41a8007001615642d286bf1166219c07488c10f3e1da43eb88ed124e115c2d18721009e237c33186f110fa15043a384fd09b6143a008c005001a1f7c14280770022096c1b34011850a0274102400d800a1f7c2d080050002160400588ed053a001400085810fbe01d400580050002160400388c111da17a4006884f05a6055440c814d0f3e1da43eb87df0b4a19ec45986bf0b921c8433186f10c5a10743a3841f014e251c1ab83550049003e00580050002160400388c10bd2213c3cf87690fae16142178457008e1722006c005087d001e00287df0002160400385a7109d001e00580010b0200143ef82d30b4223b400688df0a82003c008868f0de61c8c053801710ce0a0430a80070a2e14c428680eb0029001e261800709910046007800b0002160400287df05a61684476800d11be1504243879f0ed21f5c00884c30992135c010814d02aa055c40c83e900461c8439287290caa1bc44e78639014e004c43385eb12ca147400d826f0c561694459801d0a160d5c1aa826901c61e84479815d0289007600280010b021f7c00882d3001e13240ab83e9090e130c01081551032002c2d088ed001a237c01187210caa1ca431c85410de2029c00988670bd61c944e784d712ca147400d85a51166198c288801d04c20ee4210401b8016079c0008581000a1da43eb8267057e0b0c11780ed02121902009c2810c2a1712008c98b000a00042c0800d11be1f7c16985a111da002c2ac85170a6e14c429c800301d6004c0aa8819003600442ec85eb11ae219c2588135106a25dc329894080370a24148829910ce20d430a813512ed004600580010b0200143ef85a111da003446f8541090e1da43eb8ac1066a1c8439286550de2273c053801512ca079c27780110ad1005600280010b02003446f87df0b4223b43cf87690fae16142d288b306aa0d4c03f4013800a0b4c342800f098e00042c0800505a61f7c01085370b4223b400588d714c622cc00985eb10ce29840808835044609244838818802700143ef82d30a62145c00580010b021684476800d11be15044928335002a1c82007c0010b02001416987df003e003c1f4800b0b4223b400688df0a821e7c3b487d70b0a004c459801b0d1e1bcc39180a7128e005c2e8802308c614c4075807e803f1684476829105320084433883500fa0a0411b84c103fd006e00d8685000a00042c0801311661f7c00783e905f60b4c00e8867050218542e28537098207fc5308223049220d451b8818803b002c0008581000a1f7c2d088ed001a) (q (ReplayFast.packedGroup 4 0x169435f8011001209ac13d8283050a000c29880170ff6005440c82390026132c02483090051004e00280010b020b4c3ef80110016001c00685590b4a1afc00482850a6209ec1418003002e2304074886704d61fec00a88190472168c46f88d715a2213c26b84fd002621f420c845307aa006200bc23b056a026426484c506120c1c031816f0b46052c10c81d1034500560f3872f0d3a1b74151887d06121322004c0010b0200140088007001615643ef85a50d7e219c074800d11821e7c3b489e1040a07fc40c8091044608ec0f387fb05c604bc2d3884f002a1b44163828d051e09b4137878d0012253200ac0010b0200143ef80070022003410281ff0476169c42782e30122169435f86990d7a0efc004c2fb11ae0014169800d000216043ef80150a62131c26b80eb0a2e29ac46f8867000e230400881ff04761fec09782e30016278440c81e7044615642d286bf116603a43cf87690a7e002400982b90dfe1c1422c826d13161b743e88680802b0014169800d0991004e005853f000a00042c08867000e23043fd812f05c615643ef85a50d7e22cc074879f0ed21f5c01a40118016156400282d30fbe001c2d2800d002214c400984c906520b7a009c0050fbe00042c0800304f60b4c0088531000e002c2ac85a50d7e03a400688c10b42) (ReplayFast.packedGroup 1 0x287df0b46169c00580050002160446f87df000616844768541056e003c53188b28007003400280010b02001c46087df05a6002c2ac80e910ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1095404 : (runProg 6 (evenMask 217) (s1095404,get4 s1095404 0) p1095404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  intro h58 h90 h106 h115 h125
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1095404 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4033,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),Z2241,Z3291⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4112,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u90 Z1520 90),Z2432,Z3572⟩,⟨(R u70 Z676 70),Z1707,Z2691,Z3829⟩,⟨Z974,(R u70 Z1950 70),(R u58 (R u57 Z2949 57) 58),Z3952⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4064,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2301 u41 41) u61 61),Z3314⟩,⟨⟨Z474,Z4128,Z474,Z474⟩,Z1558,Z2466,Z3620⟩,⟨(R u71 Z732 71),Z1768,Z2767,Z3882⟩,⟨(R Z1051 u69 69),Z2023,(R u125 (R u121 Z3132 121) 125),Z3974⟩⟩,⟨⟨⟨Z188,Z4080,Z188,Z188⟩,Z1407,Z2358,Z3373⟩,⟨⟨Z526,Z4144,Z526,Z526⟩,Z1610,Z2586,Z3716⟩,⟨(R u1 Z795 1),Z1837,Z2808,Z3912⟩,⟨(R u7 Z1118 7),Z2170,(R u125 Z3188 125),Z3996⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4096 u115 115),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1436,Z2394,Z3437⟩,⟨⟨Z590,Z4160,Z590,Z590⟩,Z1635,Z2653,Z3764⟩,⟨Z902,Z1889,Z2872,(R Z3928 u115 115)⟩,⟨Z1174,Z2225,Z3268,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4037 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1322,Z2256,Z3297⟩,⟨⟨(R u65 Z396 65),(R Z4116 u106 106),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1534,Z2444,Z3578⟩,⟨(R u7 Z688 7),Z1731,Z2700,Z3854⟩,⟨Z981,(R u7 Z1971 7),(R u58 (R Z2972 u26 26) 58),(R Z3958 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4068,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1382,(R u125 Z2318 125),Z3319⟩,⟨⟨Z480,Z4132,Z480,Z480⟩,Z1567,Z2473,Z3644⟩,⟨Z751,(R Z1798 u115 115),Z2784,Z3886⟩,⟨(R u6 Z1069 6),Z2035,(R u125 (R u121 Z3142 121) 125),Z3980⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4084 u115 115),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u90 Z1412 90),(R Z2376 u106 106),Z3380⟩,⟨⟨Z534,Z4148,Z534,Z534⟩,Z1614,(R (R Z2592 u113 113) u122 122),Z3722⟩,⟨(R u65 Z824 65),Z1848,Z2817,Z3916⟩,⟨(R u71 Z1142 71),(R (R Z2194 u41 41) u59 59),(R (R Z3232 u59 59) u61 61),Z4001⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4100,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1454 u25 25) u61 61),Z2401,Z3479⟩,⟨⟨(R Z627 u69 69),Z4164,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1640,Z2657,Z3787⟩,⟨Z911,(R Z1901 u69 69),Z2883,Z3933⟩,⟨Z1187,Z2229,Z3272,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4041,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1346 u25 25) u59 59),Z2266,Z3304⟩,⟨⟨Z421,(R Z4120 u106 106),Z421,Z421⟩,Z1538,Z2455,Z3603⟩,⟨(R u71 Z714 71),Z1746,(R (R Z2726 u49 49) u61 61),Z3862⟩,⟨Z999,(R u71 Z1997 71),Z3096,Z3964⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4072,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1393,Z2331,Z3331⟩,⟨⟨Z487,Z4136,Z487,Z487⟩,Z1583,Z2485,Z3656⟩,⟨Z760,Z1820,Z2792,Z3902⟩,⟨(R u70 Z1089 70),Z2059,(R u125 (R u121 Z3149 121) 125),Z3986⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4088,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u90 Z1416 90),(R Z2381 u106 106),Z3390⟩,⟨⟨Z552,Z4152,Z552,Z552⟩,Z1619,(R (R Z2616 u49 49) u59 59),Z3739⟩,⟨(R u90 Z880 90),Z1852,Z2840,Z3920⟩,⟨(R u71 Z1150 71),Z2214,(R (R Z3237 u59 59) u61 61),Z4006⟩⟩,⟨⟨⟨Z315,Z4104,Z315,Z315⟩,Z1485,Z2412,Z3508⟩,⟨(R u6 Z647 6),(R (R Z1661 u41 41) u49 49),Z2667,Z3803⟩,⟨Z929,(R u6 Z1918 6),Z2906,Z3937⟩,⟨Z1210,Z2233,Z3277,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4045,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R Z1370 u89 89) u123 123),(R Z2275 u106 106),Z3308⟩,⟨⟨(R u90 Z450 90),Z4124,(R u90 Z450 90),(R u90 Z450 90)⟩,Z1547,Z2460,Z3616⟩,⟨(R u71 Z726 71),Z1754,Z2754,Z3874⟩,⟨Z1004,Z2011,(R (R Z3100 u122 122) u123 123),Z3970⟩⟩,⟨⟨⟨Z141,Z4076,Z141,Z141⟩,(R u90 Z1403 90),Z2336,Z3339⟩,⟨⟨Z510,Z4140,Z510,Z510⟩,Z1595,(R Z2564 u49 49),Z3707⟩,⟨Z786,Z1825,Z2797,Z3906⟩,⟨(R u70 Z1102 70),(R u58 Z2134 58),(R u58 Z3176 58),Z3992⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4092,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1421,Z2386,Z3432⟩,⟨⟨Z568,(R Z4156 u115 115),Z568,Z568⟩,Z1626,Z2648,Z3760⟩,⟨Z894,Z1879,Z2859,Z3924⟩,⟨Z1163,(R Z2221 u123 123),Z3264,Z4010⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4108,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u90 Z1513 90),Z2419,Z3514⟩,⟨(R u70 Z667 70),(R (R Z1687 u105 105) u113 113),Z2687,Z3823⟩,⟨(R Z950 u115 115),(R u70 Z1941 70),Z2910,Z3944⟩,⟨(R u90 Z1307 90),Z2237,Z3281,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4034,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),Z2242,Z3294⟩,⟨⟨Z368,(R Z4113 u106 106),Z368,Z368⟩,(R u90 Z1525 90),Z2433,Z3574⟩,⟨(R u70 Z677 70),Z1718,Z2693,Z3830⟩,⟨Z975,Z1952,(R u58 (R u57 Z2951 57) 58),Z3954⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4065,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1375,(R (R Z2302 u41 41) u61 61),Z3315⟩,⟨⟨Z475,Z4129,Z475,Z475⟩,Z1561,Z2468,Z3623⟩,⟨Z739,Z1777,Z2768,Z3883⟩,⟨(R Z1054 u69 69),Z2025,(R u125 (R u121 Z3136 121) 125),Z3975⟩⟩,⟨⟨⟨Z189,Z4081,Z189,Z189⟩,Z1408,Z2359,Z3375⟩,⟨⟨Z527,Z4145,Z527,Z527⟩,Z1611,(R (R Z2588 u113 113) u122 122),Z3718⟩,⟨(R u1 Z804 1),Z1839,Z2811,Z3913⟩,⟨(R u7 Z1122 7),Z2177,Z3199,Z3998⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4097,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1449 u25 25),Z2396,Z3439⟩,⟨⟨Z596,Z4161,Z596,Z596⟩,Z1636,Z2654,Z3775⟩,⟨Z903,Z1890,Z2878,Z3930⟩,⟨Z1176,Z2226,Z3269,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4038,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1330,Z2257,Z3301⟩,⟨⟨(R u65 Z399 65),(R (R Z4117 u106 106) u115 115),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1535,Z2445,Z3579⟩,⟨(R u7 Z691 7),(R Z1741 u106 106),Z2710,Z3858⟩,⟨Z987,(R u7 Z1974 7),Z3052,Z3959⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4069,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1383,(R Z2324 u105 105),Z3320⟩,⟨⟨Z481,Z4133,Z481,Z481⟩,Z1573,Z2474,Z3652⟩,⟨Z752,Z1799,Z2785,Z3896⟩,⟨(R u6 Z1073 6),Z2045,(R u125 (R u121 Z3143 121) 125),Z3981⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4085,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u90 Z1413 90),(R Z2377 u106 106),Z3382⟩,⟨⟨Z537,Z4149,Z537,Z537⟩,Z1616,(R Z2593 u122 122),Z3724⟩,⟨(R (R Z840 u89 89) u113 113),Z1849,Z2818,(R Z3917 u106 106)⟩,⟨(R u71 Z1144 71),(R Z2195 u59 59),(R (R Z3233 u59 59) u61 61),Z4002⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4101,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1481,Z2409,Z3488⟩,⟨⟨Z633,Z4165,Z633,Z633⟩,(R u1 Z1644 1),Z2663,Z3789⟩,⟨Z913,(R Z1902 u69 69),Z2884,Z3934⟩,⟨Z1194,Z2230,Z3273,(R Z4021 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4042 u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1347 u59 59),Z2268,Z3305⟩,⟨⟨Z425,(R Z4121 u106 106),Z425,Z425⟩,Z1540,Z2456,Z3610⟩,⟨(R u71 Z720 71),Z1747,(R u125 Z2734 125),Z3863⟩,⟨Z1001,(R u71 Z1999 71),Z3097,Z3965⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4073,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1394,Z2332,Z3333⟩,⟨⟨Z490,Z4137,Z490,Z490⟩,Z1584,Z2486,Z3658⟩,⟨Z761,Z1821,Z2793,Z3903⟩,⟨(R u70 Z1095 70),Z2060,(R u125 (R u121 Z3150 121) 125),Z3988⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4089,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u90 Z1417 90),Z2382,Z3403⟩,⟨⟨Z553,(R Z4153 u115 115),Z553,Z553⟩,Z1620,(R (R Z2618 u49 49) u59 59),Z3756⟩,⟨(R u90 Z882 90),Z1860,(R Z2853 u115 115),Z3921⟩,⟨(R u71 Z1153 71),(R (R Z2217 u105 105) u123 123),(R u125 Z3241 125),Z4007⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4105,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1507 u26 26),Z2413,Z3509⟩,⟨(R u6 Z648 6),(R u65 Z1670 65),Z2684,Z3805⟩,⟨Z935,(R u6 Z1924 6),Z2907,Z3938⟩,⟨Z1212,Z2234,Z3278,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4046,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z1371 u89 89) u123 123),Z2285,Z3309⟩,⟨⟨(R u90 Z453 90),Z4125,(R u90 Z453 90),(R u90 Z453 90)⟩,Z1549,Z2461,Z3617⟩,⟨(R u71 Z727 71),Z1758,Z2755,Z3875⟩,⟨Z1013,Z2016,(R (R Z3101 u122 122) u123 123),Z3971⟩⟩,⟨⟨⟨Z161,Z4077,Z161,Z161⟩,(R u90 Z1404 90),Z2340,Z3341⟩,⟨⟨Z516,(R Z4141 u115 115),Z516,Z516⟩,Z1602,Z2579,Z3708⟩,⟨Z787,Z1828,Z2803,Z3909⟩,⟨(R u70 Z1103 70),(R u58 Z2136 58),(R Z3182 u61 61),(R Z3993 u106 106)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4093,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1426,Z2387,Z3433⟩,⟨⟨Z569,(R Z4157 u115 115),Z569,Z569⟩,Z1628,Z2650,Z3761⟩,⟨Z898,Z1880,Z2862,Z3925⟩,⟨Z1168,(R (R Z2222 u105 105) u123 123),Z3265,Z4011⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4109,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u90 Z1514 90),Z2420,Z3515⟩,⟨(R u70 Z670 70),Z1693,Z2688,Z3826⟩,⟨Z951,(R u70 Z1944 70),Z2911,Z3945⟩,⟨(R u90 Z1309 90),Z2238,Z3282,Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4035,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2243,Z3295⟩,⟨⟨(R u1 Z370 1),(R Z4114 u106 106),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u90 Z1526 90),Z2434,Z3575⟩,⟨(R u70 Z679 70),Z1722,(R Z2696 u115 115),Z3831⟩,⟨Z976,(R u7 Z1962 7),(R u58 (R u57 Z2952 57) 58),Z3956⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4066 u106 106),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1380,(R u125 Z2305 125),Z3317⟩,⟨⟨Z477,Z4130,Z477,Z477⟩,Z1565,Z2469,Z3637⟩,⟨Z745,Z1783,Z2779,Z3884⟩,⟨Z1057,Z2028,(R u125 (R u121 Z3137 121) 125),Z3976⟩⟩,⟨⟨⟨Z190,Z4082,Z190,Z190⟩,Z1410,Z2369,Z3376⟩,⟨⟨Z529,Z4146,Z529,Z529⟩,Z1612,(R (R Z2589 u113 113) u122 122),Z3719⟩,⟨(R (R Z814 u25 25) u49 49),Z1840,Z2812,Z3914⟩,⟨Z1132,(R (R Z2191 u41 41) u59 59),(R Z3210 u122 122),Z3999⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4098,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1450 u25 25) u61 61),Z2398,Z3470⟩,⟨⟨Z599,Z4162,Z599,Z599⟩,Z1638,Z2655,Z3784⟩,⟨Z905,Z1895,Z2880,Z3931⟩,⟨Z1178,Z2227,Z3270,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4039,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1344 u25 25) u59 59),Z2258,Z3302⟩,⟨⟨(R u65 Z405 65),(R Z4118 u106 106),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1536,Z2446,Z3591⟩,⟨(R u7 Z694 7),(R Z1743 u106 106),(R (R Z2721 u49 49) u61 61),Z3860⟩,⟨Z990,(R u71 Z1993 71),(R Z3077 u59 59),Z3960⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4070,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1384,Z2329,Z3321⟩,⟨⟨Z484,(R Z4134 u115 115),Z484,Z484⟩,Z1581,Z2482,Z3653⟩,⟨Z755,Z1806,Z2786,Z3900⟩,⟨(R u6 Z1074 6),Z2051,(R u125 (R u121 Z3144 121) 125),Z3982⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4086,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u90 Z1414 90),(R Z2378 u106 106),Z3384⟩,⟨⟨Z550,Z4150,Z550,Z550⟩,Z1617,Z2613,Z3735⟩,⟨Z845,Z1850,Z2819,(R Z3918 u106 106)⟩,⟨(R u71 Z1146 71),Z2203,(R (R Z3234 u59 59) u61 61),(R Z4003 u115 115)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4102 u106 106),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1483,Z2410,Z3489⟩,⟨⟨(R u6 Z635 6),Z4166,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u1 Z1647 1),Z2665,Z3791⟩,⟨Z916,(R u6 Z1909 6),Z2885,Z3935⟩,⟨Z1204,Z2231,Z3274,Z4022⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4043,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1354,Z2269,Z3306⟩,⟨⟨Z434,(R Z4122 u106 106),Z434,Z434⟩,Z1541,Z2458,Z3613⟩,⟨(R u71 Z721 71),Z1749,(R Z2749 u113 113),Z3866⟩,⟨Z1002,(R u71 Z2002 71),Z3098,Z3966⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4074,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1395,Z2333,Z3335⟩,⟨⟨Z493,Z4138,Z493,Z493⟩,Z1586,Z2487,Z3690⟩,⟨Z781,Z1823,Z2794,Z3904⟩,⟨(R u70 Z1097 70),Z2061,(R u125 Z3155 125),Z3990⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4090,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1419,Z2383,Z3405⟩,⟨⟨Z557,(R Z4154 u115 115),Z557,Z557⟩,Z1622,(R Z2619 u59 59),Z3758⟩,⟨(R u90 Z886 90),Z1866,(R Z2854 u115 115),Z3922⟩,⟨(R u71 Z1156 71),(R (R Z2219 u105 105) u123 123),Z3247,Z4008⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4106,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u90 Z1508 90),Z2414,Z3510⟩,⟨(R u70 Z661 70),(R u65 Z1673 65),Z2685,Z3806⟩,⟨(R Z947 u115 115),(R u70 Z1938 70),Z2908,Z3940⟩,⟨Z1213,Z2235,Z3279,(R Z4026 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4047,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2297 u41 41) u61 61),Z3312⟩,⟨⟨(R u90 Z459 90),(R Z4126 u115 115),(R u90 Z459 90),(R u90 Z459 90)⟩,Z1550,Z2462,Z3618⟩,⟨(R u71 Z729 71),Z1760,Z2756,Z3880⟩,⟨Z1019,Z2019,(R (R Z3102 u122 122) u123 123),Z3972⟩⟩,⟨⟨⟨Z162,Z4078,Z162,Z162⟩,(R u90 Z1405 90),Z2341,Z3353⟩,⟨⟨Z519,Z4142,Z519,Z519⟩,Z1607,Z2580,Z3710⟩,⟨Z789,Z1835,Z2806,Z3910⟩,⟨Z1105,(R u58 Z2137 58),(R u125 Z3186 125),(R Z3994 u106 106)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4094,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1428,Z2388,Z3434⟩,⟨⟨Z578,Z4158,Z578,Z578⟩,Z1629,Z2651,Z3762⟩,⟨Z899,Z1883,Z2867,Z3926⟩,⟨Z1170,Z2223,Z3266,Z4012⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4110,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u90 Z1518 90),Z2421,Z3543⟩,⟨(R u70 Z673 70),Z1695,Z2689,Z3827⟩,⟨Z957,(R u70 Z1947 70),(R u58 (R u57 Z2947 57) 58),Z3946⟩,⟨(R u90 Z1312 90),Z2239,Z3283,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4036,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R u90 Z1321 90) u122 122),Z2255,Z3296⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R Z4115 u106 106),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1531,Z2435,Z3577⟩,⟨Z682,Z1725,(R Z2698 u115 115),Z3847⟩,⟨Z977,(R u7 Z1965 7),(R u58 (R u57 Z2954 57) 58),(R Z3957 u106 106)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4067,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1381,(R u125 Z2316 125),Z3318⟩,⟨⟨Z478,Z4131,Z478,Z478⟩,Z1566,Z2471,Z3641⟩,⟨Z749,(R Z1795 u115 115),Z2780,Z3885⟩,⟨(R u6 Z1060 6),Z2033,(R u125 (R u121 Z3138 121) 125),Z3978⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4083,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1411,Z2371,Z3378⟩,⟨⟨Z533,(R Z4147 u115 115),Z533,Z533⟩,Z1613,(R (R Z2591 u113 113) u122 122),Z3721⟩,⟨(R u65 Z821 65),Z1847,Z2813,Z3915⟩,⟨(R u71 Z1139 71),(R (R Z2193 u41 41) u59 59),Z3211,Z4000⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4099,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1451 u25 25) u61 61),Z2399,Z3472⟩,⟨⟨Z610,Z4163,Z610,Z610⟩,Z1639,Z2656,Z3786⟩,⟨Z907,(R Z1900 u69 69),Z2881,Z3932⟩,⟨Z1181,Z2228,Z3271,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4040,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1345 u25 25) u59 59),Z2259,Z3303⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z4119 u106 106),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1537,Z2453,Z3593⟩,⟨(R u7 Z703 7),(R Z1745 u106 106),(R (R Z2722 u49 49) u61 61),Z3861⟩,⟨Z998,(R u71 Z1994 71),Z3095,Z3962⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4071 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1392,Z2330,Z3328⟩,⟨⟨Z486,Z4135,Z486,Z486⟩,Z1582,Z2483,Z3654⟩,⟨Z758,Z1817,Z2790,Z3901⟩,⟨(R u6 Z1077 6),Z2054,(R u125 (R u121 Z3148 121) 125),Z3985⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4087,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u90 Z1415 90),(R Z2380 u106 106),Z3386⟩,⟨⟨Z551,Z4151,Z551,Z551⟩,Z1618,(R (R Z2615 u49 49) u59 59),Z3737⟩,⟨(R Z870 u26 26),Z1851,Z2823,Z3919⟩,⟨(R u71 Z1148 71),Z2205,(R Z3236 u59 59),(R Z4004 u115 115)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4103,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1484,Z2411,Z3491⟩,⟨⟨(R u6 Z641 6),Z4167,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u1 Z1653 1),Z2666,Z3792⟩,⟨Z926,(R u6 Z1914 6),Z2898,Z3936⟩,⟨Z1207,Z2232,Z3276,Z4023⟩⟩⟩,⟨⟨⟨⟨Z35,Z4044,Z35,Z35⟩,Z1365,(R Z2271 u106 106),Z3307⟩,⟨⟨(R Z442 u26 26),Z4123,(R Z442 u26 26),(R Z442 u26 26)⟩,Z1544,Z2459,Z3614⟩,⟨(R u71 Z723 71),Z1752,Z2753,Z3868⟩,⟨Z1003,Z2005,(R (R Z3099 u122 122) u123 123),(R Z3968 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4075,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u90 Z1402 90),Z2335,Z3337⟩,⟨⟨Z506,Z4139,Z506,Z506⟩,Z1587,Z2541,Z3696⟩,⟨Z784,Z1824,Z2796,Z3905⟩,⟨(R u70 Z1100 70),Z2062,Z3158,Z3991⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4091 u106 106),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1420,Z2385,Z3412⟩,⟨⟨Z566,(R Z4155 u115 115),Z566,Z566⟩,Z1623,Z2647,Z3759⟩,⟨(R u90 Z889 90),Z1869,(R Z2857 u115 115),Z3923⟩,⟨Z1158,(R (R Z2220 u105 105) u123 123),(R Z3262 u123 123),Z4009⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4107 u115 115),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u90 Z1512 90),Z2415,Z3512⟩,⟨(R u70 Z664 70),(R u65 Z1679 65),Z2686,Z3817⟩,⟨(R Z948 u115 115),(R u70 Z1940 70),Z2909,Z3941⟩,⟨(R u90 Z1306 90),Z2236,Z3280,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4063,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1373 u123 123),(R (R Z2299 u41 41) u61 61),Z3313⟩,⟨⟨(R Z469 u106 106),Z4127,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1553,Z2464,Z3619⟩,⟨(R u71 Z730 71),Z1763,Z2757,Z3881⟩,⟨Z1022,Z2022,(R Z3104 u122 122),Z3973⟩⟩,⟨⟨⟨Z187,(R Z4079 u106 106),Z187,Z187⟩,Z1406,Z2342,Z3372⟩,⟨⟨Z522,Z4143,Z522,Z522⟩,Z1609,Z2583,Z3712⟩,⟨Z792,Z1836,Z2807,Z3911⟩,⟨(R u7 Z1116 7),(R Z2139 u41 41),(R u125 Z3187 125),Z3995⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4095,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1431,Z2389,Z3436⟩,⟨⟨Z579,Z4159,Z579,Z579⟩,Z1634,Z2652,Z3763⟩,⟨Z900,Z1884,Z2869,(R Z3927 u115 115)⟩,⟨Z1172,Z2224,Z3267,Z4014⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4111,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u90 Z1519 90),Z2425,Z3545⟩,⟨(R u70 Z674 70),Z1704,Z2690,Z3828⟩,⟨Z973,(R u70 Z1949 70),(R u58 (R u57 Z2948 57) 58),Z3950⟩,⟨(R (R u90 (R Z1317 u89 89) 90) u122 122),Z2240,Z3284,Z4031⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1095404 ok1095404)
