import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2473586 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2039991) (lf 155653) (lf 155653)) (node (lf 88858040197222780681601030) (lf 3441023) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 96718788228421268288241696) (lf 1558297154291458074)) (node (node (lf 1433735) (lf 70926889525313) (lf 1433735) (lf 1433735)) (node (lf 3288703013) (lf 15033171975) (lf 3288703013) (lf 3288703013)) (lf 8486466157489772093574) (lf 123710025195679)) (node (node (lf 48930482233367) (lf 3244315) (lf 48930482233367) (lf 48930482233367)) (node (lf 12416491669) (lf 109962437656616) (lf 12416491669) (lf 12416491669)) (lf 8707854109071898132676) (lf 66528037642281)) (node (node (lf 6375858207) (lf 3342673) (lf 6375858207) (lf 6375858207)) (node (lf 104466222637210) (lf 138552693194836) (lf 104466222637210) (lf 104466222637210)) (lf 52232641372183) (lf 9298240007368015970476))) (node (node (node (lf 172037) (lf 16712016089) (lf 172037) (lf 172037)) (node (lf 31339370061863) (lf 12214902838) (lf 31339370061863) (lf 31339370061863)) (lf 9445602264933595545776) (lf 53332555816989)) (node (node (lf 1543675923) (lf 1157563659344281824) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 11274616849) (lf 1433647) (lf 1433647)) (lf 128107668971721) (lf 123710025212113)) (node (node (lf 7969822186296669536392) (lf 3522857) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819308727) (lf 119858981978166) (lf 12819308727) (lf 12819308727)) (lf 16040730831) (lf 15638012073)) (node (node (lf 35736342732825) (lf 3342687) (lf 35736342732825) (lf 35736342732825)) (node (lf 12685107357) (lf 14630764634) (lf 12685107357) (lf 12685107357)) (lf 66526426882133) (lf 69826438291503))) (node (node (node (lf 1122313) (lf 141304224653501) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123428) (lf 15436128358) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 112713432342723) (lf 139103053766861)) (node (node (lf 117108525670547) (lf 3482023) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452267) (lf 15033171985) (lf 16040452267) (lf 16040452267)) (lf 120410416455883) (lf 15906709701)) (node (node (lf 120407194820755) (lf 3522875) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279021593) (lf 131953878499386) (lf 66524279021593) (lf 66524279021593)) (lf 101553310987325458780586000) (lf 131407411765419)) (node (node (lf 8265006124671624773776) (lf 3457387) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 69823350956091) (lf 136355548954736) (lf 69823350956091) (lf 69823350956091)) (lf 66526426767385) (lf 62129856913457))) (node (node (node (lf 9887797121271134814212) (lf 1720444884026638398) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204227498147) (lf 10201653272) (lf 129204227498147) (lf 129204227498147)) (lf 56630687899719) (lf 53332690034719)) (node (node (lf 47832447049751) (lf 3326223) (lf 47832447049751) (lf 47832447049751)) (node (lf 97318524526761) (lf 102264782405656) (lf 97318524526761) (lf 97318524526761)) (lf 5436448837) (lf 1612345848116068390)) (node (node (lf 10805813397) (lf 3227975) (lf 10805813397) (lf 10805813397)) (node (lf 136902151184537) (lf 117661166649416) (lf 136902151184537) (lf 136902151184537)) (lf 51132995510293) (lf 16175177963)) (node (node (lf 11611185315) (lf 3375481) (lf 11611185315) (lf 11611185315)) (lf 106115691372719) (lf 136903762026649) (lf 141303419347121)))) (node (node (node (node (lf 1204357) (lf 136354878636214) (lf 1204357) (lf 1204357)) (node (lf 127004935774371) (lf 57349) (lf 127004935774371) (lf 127004935774371)) (lf 106115691421881) (lf 122610379350171)) (node (node (lf 1695919) (lf 70926620958785) (lf 1695919) (lf 1695919)) (node (lf 7315365933) (lf 15704342535) (lf 7315365933) (lf 7315365933)) (lf 57729796874311) (lf 122610245099679)) (node (node (lf 84628054252200188107210772) (lf 3277089) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12349374612) (lf 123156577386536) (lf 12349374612) (lf 12349374612)) (lf 6376005711) (lf 16712016103)) (node (node (lf 14966595743) (lf 3359063) (lf 14966595743) (lf 14966595743)) (node (lf 1548349) (lf 126458199326806) (lf 1548349) (lf 1548349)) (lf 12617996333166656798742) (lf 62129856929839))) (node (node (node (lf 1220741) (lf 141303956185273) (lf 1220741) (lf 1220741)) (node (lf 57727112241161) (lf 12885991488) (lf 57727112241161) (lf 57727112241161)) (lf 9445602263833815416992) (lf 68725987057749)) (node (node (lf 10134659219) (lf 1157561459784024256) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 12482723857) (lf 7449485359) (lf 7449485359)) (lf 8560262138234951729288) (lf 141302345490649)) (node (node (lf 50031738724379) (lf 3326251) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292327) (lf 131953610063926) (lf 12819292327) (lf 12819292327)) (lf 14966972615) (lf 136904835670185)) (node (node (lf 87045020344130017658339344) (lf 3473761) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12953559213) (lf 136354475212896) (lf 12953559213) (lf 12953559213)) (lf 53332287348761) (lf 132507192090799))) (node (node (node (lf 110512261243017) (lf 140754468831420) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034107016) (lf 16107217008) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13758931139) (lf 123709890928797)) (node (node (lf 14295441557) (lf 3178761) (lf 14295441557) (lf 14295441557)) (node (lf 8781505959783715651750) (lf 15704342545) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129207314784459) (lf 15839592644)) (node (node (lf 981871590655615122) (lf 3309887) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622839) (lf 109964048269376) (lf 16711622839) (lf 16711622839)) (lf 132505178595529) (lf 129758144315562)) (node (node (lf 2886000675) (lf 3309933) (lf 2886000675) (lf 2886000675)) (node (lf 69823350956063) (lf 16644030584) (lf 69823350956063) (lf 69823350956063)) (lf 119311441764505) (lf 111225898279995991999184976))) (node (node (node (lf 1417373) (lf 70927023841377) (lf 1417373) (lf 1417373)) (node (lf 129205167055019) (lf 12214919222) (lf 129205167055019) (lf 129205167055019)) (lf 56630687948871) (lf 69825498701903)) (node (node (lf 100615582834835) (lf 3195157) (lf 100615582834835) (lf 100615582834835)) (node (lf 132504104607919) (lf 117657945423896) (lf 132504104607919) (lf 132504104607919)) (lf 7315497029) (lf 15638257863)) (node (node (lf 14832345237) (lf 3424585) (lf 14832345237) (lf 14832345237)) (node (lf 34638710399003) (lf 128656283091016) (lf 34638710399003) (lf 34638710399003)) (lf 121510599237781) (lf 16980484331)) (node (node (lf 1384613) (lf 3473785) (lf 1384613) (lf 1384613)) (lf 864796144299327662) (lf 136903761928345) (lf 141303419117745)))) (node (node (node (node (lf 1335431) (lf 8658034745) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 1187845) (lf 127005338427555) (lf 127005338427555)) (lf 141300197744825) (lf 999920078253801626)) (node (node (lf 270353) (lf 141304224751809) (lf 270353) (lf 270353)) (node (lf 15906218155) (lf 16643981319) (lf 15906218155) (lf 15906218155)) (lf 99135754527523827993837576) (lf 1843297)) (node (node (lf 88520954929301) (lf 3195173) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638441930791) (lf 136350717116456) (lf 34638441930791) (lf 34638441930791)) (lf 7449731147) (lf 132506789404873)) (node (node (lf 12819095703) (lf 3490135) (lf 12819095703) (lf 12819095703)) (node (lf 68723839311901) (lf 138552827412566) (lf 68723839311901) (lf 68723839311901)) (lf 122610110881943) (lf 69826572574799))) (node (node (node (lf 73735) (lf 2072701) (lf 73735) (lf 73735)) (node (lf 89464347826474012186542088) (lf 14228168788) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 5033746499) (lf 105181121517887267174711324)) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 13422362641) (lf 7449468967) (lf 7449468967)) (lf 58829979623499) (lf 141302345441489)) (node (node (lf 10404368998033204142098) (lf 3408183) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35737953558553) (lf 105565599039546) (lf 35737953558553) (lf 35737953558553)) (lf 1712209) (lf 61030076604459)) (node (node (lf 123705863954585) (lf 3359079) (lf 123705863954585) (lf 123705863954585)) (node (lf 139101174472861) (lf 131956831289446) (lf 139101174472861) (lf 139101174472861)) (lf 53332287332425) (lf 131407411994799))) (node (node (node (lf 237585) (lf 1153060608667254972) (lf 237585) (lf 237585)) (node (lf 58827831894059) (lf 16912523388) (lf 58827831894059) (lf 58827831894059)) (lf 14295834821) (lf 139103053717661)) (node (node (lf 17044108140563) (lf 3260685) (lf 17044108140563) (lf 17044108140563)) (node (lf 62125695688745) (lf 16643981329) (lf 62125695688745) (lf 62125695688745)) (lf 129207314768067) (lf 129757942939812)) (node (node (lf 2214830101) (lf 3440961) (lf 2214830101) (lf 2214830101)) (node (lf 12953526441) (lf 123158187999296) (lf 12953526441) (lf 12953526441)) (lf 132506252353741) (lf 62129722712141)) (node (node (lf 11476983971) (lf 3375473) (lf 11476983971) (lf 11476983971)) (lf 69823216705583) (lf 136903762043081) (lf 111225898279994892218925104))) (node (node (node (lf 253969) (lf 70927023808577) (lf 253969) (lf 253969)) (node (lf 1053944579064430763) (lf 13422362631) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 118210990497987) (lf 52232909938719)) (node (node (lf 6715326495144419672198) (lf 3375385) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132504104607913) (lf 128653061865496) (lf 132504104607913) (lf 132504104607913)) (lf 14832738507) (lf 1908841)) (node (node (lf 2214846491) (lf 3162443) (lf 2214846491) (lf 2214846491)) (node (lf 11584834534455803985946) (lf 13422805064) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 120960776315028) (lf 139104127639725)) (node (node (lf 30239321546787) (lf 3219847) (lf 30239321546787) (lf 30239321546787)) (lf 860289795624386718) (lf 9150562459341049888920) (lf 9445818464107209818288)))) (node (node (node (node (lf 1597603) (lf 13872528070709319761976) (lf 1597603) (lf 1597603)) (node (lf 8486322021408760414342) (lf 10201636888) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 141300197728417) (lf 122060489179290)) (node (node (lf 1319057) (lf 141303956250849) (lf 1319057) (lf 1319057)) (node (lf 12684992677) (lf 1032199) (lf 12684992677) (lf 12684992677)) (lf 128107132035271) (lf 106390194929471084095537232)) (node (node (lf 119309428007061) (lf 3375401) (lf 119309428007061) (lf 119309428007061)) (node (lf 1396149973103861782) (lf 105565330604086) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 100949364644900102929465414) (lf 16175145161)) (node (node (lf 1318945) (lf 3490139) (lf 1318945) (lf 1318945)) (node (lf 106115557187757) (lf 128657491050586) (lf 106115557187757) (lf 106115557187757)) (lf 999917878962077846) (lf 61030076833839))) (node (node (node (lf 1122439) (lf 8389369917) (lf 1122439) (lf 1122439)) (node (lf 128105521160359) (lf 14630821978) (lf 128105521160359) (lf 128105521160359)) (lf 13624729795) (lf 123709890977949)) (node (node (lf 86321931657363) (lf 3326211) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819243183) (lf 14362001425) (lf 12819243183) (lf 12819243183)) (lf 12175256455500821782594) (lf 9445746397716005191840)) (node (node (lf 102814874558611) (lf 3522871) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524279136281) (lf 119859250413626) (lf 66524279136281) (lf 66524279136281)) (lf 53331750395977) (lf 1630363545428901930)) (node (node (lf 123708011454621) (lf 3506535) (lf 123708011454621) (lf 123708011454621)) (node (lf 1564735) (lf 131957099724906) (lf 1564735) (lf 1564735)) (lf 66526426865689) (lf 1080995317645164718))) (node (node (node (lf 368645) (lf 1720445434923434078) (lf 368645) (lf 368645)) (node (lf 96218878664867) (lf 1187847) (lf 96218878664867) (lf 96218878664867)) (lf 47833655337027) (lf 9298167940976408625308)) (node (node (lf 47830836387863) (lf 3211535) (lf 47830836387863) (lf 47830836387863)) (node (lf 62126769446957) (lf 1032209) (lf 62126769446957) (lf 62126769446957)) (lf 1679437) (lf 57731273252903)) (node (node (lf 10805813403) (lf 3547567) (lf 10805813403) (lf 10805813403)) (node (lf 16711622825) (lf 136352327729216) (lf 16711622825) (lf 16711622825)) (lf 8855446076609906966672) (lf 68727060930637)) (node (node (lf 95119098552483) (lf 3482023) (lf 95119098552483) (lf 95119098552483)) (lf 96111964126363120197550110) (lf 136904298930389) (lf 132507191877809))) (node (node (node (lf 1302673) (lf 70926889590897) (lf 1302673) (lf 1302673)) (node (lf 3288703019) (lf 14362001415) (lf 3288703019) (lf 3288703019)) (lf 127008023060679) (lf 69825364418591)) (node (node (lf 1253401) (lf 3490073) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497287824) (lf 10201579544) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 15906513101) (lf 66527500755017)) (node (node (lf 2080595991) (lf 3359055) (lf 2080595991) (lf 2080595991)) (node (lf 105016045559963) (lf 126458065109076) (lf 105016045559963) (lf 105016045559963)) (lf 1761367) (lf 139104396091597)) (node (node (lf 56628540153895) (lf 3441021) (lf 56628540153895) (lf 56628540153895)) (lf 35738221944865) (lf 52233044189259) (lf 991317))))) (node (node (node (node (node (lf 286725) (lf 1892567) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 3473791) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 96718788228421268288176160) (lf 1558296054712582170)) (node (node (lf 1695879) (lf 70926889394241) (lf 1695879) (lf 1695879)) (node (lf 4094042157) (lf 15033491552) (lf 4094042157) (lf 4094042157)) (lf 8486466157489704943750) (lf 123710025162959)) (node (node (lf 48929945346057) (lf 3277083) (lf 48929945346057) (lf 48929945346057)) (node (lf 12684927125) (lf 116559507521576) (lf 12684927125) (lf 12684927125)) (lf 1695823) (lf 62129453998121)) (node (node (lf 10805829787) (lf 3375445) (lf 10805829787) (lf 10805829787)) (node (lf 855787295844155546) (lf 14228111444) (lf 855787295844155546) (lf 855787295844155546)) (lf 1540282755513507910) (lf 1957999))) (node (node (node (lf 303109) (lf 16712016057) (lf 303109) (lf 303109)) (node (lf 26940786663433) (lf 12482723845) (lf 26940786663433) (lf 26940786663433)) (lf 9445602264933595545760) (lf 68725718605909)) (node (node (lf 1812111379) (lf 1157563659344281792) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 11275477032) (lf 3288719403) (lf 3288719403)) (lf 8560262142083443769540) (lf 141302345490653)) (node (node (lf 7969822190145161576584) (lf 3195179) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101717107859607) (lf 123157516910646) (lf 101717107859607) (lf 101717107859607)) (lf 13893198023) (lf 136905372803273)) (node (node (lf 53328528777241) (lf 3375457) (lf 53328528777241) (lf 53328528777241)) (node (lf 16980091067) (lf 126458870415456) (lf 16980091067) (lf 16980091067)) (lf 48934106603545) (lf 110621361578709332567638062))) (node (node (node (lf 40134926082057) (lf 141304224522429) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 15704342533) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 117111478853827) (lf 139103053766813)) (node (node (lf 14295408787) (lf 3514795) (lf 14295408787) (lf 14295408787)) (node (lf 12819226791) (lf 15033573472) (lf 12819226791) (lf 12819226791)) (lf 129206509478091) (lf 15906709669)) (node (node (lf 120409073901723) (lf 3277117) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526455) (lf 136351925076026) (lf 12953526455) (lf 12953526455)) (lf 101553901283135817486237712) (lf 130857723322570)) (node (node (lf 1335331) (lf 3506539) (lf 1335331) (lf 1335331)) (node (lf 35738356211759) (lf 138554572243056) (lf 35738356211759) (lf 35738356211759)) (lf 123709622509781) (lf 62129856716849))) (node (node (node (lf 1286289) (lf 2105473) (lf 1286289) (lf 1286289)) (node (lf 129205167038635) (lf 11274616839) (lf 129205167038635) (lf 129205167038635)) (lf 47834057990211) (lf 53332690001999)) (node (node (lf 84022336846697872777953286) (lf 3358995) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106114751783085) (lf 105563317338136) (lf 106114751783085) (lf 106114751783085)) (lf 6241787981) (lf 13208364209916567142438)) (node (node (lf 12684894365) (lf 3342663) (lf 12684894365) (lf 12684894365)) (node (lf 136901614182553) (lf 119860189937736) (lf 136901614182553) (lf 136901614182553)) (lf 6241820693) (lf 139104396091627)) (node (node (lf 1351843) (lf 3408249) (lf 1351843) (lf 1351843)) (lf 106115691372703) (lf 136904298930377) (lf 141303419314385)))) (node (node (node (node (lf 1335429) (lf 2039929) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 1105925) (lf 127005338443943) (lf 127005338443943)) (lf 106115691421857) (lf 121510733373595)) (node (node (lf 927837191354318982) (lf 70926084087873) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686315) (lf 15704580202) (lf 11879686315) (lf 11879686315)) (lf 99135754527527676485877828) (lf 1008928926708908190)) (node (node (lf 84628054252196339615170568) (lf 3359011) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12617810068) (lf 126455112319016) (lf 12617810068) (lf 12617810068)) (lf 7449747535) (lf 15638257865)) (node (node (lf 10671579287) (lf 3408215) (lf 10671579287) (lf 10671579287)) (node (lf 35738222026797) (lf 128657222615126) (lf 35738222026797) (lf 35738222026797)) (lf 1540282755446259734) (lf 69826572574823))) (node (node (node (lf 1351813) (lf 141303956054201) (lf 1351813) (lf 1351813)) (node (lf 89462576903014139050622984) (lf 13422362629) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1597507) (lf 53332555767837)) (node (node (lf 10403094675) (lf 3162371) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 12483436602) (lf 3154468903) (lf 3154468903)) (lf 8560262142083443769480) (lf 123710025179297)) (node (node (lf 50031738740763) (lf 3178801) (lf 50031738740763) (lf 50031738740763)) (node (lf 855785096552431766) (lf 136351656640566) (lf 855785096552431766) (lf 855785096552431766)) (lf 16040714439) (lf 9150666052579047833768)) (node (node (lf 87046200935750735069642768) (lf 3490145) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12953559197) (lf 138553498501216) (lf 12953559197) (lf 12953559197)) (lf 66526426882121) (lf 132507192058063))) (node (node (node (lf 6198790635083801870468) (lf 140754468700348) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1400875) (lf 16643981317) (lf 1400875) (lf 1400875)) (lf 14295802051) (lf 139103322218701)) (node (node (lf 14295474325) (lf 3178765) (lf 14295474325) (lf 14295474325)) (node (lf 1450033) (lf 15704662122) (lf 1450033) (lf 1450033)) (lf 120410416439491) (lf 15839592612)) (node (node (lf 1286173) (lf 3350935) (lf 1286173) (lf 1286173)) (node (lf 106115288719529) (lf 116561118134336) (lf 106115288719529) (lf 106115288719529)) (lf 132506252353743) (lf 130857655943338)) (node (node (lf 1306066984232058915) (lf 3342701) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 34638576148527) (lf 16912466044) (lf 34638576148527) (lf 34638576148527)) (lf 123709622509769) (lf 111225898279995991999184944))) (node (node (node (lf 1679517) (lf 70927023841345) (lf 1679517) (lf 1679517)) (node (lf 129205167022243) (lf 12483354682) (lf 129205167022243) (lf 129205167022243)) (lf 98531217785703672605851654) (lf 69825498701855)) (node (node (lf 118207768879251) (lf 3227925) (lf 118207768879251) (lf 118207768879251)) (node (lf 106114751766697) (lf 119856968712216) (lf 106114751766697) (lf 106114751766697)) (lf 7315628109) (lf 15638257831)) (node (node (lf 14832607389) (lf 3457353) (lf 14832607389) (lf 14832607389)) (node (lf 34638576050203) (lf 131954818023496) (lf 34638576050203) (lf 34638576050203)) (lf 119311307415701) (lf 15906726093)) (node (node (lf 1417381) (lf 3506553) (lf 1417381) (lf 1417381)) (lf 864796144299327646) (lf 9150593986187843240136) (lf 9445818464107210014928)))) (node (node (node (node (lf 1597575) (lf 8121032793) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 1089553) (lf 127005875298467) (lf 127005875298467)) (lf 106115691323553) (lf 122060556427418)) (node (node (lf 401425) (lf 141304224686305) (lf 401425) (lf 401425)) (node (lf 11879686309) (lf 16644104312) (lf 11879686309) (lf 11879686309)) (lf 99135754527527676485877768) (lf 53332690051105)) (node (node (lf 119309428007063) (lf 3162407) (lf 119309428007063) (lf 119309428007063)) (node (lf 31339772698647) (lf 138549740404776) (lf 31339772698647) (lf 31339772698647)) (lf 6375989319) (lf 132506789404841)) (node (node (lf 14966579351) (lf 3539287) (lf 14966579351) (lf 14966579351)) (node (lf 11658900734477227884572) (lf 14362329174) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 14564384967) (lf 69826572574767))) (node (node (node (lf 188423) (lf 8658067517) (lf 188423) (lf 188423)) (node (lf 89464347826477860678582280) (lf 14362001413) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1450199766641705027) (lf 123709890978005)) (node (node (lf 46730922074131) (lf 3227907) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449600047) (lf 13422960712) (lf 7449600047) (lf 7449600047)) (lf 50033081278531) (lf 123709622460577)) (node (node (lf 87421711769747) (lf 3424567) (lf 87421711769747) (lf 87421711769747)) (node (lf 66524816023607) (lf 109963645616186) (lf 66524816023607) (lf 66524816023607)) (lf 53331750412361) (lf 1630363545496281162)) (node (node (lf 123708011454623) (lf 3408231) (lf 123708011454623) (lf 123708011454623)) (node (lf 16980091053) (lf 136354877866086) (lf 16980091053) (lf 16980091053)) (lf 66526963769429) (lf 1080995317913796814))) (node (node (node (lf 368657) (lf 70927023726655) (lf 368657) (lf 368657)) (node (lf 58827831861283) (lf 1032197) (lf 58827831861283) (lf 58827831861283)) (lf 14295867589) (lf 8265136760400524181660)) (node (node (lf 30238247673875) (lf 3293453) (lf 30238247673875) (lf 30238247673875)) (node (lf 62126769446959) (lf 16644186232) (lf 62126769446959) (lf 62126769446959)) (lf 981897982156300482) (lf 1892455)) (node (node (lf 4093911069) (lf 3473729) (lf 4093911069) (lf 4093911069)) (node (lf 12953526425) (lf 126456722931776) (lf 12953526425) (lf 12953526425)) (lf 132506252353737) (lf 62129722712109)) (node (node (lf 93469629776035) (lf 3408241) (lf 93469629776035) (lf 93469629776035)) (lf 69823216705567) (lf 119311441666201) (lf 141303419363561))) (node (node (node (lf 385041) (lf 70927023743073) (lf 385041) (lf 385041)) (node (lf 1053944578930204834) (lf 13422878792) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 127007083520195) (lf 69825364451407)) (node (node (lf 7895918115861830975622) (lf 3408153) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7084346957107568115856) (lf 131951596797976) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15906480331) (lf 66528037642343)) (node (node (lf 2214846487) (lf 3195211) (lf 2214846487) (lf 2214846487)) (node (lf 1414163272302936090) (lf 117661971955796) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 118761551593620) (lf 16980517101)) (node (node (lf 56627600613411) (lf 3375485) (lf 56627600613411) (lf 56627600613411)) (lf 1581121) (lf 9150593986187843141784) (lf 9445818464106941382832)))) (node (node (node (node (lf 873787397950718084) (lf 17249018089) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486322024707362447494) (lf 11274616837) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 141300197695665) (lf 1810525)) (node (node (lf 1450129) (lf 141303956250817) (lf 1450129) (lf 1450129)) (node (lf 15906218149) (lf 1106046) (lf 15906218149) (lf 15906218149)) (lf 128107668906183) (lf 106390194929471084095537184)) (node (node (lf 6789122479188201341064) (lf 3408169) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1396146674501730326) (lf 109963377180726) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 14027448523) (lf 16175145129)) (node (node (lf 35736342749209) (lf 3539291) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557187741) (lf 131956025983066) (lf 106115557187741) (lf 106115557187741)) (lf 1777753) (lf 69826438324303))) (node (node (node (lf 1237127) (lf 68726792364093) (lf 1237127) (lf 1237127)) (node (lf 101716705222793) (lf 15033171973) (lf 101716705222793) (lf 101716705222793)) (lf 111063963566275) (lf 121510733455565)) (node (node (lf 10268876947) (lf 3350935) (lf 10268876947) (lf 10268876947)) (node (lf 16040468655) (lf 14362484822) (lf 16040468655) (lf 16040468655)) (lf 12175328513094859710530) (lf 9445746397716005126304)) (node (node (lf 120407060603027) (lf 3359035) (lf 120407060603027) (lf 120407060603027)) (node (lf 35737953443865) (lf 123157785346106) (lf 35737953443865) (lf 35737953443865)) (lf 62127843418185) (lf 131407546245323)) (node (node (lf 123708011454617) (lf 3539303) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738356244535) (lf 136355146301546) (lf 35738356244535) (lf 35738356244535)) (lf 66526963769417) (lf 1076488969238724782))) (node (node (node (lf 630789) (lf 1720445434923434046) (lf 630789) (lf 630789)) (node (lf 102816082665643) (lf 1105937) (lf 102816082665643) (lf 102816082665643)) (lf 56629748359235) (lf 1826911)) (node (node (lf 47832447000599) (lf 3244303) (lf 47832447000599) (lf 47832447000599)) (node (lf 62126769446953) (lf 1187966) (lf 62126769446953) (lf 62126769446953)) (lf 5436448843) (lf 61029808136231)) (node (node (lf 10537361557) (lf 3391811) (lf 10537361557) (lf 10537361557)) (node (lf 16711622809) (lf 138551351017536) (lf 16711622809) (lf 16711622809)) (lf 8855446076609906933904) (lf 68727060930605)) (node (node (lf 11342749859) (lf 3506545) (lf 11342749859) (lf 11342749859)) (lf 106115691405495) (lf 123709622493337) (lf 141303419347177))) (node (node (node (lf 1433745) (lf 70926889590881) (lf 1433745) (lf 1433745)) (node (lf 3020251173) (lf 14362402902) (lf 3020251173) (lf 3020251173)) (lf 127007486173379) (lf 105784551419033653416149022)) (node (node (lf 18143619768341) (lf 3522841) (lf 18143619768341) (lf 18143619768341)) (node (lf 8855301943827363070096) (lf 100066832859176) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 14832738501) (lf 66527500754985)) (node (node (lf 4228112411) (lf 3490127) (lf 4228112411) (lf 4228112411)) (node (lf 103916399583387) (lf 128657088397396) (lf 103916399583387) (lf 103916399583387)) (lf 52232775721031) (lf 139104396091565)) (node (node (lf 56628003266595) (lf 3359103) (lf 56628003266595) (lf 56628003266595)) (lf 70922862469153) (lf 51133398212635) (lf 1024085))))) (node (node (node (node (node (lf 548869) (lf 1892535) (lf 548869) (lf 548869)) (node (lf 96218610196643) (lf 3506559) (lf 96218610196643) (lf 96218610196643)) (lf 96718788228421268019740704) (lf 1558297154224209946)) (node (node (lf 1433759) (lf 70926621089889) (lf 1433759) (lf 1433759)) (node (lf 7315267629) (lf 15435874311) (lf 7315267629) (lf 7315267629)) (lf 1646665) (lf 123710025162911)) (node (node (lf 48932092846103) (lf 3178785) (lf 48932092846103) (lf 48932092846103)) (node (lf 12617973924) (lf 117659019165736) (lf 12617973924) (lf 12617973924)) (lf 5436465227) (lf 66527500509225)) (node (node (lf 10805829783) (lf 3391829) (lf 10805829783) (lf 10805829783)) (node (lf 103366643761306) (lf 119861129461846) (lf 103366643761306) (lf 103366643761306)) (lf 1540282755513507862) (lf 62129856929895))) (node (node (node (lf 565253) (lf 16711884985) (lf 565253) (lf 565253)) (node (lf 57727649128487) (lf 12483338298) (lf 57727649128487) (lf 57727649128487)) (lf 9445602264933595480224) (lf 51133398294557)) (node (node (lf 1812127763) (lf 1157563659344150720) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 12214255633) (lf 3288719399) (lf 3288719399)) (lf 7969930299079227113608) (lf 123710025212065)) (node (node (lf 7969822190145161560200) (lf 3260715) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416639143) (lf 126456051843126) (lf 12416639143) (lf 12416639143)) (lf 14966972619) (lf 136905372803241)) (node (node (lf 53330676293661) (lf 3408225) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100906021037) (lf 128657893703776) (lf 139100906021037) (lf 139100906021037)) (lf 53332287348809) (lf 132507192090855))) (node (node (node (lf 79790579942186610048679940) (lf 139104127525053) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118005452542083208) (lf 15704563818) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13490495683) (lf 123709890928845)) (node (node (lf 10537345173) (lf 3547567) (lf 10537345173) (lf 10537345173)) (node (lf 16040452263) (lf 15435874321) (lf 16040452263) (lf 16040452263)) (lf 120410282221763) (lf 15637979301)) (node (node (lf 120409073868947) (lf 3309885) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416639145) (lf 138550948364346) (lf 12416639145) (lf 12416639145)) (lf 101553901350691461298487312) (lf 130857723322538)) (node (node (lf 2617548835) (lf 3539307) (lf 2617548835) (lf 2617548835)) (node (lf 69823350956087) (lf 16107159664) (lf 69823350956087) (lf 69823350956087)) (lf 119311441764553) (lf 62129722695761))) (node (node (node (lf 1417361) (lf 70927023841401) (lf 1417361) (lf 1417361)) (node (lf 102816082649251) (lf 11275395112) (lf 102816082649251) (lf 102816082649251)) (lf 56630151012419) (lf 69825498701911)) (node (node (lf 84023517546408279781031942) (lf 3391763) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106114751783081) (lf 109961363914776) (lf 106114751783081) (lf 106114751783081)) (lf 7315529805) (lf 1612349146650951718)) (node (node (lf 14832378013) (lf 3375433) (lf 14832378013) (lf 14832378013)) (node (lf 9150449853405433495704) (lf 123158724870216) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 12544200349672429617172) (lf 132507057873101)) (node (node (lf 11611218085) (lf 3424633) (lf 11611218085) (lf 11611218085)) (lf 105015911309487) (lf 123709622395033) (lf 141303419314353)))) (node (node (node (node (lf 1597573) (lf 8658034793) (lf 1597573) (lf 1597573)) (node (lf 127005875314855) (lf 1089543) (lf 127005875314855) (lf 127005875314855)) (lf 141300197744829) (lf 122610245001371)) (node (node (lf 1187857) (lf 141304224751857) (lf 1187857) (lf 1187857)) (node (lf 11611234469) (lf 16107044871) (lf 11611234469) (lf 11611234469)) (lf 99135164195684672269221896) (lf 1008928926440472734)) (node (node (lf 84628054252200188107210760) (lf 3391779) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103366442385556) (lf 128654135607336) (lf 103366442385556) (lf 103366442385556)) (lf 5302214727) (lf 15638257833)) (node (node (lf 12819095707) (lf 3424599) (lf 12819095707) (lf 12819095707)) (node (lf 35738222026781) (lf 131955757547606) (lf 35738222026781) (lf 35738222026781)) (lf 122610110881991) (lf 62129856897103))) (node (node (node (lf 1613957) (lf 136904835801273) (lf 1613957) (lf 1613957)) (node (lf 89464347826477860678582308) (lf 13422862408) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 4765294659) (lf 68725987057741)) (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 12885426193) (lf 4228243499) (lf 4228243499)) (lf 8560262142083443753096) (lf 141302345490641)) (node (node (lf 50031738707987) (lf 3309873) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515577) (lf 138550679928886) (lf 1515577) (lf 1515577)) (lf 16040845519) (lf 1925227)) (node (node (lf 87046201075363972919820304) (lf 3514795) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 16980123837) (lf 15033417824) (lf 16980123837) (lf 16980123837)) (lf 48934106505241) (lf 132507192058031))) (node (node (node (lf 7379382255801213173892) (lf 1153060608667254972) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 32438613270563) (lf 16644087928) (lf 32438613270563) (lf 32438613270563)) (lf 117111747322053) (lf 139103322218653)) (node (node (lf 7822122132367603810436) (lf 3195149) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62125695688749) (lf 16107044881) (lf 62125695688749) (lf 62125695688749)) (lf 129206509461699) (lf 15570862244)) (node (node (lf 2214830107) (lf 3375425) (lf 2214830107) (lf 2214830107)) (node (lf 106115288719513) (lf 117660629778496) (lf 106115288719513) (lf 106115288719513)) (lf 123709085556937) (lf 1941613)) (node (node (lf 11208532131) (lf 3285391) (lf 11208532131) (lf 11208532131)) (lf 34638576148511) (lf 136904298930391) (lf 111225898279995991998988336))) (node (node (node (lf 1679533) (lf 70927023808625) (lf 1679533) (lf 1679533)) (node (lf 837765199746654370) (lf 12885426183) (lf 837765199746654370) (lf 837765199746654370)) (lf 98531217821735768159698950) (lf 52232909938767)) (node (node (lf 100615985504407) (lf 3211543) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030833321) (lf 123155503644696) (lf 132503030833321) (lf 132503030833321)) (lf 14027432139) (lf 16040911047)) (node (node (lf 8117414157133615939732) (lf 3490121) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1414164371881812010) (lf 136352864600136) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 121510330671253) (lf 15906726061)) (node (node (lf 1368103) (lf 3539321) (lf 1368103) (lf 1368103)) (lf 864796144299262110) (lf 8265118743802991411352) (lf 9445818464107210014896)))) (node (node (node (node (lf 1335443) (lf 8121032761) (lf 1335443) (lf 1335443)) (node (lf 6715398561535624495238) (lf 1187973) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 141300197744817) (lf 999920078253801626)) (node (node (lf 663569) (lf 141304224686273) (lf 663569) (lf 663569)) (node (lf 12685025453) (lf 16912449543) (lf 12685025453) (lf 12685025453)) (lf 99135754527527676485861384) (lf 53332689952801)) (node (node (lf 88520954912905) (lf 3211559) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638307581975) (lf 11275321384) (lf 34638307581975) (lf 34638307581975)) (lf 7449731143) (lf 128108608430249)) (node (node (lf 14966841503) (lf 3391835) (lf 14966841503) (lf 14966841503)) (node (lf 11658900736126696652828) (lf 123159932829786) (lf 11658900736126696652828) (lf 11658900736126696652828)) (lf 14564384919) (lf 69826438324327))) (node (node (node (lf 319495) (lf 8389501021) (lf 319495) (lf 319495)) (node (lf 89464347826477860678565896) (lf 14362386518) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 13356277955) (lf 123709890977997)) (node (node (lf 46731190542357) (lf 3252619) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702699) (lf 14227767313) (lf 11879702699) (lf 11879702699)) (lf 58829979639883) (lf 9445746397716005191888)) (node (node (lf 102815008792731) (lf 3473719) (lf 102815008792731) (lf 102815008792731)) (node (lf 31339772715033) (lf 116560715481146) (lf 31339772715033) (lf 31339772715033)) (lf 62127843434569) (lf 1630363545496281130)) (node (node (lf 106113677893785) (lf 3424615) (lf 106113677893785) (lf 106113677893785)) (node (lf 16980091037) (lf 138553901154406) (lf 16980091037) (lf 16980091037)) (lf 53332287332377) (lf 1080995317913796782))) (node (node (node (lf 630801) (lf 70927023595583) (lf 630801) (lf 630801)) (node (lf 10994520702001000833058) (lf 1089662) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 7822338331541218279556) (lf 9298167940976811278492)) (node (node (lf 47830433718291) (lf 3326221) (lf 47830433718291) (lf 47830433718291)) (node (lf 35737416605737) (lf 16912449553) (lf 35737416605737) (lf 35737416605737)) (lf 1053955576194228418) (lf 61029942616135)) (node (node (lf 6241394717) (lf 3506497) (lf 6241394717) (lf 6241394717)) (node (lf 16711688377) (lf 128655746220096) (lf 16711688377) (lf 16711688377)) (lf 8265082710607389065360) (lf 68726792478797)) (node (node (lf 1351717) (lf 3441009) (lf 1351717) (lf 1351717)) (lf 69823216672815) (lf 136903762043033) (lf 132507192074449))) (node (node (node (lf 647185) (lf 70927023743041) (lf 647185) (lf 647185)) (node (lf 1053944579064422562) (lf 14227767303) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 118211393167559) (lf 69825364451359)) (node (node (lf 7896026205551489900678) (lf 3424537) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8855234388183685070992) (lf 136349643374616) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14027432133) (lf 62129454243913)) (node (node (lf 4228128799) (lf 3260747) (lf 4228128799) (lf 4228128799)) (node (lf 1414164371814563866) (lf 119860995244116) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 120960574849172) (lf 16175177933)) (node (node (lf 30239724216359) (lf 3391869) (lf 30239724216359) (lf 30239724216359)) (lf 35738356228129) (lf 9150593986187708924056) (lf 9445818463007429755056)))) (node (node (node (node (lf 1089541) (lf 17249018073) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 11275378728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197695649) (lf 53332555817045)) (node (node (lf 1712273) (lf 141303956119745) (lf 1712273) (lf 1712273)) (node (lf 15906349229) (lf 10200743953) (lf 15906349229) (lf 15906349229)) (lf 128107132035269) (lf 106390194929471083827036192)) (node (node (lf 7969714099905612644488) (lf 3424553) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11437260579666835849238) (lf 116560447045686) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027448519) (lf 16712016073)) (node (node (lf 53328528793625) (lf 3342685) (lf 53328528793625) (lf 53328528793625)) (node (lf 139101174472891) (lf 136354072559706) (lf 139101174472891) (lf 139101174472891)) (lf 53332287348821) (lf 69826438324271))) (node (node (node (lf 1368199) (lf 14020102025498287898684) (lf 1368199) (lf 1368199)) (node (lf 128105521225897) (lf 15033475168) (lf 128105521225897) (lf 128105521225897)) (lf 1613893) (lf 139103053766869)) (node (node (lf 117108257235091) (lf 3416479) (lf 117108257235091) (lf 117108257235091)) (node (lf 11745452199) (lf 14630469649) (lf 11745452199) (lf 11745452199)) (lf 12175328519691929477186) (lf 9445746397715736690848)) (node (node (lf 120409073885339) (lf 3391803) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524816023593) (lf 126456320278586) (lf 66524816023593) (lf 66524816023593)) (lf 62128917192781) (lf 131407546245291)) (node (node (lf 7084274890716363292816) (lf 3391851) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35738356244527) (lf 138554169589866) (lf 35738356244527) (lf 35738356244527)) (lf 53332287234073) (lf 1974385))) (node (node (node (lf 368669) (lf 1720445434923302974) (lf 368669) (lf 368669)) (node (lf 129204361732267) (lf 1187975) (lf 129204361732267) (lf 129204361732267)) (lf 47834058006599) (lf 53332690034775)) (node (node (lf 30238650327059) (lf 3260687) (lf 30238650327059) (lf 30238650327059)) (node (lf 91882494582086001678942224) (lf 92369177608216) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5167996997) (lf 1612349146718330950)) (node (node (lf 12684861595) (lf 3178821) (lf 12684861595) (lf 12684861595)) (node (lf 106115288604825) (lf 12885934144) (lf 106115288604825) (lf 106115288604825)) (lf 8855446076609772716176) (lf 13429788191944845393964)) (node (node (lf 11342749859) (lf 3539313) (lf 11342749859) (lf 11342749859)) (lf 106115691405487) (lf 136903762026697) (lf 132507057856721))) (node (node (node (lf 1695889) (lf 70926889590849) (lf 1695889) (lf 1695889)) (node (lf 4094009387) (lf 14630469639) (lf 4094009387) (lf 4094009387)) (lf 7896134315035445444742) (lf 123710025195735)) (node (node (lf 18143619768329) (lf 3162395) (lf 18143619768329) (lf 18143619768329)) (node (lf 12685090981) (lf 102265856147496) (lf 12685090981) (lf 12685090981)) (lf 15906480325) (lf 57731273269289)) (node (node (lf 4228112407) (lf 3178833) (lf 4228112407) (lf 4228112407)) (node (lf 105015911211163) (lf 131955623329876) (lf 105015911211163) (lf 105015911211163)) (lf 52232775720983) (lf 16980484301)) (node (node (lf 56628540137507) (lf 3383707) (lf 56628540137507) (lf 56628540137507)) (lf 96716463925156082222497824) (lf 52232909840411) (lf 2040039))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1761463) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100616656707747) (lf 3539327) (lf 100616656707747) (lf 100616656707747)) (lf 96718788228420168508112928) (lf 122610379350219)) (node (node (lf 1695903) (lf 70926621089857) (lf 1695903) (lf 1695903)) (node (lf 4094009381) (lf 15436144742) (lf 4094009381) (lf 4094009381)) (lf 48933703852103) (lf 122610245099727)) (node (node (lf 84628054144109948558278664) (lf 3211553) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12617973908) (lf 119858042454056) (lf 12617973908) (lf 12617973908)) (lf 5436465223) (lf 16175145191)) (node (node (lf 12819112095) (lf 3424597) (lf 12819112095) (lf 12819112095)) (node (lf 104466155389082) (lf 123159664394326) (lf 104466155389082) (lf 104466155389082)) (lf 1540279456911376406) (lf 69826572574827))) (node (node (node (lf 1122437) (lf 141303956185305) (lf 1122437) (lf 1122437)) (node (lf 57728185999399) (lf 12885426181) (lf 57728185999399) (lf 57728185999399)) (lf 9445602264933327044768) (lf 53332555767885)) (node (node (lf 1234000593027235859) (lf 1157563658807279808) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 4228259887) (lf 12215001142) (lf 4228259887) (lf 4228259887)) (lf 8560226109437932765320) (lf 123710025179345)) (node (node (lf 1269787) (lf 3309867) (lf 1269787) (lf 1269787)) (node (lf 12416639127) (lf 128655075131446) (lf 12416639127) (lf 12416639127)) (lf 16040714443) (lf 132506789159081)) (node (node (lf 53330676293657) (lf 3440993) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100906021021) (lf 131956428636256) (lf 139100906021021) (lf 139100906021021)) (lf 66526963769431) (lf 132507192090831))) (node (node (node (lf 79791760605864921497911300) (lf 140754468831452) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034123400) (lf 16107044869) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 117111747289283) (lf 139103322218709)) (node (node (lf 117108525703317) (lf 3383707) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040583343) (lf 15436226662) (lf 16040583343) (lf 16040583343)) (lf 129206375243971) (lf 15906414757)) (node (node (lf 837756402579759250) (lf 3277119) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416639129) (lf 12483280954) (lf 12416639129) (lf 12416639129)) (lf 123709085573321) (lf 1071986469458493610)) (node (node (lf 2885984291) (lf 3178861) (lf 2885984291) (lf 2885984291)) (node (lf 69823350956079) (lf 138555109113976) (lf 69823350956079) (lf 69823350956079)) (lf 136903762043093) (lf 62129722499121))) (node (node (node (lf 1679505) (lf 70927023841393) (lf 1679505) (lf 1679505)) (node (lf 129204361715875) (lf 12214255623) (lf 129204361715875) (lf 129204361715875)) (lf 56630687883331) (lf 53332690001951)) (node (node (lf 87421443301523) (lf 3178773) (lf 87421443301523) (lf 87421443301523)) (node (lf 132503030849705) (lf 116558433779736) (lf 132503030849705) (lf 132503030849705)) (lf 6241755205) (lf 16040927463)) (node (node (lf 12684861589) (lf 3408201) (lf 12684861589) (lf 12684861589)) (node (lf 1531963) (lf 126457259802696) (lf 1531963) (lf 1531963)) (lf 121510599237829) (lf 132507057873069)) (node (node (lf 11611218085) (lf 3449251) (lf 11611218085) (lf 11611218085)) (lf 105015911309471) (lf 136904298930329) (lf 132506789224625)))) (node (node (node (node (lf 1204359) (lf 8658034777) (lf 1204359) (lf 1204359)) (node (lf 100617059360931) (lf 139269) (lf 100617059360931) (lf 100617059360931)) (lf 106115691389105) (lf 122060556427466)) (node (node (lf 139273) (lf 141304224751841) (lf 139273) (lf 139273)) (node (lf 12684992683) (lf 16107233392) (lf 12684992683) (lf 12684992683)) (lf 99135754491495030974873608) (lf 1004422578034032798)) (node (node (lf 84628054252200188107194376) (lf 3178789) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1499191) (lf 131952670539816) (lf 1499191) (lf 1499191)) (lf 6375989323) (lf 136905372803303)) (node (node (lf 14966579355) (lf 3473751) (lf 14966579355) (lf 14966579355)) (node (lf 68723839311931) (lf 136353804124246) (lf 68723839311931) (lf 68723839311931)) (lf 14967054551) (lf 62129856897071))) (node (node (node (lf 1105927) (lf 1153058409375531192) (lf 1105927) (lf 1105927)) (node (lf 89464347790445215167578120) (lf 14227767301) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 5033730115) (lf 68725987057693)) (node (node (lf 84672462880915) (lf 3195139) (lf 84672462880915) (lf 84672462880915)) (node (lf 4228243495) (lf 12886089792) (lf 4228243495) (lf 4228243495)) (lf 1663051) (lf 141302345474265)) (node (node (lf 10404224882845128286226) (lf 3359031) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35737953558569) (lf 12214845494) (lf 35737953558569) (lf 35737953558569)) (lf 8781650092566125297862) (lf 59930564976683)) (node (node (lf 123705863954589) (lf 3539297) (lf 123705863954589) (lf 123705863954589)) (node (lf 139101174472877) (lf 128658296356966) (lf 139101174472877) (lf 139101174472877)) (lf 66526426882073) (lf 131407411994831))) (node (node (node (lf 7379454313395251101828) (lf 139104060407996) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58827831877675) (lf 16912449541) (lf 58827831877675) (lf 58827831877675)) (lf 13758963909) (lf 139103053717709)) (node (node (lf 1237015) (lf 3244301) (lf 1237015) (lf 1237015)) (node (lf 35737416622121) (lf 16107315312) (lf 35737416622121) (lf 35737416622121)) (lf 129207314800843) (lf 15839297700)) (node (node (lf 4093878299) (lf 3408193) (lf 4093878299) (lf 4093878299)) (node (lf 101717107875993) (lf 119859653066816) (lf 101717107875993) (lf 101717107875993)) (lf 132505178579145) (lf 68727060930667)) (node (node (lf 11476967587) (lf 3309935) (lf 11476967587) (lf 11476967587)) (lf 69823216705591) (lf 123709622509721) (lf 111225898279995991730552880))) (node (node (node (lf 918828892453732484) (lf 70927023808609) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053937981860438178) (lf 12886007872) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 113812943986883) (lf 69825364451415)) (node (node (lf 118209782161559) (lf 3277079) (lf 118209782161559) (lf 118209782161559)) (node (lf 132504104607917) (lf 126454038577176) (lf 132504104607917) (lf 132504104607917)) (lf 13758980293) (lf 1071984270166769830)) (node (node (lf 1302559) (lf 3539273) (lf 1302559) (lf 1302559)) (node (lf 1414164371881811994) (lf 138551887888456) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 120960776315076) (lf 139104127639757)) (node (node (lf 25841275035683) (lf 3187075) (lf 25841275035683) (lf 25841275035683)) (lf 864796144030826654) (lf 9150593986187843240088) (lf 8892402629997261095088)))) (node (node (node (node (lf 1597587) (lf 8120901689) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 10200743941) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115557105825) (lf 120960977551514)) (node (node (lf 1187977) (lf 141304224555201) (lf 1187977) (lf 1187977)) (node (lf 15906250925) (lf 16912539772) (lf 15906250925) (lf 15906250925)) (lf 128106595147973) (lf 53332287299617)) (node (node (lf 119307817394325) (lf 3227943) (lf 119307817394325) (lf 119307817394325)) (node (lf 1396149973103861798) (lf 102266795671606) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 7449862223) (lf 16712081641)) (node (node (lf 8191210140627843104918) (lf 3440987) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953559227) (lf 126458467762266) (lf 12953559227) (lf 12953559227)) (lf 14967038151) (lf 61030076833871))) (node (node (node (lf 581639) (lf 8389500989) (lf 581639) (lf 581639)) (node (lf 97318121824421) (lf 14630469637) (lf 97318121824421) (lf 97318121824421)) (lf 13624713411) (lf 139103322218715)) (node (node (lf 10182981046450943836164) (lf 3285391) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11879702695) (lf 14228267092) (lf 11879702695) (lf 11879702695)) (lf 58829979607107) (lf 8302034753247350751392)) (node (node (lf 120407194837147) (lf 3506487) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524279136297) (lf 117660227125306) (lf 66524279136297) (lf 66524279136297)) (lf 62128917192783) (lf 13355938164705535279146)) (node (node (lf 123705863938201) (lf 3457383) (lf 123705863938201) (lf 123705863938201)) (node (lf 9298023808194401632412) (lf 15436071014) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 66526426865737) (lf 1080995317913600174))) (node (node (node (lf 237573) (lf 69826438225983) (lf 237573) (lf 237573)) (node (lf 10994736874783114616866) (lf 139271) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1630279) (lf 9298154428528259072156)) (node (node (lf 30238650343447) (lf 3162383) (lf 30238650343447) (lf 30238650343447)) (node (lf 62125695672361) (lf 16912621692) (lf 62125695672361) (lf 62125695672361)) (lf 1053962173263995074) (lf 61029942616103)) (node (node (lf 4093878293) (lf 3522881) (lf 4093878293) (lf 4093878293)) (node (lf 12416524441) (lf 131954281152576) (lf 12416524441) (lf 12416524441)) (lf 8855378520966094717072) (lf 68726792478765)) (node (node (lf 1315075282931302404) (lf 3457393) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 69823216672799) (lf 123709622493385) (lf 132507192074417))) (node (node (node (lf 9961593105864873607174) (lf 70927023611969) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1417261) (lf 14228185172) (lf 1417261) (lf 1417261)) (lf 127007486189767) (lf 69825364418639)) (node (node (lf 7896026205551422750854) (lf 3473689) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8855301943827497320592) (lf 138548666662936) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14832771277) (lf 62129454243881)) (node (node (lf 6375612447) (lf 3342667) (lf 6375612447) (lf 6375612447)) (node (lf 105016045559979) (lf 123159530176596) (lf 105016045559979) (lf 105016045559979)) (lf 990910679573102740) (lf 16175177901)) (node (node (lf 56628003282983) (lf 3416479) (lf 56628003282983) (lf 56628003282983)) (lf 35738356162593) (lf 1794139) (lf 1024121)))) (node (node (node (node (lf 73733) (lf 17249018041) (lf 73733) (lf 73733)) (node (lf 1384489) (lf 12214255621) (lf 1384489) (lf 1384489)) (lf 7121298999747529801888) (lf 68725987057755)) (node (node (lf 1204243) (lf 141303419248833) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486564) (lf 10201735192) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128107668906181) (lf 106390194929469984315408416)) (node (node (lf 7969822190145161576596) (lf 3457321) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1396149973036613654) (lf 117659958689846) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 14966989007) (lf 16712016041)) (node (node (lf 53330676293663) (lf 3318163) (lf 53330676293663) (lf 53330676293663)) (node (lf 12685107373) (lf 138553095848026) (lf 12685107373) (lf 12685107373)) (lf 48934106603593) (lf 69826438291535))) (node (node (node (lf 1630343) (lf 141304224653533) (lf 1630343) (lf 1630343)) (node (lf 6789194545579406164104) (lf 15435874309) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11953868503918561476612) (lf 121510733455517)) (node (node (lf 10537312403) (lf 3449251) (lf 10537312403) (lf 10537312403)) (node (lf 12819226795) (lf 14630920282) (lf 12819226795) (lf 12819226795)) (lf 113813212455107) (lf 9445746396616225063072)) (node (node (lf 102815008776339) (lf 3440955) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524816023577) (lf 128655343566906) (lf 66524816023577) (lf 66524816023577)) (lf 62128917192777) (lf 130307900137643)) (node (node (lf 8264866511433774596240) (lf 3441003) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 35738356244511) (lf 15704506474) (lf 35738356244511) (lf 35738356244511)) (lf 66526963769369) (lf 62129856913489))) (node (node (node (lf 630813) (lf 14093889002892771967038) (lf 630813) (lf 630813)) (node (lf 102815948431523) (lf 10200743943) (lf 102815948431523) (lf 102815948431523)) (lf 56630151028807) (lf 69825498701915)) (node (node (lf 47832446984211) (lf 3293455) (lf 47832446984211) (lf 47832446984211)) (node (lf 91882494649641645491191824) (lf 100065759117336) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 6241755211) (lf 1612349146718330918)) (node (node (lf 14832345243) (lf 3195205) (lf 14832345243) (lf 14832345243)) (node (lf 136902151184553) (lf 116561655005256) (lf 136902151184553) (lf 136902151184553)) (lf 1744981) (lf 13429788193594314162220)) (node (node (lf 11611185315) (lf 3252619) (lf 11611185315) (lf 11611185315)) (lf 106115691405471) (lf 119311307448473) (lf 141303419347153))) (node (node (node (lf 1302663) (lf 70926889525345) (lf 1302663) (lf 1302663)) (node (lf 7315234859) (lf 14630838362) (lf 7315234859) (lf 7315234859)) (lf 8486430125394151096454) (lf 123710025195727)) (node (node (lf 31338296188951) (lf 3195163) (lf 31338296188951) (lf 31338296188951)) (node (lf 12685090965) (lf 105564391079976) (lf 12685090965) (lf 12685090965)) (lf 15906611405) (lf 66528037642313)) (node (node (lf 6375596055) (lf 3211601) (lf 6375596055) (lf 6375596055)) (node (lf 104466222637226) (lf 136353669906516) (lf 104466222637226) (lf 104466222637226)) (lf 48934106488855) (lf 16980484269)) (node (node (lf 56628540203047) (lf 3408255) (lf 56628540203047) (lf 56628540203047)) (lf 96718788228421268288241712) (lf 1558297154291458122) (lf 2040023))))))
set_option maxRecDepth 524288 in
private def p2473586 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc44ba4c7d834e21c451d885b0aa6280445f898d0ff21fdc2c18a2f149e196c2eb864711261ad24bcca1f18c231f44bc4c7f8746293a63eca1f143607b463dc3b9068a0caa4bcca1f12f2286a63cc1a710e228ec42e865b0cde28dc629c6330c2525e66298a11003a0d140f48309060a294c0b38925148e1c6c61948b592f228cc00288b5032d31de1af82f1048d22d650d8803147e1bc40f680f90df228ac63588b5144d31d61d7806e98e72844505801d0b96154c44f87f30d7a1afc3fa86830d0a1dd43bb808b00de0b1c0b5842492f328cc6288a33000a040407f831512f2065a638c9f7130931be47e896492f328cc07c8025003e25e40d38a3b100628fc5298871103227844f488c7118227ec4b5885b0db612446338a2a98db112c2b74c6b834e31a651d8c678b961fe43fb8a2f149e312622886470add3116632881892f328cc50d81ed144e200c51f8a53124a291c38d88b492eb0d440f48240924b21b43c5881910b6245e4f088fd93fa27ea45bc1e9060922d65088a0b003a1fe44268a2f17c20132426c1e906a209123cbc6dd187e2782331c9e513ce275228ac4510d990fe64f48818800b00141fc80db143e318450f86fb18a512f65078003141201dc10188db07f7277c48b43f9800a28cc02c81978ffe292a02cc6fb1885001662280db143e318462280db143e087c08080ff03322844011801f000a08d448f88c113d2206443187f7149e31945138343075a108c182842907c207ac424877305e9001662280db143e040407f819902f2049c0678a111416015c5078003000228241528059144604bc47e88ff115a22c462488d911da245440c80770406278428188c7131226c40028c5b0f2e069c51b8a4314760fe41c3826901161a040cb43f99422282c1f383e5011501661528c4501b6249408080ff02f2015c50780030002282402c807711ae236446d88ad116222d44828c4911fe245c40c813104062784463893b131227ec6338057141e06b432e85830db631a202cc1790a2a01645138005118e2784529881910da219443788630ff2291c5278a3b00b728bc1d687730c8e213202cc3f707f20fec40c89e1118e24ec1b64005854a05e402d805900ae283c002800112f226244d88c5b026223f447f8903115a22c445b8905125623b448a8975035a0b7c3cb878d097a198a28ac2a500ae000c0008a090406244c48a88ad1162312447f88190262278433688c7131227ec2c1851518d321645294c45946631146284c6787ee0fe41b64c5f88a212b262cc49112db230c4b64c418ed22122492c2ab124a31040fc8a1f18b21bec6304c59943e05e408080ff00ae283c011801f141208d448c891f118e23044c489b113d22004525881918b2317c03b88d7115a241463281ad10de294a632c87114a5318e3b9884698bf11a42c185170db9316650f88071465310651f8c41100a287a62ac861188f26344f38a00988328fc06d8803146525864ef8960924b05e41558c4106d6040407f805900ae283c0018001141208944928131188e287c6288a3318aa3164463898918b601dc46c88b11246095c62f8c619002292a62fca0f141201dc46b88ad18b2231c4fd8c4914a631763ca885a98b719b4234858298b30b2c0cc89e11002292c40c886307f61fdc5138a4f18af0d0c6254c55943e314e4028a3e98a3201c50f4c4f88ae1b72626c61b0bfd312e1d68428924b0894155810101fe01645078003141223f447f8903115a22c445b88d911da2454492807704ae311c50f87971362231c4f0880114962064624c92b120a016402b8a0f07f606b444282de988f036c622c1f91466310e4018a3e8f2f000c0008a0901ca080c23487970db9310602c8057000600040978255120627344924c3f93fa26c261ec5710ae60c1c0b58c3b89f601ba61cc4530ad60c2c1d58c37875201ba614c4f1185130d6151825498671b3436584fd0eee01ba618c6cd0d9613f422a4c2f90ca216a616c4f3052201ba615c9b113fa2462614c4f3108d309e12d8382984b038406f8c1c98470c5c36f8c21926a307e4ec89b6983b07f40ff8bf797ee001a60dc1950c2530660a28612982f0f7c1c04c1581b60c62609c1f9062d260e4c488c713053046320806e981f1d143a5829d09e601ba466c061035623344f88906981b2364605c06111622332604c7850dbd22ae4558006980f13443a44c05800e018445589ef1195300e4f08c0193fa24ba5ffc9b10db91dc63b8876f00dd2ff61cb838097f70f3c42d446f88de2fe6265843a97ef01dc45789f111b12fd646c807697e727f44f04bf1886e1d0a5f7c7f916ed2fb60f4804904892fae0ed830897d303242b94be597d62d5c58c8be5066e0ce41968aff15c61fe45f48b4a97d72fac5948bb10666206437886f90ff21b245b5845117b12fae5f2832d06660cf419f8afb15be1fe458e8be983d22f9e064830897cb206437886f30dfe1fe43648b7908a22d9a331c4690cc614dc28c4be38de21bcc37c86fb16d62c3c5f0c45117bf07a43664bd797a22f5c0f48bdd96322f6e19e8afa97b32de43798b7c97af2f4419b833303d22bfa5eac59b179e15bc2288bd397a62e1c2dd8b6097a7169c2d58b6497a30cb41824bcf979e2f445b985a716ed2f462d985a1170d2f3e5bf8b8f0b3a2ea25e6c0290156056c0a3807900dd) (q (ReplayFast.packedGroup 6 0x332e30d8629192a293a64ec3c5193d016e4b3891b004a008c00f86f100b608c424a8a1b0a7e3272662c79f10b1329e51d888f0ff6293a630cc61194d324e3ba806e924327b4118891d918a248211bc7ff146501663c586e48007279c48e4001800605e4067805901b6287c6308cc51496000411b834b86820cfc50d8a27065a324a11bc3b90042007c08788f71182247c11b8a270696286c011801f06860cac40281ed147e1bec1184237803e008408788f9118627ac11b8a1b100a28fc52986fb10e22062659c023003e08c437887050e0228ac52387f70ff2293c517877318ff11443644237868a294c1e088b714461fdc63f40018002289c659823699931dd43fa42378002289c11b8021003e043c47c88c313d60d2c50d8805147e294c37d8819124a21945238a4f198f0eb43b9884886970d2c6494cc38ef2330a11bc23719670cb41a08a1b192722dc1d68c9294131be46598a2a846f218c010801f021e23c446389fb0fee294c527885d112e2822000c021003e0cfc08788f111ea23e446388bf118627ec4a889eb000208da662c059196f036c64fc801143d316662c89b8993711843c586dc98df11843704a0f98de216a504c66514751f06230858280af199442e400190c610145298057141e0004504885d10b619dc33782a90f81318606d8a1f0b5e318202cca33100e016211bca53046e324a634c8590a1723f44d144758586022a189c9870d3e040645f89a680b328cc0938a1f0202289c02c8a5307720f3c5fe8a22832f21bc334869d020b142c42c4059800605e407c8021003e32dc08283131936043c47888f9118e230c4fd89eb00b2294a02dc025003e1bc464f84950a7e291a02cc7ff149611d451d81ed1422282c00e8197009a0164432886d149e291c3fc805a909b0eb4428405990321bc402c884d143511d64378cc4832f065c4378c68832f331463441058006065c65b80cf020a1ffc52585b90b7e17045178a3b1456294c2cd87ff1496203c23a4cc38ef601ba23aca11141600744018a3f195e217442d865b0f061e2c3ca8599148e290c23a84710aa61ad435e86450c9218cc0d984d300de022c12e874a997f300448c4cb7800605e4010801f10c632fc1898cb7021e23c446389fb198628ec5298cc580ae283c0008a0910ba216c334865f05621f02661c897113a293c660c7f7149532fe0018cb7032d32f60878cbb93d632e64d688f8832f319419c819698cb008400f810f18ca23c265bc7ff149616fc51d8897192532d63c5885a99671bc437d8be1143532c63ca86e4995f280445f8933062d32b6226856e995724bc4fe894c820328cc64d8100995322fc4f24ca7993628ca652c9e513ce254264fc70f0e4a28fc0fc8a1a9937065c2cd85b90b7e17045178a3b1456312464948ff88a215ba080ca1f0662000c010801f021e23c4463892f19360ee40808316916306541f74101877223d445f895111e2231c4fd81790202293c64f83b900ae283c0008a09080210141c782a5025e23fc45888d900ee294c651c85d0a2e216a64dc8f1118e24bc64d8a5319430f1418b4c9b82f20c540808a4f1936327e4358a52993723d445f8951024e10041c4838f0702288a080c8f9118627ac47a88bf12a223c446389fb0202294c11b819697c7197c3e0c077026223644f888fe846f21c4202885b10320b2c3c186f10f82291c3b987ec8203218c20282a514a6218c02b8a0f0002282442e885b0a2e01dc46c88b111fe04c432f8a3b111e224c5258a470f822062001c0cf0202000c06d8be3046d325e1ce8380846f289c50f81991422282c64b8a3b046e0ee41f083e314a6022c64d8c60993b1c945234c9b8cca2844505801d10de217450088bf131a1fe43fb8583145e293c22b83ad06860c1c18280c3019607ac0f1801b00de112c25f843a846f287c6308a27143e324c50883ad0686323420f83050656225415b8293046e0bd264bca27143e318464b8c929933245c42e4c97912e1fe45178647192b0eb44254c938fee293a648c79110b1323e46389fb10b932361d68c8b8686108a5f1c00301b6287c0938be318c20ee43fb8a4f14a60f045118c8987460e02643c453190b15d463cc3030d9d2f8e00180db143e040407f812718c2069c51d8a530ff21fdc4388a2f149e191c4028c79147e27ec46389e110322f8c4498c629907114c0374c819182247a002c84b108e0ecc1da800481cb1a1c26786188007000c1dc8a33024e03945138a5317fa288c1e78c5098fb212c424864f0ca223b63bf806e81cb294c0bc8057000228241e083c5025e039447f89f111d927d63278846922b27dc4fa40039466065c5198003020203fc48a8c5098e721bc635c65f10b92456011801f122a286c4018a3f0df608c448c8c65918e24bc18b4915824e200c51f8a5303320c5c4978933118e22fc4f08a01122a1bc437986f9148e28ac6358a2705e231cc51d886f10ba1fe43fb865b0cbe28bc5278a370c7a184a4bcc2f10851245640c87f7149e07a46328a27116b0eb436cc351060900163be806e800705e40678005116a036c36c8a1f143607b402b8003000228241578201122a22c447f812f07720cac529834b0782289a36cc8b501b6287c63080cf01fe040400288b501b625e43788a1f143607b44028a3f14a61b5c36c86f30df2291c5158c7d144e) (ReplayFast.packedGroup 6 0xcb4199833f154e2a7c07785c9024534ce06483649a63027404d87f3107e1fba697c807154d22fe4da88bf14022162696c7090f7134ae0d3869a9a532a8c693c1f90dbd34962d88d238a7e1a62684cd091a2e34863ff8ad29a3f21d41e28caf046d3476500893393ce24ca68dca011a33279c4da4d178ff22ada68ac7690e85344e04c809701de0d340914d118f0e1d0c5654d0f875a109262bc09b0132315a686c991135a24da685c099012e0cb419f8123153d21164228424820304044f24d09956e01f403c868d0d1e18dc683c7fb15ad341616d82329a0701f403c868c9a03026404b807914ba03cc07b8347024933fe45e89e099fb036c2c24cfb85b61f2a67cc801154d33de3c38858918321dc4604cef8712213a456c09b012e0cb419c88ac8e1f1bc43878cef158d33ce033806319e533d631b884a99e715a43294cf189aa1862635c3c118d5255e5038401118b23144ab4cef88c233b63ca86dc99d7199442c4ce98a7e1f22673c88b0a7e1f42106c09b012e083411f4ce58f2a1b7a671c341103133863c186de99bf036c66ec3bb0631336e0fc86e099b31ff4563492f925e27f44784cd790d22b6a457c9f1115d30363c38ada9253303403b48bb925212e445d897699ab036c18d4ccd999e122a5ffc9fd17fd332e3ca834a99930d6412448cb9196018265bc65b10c122b6123820d154d22ae45688aa9967219456d4ca7894e2aca4fac24f04a618042ff8129025a12dc2588c0492e327bc4b84779912a329c63a877913e9329e42588490ca2330a64fc551199131d61d88c74993b13e427a86c898c33184638c64b0efa211a630c8ed108e21243268c7498b330a42694c4589f61152621c099013a2aec56185cd0d792fb61d7877d0efe2fb261ecacf10e62b6a615c6f10056304601686cc8ef70ebc3bd877917db28ac03783b110950ebe4238849075e28aa523cb930b8e2e0a515c6431821287e4398bc894370eb41834a178d061ad2507c0c90bb6047a504c2bb0fd525ae4ec896a92770f3c02b48c3853201ba1a5c3c510b5016e5258001142e016c19688c3127620bc3788a530ffa28fc3ff8a33004a007c1a587170e3a291c515878b08c2261662c86dc9277294c3fe8a3f0ffe28cc01280210b3617842f485e7145e28ac51d898508c2199451385831996262c6388564918f231c4c485829187016c525893b1002287c40e832d0002285c4618a2f0ff6293c4488a27065e286c45b81e910821b2a49dc82710c624ec51787fb149e223444788910e3a1c245238a531476289c5158a3f193a16c450749f391fa27ca02dc05b149523e646389b10dc123063328237878a217202dc001142e08dc460834b11f217a42f3805b145628ec513898590021ff450f8a3f14a60f1423088771307199402b8947988e160a48fc9e7131923e61ad8023003e20bc40087fd0de2287c51f871f0e3a286c51581f908c21b84615823086970d6c2cd882f118628bc2cf834a918320740008a1706b6230451d888f149e1fec4618a2e918308dc48f88630002285c47c893b145e1fec527888d11221c743848a4714a62304513493b800224ec50b48f990c60d6c40087fd1186287c51f8a53145e19943fd8a4f111a22445238a270f160f1442c8a0f13f6280451588c7117e246449988f9062e286c0f68bec923f000450b859b123e28bc49dc35b1185247e2ce8ca680b7000450b835b123e17842f485e7145e28ac51d805b1999247e41787fd0bc217a42f38a3f14a628bc5158a3b08c2333433289830b0522f64fe898880b7261445e805b193d23e6011801f0dee1b5a461ca11003a032461e830705320c22460ca2b147e327450746d785b608d21a5c71d1455000665b8a4b06960002002c07707b223744e68946800300046308cb70dae036c06c8005144e287c5258a11003a0d0c3fc87f7145e293c1d68307060a1b5606581eb00de1df4327884e800b287c4028a3f14a6292c3fc87f7145e293c5048005188a286c4f0834503d2231c182893b07120e8c51183c106dd12f629886ba832f07a438d86ca800b284400e81971476191c002889318861c04523419790e2008400f81a70cca043c47888f511ee23e446388bf1182230c4c489fb134e247c4f5858300ae21640cb8819078e32cc36a84bc98fb1dec1d9884898cf1bcc628c4610db91b5e51986d718a131960f4871b0ec21b2a621c33f0046008400f8863103227a44f588c11186247c47c8235021e0b6c0d38a47112628ea082c50902091b5e65b8a4b18c2284400e8c430dae289c3fc87f7145e293c1d68c7c92f30d444bc46d79466284452987f90fee28bc52786d70332069c51d8c670b86191c35c86bf0ade211c34184530ee6155a36bc8710672008400f810f0dae23ec40c88c513d9310e65b8a4b067228cc63088631886289c6328a4f112a294c5238803147e1e2c3798819124a278418a88c713621b7a660c3970609319665b8cc0988732dc5258339146631846608a4f18ca069c51d889318ce294c5238a2b078a1bfc4928c4298cb218c65b8a4b06723184010801f021e23e446189eb1032294c36bc01f0042043c47888c713f60f14632885b0dae310a4d0c9a119a701dc45d88e0996f32dc11b4cd18a7e1a72667c9b113fa2592189c3130ac9283e012801f0a7e1bd43c58a0f0929333601280210aca))) (q (ReplayFast.packedGroup 6 0x2b3c4428c4f18be2acc37f853f1ab62a8c56d865f1b0636160f486ca9b071d343b48acb0f0e352c67b4c5f813a025c62f4d5f813a026c6af4c4f8de2313c563870b0e1a2acc5518d5b813a026435e8ac30b76221404d8adb0cbe34e44d389ab13ce26b44f28a0510322174196833d0772356a627c09d01321af45618adb136b1e2c442809d012e197c42c8a0113f6279c4fe89b5134634e45598451189e12926bfca031afb1f3c6bac9d913ad34a63578d75159635bc56783f5157e342404e8099012e018c03387fd10021ffc56d8ac7154e2aec3c3866f1afe1af45618653187a33dc50089e712d226d46be8d29095a2acc6c0c6f518a134a6378871f1a5135f621e84511afa2aca6bfcadb157e1ffc55d866f0ffa2b1c3578d75159635bc567806300ce218c41f881b111e33dc3648ac30ca6280421e845113ce2acc4b48d7d8dea16942308d7b8a7e122a6bac07b00ca01f403387690e8a1d0c2698019086e09b436483a310362122357c07b00fa1abc6ba8ad31af31ff43dc4d758d5e01ec03e8d750ed21eda6bac6af159e1e0c55f8d75158e2b6c68b886d0c36191c561865f10b227ec4fe89a31a722acc6bbc70b18fd35d6357807b00fa1b4c3dc48e19a7a160a357c78307ea2afc684809d0132018c033861b0ee61abc39687a515b62b1c6b78ad31ae22b0c32988e10b762acc6b9c71918fd35c644986bc9adf1dcc04e809b111a310e38b87f491c3197c52c809b012e02344378859140227fc4fd89e713ee27f44da89e5132a268c34c869b1886206419686df0dba17fc30081ed0a0e10c426d8171097625dc4a588e100ee07dc551871b048d310e37886f90d9225e62288ab28d5f1dcc3c183f5157e027404d8099012e018c033861b0d5e1c1c36487f515b6218c446889511262b4c5578ac30ca6197c228856d10b22acc50089fb0b76279c4fe89e513461a6c0d38a9f024a0cb440c870506ae2a8a357c07b00fa1eea1facd0907ea1a443578979188616545694d6d83d21c343664d6b8782216a4bcc97915a6019c03183f50bb2195c2f38a9f0d5e166c55f8c4b155e2b6c3378d699a2a33e26b3c78b08c235964a388589a2b036c1988cfd078a343e68683189897026c04c8355189533ce38c87f498af0c64612831691b7236c03b4bf388c2161a4bcc59507e9236638386c88e1f0cfc19c8aaf18ae2a9a2cac7f70ff22b5c3238ab687eb2afc04c809700c6019c56186530caa33cc2ca870f02360cb41fa8ada908b0d4c55743f58bc22b4c2e48abb0cba177c55980f90b36186c1fa886f108a2b3c37f81011a712116437861b0b36197446c805702fa2164159878314b2023469886f11032278c4f089f713fa26544c485ff0c02160c28680a508c201dc56388dd108a273444a88ef155e08dc07148d9940227ec4f389fd131a27944d18583103212262448698908b1c1c04e809b0ee61fd23dfc9fb17e62062387cac30b36186c54f87bf15a617742e38ab31576197442287fd111a2b6c2cd809d01362b1c2308583131e26444ec89ad136e281446c8d310fe21d8c3878aca91b3223456d809d0136026403d807d0f061eec42c88610ec621dc1dc87f5155e20b421348458cba2b3c61e853f0d32269c4f3898d19fa33e23dfcadb153e159c561859b0c36197c43787bf0b8a2acc42289e713ca25e44d589ad140a23624bcc09b013234e434d8acf034e2abc44a83ad085225e41968aa312e71c1440c48d990de197c42289e713ca186c42c885d0f060ee446c89a513ee26542ff84af12e62b3c67b8d15159525ce69886f110320d0438d8aa291b3026c04c8d390d362b3c0d38aaf112a343a422c86f013a026c04c861b134e280469c869b10b2217456781a70f060ee4557889510891efe561886f0cbe202c54f859b157617cc24288d913ce269c50087be91b3027404b898d13ca160c22b84a70de220641a0872115451efe43780570cbe21641598a59011a1a6c34c819d020a01dc46c88d713e227bc4b9897d0f7e278c4f089f713fa26544c485ff0b06136c218854319ee12ea3dfc86f0d36069c557869900ae0ee442c809b0132359455383ad0672109440c88950f7e2b3a2cac59b00f2297430d80cf15b6197c1fa8a9f0b2a2aec07a88010b0a2b4c4c4899113fa26b44d18a051ac90fd632f859b14b2023430d80f90b92177c2f08abb15662b4c4378585131626244c889f713fa26b44ca89a313c228143008d390d361a6402b8859159e05340b881050f060acc69880770de2237440c89cd07ea24240d44d658136026443780570d360ee40d38aaf075a0d0c20f4d6390de026c04c8895159e1bfc69c89a71356279c4d689e5140a206442e832d0772107a422c8450fe13586285869a9abf1dcc3f84d5d834e222434d810182022062456c341115a2a8a6adc427155d35664d689aa99e3005c0a28cf09aaf12945594d558132025c1ad85e11a81354e0d38cfd1a1734f434d4d0186660cfc6858aa7153e03a40648d009a7b22f44d14d099a7a342403e80790d1a18cc3474d518ffe34fa6a7c78b10b1353668d86e29a7b34f46904d4b8f9235264fd8d4793fa27426a2c7b90e8534f669e8d438fee2b5a6a0c0c9024934fe3fb8ad29a7b342403e80790c7a191c3454d3b8f0a1b7269cc8850a7e16ec34c4d3787121d344244d3581860c2a077c099012e) (q (ReplayFast.packedGroup 6 0x11f601f847c890300fc240447f807e11fa027c039009d157604e855c8aab02742aa4559813a15622abc09d0aad033601480cc85eb026c17a42f381360bca17cc09b05f10bee04d82fa837b02640de404b8072012a026c039009909e613c8c34837f02640df40f1807603c2079c03b01e503d601d80f4843700f410d4215807a085207bc03b01ed1156016845485ef026c17b41c18132070210cc03d0431087601e821c842f00f410b4dcb8132372a477c4ef11dd386e2d78cfc9c331dac3654e17899e183a70ac1bb0d7d17c635d86b5037617c2709c52d0a3e1fca290c7ed0a421fd24ecc4cf0f5e1d0a4e0c9d9138138464f088fd19ed383e39f8616937b27dc4de4e0d82b2108a705c5bf15cd382622786d09c0f1dac3a184ef0d9138160c783809c071d943b3806e9c03098c1bf48d791ae01da6ffc4c30e8537f6148826e9bf71fdc5c04df985660ac418b4df78cd621726fac1cf06fd234e030899f11a537ce33785829be3187c5ba4def90ce14fc6a58cea9bdb0b2c12449d793ae27644d449e78f161ff45bc496993ce25a42494deb83721092457c8af000d37a615382a5062d379e134837e92bf27c44af4de58e5217a44174de383a20dfa6f0cceb1bbf35243e54ddd809217a40914ddb81b62b9a6eccc4719f9375e146837e9bab07f436f4dd38f2a21626e8c26b06fd373e22286c89b9b1ffc5b94dcb830605640df498d93ce26342c24d478f9226c66a389b09b93227c2a987f29b8f07a46604dc5889e1b226e1c38706fe05746074dc18e9a1f42649c777192536fe1e7836e9b7b2fec42d8dbb87822c626dcc63d1096343e309860f053a0574614806e87d7036c6878db287d30fac04283e89b6f19e442e4db59a962fea6d9c0db0b5a161a6d8cd8f10b536be500885a9b5b0b6c1e083fe9b5711f428e852b0fdd36a6328864f00dd368e325864d00dd367629f87850dea1d3c3e44c3186120c140b380cc982330446184d9589f2155266bc32f194f0eec18b4c4b83f2308a4fdc1dd0d95209e0fc88270db911d601e8474936f00a4016857293571c5c36849878b8e15c246bc9ef11ad23be21b84d491c300a4016857481c701dc07188dd139a23ba357cd5b0b0503ee07d89ab1b060fd4357863d156e18dc561859d0ffa2b1c2bc809d012e297403e861b1b462acc2308adb1b3a1994470482798420c5a07dc61b1b061ff435783f50c6e2b0c31e8ab7135626dc567859d00f6285403e806715b630f43dc8665189620fc4138cd7140227ec65389e713fa10f45f88455130e26344d185650bd2161434d80fb153d335e3fe8ac713562b3c3c583f50d5e18dc5618ceb1b05312e3fe8ac713562b3c56d878b07ea1abc31b8ac31b06199403e807b0f7230f430d863d156e26dc42c89ff0ed2312c4fb88490e8a2abc49e83890746092c55583c106d926de567859d158e2b2c3c28adb187a199442c89fb13fa268c6ce869b156617a454f81a71b362aba4d5cd6f0d5f0fd456b8d950c662b0c66b89b7159e0fd46ca86331586360c3fe8ac70c361abc2cd85e10bba2a7c559871708c22b6c3328da911362abc0d3869b135626b4502823719f136a604e809b1b561fd2357cadb136e2b3c30d83f51b061ff46ca863315861c5c56385791b522acc23085a5013a026c04c80970cca36ac3fa87ef11361e0c5578ceb140227ec36489e713fa15b44c689a30b121a6c06781a70d5d36ae332876115961e544a38cea9b531c8c6a849b78ffa2b1c6c389b69b4f0b6c3e849b795ae1ff4563861b1b0636541fa86331586369c4db4d57958e1bc437a8d511565279604e809708ae11846ab49b790fe27946aa8ab3153e169429f84610dea26dc36e4da78ffa2b1c6ca85dd15661bd46c1846107ea18cc561853f0bc22a7c2cd8ad710fe186c4db86f508c2361c36e49b7936226dc4fe89d9134625944c784930b0e03f434f4da58fea1fcc3b087ba9b471c7425684ab088a120a653c09d012e28044fd89e713fa26344d185831a46115c6534da18bba27926cbc3f50c6e365a6cfc9e7130d36765678adb187a199469248f593ce23d26c7cd8f1405366e4488c4a9b07360c6948ad29b331fec55b4d978c6636566838ab69b27279c4b44d91958618cc55b493992b224e26c7cc1f0db9363631e8d429b1707a43674d8983d208fa6c3c78b15b5360e6a183f50c7a345a6b8c785159535a62b6811c9ac7160c36e8d5b983e263a6a8c09d012e297403e84ab095a110c2414d31922e21624a9cd7512a534a63ff8aba9a4716946914d118f063442627cbe7153d1abe08e8a9e87eb1abc56b8d5107e926d63c1885a8caf170440c43f595b62afc55d8d09013a0fd404c806300ce1abc32a86bd15ae195c33787f715a622746aa8aaf153e26d455989e58e3a317a4dac5ad1ad1262637886ff18be2aca357c3f5157e342404e80990d5e34a45698c4f10c626d45678d311ae21c1c38c871b112a1bc45618ac715662a8c56d8aaf0b76197c19e881913ca27844f389fd1402262442e8d5f0f822aea4dacd2915a616546ad8ab315b634a456983f5157e018c033861b1586194c62f86f10e1626d45634d5b9a522b4c3de8c4f10862afc30d8d5b0b2a2b0a6afc3c51a5d356e56d8ad30d2216ec32f8d631151313e6948ad30d5e0fd455f8d09013a026403180670c361af456186531abe) (ReplayFast.packedGroup 6 0x1252729c0370062394c5384ee58ed2213a771c7690d9d395e3c98e569dc30f4c1e88bf49dbf06243464edd878237c276dc4ed0aa937c61c78a57834e100225dc6291be1001e25d897700c2295c0034ed982f202940984ed782fa05d40864ed58022256a769c01113593a06485836e8c5b18b47404ed18f2a2eca767c90717ea06a4766c5330d393b2e4038b8e9d93171c2f08ae89d8f11443684ec591fe2ac2761c0a50b093b0633b89471989267631e8847109626746874ebf909621243bf8a2a9d7b19942c24ebb8f2a2e9275ccba70f0e2e9275bccaf10b53ad60e8826c9d672d741dd8b2e9d63023c04982349d5f1e2c5a94e8d9d1a1c5c3c58b569d5b09843a24eab8312109201ec013001e00f2754c7610e553a9e3b08db89d4b1db43674e9f808612526dcc7070d9526761d88c75185213f430b8e9f0ae918c6030899d0c61343e4258d0f108d238631e884b108e0a744708db90ed21df4037815d02ce185c2ba8ea38a4a23ba750ce9706dd3a7e0558de49d3b07e468f4e9b8e161b3274cc78717f53a5e47d8a069d2b2e8c3c58ba69d2718ac3138c0a9d231e2c5fd4e8f8c4e3a02746c70916a53a2e29f85bd0d313a26216846a9d0f14fc3c387c89d0b2b14542892883df07bc46b4e8383ee07cc5fb4e818a721a6273fcc9d0aa939f616d83fe840708d411981c50405294616d8a5098b31da462c8da9108d39ee0fc8ce49cf32ee429f8b6898b31dfc4248299051e1b3c3a287490896149c62c4e77918e278273acd590d3124fe49f89971ce727d41b64e7182d6194a737ce6f16ee167c5b24e6f8b3a16945af4e6d988e2162735c8c5140d39a62308d629ccf1c5c3654e65879e304a731c7090e3a2d9a730c361105d397e1e783189cbb27fc42c4e5b99fa2ca272cc44b0875395e16887ce9cab0f4c1e88928980b04b46024e538a7e124a728c09501221a7255fcabf0026003c008894a9c9f0b6c5224e4d91722422724ce491c962e543378b869c97197c3328b849c932eb45c9865d1741391e5d4861f1739391628f85290955390e1dd838f07fd39061358dc29c7f14f429b89289c7b1fdc4d64e3b81960eac1834e3981b6162271bce3715f60d0456f4e3786720cdc56e4e358682010c11a41bf831206fa719cc9300de114c3674e3184d6380c3a24e2f9c061d0a716c0890a4a1d2c52d826c9c5714a4292843a9c532bcc5778d9d15c9389e0c980f49c4b147c2ad4e238a52120a64bcdbb192d38861e083cf163136ee42e8c611b75387e6308b2919ee2c9a70ec7850e6537960c78146992f2cc411b8b1698c30f3c42e4a9b8a5a1ee454bc0850d192a4e015802906112a3e041807f0d192a2e3e987db0e852a1e686831a94ff29fc541ca830b7617045764a8396ca16fc5724a7f97522bd42de8b6c94d311342524a6194d22982027c097009d29ee53d8afb06622b7253dc33b065e2b7a53bcaeb01b62c82534ca69170e16bc5764a738ae605a42b74a6f85ea0a5c535c28b0e8929a62d385bf15d129964e685a713f929865d48b8f0b522bd252ec3bb065e0ffa52dc74305221d2a528c1a70676101a522c3bb065e07e418b8cab07fd28e65f8845309a61d0a50ac89718c124963798924941721a4675401b9492006a4feca35141527de51889fc93e328a44fb49ef944227c24efca5113dd273651e89de935b29344e6499f94aa26b24ccca45133d26565168998932328644ca497b948226424adca1d12f52566512895a929728e44ac494187b6325a49eca15129500e65098940804f009c01c402f941a00ba045c01d1279013e013804e8097009c025404d804e0132022c08f0089011e0478046808b00c402240478062011a009c01301150046008808a801f003c045401b951e006a505ca7b003527f653b801a93ef29bc00d49f194d2006a4f7ca970035277e541801a939b2a4c00d49ad9536006a4cfca8b00352666539801a932b298400d4991950e006a4bdca650035256e535801a92b329fc00d494b94ba006a4a0ca5b00350206040801a80ff01fc00d403f807e006a01ec03d003500e601c801a805f00bc00d493d9416006a041c083003500ee01d801a80c3252c03040079296001a03bc99f00ed23464e688d09173273445c48b393be22ca475c9df11d5248e4f88922922327c448848e993e223a2489c9ef122510ce4fb8432839727dc0e540a793ee029a486c9f71329242e4fb893c91bb27f446e48d593fa235247dc959128123964ac88fa8a3326b428c48e3935a266246fc9ad132114664bd85188867256c21941cb921a072a46ec90b0395029e47280a691ab238c053407791be01da468c8dd00ed018646a8060919f233c03048b991a20182003c8b9000d22ce45980069bc313fc0374ddd90d2378261cc02d187130960198c24983b00d460e4bef97de2ea26d5c03f1b551dee44a877a97ab202c5ea4d9d90fe3672680c0ef1a01319e4388cca88db1e1463342df86c6379216ec3631bb9075e04982de835b024c16e41a9812206a20d5c091035902de04881aa8043008405b40238046075a100c0350401080e01a820288d700dc236443f806e11aa012c025087d150604a8540808b007c0224545812a15122a1c0950a85011e00f80469b8f0d546604d9586a2371a622c09d1b2930d60168c44943f221450f455b813a156a241c03f0905)))) (q (q (ReplayFast.packedGroup 6 0x28a45108fb1001a002c0048a25003600a4015830906b626441ac895b06160e244d5859b15263f1c514801d13fa3f542e685d1146228f45168c2b034e222c021853f080225444aa88f51b2635640878561092900767e38a29001a002c004802900560c241ac895b144a006c16d835b13220c2c1c489ab0b362a4c5108a13141a007406d8319126a24dc4998c811972237c4a883fd07fe069c0cd8881147a277c2f18f391f2e28b4615804308b236cc119810b0a2607c40fa80b317ed28960068009001600a4015830906b626444d5882b0616166c5498fc71452288452a83c51f52277c1d18a25146a3f3c7cb8a3d0cde252c31b8c62944b00a4015830b0012002c0068fa913be0e8c5128a211f8e28a41e2830906b626441ac895b071226ac2cd8a93142628347ea85cd0ba228c451e8a2d10ee069c0218a5712a2253c4a688f51266242c47e810d021e0c5c7ef836f1946217406980b503ea2f8a7d4c00d0012002c7d589fd1faa3ea27d5d003135619947d58a3ca0073f1c514886b14420f140068009001600a4015830906b6264418583891356166c54982371402281c48f88c50802069c51e85cd19fa28d27d7ca0101b624cc18e49b787460c2a4d5cfc7145228847d88a9313560034004800b1f8e28a44db8faf003526de80189b7149940162d18cfca0072a4c4d58feb9f8e3faa549c32d152526ae7e38a290052003400580090056400c4998951200a2934184830b06b20e244ad83ff05b626ac52449b7805a00ac38b86cc93570034004800b005600b44db8a310ff6277c3b989aaa00700340058009200626b4802c00d001600243fc89b713ed400e5109003062d15862b0869ea00700a4006800b001200ac184835912b607e43fe8a40a0030b6c7ffc53f0f9d3fc60678ff09ffb0a041ff4ffb8b9215ca7fcc269070d3fde15e87449feb0b1c1f74ca5994a10027f9c67708ba160a7f8c19902393fbe3c3885a9fdb2174651867a9fd728a47f4c87114a93f9e7e38a291f6228827f2c10b125e0c6a7f1c89b0e4620ba3cdc79b11ad3f8637886cc9fbf0f5c18c817f10b93f761eb8fdb81ae0c627ecc02d00561c6c3684fd78cbe217430083b9024e0e027e5c8b912853f1e004800b001a3f1c7e589de9fab171c4db4fcf944a0f3c3328fce9e730034005800913ee176479c4fc7801a002c0048fc71c791026184840906153f4e21784b89fa324e418d4fcf8b523e5a7e6c0e10b093f1e014802b1f8d3f2e014802b1f930eb41854fc786aa0c227e2c39706fd3f0e1e98df69f8310140a983fe9f7f1d346774d658cee35927dec65d1f213eee4998a0110b93ee63fb89de9f6f1fe44d64fb587aa37e442d4fb384d21d127d8c3c514a93ebe43a8a549f5b0b6c52e4fab8bb23ea63fd8a309f4f118469d4fa58b4634527d1c125024206140e04fa18f8234f46924f9f8a16348a7cec7fb13bd3e6e0cc869a9f33149430b4f9781b60c6449b88df19f926be4d784009f2b06240e04f9390ee199464b4de1860e0c14424884b018a0a6c6f04f919116348a7c7c5c30ae13e363b6876b00dd3e2e1ad8f8981920c1a7c3c5871f0b356c3704ccf999e124a1fbc1f901b6118437e80431b66263c4c98c8111ca24e4119810d07ee0c727c1c72309593e06233846917ed3dfe1d983b500dd30ee424884707660ed461d48c39092211c365816b11853df609e86169ef7154c2554483886a120a7bcc5530d7d3dde0af83849eeb0e0414783869ee70e3c7274f7187020e1415f8dfc9edf0b6c38087ce87230e440d084069edb06240de4f6b83d21db43b583050612059c0374f699586004400789cc9ec700dc6058f629ecf26c43e54f6586a63302078c18b01e13d8e289818117e93d8618c82af0635116622c8586990715c42b9816b190530de71d8c369ebf1b0c36285009ebb11347874f5b8022004c01d4a178a96285a7acc5c10b5a2e3a7abc45311b13d5604a808f092a2ac27a9c5510d7d3d4617787f09e9f191c3198b9e9acb1e4422e8d649e9b043447289929e9706ec35c4f498a36155a4d0c6330ae119ee4d0867a9e8f19344254f459a3231427a1cd750f913d0604a80930f9d3cfe1e88f3d8f26216a476c77d11d93cee0b086be9e6b1da4015802d0d9d34266848f349e7300a40168a310c8e15da684c099013a342435f4f378c8e15c279ac099013a1af2799ca3515762fb45c24f318a8201844c04f2f8a621afa1d8cc4107622852796c38908453cae735885c9e53144c24945cb8b963122793c5d71e4b18cc47f4edd86763b72744c5bd1d113c8e16b87d09e430aa415882329e3f08cc118828103ad35fe6bf885a9e3b0cec0d384049e370f3c4924f1983e61b7a78bc8e90041295e1e08a569e2b118424549af918a26ba789c4590b053c462288f0f8b8a15ba786c5c90ae13c2e15382329e1318f42b84f078c7a23fa775ceeb016d3c1627786169e0724544984f018d961b3c38e84549b1f1e7c22f8d8f19893bfe22885729c7f025471f4efd917a259277dc7fd10022c9277cc3c110b93bbe777860e9def1d843644ef38e0e1dcc3654e4d8c423bca0b9c69b0d3205cc0d4853d1c993bd629f8d2302aa1a7229dc53b0ea21f22779c1290c013bc602184909ddf063c30b4eed83523bae468890889c71a74271869a9dd30dbc773c90b129d3a2602184931d12) (q (ReplayFast.packedGroup 6 0xf543c9885e9aa322f47f949799a022acc81a868f158e22b406789791e4a278447e87f70ff22b5c55b8d510d921b2c22581e3127a030c2b88f0907e935463fc8ab70fee2b5c81a87690ee62b2c5678d8d1aa233da792c7f710322b5c37f8705159e2a8c3b98d8492f3026404b8978915b22b468b4c4f824a048c05480f6915b36346278d510b0a34045599035013a026c48f88df140227ac45686ff159e21643c187ef0ee6350a456c68f158e40d404c809710320cb44568d41153d313e62787f9156e36342b74c4f9a2e1b143478ac70e1a2a8c37890351b1a35442c288df13d620641968341189d36366c683f49aa3027404c865b0cca1adc5614d018d1e2b1c3858c5f1a2d25e61968123115a2a7a347c579207e16544bc89e10d1e35445598d011a2d354645e87c09a031b4c2bc8d510e32114456789e50f162ffa347c579013a026403c807d0d1d25e62bc809d013201e403e89790d1f16842d385ab156e2b0c5598f250d1e0fd435b49798b2a15e481f90350136026440c87f90fee0cb455b8ad71a022abc1d68429112a2b3c3c58d6308c225e44f2503f8da6027404b807d0de21be481b8ab28b2b199456180990cb602742ca86b6a07b0194033884f0c260e8c5e6503b8c1e2afa81cc0c90ae140de2558483095940d6431886f1a122b0a819c76b08921d0c295843aa0630f6c817815b17f940be1a18306a05b0bc43f6502b87460dfa814c86d10b1409e58b8b471cf62cfa812c169186a005c066502387762974773cee706d940861358748a0330c2418281672031407e182901d873e0e84037501b86120c1436586cd02ce13f480cc29d00dd0a9e1538f3ca02f0e041c3816b051e01ba80ac35906b6012a809c8e3140940462d68e68a01f171c2b7500b89fe05ac0374cc3a01619346d18cc3201b0e94424500b9096211c1d38cc2a0131dc41da884aa00f1d442588732a00715d4363830a9fef094439c4feb8aa6175c35a4fe9954e0044007801313dd3f9e3198f8e9fb33f545ad887117953f56432887d16b93e665ad8b45194e2cb24c8cf990c2518ae54f80110026003c4c8453d8a7a189c52441a5834a18ac34d4fcf98262e227e3c49f186930ee16c89288013002461d4c37801230da7bfc0091efd3d6e0048f5a91db00244764f8d80123e327b5c0091ed5230e00488c2990700246414d0f8012343a75fc0091d7d0ebe00483ae807b002401e499d80122672719c0091c6531660048c589c6300247184e4180123902040c00901012a3e0048a8e9c5f0024717407f801201fa01dc0090075020e0048082807f002401f4da9801236a2649c0091925368e0048da29b8700246e14e038012380a618c0091861330e0048cc28ef300243bc4bed80122fb250ac009142931d60048c748ef700243bd4a2b801228aa616c009185930ce0048c3280df00240374c0f8012303a3b8c0090ee13ee60b5815f07053ede3c28e689f6319bc42c4fab8bbe04727d4c4ef09a53e5e14a82f69e7305740a34e73921624347394de18c8e30ae44988468dab002449e83ad185622444d68de1060a0c1c3fc86d513ed37f6146826c9bc300246158897139a267c44889ad10c6331c00d83ad01020cb41a88353068610444ad899113de1c042df881913c223f479c89591bc20dfc42787691bf937860048c8910c601fc49e8de102be05241bf8a2b051a0c2a79cc3cf127624944fe880312f53786004807f02d2033431e894b0292197c6448c6112b130ae0048cc7075a02046158de106a20bd414b88489bc330ac1d68c95001224f41828307052605a46d48de1019930ae00483ad127a30ac47688489e6b3edc4fb4c2b875a3cd42148355135a325461588489e6b0eb40b2884a9b13057c0a44cc7912a331a662c3511b1130ae004893d11da19445f1c7f913ed2a4e332859d1a2929560b48306949b104464443b180120ec2524c6650d3129060de86ba8763225c1d84a3d81b6042251ac725105d28c63d88fb2945b062c0794a298cde33da512c65d0b0518965fa86251815288606c86710b09287633b8cc49427284c10b4a1984da1d12509c2c51fed2836211841f0fca22824d5c66f0b0912f62a587ea87fb04142a2419b833e24a2016c66f10b900a632e8584803b183c006c52d0e85002e0ba817710b90026006800b001200744d680291fd23f1c4f8402b821e124c0cc84bc805300a4526801d90020072014c0291482201400e4029805a00ac014874d0d9d00a6006800b0012066c4ad8c2b152600a44f48d751f8e28a41fe801b05b61f2c3c289991e6a3ee2014c02d0052003400580091032166c3fc857313ed0ff6006800b001200b401583fd0d9d066e00e8029005602ce1a28308803b00340058009003a26b40598a49033628747ec83fd8ee63ee20cdc00d0012002c1fe897b1fce288400e89ad1356166c5498c2b033620644f085619802304a1fec0b3149200b401587070d99066e006800b001200747f589ac816726ac2cd8a93001a002c004801d135a3f1c5148887185620640598a3d14423f9c4f08c01063200a4015830906160e244f688c507fe0b6c50e83571322036c4fe85c3146200340058009003a3eda059c00d0016002400e89ad1f8e28a44438fe71356166c5498029005630ac184830b10320e244f688c507fe100416d81a7143a0d5c50c401d9f8e) (ReplayFast.packedGroup 6 0x34843788c0d20bb32a46c3c099158622142dd8d87155e206419685791b061fe455b856f0b922a7c1a08aa303d21b3c182874d075a416e1578ad69b0f2064077c0ef1a2d303604c880b0f7a15e46c18c0d0e9a361c45488471a85361e6068a010e9a361c6a146698cd21e448144d8781322b0c44285791b06018c1d68ee480c715e46c18adb01322b0c03d807900c601f40338acb19ee197c32d8abf0c26183c42784d5073a005c0a34c0d93aa026456188850a7e15e46c186f1055e1f243e88ad70f06361c8078c0d1595403e03d80650ed21d1477286cf039e0e741364d87955e0b6c551870d1b0e2b1a157c2af1b313a1e3818e869fa3230456d4f6381322b0c40087ff15b62a9c4608aba9b4f0e3c7d64da5889615d2157c7f715a60abc4b4c71f0136025c4b44cd9819233261ab830892d307a466445c783d21b62157c2af1a7d0e46681860e855f2a8c1578cd90df61bf45698da115650abe69f8aa3055e0e4466c44e79bb2282a1c8c5c7157602645618da11566355454f85bd008611842738acf0a7e25a41c844e78da6139a4f2cfd11375139e38b809d013601ec03e881d1b490abe04c8ac31b422acc5518d55153e16f415787fd158e139c56787170ffe20bc56d8abb10c6226c400866508c22abc5538237188e38e2273c099158636845598d55153e16f402180fb0a7e0e446c98e9f092610f44f2900f15750e4604c8ac30a7e21fc27342af9546355454f8da115660cb41c88717159e0abc1aa8aae89cf27546c387c8855f0264561853f10fe16f4021808d14220aba1c8c32d01322b0c6d08ab31546355454f85bd00860234508905b159e21fc29f8355155e0abe0d382db1b4e27544ed89dd0006364c6ac88c5046608d474f84930d3e1a74203840507220abc14384e71ec5416e04e809b00f601f482d8aaf11361ff46d2505b95b60264561832d154636845598a9f0086069c1a48aa7130e23c447e88c11a51261e04c8ac31b422acc2de80fb021e043405880db130e2aea82cc89b1cc13f2e1d1884e87273f2c1c95057819215d282ac26b0e89364604c8ac30b3616cc6c89039156d414e0568612a0a30cf440c504f921a17fa824c0d702193e0e2e68612997f0c6c65f82309e8b3e0c24184aa9d9b13ac272869e9d7b19a47664d9790022b4a6abc59d1d7926364c68a00927b20842b745cd80f2018c2e6801504d6051a2e6c07b00ca24f40a2826c88ff21dc32f8236887310e423f420d8ec6211a04cc5cd156e0264559820d1b422b4a684cf451401026604c8ada9967176c6a040998132365c04e85cd156e083456985d90d6e196c6848899159e4124659904f1576216450087fd158e355c7a2504f841a3482826cd55153d41268248d0911322b4c106c20d1a85412e33787c0a09341241f98adb159e3424106878b19b2228a824cd09041a2b5c557889d1a7d411e3dc87449a13173455b820d15ae34242ec8d3e9967173455b820d15ae218c68485d9196541163808aa28d1f1ffc400868ea0870ccc18e4c3b85a630ea659ccb315a540f640083ee9933036433c8584979b078c18546d780860cec36b45cd841a341a2e5c1d504611426066830a87eb142428b87c8841b027404c83f50b9a218c447889315a6083432d86b70b96410c55d45cb8b9a223c56988631126083456d807b00f201f433785cb157d1c3e268860e8b9b34242e68ad3179a1c3c54f85db1a2d2f362e68ad315b62f3404e809907ea1aec32d8d090b361dcc3b48acf159621b467b8a01195241122e6cd090b9a179c54f85e3179a027404c83f50d76196c56d8ab3157635bc3b48acf15961e1c4568cd8979b0fd442345cb81320fd404e820d0cb61adc2cd8897155e2b6c56787f9156e176c30985c3153e049c82389e313c2242c47e8c010b961da47728389179a1e0c42b874504960dec1b88aaa979b2a7c19f8abb15b601ec03e8d6b15560dec3a287b9100a2a9c4c4c3c51829172e307861300f6019403e8067159623bc26a87870aea006442d903d179a09bc1dc884106fd083644b8aaf15b60fd4567820d07720f141e08aa71556172c67b89891595172e1fa85cb13130e8c77243f58c6e0fd22e5ca031aea2b6c567807b00f201940318acb0f0e0e8c8158c8904de00540f18149060a18dc1a2884f15461d343808cfa841b2b6c44b8aaf159e026c04b807b00ca01f44c48a9f10ba280468c8ca90b960cb4199833d154e2a8c0f48249041a0c1411f86f1158e1ee442083a303da3ad467287451595172e2e58abb0b2a166c2f288190dfe2aca2e5cc991566172c68b4c998b9e1bfc40c85b7156e032479b4989912e2abc19f8c991576410c42e8a0119521fe455b89890b96195c5594c99912e2abc2ca85af1932411e19f90458ff2206455b86ff0bae2aca821c5c31a2d410656d866515850a1614283fea07f18f41fa5035828a0e126c8c3f51b06169c2d08d90a02316ac7344f25983e280c5054d01834e358262fc6f519d125e60a28616915b1bd480848459bc60852347c099012e01e462745958d1e2b1c2ca85a10b562adc559870b18bd16563478595158e201455345958d1e2b1c4bc8707159e1c3455186f1115a033c6808ab3206a296404c8097011a284406d80e101be0cdc54f88190246278447e8c01117a21142ca8f131aa23c945fb4845866e07c465088449e4b))) (q (q (ReplayFast.packedGroup 6 0x2a9c563809d0ba217a455d8a9f00ca33f204ec801154e25a455181f900c62acc04e80970956115c37045cd8ffa2b1c4b48aa300c62acc6d08ab70dee2b3c6b78d068b27222440c868f08db1b24366905f03d2411456740ef80c62acc04c8ac30de21c745698889103101e607d80631566026456180ef154e3d8c569888908da360c2ea8ad70b261bc439087190e1620645518acf158e27a44f682db1aea231403c85cc8b2711b455d80631566027404b8a11095a164c2534a119ec62b4c4c3c06315661a3e2288d168bab3d8c69f45cd909e0e241d18fad155511b60778aa701323f4456142af855e1d340318ab30d921fec2288ab681f7018c5598099158603ec5698da1156e167469440ef81de365c07dc099158616fc6c88a9e81df200456980ef1a86018c559845101322b0c569888907e640fc07d86c90de21c8438c905710322a8c5678a9f13da0b6c0d388c5080e0e24454885081f7018c5598451207e3c3c55d80991586222482f8ce1159e418c56540ef9002023668b8ad280f31d346708d710f95019e00a81e31861019604c904080c701e45698cf900ce2b5c6cc8063155e01e4569896915460cbc0328a0111ea02645618d55153e069c021898680cb019c56b807915a6019482f8adb0136027438b87ef0f0602645618063155e220c505885b1abe2aea03ccd4300cf2b6c04c8ac300c62abc0328d6f15a6222482f808d090a01ec03c807d01de019c4f088fd01f6213c1d18aab1df235ac32d865f0f062afc307861311de10dc2e6874481f72b4c04c8d83207e15e42ea40ef80ca35bc569905f0de21c146c28aa280cf02645618063155e22242dd806520be206419e819715450196033806500c60264077903f108e22a43fe8acf15b62b1c3c586f5011a0264031806501de019c81f884711522b0c29f843d01f634a41c8c46109162ffc4b240fb81322b0c2d28d2881df019c04c8ac301de16ec2de904d15a503be5678ad715b603bc3c58ac70ffa34fa077cadb159e2b5c157806301322b0c557888b0a7e1fdc56980ef10b2281441a8e7481df2b6c04c8ac30cca34a2033c08d00ce121422a843701322b0c55b85b115b601940318aaf159e222c29f807b00f201f4688846d157e2844565868f158e03bc07d87ff072103be5678a5915ae019404c8ac30a7e018c046843d15a622a40778d83108d284603d807d011a2b6c0328067090a11545f887b90d1f02643fe880315a62aec2eac5eb0b2911b632f861d18d21a62077c6ff08da11846664065959e019456986ff19c22b2c3a68099158614fc0318aaf15b628443c38abb01de1752032cce115961d3404c8ac30d1e2b3a031c09915860194031874d20be33845678acb0d1f14fc3ff8abb14221ff437a8ac680c7019404e809b00c61c5c44d87f480c7019407d8acf00c62b2c52c868f15ad29663a782ae80c70234032806300ce121422a807d00f629643dc80fb013201f43ff87451472340c7c14a598ffa0192347c891108d198e2858a4880c7018c03280fb01322b0c3a6905f19c22b3c565853f0ffa1a3a031c08d08962adc03280631122341a031c065011a01ec03e866300c635e45f8406381322b0c0328663159e14fc046844b156e16c421e87fd158e018c37a848b08c234a2031cadb159602645618c3d159e25946c988fd13aa018c6ce8ad68cc7027404d8c4280cb2b4c046806500ce2b6c33186c720be33845678acb0f021bfc3c383ad17a21752331cad315b60264561886f0b761fdc3fc8ad7156e0eb481f8851112a2b3c37f8663140232a482d881915460cb445b4663875a3b94031c09915862b2c03190611575175604c8ac30b761d3482f8acf0a7e22143e484e98cc62062046c4e91576023404c8ac30d921d3482f8ce1159e2b2c2ea8ad3110a1bfc52c8ac71ada361c55189e91aea34ba52cc08d0d92417c56785d515a61bfc04c8ac3110a14fc6708acb0e9a13a455d87850f9241744ea45d581322b0c04686c920be2b3c29f8ce115961d342748d830baa1a3e56386f5159e1e1404c8ac300f601e403e8adb187a1f244e989d1137a23f43998cf7095e196c32f903a8bab0194033808d0d92417c6708781159e1d3436681d509d22aec04c8ac31ada366c5518aaf0e060b6c67389d50006296454f85d506b61a3a52cc043067608d2274c4e9158e1ff452c4a11959e02645618adb187a284252cc09915860234364905f159e14fc6708acb0e9a2b4c44286ff15b628463c38d4b20c113a6046809915861b243a6905f19c22b3c565853f0dea1e147d38d1913aa3482046c6f1181a2aec6c68ad30e2e1c7c3848acf15462b1c56d846101322b0c29f85a514b2023450888730cca1e2c5ff89a313a2259477a869d0f9e1f24249848b05a20b6c16b84e90086088c60586e31d9e307c0ba8a0310bd363604c8c0d157612144058adb0b2a17ac2f98d8d20ad418e56d90618cca33da82dc8190ff20cb419e8341156e2abc54f83ad1f1134be04c8ac31d0e2b6a670c74d0ed2416a606cc0d159e1c5c38d8ad31546338419b8d2e99c33034567871715a61c1c563871b15461bc467085791b0641842ba8d16a0c3032468b4ce1a0be1b3c0ea809915862b4c2dd8a9f008633840fc8d2e99c3417c04e809b046224646408c3f13d220644318ce10fe1417e3a6877320b5348661e87c8981b) (ReplayFast.packedGroup 6 0x3012846c887067a39f2845c2c3042942263858d20a10f1aa4351856ea10b16e42db8ae4a0f30b5483c50838d7e1a0c2ab508187b60e0283fcc7510a141f643c8bc4a0f70ae43f85079832a14b41639077801e004c4cf42d58a5a06541638010850f0a1c16a8234a0eb2d744438bc4a0e71fcc3f5829705e52aee55d837ea0e3058c0de506f8026003c00889fc958f1d3c563506d8e022c2a835cce10d7a1aec2e1816901990bde123824505260bda834c06f08a615ba65dc3410086206465d810a92430d0402189211031419e14982f4a0cb147423e50638bb6360c2b8506183c60c2282fc1eb1eb61b3a67cc68119f1417630b860f031e1a3282dc78b1ac5415e15b82f48f3b0a441bf479b8f3a1e6a826c7951459411606283068fcb1f943ed829ea0830eac1d4806ea07f184c307813d099201ba700c3a51c0140ee1a28f5aa06740cc571833315bd40ce19f833916313db635f8f6d0d69407e42488470c9e3bd280cc88b203140766b78858917f1e5445f8ce4a0370db41258744a0330b6c78e426784ce0042109c213040e1caa80bc7e30d7140561c2818d0291404630f8fd687370e6c1cc806ea01f213c805c3a720130e940374ffd9096211c1d388ec9fb312c44944fd1860a34cc1854cc39126330a7d3c4610cde2d8a142c28905090a1e1438ffc9f270cbc0f88ca09f1b27fc4858dbe9f07097c1bf4f81865a0c227bfc7a70f52003a7b7cba90c3a2e72031c06320153dae03190149ec7018c80b4f5b80c640627abc063203d330e0318cc29e8b018c80d43b180c60ec2004c063001130de0318c369deb018c7bf48ed80c623b2776c0631f193b760318f6a9187018c4614c8380c6320a687c0631a1d3afe0318ebe91c3018c47043af80c60eba4cec063133938ce0318e3298b3018c62c4e3180c638c2720c0631c8138be0318e2e8023018c008400f80c6003a009c063002536a60318da89927018c6494da380c6368a6e1c0631b85380e0318e028ef3018c3bc4bed80c62fb250ac063142931d60318c748ef7018c3bd4a2b80c628aa61cc063187130b60318c2c9867018c619404b80c6012a026c063009901be031806e981f018c607477180c61dc26c4c38506fe06346c44edb80c618fc31d806e9dab19743e04ed382c63e22767c33f0b5e20625f9c5ab17e537f60648dfc9d6b0a6c1854e8f80c6004c7694e8580c636a43c04e8380c607a46c286cd09fa406273acbc5078a2d5a71acb2303f22e8a716c3c5063136c63c586f51b61384635c86bd09ee155a702c063203937f60318f89061230dc14c8df182d60eda6d3c0630ee21d126d0c06300263b526cdc0631efe1dcc6e24d999b3221e443d8ba69b332ea443f8bc09b2f21e443e8b569b231fe45954d8d832a38126c3c3c5079e2d6c6e38b448a67117c29984929b07018c322864900dd35c62d287c09adf346c36f4d5f878a217a6aec7490e860b041364d5580c60044007801312b1350e1dd833318ad34fe0319009108d34be7ec8bc69a53018c3b98dc511853486031845111fe1b243668a7309fe0a6c0374d178e3e20ba689c9b911be169433287c09a2307e437e86e0946b0d7c44d8a349a0f11842d680fb1a07356c2c444cd803213341374cf980c613240378639026e184a0c5c01701e502b60c580ac8fbf1ae43ef86b699c305840de4ccd832a310e0c68612987b04f41c24c0d84c61d12555c72715552ffe285805697a306ec35e4adb832202ba11dcf4500c608ec0254ad78a363b6a569c3cf063d2b3e073807e9597115c6b14ac79aea1f2a561c19f1c7d2aee1258734956f167432e8698815b02b40a34ab386620eec347462380c6003c7ad44bb89762ddc3118b94955f018c0088013001e277a555c049048d2a9e162803d80c600f21fbc5ad07ed2a8e1f98f9293130cc44c445958b7e165254fc87320c11ed6031815b00dd1ece3d980890f6905ce728817287ef0cbc1fb4a59806e3e0252bc0351d0528b637c9010915b1e144564a11897e40ca4c3c8771db925a643b8a568d1f220c6f845d581223bb22e6ca3f1d09165619f8d5c8b2722046d345238eea3d5a23ac8871edd11b62d88e8e887314b471642af8e0a38d207dc6f51f4d03c615e8eb481df148c21c409d839e37f204dc0ad01e102660318011001e004c4bd409780c60044007801313e102360568a2c80fb018c23a403d802200f203dcb811796355c5c84065873a212a031c06500f62b4c0468aa300c60cf4557406395b601ec569806315660234551807d157601941a08a9f0b2a177c68b408d80ca0cb40318ab30136025c0f48721049101f603d8ad300ca018c559833706822a9c54f85d31a2501ee0318ab30e3a01f45578d9b00f501f64b48aa300ca20041978aa680f70abc56b406580c62acc03d8065155e366c56b871d055d01ee0328aaf01f6018c559809915862b4c07786f10e322b3c442881913c223f4569806315661c2c563809915861c64567888500f601f456d87b90f16261c046809d157641845058acb15ae40fc80740ef95a6018c5598adb0d1e026456180ef1576199443780fb0d9211b482f8ce110322b3c7088aca81df345c04ec5791b06018c7888ab280f30f3c18b406581f6018c5598099158601e45008ca901de01942c98ad280cb03ec03c8a01195203bc68c891f00c62acc40087fd0b9a)) (q (ReplayFast.packedGroup 6 0x14b40098d2d22b1310e194911f0d8a385c109870f1832183c62189f70106132478087f91d1d454e702830a9c2f385c66683290d8a114c8a95159801e38f28a9d11f07da30dc1f84d2d8e2e34b270bc329223e084c70b81950872004c782871d032a461a70bc329223e084c3878f05089e310c70b91591dea3b9270bce17001d3c168b98f0508a9435e47e8c609e0b01b46ae43298652435c4278379074a0e9c782806ea1af084c19483b90de2435c22590a3028a38f438b87090e3e20048c64e3d9c7a277a86bc2130d8a0ca48c2915321ae20048c7cdc707dd46364f789df133e266400d895b12f6219c8c5d13b2313346c62e4f6785b622043c2874f1ecd435e10986c5065246148a991232302453c79a80130c2e0de409e90d6a30f004c0078f34a30b022415f82b911de25e430b808106f204f4224916ca303003c2928978a2f711241908f56a24730648a7860e8653448c194917b08a6112c89191530d8a084c8c083f10102460e8208d34a30345ec22991230d8a30de1a18c37060926165dd8b6d17662c445c78af50f2a11840218984a2c32da45868baf17164584578517ba246454c362917707e20224477917b0c2d45fe869915110ba28045018d191aea45f486087fb16f62de473d8b02a2fb2ef45968bb51cf62c4a8a8d151179545ee2068408a2f321945de8b91176a41345b75027967a409c57e5177900243328bac5ab0b422d7a8b5d16b170541f683e8bcb178e21b45e1517389de10dc22a4fcf963e3f3c5825171974e2e8c5d28b2322762c228b7d041061545b614f806ea247454c1f6808911de0fa436283210c2e1034184500fa01e448c4408b5ca2d72dc42cf8b92a2d32e0c5af8b7d16e62de48b3c4611b613ede5df8b71178a2e4c7db8bb69bf71fe46fd5163a2be458c8675165817e02ba8b1c7f722bd45862308ef0a2bf2f245dd8b6d171e2ecc62e84611a3633b28aecbbf0e9e2f128adcb31166e2c5c5998b3d15fa0fdc570515993be455e3fd89f6a2ab2d345a48b5301f62d5a8a9c08711de44628a8c7fb1705453e47784370105453620690a2a297452c30850bba1762aba8a5c40d0ae144a68948ef8a29310d423e5147977a1e545da514586ae0c1a8a1c49d09ea15528a0c7951cd144fe007801aa27b16c45c3513b83f2302289ccb4b06662c7289bc86f174d44d65e28bad110a2f22899cf39109d41f683e8bc910ce2f02206c0ab0819434e8698bcb178621cc5d5513180d601b41db512f97962f0c43a8b5aa25b077c14f42138426333400882bf00fa1b140e9512b96de2ef45da8b9117862bdc6838b2ca0fb219483e4d0781b6341a2c6c58d08f944a67358986a24f0b0c892c26503a5448e433900ea243217442d90e70f1643a288fc2c7057e1d1288ec89f0fe142ae8558b82a2372bec80c8adea23306540c68610a22f443406581df00dd10360ad81468427021c109808907e20fb420686c508a6443288acbd316da2e3c2d28ba8a21343cc5e491091795444e5e58bbd117e2ed2888c0fb1362367271ace351611443e63a884ea21b4104885c3430609442643d8baca20f1fe45bd51058fee2f22206c2130112021c1f888010426022404383ed219a0ca6427840d108d084e044821313220df4362871b0e0e0ca2881c411081e1fc2879d10121e62f1a880c86510de2eaa87fc3531f1134be7ea8d2e9da33b445dd50fd96de2e448268bbca1f72f2487cc7f9170543de5e490f58fee2f2a879c869175143c617988a50fe143be3fc8b78a1af02240438305061603347b2834707dd084e044821313220df43fe86c50e3e435a870cb6f21c22f0a876c359060943ae5e58b910cca2eaa874cba30cca2e22873cbc5171a19945d350e588c22e2a456c8ad1725438e5db8b5317462e245858baf15de2a7c7359018a1c32f2c5c88bbd17562ed468980faa1bf2e345e28bb11772436486ec7951ac5436e5e28bb1117e2ee286ccbb108c22daa456cb71178a2efc5db88ad15f1435e400821b03a5434e8698bc510d22e9a869c86721a543565d68b830b3a2e4a194c1d30652086a869c87f1759403e5e2886b16ad084e04386c5201e2644228845306fa0de409e81d300de1bac10990af053e0bac395500fa01e19fc86490cca01f403c866d0cd21a32f1c867c7f9170143363fb87fb16fd432e5c78665175143264278847073a22a2863c30506160d5c06650c5a18a431c57385a916ed431e2ce85a315d943165c38b730b6a2ba2861c7fb16e5403e86184c1201d430e30a8379109d430658d8b29164e2c946ce8b22a17f36645e18bc7110a2eaa85ec3a700dd42ee3fb8e8ea173307418b50b7827a1ffc3098689001e3a3c702884f216b1fdc55750b380de132471750b18e8a1d947018c3d9c0a30f2857c2c307dd42b626a860e97a3227c5e850ab8b6616845d6867d172542a61e583cd17e9429e0f4835106193d1e4de89b2942b225c7a38a14a14b07dc3cc86dea0ef004483b4f53913e3d4a851c99111de185a850c863110e21e45ae8bed1795427e3f887eb056a0a2c38d82f29fab3f545ac886b1791110622084a709da10ea84ec06f2082411284dc4fb2081426638d8e82a12f19742d38582a12b175c84450938b9240e2848c5c9211e03242b884fb1b523bd40f2830ca11f03247fd4ac395861012274c8870b7613a46734c058252) (ReplayFast.packedGroup 6 0x2d6c8c28bcaa3e31b9c3a2828f00de032c1848be5a0c60d924c8d131208e1b14872872b08aa4844898838920fa20249078991018633242b88a7f0b1e184c093815d076e0a3c3a2878317ca2d0c5e48b2b1f1a36f25f2cbe513c223f43fb91f093233ce44c891f2a42344c48ff92112425485604090baa42747cc40480c31fcd483e04391ef0d12184a823c805208e1b14872920f0e5548468ff868123de184a907d041016613bc8ec51ff899e19fc30751f3a332099c14791fea3331d1455391990f71411e40291310d8a439422a872b016647640b380c3099e0edc14791f3208d439622890cc9cf32ebc5b48e7921ca122a906cb8919fa2bba8cbcb8b19fa2bc278ace0d171e2dfc2d18af49c1b465c5b985af15cd289e58d8b23163e14fc78a479788c21e5a1e6c15d1c190f2e1b7837307760f2c1e68253144e29b45fb520b966e2c7c5a683bb1f9d482658d87c116493c5658d8f151649481e747801117c548165bc8b7316ee35c45af5203817e45ba900c069027647fe040826c9ca3394456051fd96862c445d98bc116b23dcc59551fba2e63c141608010a3f32c741dd8b4aa3ef18a45d14615828e099c2968614a3c70b0426491e50e8a09748f142c18e860b043a451f5a3ea1e2c5948c61168147d659e8c61164947ce12e8081040b08140e941d983b2074a8f8cb451b7a2f2a8f7c0850f723ab28f6c6150d6e060c0a351eb83ca0c128f4c8a30d76060c0de51e796620f1458b4e979d2e0db28f2c2670e893ab609b81411d5a01ba675cb5d169a33ac5a851e380de09b40608080a3b3183c8ec86169d5b3ab403f51e1881a0c2a8efcb91176a1f045b751dd879e2c728edd0a31e1247660c7840ca3af2ba42d58ae4a3ab2ea457a85b516fd474e1e78b2aa3a32d141e78b2ca39f2d145b78bb5178e2cb45c88af7079e314419c8c21182947265a28bb5177a2cb43ca8bfaa31f184435b8183229546165518b90a2f72d141e08b5a98871e546b54409967e0f045aa4329801e051a109c21309f60ca4204917b06fa310c3628801230a47248c751cda39a1e2c3c38baea39b2ec43ca8bb8a39338148e45185a30a01ba8d3c355060d45ee10984fb08120ca43628f010ada454a204c3290426469c362844b239a18dc20491a706520df462186c50426473451583a523921dec8bd83eea39b469c8e5c44b2199472615f82b9053d46160b4915286fb10dc3a4911f17e20df430c81952309471e5e1888716b547161318748a38714bc00951c18f0e1d3c6f751bf87de310e0ca8c42a34f084c8d3856d065213ec36291528137026c2cc51bda3762eac5e3888916b546ee8dd8b5911062ea28ddc87b10fa2d428d3c213065230d43628719234e10228d9d11f04c646c63a28749099e1ee28d3c6372199462e85a89ac88732f245dd8b1117662f048c58b2a881313ec8d48f570cb2002420888a886f328ac1d28ebe8653084c27d86c506f2447c19484091e0215b440091a6865300641948439032a004a8cfc6070e8614b43dc4fc78ace3f1a696ca0b166d0fa6431910917da458a194c01709a20ca21bcc6c5042613ec8d88195233e34b43ff83790cfe18e4009806f057e0ae414f880120820fa21bcc19506f146b64488beca2c7458c8d28ba710ea2d428d2c87310ee2d5a8b1cbad178a222c5ae4d2da33e112c22280192362065410986c509f646948d98d2d145618dc346808907da09d45f68c75082a0a7a696c3b90de234b483e91629a5b0ee437891ad032a0fa469683f10d1a0b1c15c86a1223946ce8cf91b1032a084c36284fb0d0e004c15f82b9236628ac8dccef5053d46de89a91b5178221cc5d451b590e221b45ab450b8a1634928d9c213233e112c27d91b10cfa196436291a8a34b084c8d886c509f6200c0ca880507d234b41f890410d1a0afc15c829f20f718e40374409842646cc31991b1032a1b1427d84090d1a02246968c3707d910268da8213236618cc31e856d08a246c436284fb0d0e450c8d28195081241ea8dac213236618cc8d8819510061a344028d2ca36746c40ca82130d8a13ec61a8f010e32433451586371dea0024454910d082a0fc415f829ea363084c8cf8017086e0ca2897d00f225d46ae5bd91ab170546be1858305068e03328d6d10d1a5e458a8d5cc5d16f146a60b4816b0615469639580b323420fa2696c0871a59467e109919f0ada1b148d291a788120fa28d2c56d06420c228d1cbbd16de2e445da80fb1785468682090a6a33f1b1410984fb186a3c0438c90cd0c6e466c5f68c7508220c128cec7f91669466e4548008a333074c04051978b721684574519596f62df45bc8b03163a307c89d5191a322464e6cb8bc111022d628c8cb5b178e221c5e15187868e0c228c2c52d002541ee1f688a5058e41ea70bce17175621dc5ad4e1790d621a45a84d2d81120fc2056c599015a1862666cbab0b4e2e42194c3290c31310e043818d11de18621bcc68d011220041f8432982be06340a3421384260ca470b86c5223e34b4621844b199a114422983792302020c8ac87170e12155c3dc874504c601bc40d90b710421a3479d857086f3447c60c903f0c26020c13183790e8a0a7c3eb86e70f7134b677283a5074e0ddc03784ef0e91310e194911f1c2e084c6218195230234b438e84451e6934b662181950652447c10991730e86))))) (q (q (q (ReplayFast.packedGroup 6 0x2caa7bfcbc910c6225c8ac861511de45cc0438f7ea177122c0a08847109e42ec89c91ce9d430f047508d6aa39f107443186f123321c6c3bd90f90ff22cd45af8b0316ee2d2c1e0833d0b761efc8d54f2f969a2d4c7978b48a1770504423884f083a218c44988970e5644e436291730c2a42ec3fc8b3523f245a285dd1d90165185633e860e89170504427848b0e0e1c3430a8b1117820eb45e48b43109e0e24423886316b20b6c40290bb1655470612590228c2b122c38687070282211c427841d0de218548ccc3ad115118564278389108e218c44b86152273114c77a50bb9f5a408c4a6824b11fa1d143c18dbc9e0b0f04846461593b245cc22a8f05100a47ec3a1806b09ea0054340878323da166c87c86150ff244e440c461593c227b447e88c51b7a2bf45a08b31162e0f14846448b8282213c20e848b0e361854826c4531d5f3bd44274c8f9df23abc42c448b908e213c20e872b151613bc77a441d889e3bd20a0c43d0de20504647841d0e321c1c38d90bb219a122c7bf910921ee462c21e848b1efe442487b87f7104f45f468d91c8891743dc24590f3209a0ca2245d0f723322d0c5dd8b6d16222ecc5958b8f065211843ca83cf10c634bc413848b066a166c81c8af4a33343dc3fb8f49176a2ef43ca91cea3172d0c5dd8b1117662cac3ca914d9cf6346c5fd50bb900e42ea621cba31676310c5a84987967e2ef45d28b55161a261c57850bb883a1c1c38c81410d8a1bc4866845321764434884914d230745645e4514da1ee41363fb8bab176a2e445b78bbd1e5f1994826448b97762ecc5c78b6d08c233b44dc896d130a122c2ed81bb1e5d42ee37886c50e321c1c22990baa1eb1f9c21350bba21a34bc87b91591e921fdc5ad8bb517222dbc5de8af71d9e1e543cb4fe7a3ae3d642d78b609e93176c81c46d990ba1b642044991807a188c19546d98f2a450a20ecc8f0282460c872841d219a264422986c50db23d227bfd14d1fcd264683e86f111463d2438690f7239a3dfc4c890ad16862eec5b68bc717822cac5d4853f0e9e36d2856d093206629fc40c4991a39a26427bfcfe70192462a7a4c8030e55387e3a787ca932327a44f08d7511fa47246de885b1efe430220ed0e520fa1bc4866919908391b6682086d8883b4394378841d13222eec5b68bc721762f224c8d0f7222a41f44c8441da1ca114c87a86c5083a19fc47791d922dd10762298c392082452c7a490ad0a361adc20e8304837f387c0df8b3ea1eb439483e86f121ea466638690f70652459e3fb8bc3176a2e445b791d122cd3d2635a8f49229543d687a907d16862eec5888bc717922f045ac8b2b0f0e35ac7358592a1eb41f487a87f7168a2f0c5ad8b9116262dbc5de87871ad60cf42d587be88732d0c8e98438a3173f9c33e85c319c3338435c51838d8a05046479183214610340595183a1ca2014395516d92da276a759ceb3168d45665a1915f07822d628a1cb3d07822d4a647c141010e23bc77749918fee26445d58b9123a227843328c8ea1772ea45e091c1171d3dfe1e28b309d5b432c5e449918fee2064589833716590ca65a191d322bd08f68fa8858837f33dc5a041418d8a06fc8668453003a050411e91830f523dfc008918a847b0504866801d037e1b141949143217505068ac90cd003a114c0df87070d8a084c4c89143028208f4756916c847b3bbc3eb87d3047a184c0c49041084908f6820823c82831c6c38380850436264477788a523321d040a0916d8c261a2440441418282074c03f5159a19a007422981bf0d8a45b48ac9143221a42ee85d88a5233145668868329803a42ec3a291e50652184c8f8857123c645628f8c6a90d4e4662194d2011c66097419450bb8f523dfc85d516da19a007422981bf0d8a201c4c89143221a264438387190de222948b69199a13e1d128b6cd2f222a3bbc3c1874122da184c32d90f719d6280448f8d1923be1fdc5b68bb318a22e3a8b6cd2f028201fc0e981ed21ee33ac5008d190dbe2ecc696c7f7176933ae6758d6b168a34b459d49918d02184c75681830fa61f5435d41bf8d8a264490881bf0e1a4334229916d13b23f443739183a3ca460c71e516d8d8a264490881bf0e1a084c86684531fa245b445086e7010a3ab45378eab0c2545b634086130dce3ab211ecead026e1d048b641bfa4222644362821321ca1cac30a8453003a466490791f1114208f440491f30c26163c2b8816100de06fc175835d084147ce2068f0d1b9508f6506823d084947c600e9199241e47c490d8612a3e310348d05199a41e47c48f9868d2332163c0078571058203048f1806f0e820aec14f51f3a41e184c8cc800f027647ca8ccd199242947c68ff855723e2486e33e8808a433031c83151f1914647c42ed86b4a41f483c404401d899e007290bc2e3053d3c6e19b8f1aa333099c8cc5211900a4842006c4cf0019484e3328b369d5f3abc5ab51efa3de1032908d0e513221b148c2872aa3e701bc12e82e1053d355604b8d551df241da8f8c8a30c261aec0ac91e8a30b0d14182499193224334823c453208118568b984551e0a1d0c3a482c100d6005430a80870f712646823838920fa1b14378913113221c2c386845523e2200c37391150e8a092c147806f01960c24196918516862c445e08b5916560b6c81151859032278447e87f71756) (q (ReplayFast.packedGroup 6 0x64384844910021ecc10c806f04b60b24911c29506fd48861bf82b5084148461cd921100dd487e1748424a3c31c5c8045133879a379270bce1717962eb44418b5c9e73410479c830b060a04dc1a980cc9e733ce48f05017a02e1ada804c49f086e005c80491cb0c2e3bbc8995179a2f22eec5d98b6d16fe2e3c3ca9214a43b2d7c2dd8b76a2d723f445e86d916e22e4c5db916b0f81335658e8cd515cd1b6636c8858a43741d45e491b5978221d45ac5075a36a41d290bd21717922d6443b8ba8a42f485c438886f16a1485e5d6888916b94856230859f1ac5402624f84370c2e04f48e584492012213a8fbc85d23ee33dc73a521184b6485a907cb2b078a2d62905c5b716c9472e8e5849e97bb2f74900c333066e2bfa8fdc51f0a5a1fc28fbcb55046e2c9a8faceef003a0b040094fb7a2d63eda8f9cbaf177e2da45c58ba5239a47c66898c50a3df473442c51ed964e0f145aa4ddf99ee1e1c6ef4f659eca084400851e584be074a871cbb71762473c87151e3976e2c545b88b93165e2d741fb8af8a3af2ec44338bb6a3a72f0c3c38bca9ceb39d459445f1913e17c28e7cb53078a2c92892d0c3172142ae4de87349f07482458f45eb84d60e1a24fc0a90426127c2f584fb0ada3b6c6ebce051bae454a2f5c49f0bd602a4362845310463d5a71ec39721fd17ae24f80a90bd615ac362845322a5361e7c1806e8bd7084c054849f1f9615c406180cb08a63814037837f04be38f224fc0a90426127c27d8c351c0a1b1438e837f07020c2c0a287b504be3cd224fc0a9042642ac6c3849f238e449441085eaa38f163c30751259b0e1b140548213215625e4892882d0bce30c208cc30b02320c12878c7bb21e146660a186810c21361e0548213215625e436291250e2e1c2438f871d1e02371c027806b1b0e20043078eef0ffe208c7ca8c4f1861361e6e389791f9618548a5912f100245448ca914f078a361c3fd8b4aa32b45448e6916910b61fec5008d192345453e58e87fb165944960548fcb21993d9689280108a130e5c7b28508a2974084041913d8e860b043dc50ab89de3814362837f0702454c0a287b504c6097c8a74a9781122a5a73cd1d90ae133ae8558bca815302a46758e791036238273ccceb01521c7461a8e6f9036211a513cd931a3245c473c8ced19ca289c86c8b8c944f34646c98a271cde07e42308b049e372d1c5db8bc5162a2d747278b2e99d702a43628f1b19d615b489e4caf879e32bc5fd4987a1a6261c870513d90460c2289cc5a51acd43062d68fe49f8f476485188ef010e1032675cf1b08a602a43628ceb1c530d54820830499d73c6c05487090e2e33ac6a28e289eff155c043851f229538a67778fc69a8b0b0400e8d4499d702a436287170e121c7478d84531efe23bc0438fc6930f42ac8e68ceb1402280c50389331a3235d4462920b22e2409c86089871c42305471450ab968e2edc5e28b1516ba3dcc5974fc7a146103441085709eff133c2ab88210ffe206c411857120720c1406591ef076e3db4309828f15361d1278dc0a90d8a3c0438e9173186a1b1478d871d22e61b141aa91d906113c6e89891d9061539be5b4913b1601382e7378b61227a2dca6b7d1f717690506185830506b60332054c6f10d8a05047e38f7f0c7a18dc61a84970e161c8438c83e901522f045e48bb30f162c445a1863709f60024454910d165607e46b78bfa815318dc3218a2b0c7a13ec00483b31152443478d916f060a0cb41a980cd0152166434386890c0e003c16091390cb642ac0df8a011a321fe47059170a27320644f487f923293c6e8868bcf233a1fe45c18b7916fa2c0c78d8b1ca17741441c84f919606335c58e4f7f828213ec3628f7f0e0e1c2c61a856d0c663e448b78b6d17822ea429f8bc9168642fc30d8b590782200c5ffcba9222a2e3c5ff8a489f233dfc0a0870b186a15b427d86c522de18cc38587070c36200c85f90f70fee2e445e18bab16de2d6c8bd866517fe3e427bfc1411efe442483e86330e3230d27bfc14109f61b143788f7f0e321c6c61a856d1db618cc85d8b4317662f24588916f16b20f04872830b051e201c59581f919ae24d460f86df0f061d146728bbaa1cb2ea45b68bc9222a2e3c7568057188e1f0285dc6331db643dc3fb916f168a2ed45898bab16de2d6c8bd830b0b760cf4147881913c223f46b58c5d0f061d145de4f7f828213ec3628f7f16862f1c5d98bc917821e2c8728c350e5615b43198ba9234202cc5ac8dbd061233241c78a07065a2bd446289689eff050427d86c521ca30d4395856d0c66468487b87f701662ed45e18b5b17562dbc8bd8b2d0b760ccc4924ea18f1635aa6cbc7f91695335e0fc8cd6891725ac1fc441d9b2e471a1c8c7f9160505060a08847109e0e4438391990722122c0a08847109e218c44b91390e1a1c1c1c4841d16862eec5e48bc116222d643c38d6b140e23147d68805165510768ce90f90ff22dec5a58b7d16060f043c3908d1cd635aa1c8c48b0282211c427841d0712218c37890bb16862eec5d98bc90f2a3dfc5d4839108a6428c63a81271d422d621c8cbc917762ecc3ca8b6d168610f4378917316fe16c41c8871b0ef62c445ac91591ad6280468c8e7b1f1b201c595439197661e545b68b4307121bc45e0853f07222e3c30b860f024e196c4038cf71f1a) (ReplayFast.packedGroup 6 0x3b6a0ebc8d71256075a079c2991db500ae86680a90c66314c60c860f0ade15d40a184af0b36176c2e180f307fa43dc05887190e361bc417f886310ca2ed45de8b1316de2e4457b879508c20d040218c51137232e44b6802a87fb1b3c0f581e30f6a13144d642ff8d221c6438d87bd0de220243fb8bb516262dbc57b82ff0682195a17fc9eb1972278447e89e9183e25ac05882ff15922a245b48b8b161a45845788a1d08c2010c463849309c20ff44be8341021605fc46b87a10db90bfe4f088fd13d2307c4f189bd0f2a339462e873903da0ee4125832b05fe0dfa24bc4cb002510d690e85b324150be68d491ae85c307ac0f1806f09821314276808121e10a8630c84f11c0a09d61c08385057e09ba139c86522f9084e5d98ced177502a605687fd0151051e00981430c3102a613991cb0c7a18dc056814701520a8421b8619002e13ec362870700123ce4454414784e6472c51583a50c7a18dc32180ad09f61b14383870b1d7e115445480170a1102b61398213092e02a415080ad0c8610dc30c84fb0e2e0b8438f8017028e021417c8019010e28ac362913d04ea46e2109c27309f60a8424f86c5092e02a421b8445015a1c5c3ff871f0032005c10986f10c32057c0a3806f0cb2021c0428183227a09d421a889d1c2220b42118295084d10d689782f9053e0e244008f1b104e46543fd8e2116690466410881b1c2102b624f82732396125c05480ad09f61b1400b864310123bd48d740ad84e613ec3628497015210dc22291cb0c860a8431b8435093e02b408c85f49a0738847594c27967e2d1c59e8b3118ce2c5a08ccef502311f4e5828b891a4e2c7a2aecb770a7e2d7a24bc6c5093e0a8413984fb092e1c747809173002e18640af849d9c0a050224bc7d30d8a127c150827309f6084c8e58a2b0c8618dc1d28ebf115248442ae8497093a365c3d98d03088a33c4613455da2e611542ae91c5086a1ecc30c852f0286004a681cd030a5d309e90381431c5201fa3e9c7170d8a127c150827309f61c648b98455086a18640af814300de472c1d28ebf0fc61f4c61387e49cc72c0c0fc8b1c9b2f4714681c60b1ee92e965b485bb174933165ad8bb5177a319c5964c2784b6470a54dc03f0076166224fc44b093d0b8e177839b053d0a8608a8709022a0a8413984fb1cde1c5c54d82130d8a1c7c1718f009537434c170916285c7006443186070c6e18e433f86a522e244bc037913d0f660b8a513c28f0e910a8608a87ff054111b65db8b15177e2d745978b472276308466b441f961e2ec459481f921b50e0e1cd8382875f31442308d0285c322441d742a184e60b8431b8a2b083e006454b82a1022a13ec36287090e3e467c2368275235a0be48dc446d84e60b84515860904263dd220fc2730c12084c20f42e18542045413986070cb613ec384871d05c22a6c3a18e6f144e115220fcf7501510b8608a871d0e3e1c2415082730c0e196c27d82130de218cc31c867f0d021a8c352845500de44f400980191f6e1ecc8f78a011a32468c17082e3100246543fd91f9204d0b8e1718801084a086414782c885c31c7c91242a18e2e04520cdcb3316022d9c58d8cd716910456150821304e640245158e632456066c31b86431cde13ec00b844510061b14395919b05c231d414f82bd214e0d4466280cd022a107a20dc7f916f90fa689a886d226d0a8613990090c6e066c8cd83e904e6402431b8a97042613ec7318019054209d43628a2b18ea2fb414f841b06090a863048f62833709cc804863703361dec90b419b87d2084c1398609201228ac7318d972456309c15082770c6e39bc32d861b0de21114383877b1dbe292c5488ad117522dfc5e48bb316da2d6436c85b11b1e28146ac846d034a066c34d4edf8e0e40243bd871b1cc611141f4821304e618245158d972456309c31b8e6f0cb61bc476f86d914021fe46548b0316be2ddc5a585bb20a13b7e73790f8984f0e946134d9784e6402431b8a2b1cde0fa4731860909f6084c6cb8863242e31d4177842523f63b7a6cbcbcf0cb61bc4222871b0e0e1dec7ba916b13c2460c85d8d96a01339bc8664bef8b762dba1f4ce63003209cc303865b09f6186c1098bf1180e0034160878322e248ac00981891cde40246ae8069051e0a2c32c9133179e1bc42228c4107d222a420f832d21f621645008a051952356440c8bef0d322f0429f8b6ca2672a2c424500984c628ac8664e6f8896398e139860909f6084c7b180a89c53097c1c34273893e10dc8048e6f04e6183a6f2c5e1207109ce73191e10cb6127c21b91f52012084c9168089010a112c139868d0de21b1422287090e3e1124714880722a2434c0df8a011a32409c710917e84e748b421b8019002e111422480890aae1c7c38491330f66185c6f2806904e60bec1648801043144ce8998616a45f0d541825133913a37948998159105a1afa916c65b22e2112c513922b8d0e1a240094a278e3e434c51352278a5a1eda8b8c67f0d02004a731d1e1244e434c7315155a2aa2d52731d227093e10dc77791e123ea402473180890ffe1a32731c4371dde196c009868708961c7c513c8010ffa45448f78a01140a35643788d1922e210f42228e0b144e2ec47318b791ade3492914c39706aa4882913c49f086e47d4109900923c21c7c21b8eef0cfe004c30b813d244b))) (q (ReplayFast.packedGroup 6 0x184c2ba8127081a0dbc0c681831e5909ce5898bb504e62cb48e889bb066e07e449c831692bf1a4438c871b0f7a02b437885f710ca2ecc5dd8b6d16861e545078807171e314460f8a031f723f4c4af8861219a19e47a189849fa72db47dc8bb317761e545c78c511372237c7f94fb9971e3d642cf8af51e862dfa4c2cb6d17662eec3ca8b8f18a226e44b689b3137a11845888ad115222bd44c28043092613842a2897d12e2235c7e98ff692bf21945b68bb317761e545c78c511372237c4d989bd16862b4454888551dc245e44af855f0c6615d47a4856f23b2166c25789851e261ccc3aa8024941f2d0c5888bbb17662cac73d81f9079e26ec49c8317063e0cb419a80cf15ea06ec50790cc87fb0ff487b4af18b56036465d4827834224a21fec46f0e321c6c37883fd176a2f1c5de8b6f104e1e544038b9118a216ac60f8af113d237ec87582e11e8718cc7a44e75922e195a1fec46f0e321c6c05686f11cea1fdc5d98bbb16da1e544039159171e0d0c6288c1f1406216432d90cb219a18cc71d8c530aea183c64980c307f93c664f48c1f16662cf459f879518a2201c59b4e758fee462a056c6c1015911be01586c308de1dac776813d1c0a46a470783849cdf14fc7a1450990ba216473a878b239d11be737802b0d861b043a686f108de201c28487211f7201ac27984ff09f241ac5dd8b111e320d0c6604f1997922f0483e8b5905b6377c32d8f19219541ae866907d1e4e15d4064860f14c20b8432d89e111fa47bc87b4f199e3218427dcc7811c0a3d5c148832106fd1426403907d0e5643dc81d84f309fe14247dc860e8a13183c32d91ef140234643fb91a288df39bc01586c30d821bc4835872121b611bc3c0806b09e613fc4bc90b70a1111be1cb8291073240d41dc83df07ba086c8f2918d08de004a86dd0db073e3f44866506b9cde00ac36186c10de21cac83590db8f0213cc27f90cd216f15bc8e38808a0d73654451907d00da01a482f839f0522454c1968357206a0dfc1c280cd0772050c1f780891012155c85d906b216e2ea45d98bc117922f1c5dd8b6d18ba35246ce50bb8c12163c2b750b7914641f48358a7f1032278447e90f7213b473442d439987321e727dcc65b20fa2f045e48bbb19ee28045018d191aea427279ac9bd0e653c6645186b50bca47a2737c02b0d861dd4649915301964332684d20f17912f5676d861291772dbc2308b9086f30de4423402b805602a410986ce84f3342442c42139f9607ac515402b815200ac109827917aa22ec006913d099218347378edf9c0a0e02737d11f032a3a3a13cd02104d609e426484cf0e8a078403787b9027a447c2f548bb854222ec4d64bd5842600ac05486cf03d207ac0f1872b14260a845ea800d227a13243038e0500de365c6c690b723022a3c7938f3497ab1fdc15088bb2296277c26484cf04d6074c0f08745207e01bc3dc911f1f7122ee0a28f39183218648d9911f0992133c0378e6f001d0a86268843b0e8614ac89e4279a04209ac0e984cf0e8a0b143dc4213a1ee00ac8e6907d06ce02a437885f70d9e07a4150865b23de28044ff8a031a3232a44de8d7517aa2ecc5888bc1178e2eec1098f190e9e377c39987350f9209e428284db086222ea5eac02b01521b3c0f4872b03d641f43788dfb1e4e3b6c2ba8f0f01922f5417042a181521b3c0f181eb005642ec15089ad1dbe41ea85dc1e90e56078c0f591cd20fa1bc486d83b910b6280465482a121760b846fd80c921e33b6c2ba42a1828a0a8460c50bb8b3642ec309860f027a01bc26284ed007e009c25250bb8b360a843058edb1a5a42ea86dc1e303d63ce46fd87f71db615d44ef86130c1e13143da50bb979e2a6c238843aa13b2ecc5b68bc1178e2eec07d8d9d171e19f45d4507b8c26183c09e84c500dd3ece5de8d3b17853ce60a28c191eea0e0430c8edb1a5a05ac278865888df11bc04146b78732378c8f244198d6a106435b402b8056379c2fa871b01523ce47d98e8f028606540c986890bd6085c1c0907b0d9d3ece79c802b1bce1c6c05486cf03c6085c7d9819503261a246c6907b85fa0cac404500986a64272737c1911cdd3a3e0078e8e9e7300ac05486cf03d63ce27d9cde70bea42d279cd03f1dbf3b6c8664e6f82d202ba714c0110026003c83785ab1329379e3d48fb29b2f447c6f34d2d8c6a41ea2fac4cf0f4e1d0a015d0f70056196c38c80a90de217d46968bb316da2eec5c7879518a2307c501885910c2218c8848d2f22f20ee4319867f0d020e5c5fe856f028a1aac90f8e8e9a5b196c6968af18fee43f22fac02b0cb61c6438d80a90de219f488490cd211e29fc2fa8bb316222eec45f81f91f1917d6847865b05c2278447e88590bea1e5469645f58fee2ef2170c8190fee2c4c1a08af6805743dc01590cd0e3202a417085f5105b15bc2ba80c90be50b8686680a915e217d441686130c1e15d417083fc95e300540a28c1901860a8431d8a0d83d6454a416c5f50c26183c2ba86cf03d6078c3da84c512f517d676d849f83d61b3a170c02b22121c6486680a9211e29fc37888070e3638dc40c82e116d22c345938af103f224840ea86ce85c3278447e802b221231741dc82e1002a051460c8f7505410b8686680a9211e00ac38d86cf03d63b6c309860f0aea04f46e582e106020c0c50642ff9eea) (q (ReplayFast.packedGroup 6 0x10261008bc904e602b43cb820108121cac5e4827314263bd4320884711523c9c87c479791da1dfc4c2440984022f242048272887310e461b44098ee602b4204884f0d9e0c0c2ba90f888131dcc05689c6840309cc100886317da485c194907523690806056827308121da436782010f2e309c1d68c3783d628ac7724c278ed2284c21cc2990ed2078c77a84c91ab9102613984390db210243cb8b43040210e48e686f116b20f046b58a03140e35d44628c270e42201c8af4c2796b22f0413980ad0de21cac58882db0f961f3c3a6853114260e2477a83ff08061904280832d0676066442384c50d9e2bd445481e30606179408f80e91359102621c8273015a1b6420481e9230a0ed447686ce8db30d0c1d683050d8611be0f58a2b109d102621c8273015a1bc42048a01140e32a4462846f11da1df4361877f100e13847ad832d068e3c5440c446f84021cac3cb827314260e2477a8641108e22a479387f916062df459a8f051695102621c8201239a1e5c13980ad0de21b6484e865b081211bc3a688ed0efa1b0c3bf88070c860ed42708f5b06160cb41a3815b1e2a184440c84af1e6a278a237c79704021cac8e6827314263bd4320884711523c9c3fc8b351ad62d2a21cc201239a1e5c13980ad0de211bc5e08b4308722eec59583cf0e422fec5b6915f13fe26f46c5874d11da36d439986430a7e12bc489c615175111be100879704e602b4378846f0e4207a46c5874d11da1df43bf84e112260d447ad4913a39a244c5008d190ff22de45be8b3516be2c745a591f90dba36d419984871249300e2cd88189427213c75f8637115111be10091cd0f2e09cc05686f10e5611bc476877f09c21fe459a8b1d16062de45098ba59a36349a509d1cd17f6364458e446fa39a271c423884f07120eb4454846f12263c9c7108a01140e24cc4628a1324020c5c3fc8e631749284e5948afb211a2c624e3c49f1455257e5a08bfb1651244e6de8c268f2f080413980ad00561d343b488ed0efa1b0c3bf91cd027a190c1d38ebf09c23d5c6448f71070a0ee42089127049622a448980110cfe1844257879717662eec62e88550e6d244e34086128f2f47343cb89ff137a1cdc88347978f2e47ba42ac9c114051e5e32d8612840309cc05687730056080426cc6cf03d6078c5158d5d1dca132477a420184e60ca43b9802b0ef61c6438d80ad0de2257c3fc8ba514262154100879516f618f4403882c84031bc438d87190ef6300c18783290ee61ef441880ad0f2e206440386cf03d628ac423884f0fc63bd426c8f5f095e0804586833d16a9080661b8a0113fe34644de86df0e661ce413f825104a61d7c4e3891304020cf47978b50986f1b646b58c430cca2d32601cafd16623c648284a13942611ba5d2cb790c7a32144274a1394261e545868b2716aa2e949008cd718062062509cdbd140224cc68c8ca90336314436f87d31cc618f4856495f84e61dcc015877b0e321c6c3788bb316862c445ac8bbb22b20f0462e8a011266335c7c64855900e44523cbc9e111fa35ac36c8b510cca201c5a6446fa04e346c61343298ee618dc6154273a1ee02b4194895f04e60d147e942a189a20a84387861902be3bb2139c32908de1e5c5a18bc704e62f0483e8b1110aa281c4628a13065a0d0c5ac838f1b59284e42a8a07118a0ca43cb827320fa11bc5a18b1112be2f040568a0f05421b3c0f581e31aba26b4264806f017e04ec18380af07120eac0748b5915ea0b6c1e0833b07fd2156194895f0f2e09cc83e846f1686201c5d98bc10f1602b442d8d6b10b20ee45ac865b1d5a0d0c50782a10d9e21540f581e3065634b482989ac92bf0ca43cb8bb304e62f043c58bc708de41f45dd874f12be1c845b681e9068a02cc1828389142626cc48a89bd107a1ccc30d84af23b1284e07d8eca92bf09cc3cb8bc1178e2eec3a78bb306521e2c5688a4b20fa02b4378872b1622433479390b717522bd44038b8f1d5a3c2c5058ddd117e358c50082d103e6247c64c858501aa2962194c79704e62f04237907d015a1bc4509872103d20ca475286cf12be3bb2194cb6d16862ecc3c58b2b17f6280c6ba89ff137a2f1c5dd83291b3a1d3c5d48733095e185431990cc94271e5c5958bb304e62f043c586f108de2d0c83e8bfb140234646938b108f2f11bc139907d015a1bc45098dfb0fee3fdc39081e901662dbc0648af70f2e195c19f8b5b186e18ec8ec84f30d9d1e5e40387969fef1fdc5da827317861e2c6fd8a1320fa02b4378872b1e4e2eac85b906b13c223f47fb8858a16f177c5f4506b95ee16fc1704ff7900e43aa7e9c1e91dba1b3a796c0e900753c2e2cd8bcf17d22982509c27320fa11bc05686f11bf61fdc5da8b4517862cb43c58bfb1402346465486df03f22c4c390916716de423c57b83390cad283e361876b1eb5144e062830c87eb0fd428989d51a3233b242aca1310aa083c8d84797976a2dbc5e18b910f161e5a4c2c4e121f109ce05682730ec21b3c0f5846f03c63574264806f12bf4334270c0cb21e105fe669898109c105de0bf817690ab074450943fd83ee3c2a139c46f07fa4424697827321ed05de0bb810c89c3124424984e10a8909ce43187190e3602b4378895f176a2f1c5a28bbd16de1e541398343100e2e442d58c51136626e448588df1bf6477c319865b10aa) (ReplayFast.packedGroup 6 0x3a0c5818f458dee349a3f0c1e31e8919663c586f5248113b615081b706aa13b452a8c930cb213ec36441b785421f848ad8b45176a2e445ad8bcb036e283c8978d6b140224cc936926f90022cb2936ccdf19ae2bdc589926b86b63a0a0dbcb5b17222ed444c81b7100248ec5b78b2d15ee499c1fb8b12a4d3179c62b515b90021f848ad82a1225e1fec5bc92671ee5456e1508899036e200491d926722b648b640092670ff62de49168b72a4cf07a41ac8f44a477179c1ad882e82b31aec0ac861098af0d8c41742938c26186469691730eee1b220dbc8990bc6154c41786bd0d6a08ec0db8d2d1866324c14987f48fc30a8491d8b45176a2e045d58b9116b6167470b8bcb21d645ec77c898314022dbc499891f0b06119c2348801165a3e9466b87e115ee2c4c45382de8fc32b5454a8a4f1f4a335c62b8af716260cb40f482df009209243f08196a47748ec87d52659c2e382c5bb8b7316962e0c5af83c11305498e3b092618d92498436549dd923a2772930d17324bf0b0404e8748a4770a843fd8e17166a2ddc5b98b4b17060f0402b8a01126648ec1ad88011f233a0c7c8523b9c2e2ddc59a868f247649761a48e82a4b738fc34f468fa3f22c745a58ae706622ddc5b98b4b163a2b9c34792599956337a730c89d0bce398266fc33119bd08ee44c85530d7a1ad40b28d2d037a021c042823b24af1fd43f987670f75494e0fc8f868a9f0a6403744ed91360a841aa87ff105e184c307854f24a6410426484f309da495a2a7c5ed24aa0c1c82084c909e6153c92bc4c10fd61fd415d87baa4ab02ac0ad80cca4a70c1c08b840d031a108a91dcb8117062c0c5b98ae724762d2a52ac3ab14a9494687591dea49f2e8c4458b5285430a84621802aa3e7359c23086651b620f045a84c43903649324c3d1cd22c647cc4c38a0123ee36f4621524d9d7e48ac77a524997062ddc43b8b4aa47b0cbc68f518f911a31f45158c629eff3dfc8c75231976a43ee3fd8b789c2322742f381bb06c238440438c4e941f2f0c3c58bca930f346491887d2854300ac50780ad24861c7c38e9249247a1bc43ff82a121f60cb41aa835b130d43ee0568a0f0056208413990faa25b00fc041912ca49747343c28bbea493200401552438c6617642b7511196f644445af4f739ee62cd289fc011227d44465bb911116e5283e01587ff141d463682090db0845333e66786dc941f4634015871d015a48f4507924721c1283e015871d247a20048a8924310ce283a923c71d1046206c41082731a5a183c922c6b50a3613b42ab52438ff62df28c6c02b247a1ffc15051699ab61b8a507c7fb23ba45a2150c02b10021c7c38e804f015a208c41082a104e6283c36781e31aba133c264918d00de021404090db017e04ec62780f5015d46363dc918ca48334646288b72852b0a4c14a830aa47f2ddc43f8b7c9ee72df45818b1d1ee62d2a91ec717005548ee3329128a0bf36cc06d833520be264a87ac8990e461c9402783610376179c09186bd189e064487a498388c2260a91cc6651c7148de23085a51ac547768ee8b34a46b2da43ca8b70a4672dec3ca8b82a46324cc68c9230a36b2d145b78b1316b646d4596523198a2066a916cb4b16be2c748da8b02a4571df43208846a44b18cc307521f81b60cd418d521d945620fc24f5201909e23b43619200a42715d407588ed242331e4427520f9762482e5ab8b2919ae2c3a903cbaf16aa2c9c66b8b0ca403056c18540b383d202ca8fac4c90e8547a66968612a3c3079c75251cb895e38728e1c3511fa546e6607828f076d462e8c58bb2a36b11848d8ccd7184234421fccc1f07f146567318317163946363a2809d0d9d1f961cf87e4a317335c5955183970216845c85181958a408455842ff8c120bfa8bfcb3d166e1f045995179808606b28b5c1b90d75138626891f481d701a4270403b81d600ea4cec0651339459e8ec8574a2c32804499898892af255c62e45b98b7e16e45bb42bd84c640d20e8c2bd03a208728acc1930d1944de14c8295047d44d606389a09c1f04f47078c3c9887484c62151338e7e074a898c3b9205544b62ac84a4a1fb2eac2df8af6a1f73b6c2b750f184d6074a750cbc316b63a845a250db82c2058c18350bd8bbe40e278cc7651e3142b642587db109d1f9612f81df0fc93aae0ca8eaaa1430afc1c05085895e184282fc9390639414e257824b0e713da60098f68a04f25e44fb5021812a023c55c846109253fde1cd8c269f1b0d5c57a4f35873e47aa797c35d037610a278cc4c920413c1e0b4806e95b73ce456d800e9e0b30f42648748828f13442fa8de7028d30f661e806e9c431e7c23486dc9b5b0f9c1f28e8e9b433b6c81f4d9d84c244b26c8ce05184d362e0488093080932160078da0986f309c70090bc984f0e041bf813d1425300e7008796958f41041ed903106fe284e131806e938f00dc01a86e08f2f28ac81f46d9912621420c1c18302b305640de44d99ad60b6c5638a028813421457385c116bd09ce036905e840340ec8989184805709cc1008bc90056218c8508bed178a0ca490b402b84e602b4015827308120eb42e3820104e6102436c8b2f176e2efc3bd8bc50f0a2f24378872b162a349c19b87f9183e2e0c4f48c031e0d00ae3b4802b09b110261008bc904e602b420481e90f2e1b3a4c2c0c30ae9)))) (q (q (ReplayFast.packedGroup 6 0x62421183ab20821c5c64986c9089e45cc27d8eee88d33b646df4241816a196c2348a8517462de451f8ac517122cf45a9859d151e2ec49278bb70ff60f0477c8bb5140228145038933123e35644628d570b0614f40d28801164a038406f824116160cbc7c98fad062e0e2c0fa8986951f2de48c78a238ff62ed2234ca8f10022cdc59a8b3b0b3a2cc45548a23016a196c58b8c431682222c5a3878b078a217c500891f1a32355c67e917f0b062b84234846705ba309457e86f70dbd310e59a918f25052a3e4008f911b76458c05a865b24922a3c5c98b4d163e1424500893319ae09045824a8f9f2236ec05a865b1f2e2a3c5d68b5116462e9c5848e3524792a3e7cb80b51f2236ec9248d0322c6196c2ce8c431186482c236850913063b045008a05140e24cc48f8d191ab223140cd92071aae160c72880cf00b6119c932911b06b617a43f08f95017603149498a8e9f2b0c1c08f83b51f294a4e4768dcea4cb2bfc8488b18a23729ec707911aa4172f149058d1d0a113e5e7c88dbb249209061ac80b5152e310c0f487e1043a09047cb8304a49336ec05a865b114e4924932929186b64a3e2f4928d8e3a20ba945ccfd1a1a337a6ddc0b5231e200470b865b2492499416e87fb17962d6c5968b131b76347466b52659a06385c3fd8b9117562f2c4c18b6ea49343143fd8b9117962d6c5968d1515ed46d68da8b909f2302d432d8b4b24922e0c77c8a0124ca310c40089331f2249f2932c0b510022e045a58b830cb6492477c8a0112661a3c58e8cd716060b74932528986be1ca44174c578e4a315a7bcc5e31ef14a1e5c9886717194a160259036a3b70b9c8ed4c458fe631143f652838ff62d12940c3610bd23f8a93fcaf919fa2cba935c00f002649aa93dcc1f1a210b762f480490e523914346819303120b7293ac00f002600444ca526b802227da925c78516f5484e27c8558a3b71c943f644d98f0e136289dd21d242542e631e91da9977170465d49218e0a2482694c7191a51366e38c8d9a8a7b21cc29e50918dee44ea818c357212131f63de924a98e30e848184c5991c23162631c89318fa368c6314a15912e28546388c749c1f0c6407080df21712206707806e89b3220426c4adb828a2b6a4c1c5a5130544b6013912ca25321a48944fa18b623e82760c4691d8143d687a8e6083af024c0eb4af18e0a2bc2910c3dd2441476e8ed914299771c1465d49218b822482274c6ff09d13a1e4398e868a7b167429e521da43a4932914c3dd24510b8e03682e29baf01b46eb520380d6480a7e3c56d1f8d2ade30e8ab695470d9c55151358bb644d2930c59f0f81492e369924a9d0b13fc7424ed58b4a3b52681c3671a05450e31e856ea1d30d0c50d4fe790163f9a2c6c5290b19133604484cca04b15b48124fa9886e3ea2031c29d00c507ee60588cb17ea07ec45550e78122024c2034d0f8ed21b2a59fc667033e1a6a0fdc78f03f61b7a3c6c78d17e91e663cc81ff83fe1b7a4afc6651ba50a863b085f4836f1da493040b5816a06dc15088c38ed210e436540b58ffe200405a927b036e230c447889110c649d415090e7239a257c59e8a3f150a2b145bc8ba316a62e245d8914321d22ebc5928dbd0b3a28044ff8a05123e242c6ac8d570b0614f40d280e101be184c093836f06ea0e2c1288253130f233c2e684631165257e93a82a1036e230c4318891111e02d487391cd06b649ec4af89871d0649ac59d8b37162e2cfc57e866503f2343a935cdbd140227fc49989bd24d5261e15081b724ea230c448888f016a439c93d927f03d249cc4c3527f8c1e45cc366526b86b6183c74184af240e38748f9c74d1b8a3aba7c8c93306b63e445a5495f86b62d044af8a0112663a0c90550e7978a49ac236cbb708da1bdc58a40b58ffe20040db88c3111e49d405a9281168d02d60db88c3111e224443192751a0602d48908a01140e247c4628a5321ce2d345c38ae924fe40641c48b0521db07a487650e7a4ea06dc461888f10c6224468180b52242280448f8a53126649f450388c5218a0a848f9888f11222c645918adf2032199457d90e7241147ce48f8933111e2244431928515de47cc941528599be036c6ab8b50a50722445718ae519ae2b74873c1e906b20c1472dc8411c123bd2529d0c5171a2bcc8738e5a816b43145c98b8314a62a6457c8b5d175a2f1459781a719be0cc449b89331972237c6ac8951147a33f420084050ac602d4333838b05a6496a940d0c516762cdc5a08ae1162e2cfc3328dd9153d48369068b24a4ff2d345c38b1f15d20cc44b4527d96e62d2c5738cdf163949ee46181b7107e28ac150927983d61b2a687c6f7117d230e0db8d0f036e0a84320864311da230a93bc7f50a42155293ac1b7111a0a8491587731185376e6ed8b72836f1ffc0db5273a4e61bf437a8b0ea4e72dac37b8b00a4e31f840f48249048a0b9410e51e9965a335c58944ed9646335c58441b7854206dc1aa84ed113a398441785e323d2410431a860f22e613cc36451e9860a0c1c0f5925523d13d165bc8b7317062b9c58e91dd16be2c0c731846120bd13b615081b706aa13b48699271176a2f2c8758a0f10b2280468c926f17863a0c7a28b12a4e30a840db84ed0ff6456e1aa90d316f22ddc5b98b8316fa19943c58859140234648ad8801229d49060f49184a2b7) (q (ReplayFast.packedGroup 6 0x46642f381bca223012422b903c9487013478c499194862a24564892887db0fb44c844ed967613b45a850f1968a47a45ad50e3828204f4850d0a1070943863fa87eb05760bca858c1ed1d6d40f625584a909ea1562813d20f16813e765a58ae706622c7278cc71f06b2090217bc03d05ed039e3ff80e69a8b49cc5d88b0b0e062d9a55dc3c51d6d26361e2844890bf1d344208aba88934624676437d909e140480542a190be473c42f8dd323d9084e6a283c30c2d039e0738213235a4492073c213101601ec8d68dc7072e0d540f181eb131a1c5c400889b2452039c13a88a7028a1dd464e86c90fd6112404187ba81cf07ac0f182a122b61d841be8f190ff627dc073926a9e33277c0738aae931b084c1aa880b00f60e5c1838dc703d636548d690d31e3226345bc8b7716fa2dec5818b830dee20043328e63117d263610991ad101601ec6ca8dc703c607ac1aa8397060e3c6413a81450ff6434c5da8b811756293c5e590eb15aa2f0c5de8b1313be1674760898d0dee10ac9378c25117d3c661cb913d184e01bc3da83df07ba05a451f8adb955e1fec9354a3f899e185a4c6c98d1ba50f0e09e8eec84270f0c5b98a3f1016084c03d437d88920df46c849b193622eda42fd1cd10bd0dde1358f9d21621e9c0088143070a3c6470240e7828a021c0738adb060640d46c6837695b705140578e2715b5039e05d80e7015d3e763d4826921613c1e1ac872905ed0af61d18f9d057a3804040807f20790dde0a2903f1e7218641bb84c91e0e0c1a7d7c81f06093e765158fcb0ede2202795c7751b89273603580690f01190e0f190f08787202c03d8213139a0f0c38b88011c6a190c00c81e3186601ac8d483a1027a30f41c0826507de021c26a91188c8738d432188a69c6b01a40f58c32914f3814037813d04e9190e3ba86c90c86229a655ce051eae0c1c0f5925504e9190e3ba8642914f13bc22484fb204d190e36484ef089213ec4bc8f9c878727341e1880b00f6084c40088a72396438c4d8864316ee2d2c5be8b7b16062e04332874f0dee310e16d8dde93632d745e58bc5177e2cbc58a915d18fa1bdc84889b119f5190e45391cb0c862d4459183c514f638d2321c66523ee280448f88a70cca43148a7864319fa46fc57148a7914e0d6c94790e10ff62de48888b7c939b0f0c405807b0426200462187170542456c3b08de70d96078c0f589cd1b223814037837d07de363403f80bf15b5273622784c9089213ec4bc89f1139a27bc4cf899512f60f144c14c43901601ec8e5821310020f0c8a7913d1b220ee48cf8c43065a38d46558b4b16fa2e0c5818ae70cca3cac80c4e35975a38d45768faf224132ae2ce864319562d4c5db8aef0cca354a655ccab0ff62d6a655d1bf178a2be458a80db03f24064655831c988738146c88f57060e07ac92a8c3d00de09a40b480bf07de310c30b519f86b635ba89ec76b09920b0489e8d45233e284430c81452295472e38f9266a37f16743328d530ff62bda6b7ce051eae0c1c0f580c500dd190e2ce88a71ade18a45ad8a0f21d6472c500891f200a49449488af68c831dac61e4213a49a0e8c9158801183620fc32086431456084c0a08f57028a40d44148c8904b646fc3684c1b87463f2c476877d0efe04f461e8c891ee2099460d83eea4571da4109920b8d9e02a43654fff8dea3ffa903cf7504dd0f0e70b918f22c50b4e1e182d30809357e3328d5ea3972f2c8758d5ea31b119c36e515b8e2e3bda88dc7cb12a6101a75fcebf21cb48ac8054fa583461a6a7cbc19f0d39351e3c2853f01f61bd46a34f95806e00cc01a8f869f23217442c83b90f063902621c4d104d601fa4c3c5e325191fce05a86810cfe20041aa889d0e2e310c41792630d561a9c4c382e9084e0b1c3f949878f76261a7b9c59f16d536ee2f38c4e947b28f459a8b312505323e1978ca098871c8c5114a3d966228f49184b31911e493251ec801147a02d432d9151225e323c50089331662310c51f4d9b8e3e3612621d12f191e280448f893324c21fec8a78b5b16de1c749364b31970249f47b9835b151f1c7c7414a3d816a19fc38b8801144648b493391b4944722642f18553105e3dac81b446f86de049c30b407b80f62f245c78bb316fe2d0c5e7846f14463b04756802b175243343bd83ad11862f045dd91ef1ace28044ff8b6d1266247c68c89bd1aae28f41a190e9060a07ac515884f23b21d348e54a3d9766160c2338ad114962cac1e78cfd2122309418b8af516220cb4024927094472f245d4910910e61dec5e046598e423a0a237c07b16862d645e4802b17662dfc90b83c121ca1fec5e3924d11520b763b986cb1b3611ba15bc3c116fe2ecc5688a4b1656462c7d28e0f16222bd41968049048307a43f08240815b1da421c88c3015a1b3a120c249048a0adc10e4189834e0cc466f892f147901ee120807b16f246b4511407ba35a2a3c40091ad0312434c05a865b0cb22e445c08bab149e2b545e58bc3141e2cb48e8859d10b2260c7608a0116de247c68c807b19fa160c07080df15ee119c60e82dd0dbe1bdc5894659a18606243fd91ad21a62ddc5c18b7d163a456c49d871d140219645af4a8fa5062cd20c4c801031128fe3fd8b90831302d40c4868d0a3e14b454b898787e21c5c44d83550fd61dd48c68c928313226c1aa80b5032a) (ReplayFast.packedGroup 6 0x2bea872c55d16f9357e6af8b670dfe2ec2871cba316ee2d949308b8699ab2d0c66a8b58a13b01247d55035841601241214eb580c63ad27dbc70b19e93e36165829e9ec7078c3674f4b8c7a23b47e54f47893639627a2c7f717222bdc70d8b2c9e73067471f4eb988e610ea637cb6f18de2e42708c1eb1d49375e3a68d849b77176c7a54d5f8de61be45b543838f0a1d3c1c180fa9a0f1be46284cf188c236ca66acb2b2316337c7c68b1099570bb40f2824883c307843654c2d91da01bc42782990d950dee1bd8c2d109d313e1ab8e8298232f0c5898cfb16b52fe636080a892a7254c7d6479d8f3a004a5dcd153073e0a341c24b6997862da45ab41c18382313a241c483207907060e0816102ca15c25d7c0bd0ae52da65798b29174e2e345a08b55a4b22aca586c3591e692b6e8da8bb4954f02c40854a6f81d601ba521c46103f20cd406d89e51a21290659b8b35162e4014570429385262d2a51ec7b10e9527f604289fc94132d6c1e28b2c93fb481c1c343f187e22df24d8ccd516e5267e13187670e8925ee12f83848fe71ccc42a885a8f731ff40c347b396e62ddc5a588c116391e7623d8bf88947022404384970c1d12763fd8aae87e31e1c5bd42fb9d722eb2175c665128e357a173d23516cd0b2644c872524d1061e3ff80b581ce02d40c38a3d113a0b220c3c0e7030e227405a82c986aa261a11dc89d0bc64a247309284830f039c05a85e3030e2264391882f144648ec33f823a830f200416482e7016a039c0c382fb139a0bac7028781093a0a4481a42eb81ce02d48e5880105920b9c0c385e705d644bc38e83b90bc6153422784a308ae0fc217dc71d05f5179e89789b087e3473484e8a011a321fec5bc8e630dc90b9e073913d05ce1db46968c3d04d21cfc8cc83ee859320048e580e7016a178c38e8187225e267c3d982eb05f60fc42a6844f095a012c16489b087e338143ce878085f71b2c36481e303d6113c45342c9a39a1c7407385e3233e0d6c035806d0c6a153422787e105f61c3c36484a30432183c3a68e230cb645c442c82c913fe280c12589bd1aea179c1f890fa8bcf1cd45dc43f18e6a2d54586834b8dee33ea175d12f176a2f2c5e18b5b16262cb45de834b1a364242173d11f23660fbc6968681207d0aee58c887516510a4e5a68b19200a2b8a0c3c63705d5051e0fc878b1d6d02d607380b5028e1fcc51e414781ce02d40a3839706aa0c1c44c8355030e0f6c1ef83971b8e27f40f181eb24aa34b413a861722e6456a0c3c39717fa108c0dd925482b309a46e1414781ce02d444c87171002051c33f868102b2061c15d82931fea0ae415f8c9f0fda1ddc61e4293852604f492a8c931bae01bc2a88a09193d0a4e1c083871c0a0ad464f418781ce0a4c05a4159816a039c40088990e2e49a45214147900202d438b80e71132061c0a380890a960fbc14981590c7234b464985210516488a0acc6bb0306184a0a3c0e7016a061c0a388011986056414982bb05ce18d431c8d2d19e21272173c89918320b9c87181e303d60fc21fbcc1904ca096c1f8d07b01010b9e70283a10aa2290215dc09720de49d404c8fe90c560fdc64242938e2e226491d415981ce1c5c44c9269009a2b6c1738c9f02b218e4109c13d0c2505661738717192601bc8ed81e7154e090a0a3c89922b61d848b98147186a11542a886b50bce05620c3c71701ce050c14940b5830e20040738a3d06aa227405a86810cfe196c8d689fd009a019c78c821322561fec7a2421384260fc415d82b9223e10a40dc8eec8577108c21081b905760ad4776874487e30fc43dc8a6f0841084e82083a909921dac6ae418781ce084c44e81870d0220044bd89fd24521a0433f865b22e2003c008906f24ea02647f4862b0036341c4cc49fd9cc20d840dd85e7189e1c7c027498d86c206ec6dd497b81ce084c44e913d0736371c1aa8d95245207ac833830700de0584214421381ce084c0c386350c121a0433f91191c0a4284007441f84c63bb43a44213830e196c07382eb225e2004109898d12f647342848a011406472c48f8d191aea351420f91550fa627f43a78cfb16162c0c9308b0093fb2dec5d7926116d125ee5db8b7107872f1437a8fb68427200407381870d0244f4109860d1b220fbc1bcce0521410bae44790e51095061e1bc80e7030e2274400897b0c6a34b4175804f07850bae1af871f05d6079c730804d049125ee309860f027a45cc387882124891c3e67a86c909e601ba1e1ce1106aa019c65543839e8e1cca1bcc0e7030e227489e83790e1e11541c184cf0aae1aec35a81b9104233d403743838e1e30648a583c30c210de689e86391a5a3bb413191b3238a182c1c141879002061c073837913fa25ec00b81451e72306430c83ef0c6a022426a497b81ce4464307917312f600640f19247182125ee07383791002061c4fe9119225e3d8c4bd511981ce18d431c8d2d093b07ac24e4f63a24641ec9238cf4931b44bc5c88bb517962f0c5b78b5b177a263459649fd81ce267c1f7911f0eda27c6696903e933f44f46c849958dea11224bdc999132a006c4bd89fd13e2267c4f7898d88c21bd44c6418781ce021c0a186130c3218d46968f6322e6061c08c8cf58d9a0a6c364434ba39a0d2a614c1eb06150de6447863719ea0de403283a7201613e461486bb0d6a))) (q (q (ReplayFast.packedGroup 6 0x2f1457c81a707461ee431e88e1109e0d741c8835910562c5478490190162254447a810887230c1c7ab80cb053601ba1aec7b9074618f4427918f0af213cc27e876f0c1e15bc32d85dd0ffa22b2175c3b91d6632243dc813d1e950b9634885791742392430f8d52859b3bb436781eb03c63574278806e856f19bc32f8b370b862cea150c16711d9082e1058a0121f247345fd919c841743bc68c87f921222c0a0aac15520fa082c5e48bc110e621d45d48245942a2d62105c15520fa218c5f6907482ab196c105824517762f245958bc717821e1c67b8a1514022ea468c815516fe0a8437882b7179e16d42d886890d0e2bd45b68e8f10062ecc8488b1105ca0baa15bc2a116fe2f245e0865b177633dc5008d19123e285459582b705990bae2e9804906ba40f4123845703da1b92166c6f117822db438187c516210a865bf8bc91782196c5dd8cf71402346450a8ba916560a842cd8bcf0b6a16c43438af516da200c0158bb3212233b48888b1085432f245e0865b177633dc5028d59140635d45008d19123e28543c38b2b05422db415bc3ad056e2ecc84885c716210ade595865b0e16200c54b8b8f244e160c802845715ea1bbc1a991f30fc20852150cba9178214fc69287c90c3606a63a683ad109d05565e48bc10cb62eec67b8a01123e2f1c50a8ba907e6157c31e82eb0b360a8415b86f10b362f245e0865b177633dc5028d59140635d44ff89bd140224cc5d4878715a2292c2fb8b6d0dea14fc5d986990d3a05541c887cd10062a5c5c785f3244e03e422e841b03520b3415189071816137c39b445d82de0f5c070868d063e14a40f686ee88372db4548865b171e17cc07c85d50a0611743468519095e3bba150c59b0abe2f2467b8a051ab2280c6ba8a01123e1e1c5688a4b0bee0a8429f8b6d056f17142ef82b7171d0bae31e91431e1242e485190c902b623b2150c6ad0d310916122841b048a082c2bf8bc2848b082c32d82a10cfa091450a90cc848b09145e58bbd19ee280448f82ea85430a8410587f90c621bc43808b030f8b0d4474146318542082c3fc8b830cb62dec67b8a051ab2280c6ba8a0119520fc455a8a2f16ee17dc3e28b5f0c6220645e786890d0e200c935802b16f222fc0f68e6305ca25d2318cb1d065a0cdc32c8b028543196c3188bcb177a2cb45d58cf71402280c5028ca91aea356415086f30e021bfc5da8b1316de26762288d6c85432f2c3c38a4f15aa157c2fb87c516de114485b8af70b7e0a823e2c5bb0a7e34e4356c7c90d3a05541c84631841615fe31e83ad2276213c75190a311da1b1c185813d23b10e463a887530c610ade67e8af485430ce440c4245912e18dc4ce420b8cb6082c015824517762f245958bc717822ecc1508a01123e34648488b11056e1bd45b686a30cfa19fc7938b8f16fe401457a85e5009240dc356924c856f196c5e482a1140234644998bbb17662d64684802b08921a8c33e863722be2e3c7938e2108ce306c15b8b42848b0914105802b07222f2c5de8b2d16b62ed466283c506661bcc5008449124a24cc2cd90cd1c5a15fc5c8867d175634845f7439187221bcc37f8b670f8a3c9c87747c59152238487743918cb61a8c33e87f9072247341508a01140624cc68c8d751e82476c5178b4b163a2de45b983c5066646347108e0e87232edc5c98b8318fa28b47938b708417082c5e082459786476c20d420b8cb6082c5e58bc7165a2d6c8fb8a01123e32a4122867d0ff22e04175cf431e8909161998bcb078a2ef43c38eb703da200c5d5833317962a5c5c88ccd244e0bac8c488188417196c8ed8ebf0722082c5488ad116fe2eec5e48b2b1a122d643c381bf140227fc5018a071266247c4de8d75118a493445486910cfa2e3c8028af5220e3adc18c80e123d22c4416d8fc1224a46cc3e285050e65082e1c886f123b6196c38086ff0d4619f433f86810ff2204c5c18b4b163a2dcc68a8ae724d62c0c5af820b009207a41ab82448d4722a492643918cb60e445dd8bc9165634245ac8b430f0e06fc5008a03140e24cc48f8d75118a493445486a30d2219f45c7898915ea441c650831901c247b42c18fb916da47cc5888cfb1f7e3eb28f9c3570cb147b657a8ad1152247a458882db1f821f3c28391b2a3d31c34627510796b22cac196832f162240d63868e828723476c32d924d11521a8c33e867f0d0243e40df8a01140624cc6548d75220e1fe45a58b1d16e649ac59a833324fa20642d58b5f0e1647cc38587871bbe33ec165839103d240d275fcebf11521a8c60d51db91c218f445486a9210e42e4616c45321462fe409e8c2c94d70cc457a47678ece29ac3f6513f802644fa8e7c70d1b093bae0b8814d1dd546fe0f38c32a36b1d543ab88ce9333004c0078011133146ce16d81f51dd610128ccc7190aa9462622b86f10ddd05068d48140a0032d4c5b39001161516e62dc8ae70b662bb28b8c1a705961012276c4ed174545765e191558de61b7a8a5c1cd04392b0e7e08ac285b30b643a987ca8b0f00dc019858714f144963e787cd0de21c0c3a686c916da1b2c22781eb224944f63a982d70f9544965158eaea2472e8c3798ba69f9b30cc0f3806e8ccf199c7e64bdb86662f6a6a1c333103227a44f08c1f180246346a1511f8716302a071c03301c544663b48d0f17f21b3a87dcadd2516) (ReplayFast.packedGroup 6 0x1a942cd80130022003c0138623024303240904a9b953644fc00780110026166c34587ff20de00fc01385ad0b5249d44d68f6895372a6c93a868b00260044007802710021ff43ff8fe9013241dc83784610b4a16b47b4862b131a025c43a83c51b612a6e34586310d4929a6499895108091a96345859b0022004c007803f004e188c01e89f70d4a41bc2ce859f0b463da493a862b135a006c5348123033206ec4008f070ffa025c7f48187190a0b6c55f9077065e19bc43a83c5046e39ac2024a698022003c009868b13ee1a9483785a30e2129963378d1e935b1c8c7bd471186b618aa352c7ff0d151a862a68a688d173a3c008800f00261a2c00d89ad0b361a8454d8803100e196c04c8fe920ee1e2c3fb87f92052277c4fb8a0106fa346493a8d270b82256c818862a8d433a3c008800f002641bc7148a650b4216bc4fb862b1ad242f2345ce8f0022004c0078be31d1e166c34588030e211a2e3508e8f0b36004c008800f00561a94532868b15351a96352862b0b821c6493a46a58d4a35a632390b48d4b166c81c46a19d1e166c0088013001e009c311914b24ea38a42db85bb0b822a6c40189f71ed218ac40386a120721a946b446a18ade15cc84386a51b061a84091925705da0bbc699514b9d1e166c0088013001e00fc013914a935b166c0088013001e00fc01386f1135a02648ed8e8f0df21bcc8d951db935a02640088013001e009c8ed801b0dee256c4008f18a3b7476c93a859b0022004c007803f0de2009c25585531ed212a44d6862308a2061c4fb868b0b3a166483751db935a02640098011001e1bf44ad87ff20de16942d68f69059218aa4d6c0110026003c8ed87fd1359476e0078011002600fc2cd86f1100641bc0138e290b4212a422889f6a36744fc93a914b895212ac228855313ee16cc7b447118022004c007803f004e38a453285530e2212aa896c89d0ab30d54417437d98923714041807f010211448d9906f00363da48ed837d00d601b43be8a2d1aee1c8438e8099005632147478abf0daa3f2c442865d012e0cf48a58a011aa90df68ed808300fe020422891b320de006c7b4803f0072009c0458559225a129c2cd85dd0bbe1bc438587211d1e18ac04c802b190a22141a08abf09a620644f489e1183e22f484b802918b6119c06a80d914ae30244cc87690d9e0df492f51db88a236a43bf849ea3673c3c2e2864f225931262eb8c48a29732a43fc89f7123e01fc04180810b4e3b5440c87f724ea1bcc4ef8dc5227d43ee009800f002227bc55f8623007a00b442c83b90f060cac40280990f1644fc3b087431f52134c367806b02920bf41c0503780d2098c6d34c0d8eda30326b0ccc312b12aae3fb8e8e8fd3015c403906e8c0f3a3c04b833320ee0f147b4887711c218f44548773109e0e2420081a7212618aa25dc56f0c0e10ea16fce17175612ec6b040498bc2012416f83630382021c04290370fd22aac124d14b04913fd65c88e171fe943d63fc8bd90ee637ea791c7531e45426e84d8572a0e71fec5cf4e9d83d21b1c02584ac9cc3032c8014e4589f60c2c8d4856d0ca504663ff88011cc206ec87a898d010e0462511d0731c8a288c2d18b0316f23a745be4a2395de288c56e5073960a2e2474e8b8c9c8b345487d8aef14473a7457946bd965e2e4c5c18af916ba2d1c2d1928a837b40dc0438e450d6a1af40b281bc8a571ffc3fe85e30e3a154c44c8a23130e02241aa8f6b20e614ac255519d913a178c944518f80c605ac36784fb086e289e513806ea3131994597516597b645862dd8818a2bf1e2c37a8f24a27715bc423884b09fa31d288fc66f1acd44465fc9242a20f064c0914f259e4a314287cc4fb0ca926862ec89a0a1df09441b650c9871a447a85ccbcb0cbe2e7a7facff515ed42de5a88b2315da337c59d4ff596b63fd45965075970e2e4430f8b849feb2f2c8758ff4a00b45844604ff5a2c208da6b0caf716b62cb45c08bcb173e069c2da865f1ac211fa7dfd28b163a069c9458b2f164221dc551861d1ac13bf677e84909d670e141bf818d1fe9340e7598d0323cd3ee653b8b849f4b2ba45c38d2b16993e8604482f29edf0e3c41e4f4b82664592746cbcb141e21622a3c67f0a8e1ad24fcc9f9132e0c3c64b88590c3e180409387f70ff62d645a58e8d1e960e24702883d08a61d343644f4b861e325c42e8f1d87720e026decdbd23ce216a769d1eb00dd3afe06d85a900512ebe2f08bae99e3247c6784e2183d601ba707d28b165d37163b98d7288bf116c22f8bf68c4318847d24a83a22a424c5414d539ede2dfa6a7cba71746353c5d644bb89762e7c5d5861d17010e964248847074a368a676cf892072018c80f4cc59f1603244218ef5183711342bb482787fe1004167882697df11cc22284a6945b01bc4768dc4943f0fa45e08a1f175125d627f8652915b2f045d98c0917750876162821c8e6f0b3c1de8f1c8e531c2c36446e588a229ca2e3d1cb0c62171c356c3551c7518c638e85d38bba34822e3c80109be013c2bfc0cb06b61784769812489bf1ff43ff91e288bb2234004441b8d222e4c7248fa086bb0eb44488848861b223c42488470c963bd2175c72924cd06265978b5d15f20cc40d380db0d22463c5e2916305d60d745a38cdf031224cc05889512032100458a838906b207a4186435da31e)) (q (ReplayFast.packedGroup 6 0x34c440c46238026003c008872713de009c2ac809720ee0f044ac880720de022c74782f7190a0cf437d868b10e220644f088fd0f2a215c4cc90fb0026003c00880270772156404b9077078225643ca89990f061e2c89f899f216601ac6c840278026003c008872713de022c74782f7190a156404b833d0df61a2c83b88711032278447e86d3007e009c49287e9227e3da43b1906f005a252c015862b08c2188a315c6d30116003c00880131d1e0bdc6428559012e0cf437d868b20ee21c440c89e111fa249439389ef0fd21d8c837802d129600ac7b4913f007e009c3158623a4ea188c5f1462ba0ee022c74782f7190a156404b833d0df61a2c438881913c223f442d87a11946004c008800f005e00e442e89250e4e27bc3f4876320de19e4016894b1ed227a44b5817f0c561fe47a189f68ec7004c00780110e4e201c4f7417f808605fa393c08b1d1e0bdc6428559012e0cf437d868b20ee21c440c89e1180207e46504713866e3992311c5d71ef50fb63c2834a869f07e44f48c1f0df61b7a17bd07701163a3c85a86230026004401e800f07da27bc63d8011001e004c1a7801b07da27bc17b89e111fa022c7478559012e21c44028cb50131138e1e08d60869f0d3c6318f6887db0d3c7b4855907da02642718c63227d138e04b83c501163a3c199868b12490fb62ac830f07de025c1e282f713c223f41a78f6907da1c3427146638ede47d2271c08b1d1e025c43880110026003c01f803d0dde1e0c3db88031ad61c9c83789590cb619bc70089f112950fb617b89e111fa022c7478559012e21c40088013001e00fc01e8713136a1bba17bc08b1d1e156404b88710d16004c008800f0fee277c17b83331032138c37881e91a1e1eec77987b685ef0044009800f01163a3c2ac809710e21a2c3fb89df069e3da401389ef068a0fb440288070132330c837801b05ee00ac3908abf223e49d2271c0110026003c0458e8f0d161fdc4ef803f007a138a1a7c08b1d1e156404b88710d160044009800f007e00f44d68783069e1fdc4ef895b0666138e3fc881913ee1bc4377837d01321be493a434f93c223f40458e8f0ab2025c43887631aaa26b433189eb1ab222f4348868b002600440078039005e188c01e823710ba27bc1dc83c9078e0cac4038805069e41bc34680990c56257c50e878b034e266446b84e30d3a38044be85430f2e3b5455f47638ab226b433189e111fa1e0c0458e8f012e21c40098011001e009c01e86650cbe215c837894b0fd2200c0158fe907de0264633878b133244fc3b187430e8a132461b826d013a0a2c12149ad81163a3c85a85590c0e022c747809710e21a2c0098011001e009c01e87271402281c65488c512b60ccc1e287f9103227dc37881e919b2090c8b8862a92b715640098011001e27bc1a283ed07464902393c08b1d1e025c43888588c0f022c747809710e2004c008800f0cb6199432f906f1296201c4018fe907de02640e089df0c0e35ac633895918062662303c08b1d1e1a440098011001e281c46287f90c0e27da388c771109d1b564428cd08d5f368c42846a585e21c9c6e4466383822aba2acc0130022003c0e086d513bd0706555808b8022003c00981c10036022c83b886713be21d436a8096828f237c2c2408ba0ee022c04b88011fd20f14008800f0026070400d8559190a0cbc0a34559811607040098011001e009c1ac871f05ed051e3fe8147013112760fc8eb685931abc371408b893a022c7b4889d05921562255c9ab0cde39b2164c7fd05921c7493a42c9813241dc0458f690ffe41bc008800f0026070400d868b0592447c888894a859302643ff906f0022003c00981c100361a2c164449da0ee1ff43ff906f0022004c007808b1ed217642f192750382006c34580990593061c88f8abe8117004400780130382006c83b87fd01321e2c3ff869120ee003c008801303820b2493a87fd013241bc332868b007e009c04588590de2280481e891f0bd220043158cfd1fd1022e3ff906f20ee199442c8a011a321ffc837918d0cca004400780130d1600e404588591d82280448f85850dbe309440089ee85931ffc8378011001e004c0e0801b0ffa026437a90770f1647c20e0c7ff0026004400782c9038249d43918027007e177435242c990023fa483780110026003c01f8027038249d438889ad012e3da44fb849d0bd20b24315449d8022004c00789f7007e009c0e092750e223da439189ad012e20047f4868b09561ff42988187157e41dc30e88770cc611fa164ca9320ed07064d68801002600440078027093a1ffc63b862b0bc2336c4ad82c90381336e24e8c770c561784007801100261ffc83787fd013211844008fe9135a025c8d8895917d2114c8cf4c778ffa02643ff906f10023fa463b8a43190931de3929077093a26b404b88011fd240147b48a9b913217641ac882e83830d8c0e0449d8022004c00789f7090a26b438b9267093a1c5c44687730d92115427a806d21c126b638b8a9b135a49d254dc0130022003c1aa889b105e1b5455785dd22ad26b601e80130022003c01389ad0ffe41bc1aa889b105e1ff404c9077190a20047f4868b0dfa118466d89b911be412c4a581870bc2176431592391ed126b63928c768e23178c4d646a588a212a2345c68b0d4a2a6c388420d8c8e0832352ca9b0c56) (ReplayFast.packedGroup 6 0x20047318b1d066a1ffc4d8cb1d15ce2dcc4d88d0d1d7d22361ad904486930d24347c7611ccd0d2614c8b7d06922cd4347830486932ddc63b8dc7233e3d5c8a98b4b15ce4954196834906b20e0458e8b03077240644a889330632304c4468dda8d1f0d241aa868e85eb108c21482b905e91a3e5c08b4b071e2c7491f8b7d06b20d6c581868f1c9e22364018b788533223463b87691882211c0b5806f0532463c780488d911a2e0c5be89e70ed222445a58b8310c6005459a8d6b13fe243463b8eaf0c360054642871d1a1e230c92f8b75095e2a4c2ff4c858ffa321265acd491ad532164468b5f16fa2e0c431818716f22dd43c586f5110637324d7c9af13ed31ee38e8a2c98ef1dac63b844f0e3a1b2263bc76b1b3630de3fe8c21809e2d7c581818716ea2de43ff880117062dcc58e8e6308c219bc5218d1115ce26e44dd835b11be24e4825858b240a166c06781230376323c5a54c198cbe17fc80988589107314468d8fb085cb220c2d482e48143043408780a10041300e3d387a9001d0f0e1e18a1517590f0e1d691ad174219742bc855f112231045df8c0316e231043fe8849176e1dcc1e14c03a35a2e8432e859d11220bac4008b150ffa2cbc6948bb7178a42444dc88df24fe0d849474027810e009a5f1c7450e9613cc2694b3f89f615ca55fc3e51ff11af6063816b0ae104862f0835b024106265c980150d221af40c48e488837106c30e8ba09527223c5498b76955f0e141bf818d07dd2aae3c58fb093af275c34c4a938cbe2e0a4fbc88b0a7e004a4f8c861188247324f7c63f030d0e661c0839913bf057c03749b78bb2256c2b88c6d136b030403f49ad9d1a2ed24ccc26b070926165918c61167525e644f916a92c33f9c5c78af50b5a2db24acc95915ea215c2cd908916da200c7ac495b9b0641a24acc8570b3642244018fe692971b2c36481eb128f114c0374913819619242b8485790063c522dcc5b923a920ae5b6859f0b62244c5c7482987be0dfa3d8c7af0f62003a3f4c3df001d1ede1d580c5214d1eb65e48b8f09562e723d5c70d0f891d8e04184fd1ad902063c38bc080ff01fc040408386a238ec8208ed28103020c040800e8e4f2f2457a8b9d16562d0c5c7866f1bb23182345c1370c2d198e06585748ca70214136824987360f7c21242478e4a1784400804d0492091a315c7ad0f56003a311c66f173d17ee59e8b53164a337c577428b85160bd20b9ca29140a356433789ff121a39344de890b0f0e0f3c1ba81730bf61ce20b9c1730ea61cd2303cd1d005915662eb88fe89c7245c4b944839e763db2236c0db182a34344d5443f8ee6065a10ac1cd04290df606485db1e6d0d2e0168c4713550bde337894700590af673d8c210e250ace76d916683832164159885c834b169c34d41498e4231fa04cc66f2429019e1d288ed0c9a0e9c425403d8cde437201cd24b16f900be2368bc4804f02241f7401580ce1b4c0178039002e005400d888d1122223c01383a321da026402587ff007a42841c081411dca1da4400881b103a0fbc3648087090630d201ec01b074600e4055803c82830e8c1c2827500d20502033c7ff00cd050603682910ca63f2a033c0670ffa2e22033c01b11220264033812f8ffa2d4a04cc03900360e8c0618d35060e07ac4158da90ae1019e1d180270036223c01c802f1c9204bc04f888d10c60d9c033830724aa0e041dc8098825f1ff45db402f8072005c00a801b11221ee40178c1912f2261415e8ea2813320048628099172a2bb45918dd90059026604c8aeb16ea2a4c5904099805a28044ff8a05123e24346ac85830b0a02646ed8b79019b201458e4099834a187455b8b3f0c0217fc34d8507025e10c40d3890115e625847de843e80cf207c00d4039819a00e47e5877f0ed20e8c04c801b004e495413a881f00cd03361d1803d0035026601c8fcb00360e8c476877d01960e444db882b0d8e15da04bc4fd0add022e40e9142807f15bc2b884fd0f6900e600d8027074620fc0178d89007236a41468fae80730504146803902d200f640f830680730334037830709f620a4364402f8c7a1ee2013c3a306b63e2418283070f72031405d8027051a01bc017884909fe212a017c3a306b60c1c0628f890f7202ec0138305039e0a344488801007202141378771005e01bc043888d098e35e43a14039829242841f78380805f020c040807f0115009e1d190152055006e1d1884910963104476877f02be46a40f182748027069c2de869e801f41dc0458e8f001e21c4009400f81163a3c85a800f0027156404b400f8036026417b8c8501163a3c0088013001e0fcc19e803913c223f4013803d0ed200bc3c1880510061d141f7906f005a252c88c8663186e0272017c01b0132022c74782f7190a0cf401c89e111fa004c008800f005d00f6007803d0022004c00d809901163a3c17b8c85067a00e44f088fd007e266401787830f0e1bbc383913e80730bdc642808b1d1e1a2c0098011001e25cc93a87f906fa27da017c85b004f0f1440289ee80370bdc642808b1d1e1a2c0098011001e00e401786fb20ee156404b833d10e220644f48d75183e1c9c4f7802707920f1c403906f0c4618ac30386771ed2334c4c081c113be138c00d84750696139462885408c57188c0458e8f05ee32142ac8097067a1bec345907710e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f5c1ab8ae718ce0f1475b8a0108921fcc49984310a1a0c647ee80d31839082e0668b4b017e2de414c8dfb13ce36143648b030df612a45c1852b16ee082c59a83a31f96186c51584fb16ea01bc32f816902be16541838c8915ce0ee41a38c731a3a1742105c2991bf602fc5bc8b4b1b0a2c0c4f3852b17060cf437d86cb03c61b241b383c10416230c0db925f1e561114269852701122862105cb4b05322e0c43880bf1bf6082c8d58eaf1402113c6548435103114ae4498da321c221442a88ef489530a646c28b030d9237ec4f380cd17062d2c14c8dfb101600244548da31f96181a23cc0bb068e0c1a239ce45109d0fc60948c0500c212dc4e5875f0fe5082e5bb80bf16f22dec3ca8b4b053221c46fd87f7101628bc55a8a750c3628ac5ba865f10b227fc485890d137a17fc30084b1024e050459a83c11c9a27d41b6873507120e2c42480611152272c3de875e83f71cd43a981fa819b0a644058dfb017e2de40668cc716fa0eb44248b830f16218c5ec884f142a2ddc4f38d850d9228ac58184fb16ea402432f8ae70b7240a41a087be819b0a646fd8a15053237ec405877f0efa40245738769017e2de43b9803916fa2dec87a88ed0e9a2ddc2dc8885019a07a43638b03068220644f489e1187e012c69d84571aea1f2429884a721c903365be888516f60eb4886916f060a46a458e815b06a2082c5268064817f0a644058dfb0fee14ac5be87b316ee22141f88b4b075a03343a687690f561df4476877f16f62c0c380855d13d227846ba88fd2012012c524885708e602fc03f81e30fc244348b791a902b6212c2088b83191247747f740bf96fa2ddc442874d0ed22dec3d58b030e021df4476877f0aba27a46ba880b10ae012c4f088bd240602fc36390e9095211e45ba921d027605543094473888a11cc254c4a9100617ba42bc85716ed29263d58b030ed22dec3a6870b10af2d7c7438b828abb2c0c8048856819b033414c855d0e522d7c6fd83f116960eb42958b7d0f662ddc4f58d59109e186c90e8b831a72197c5ba4a1b8cbe33da066c2990a562df43d98b77110a473c58187010aba1ca421a8819066e03322aec52b16fa0a646fd83f116961ecc2ae48579016215c6718ae68abb473c5818701075a2ddc442880b1092213c27d8b830aba1c2c4f3806f145605a40af8b7521d2197c58e900914360cdc42b8411103232244f090d71669157630d870116ee22142ae8435100a2c7419b881913d63564524880316e50fc61f88b828d2f02fc18543f187e614ac5be82990f662ddc442880b1bf622a400d924d166a2dd41e08c6b1402280c5038ca91aea23141f8869716061c345494697910a1c0419e82db08ea206434b8404859b006c3b48d3f188200240b582cc87e349343c183f10ed21d0c69f8c4109e239c23d9c52b16fa0a646fd87b30e1a2c0c63b838907460eb41da8b351696221c5c183c1211a253c4a6890b11fa0db46b5824b0f06369c1f84c7785321ecc3868b030e161bc42958b7d1bf628545a5833d110e2e0c4d8884f0c6e368c3268b7503d61b3c61a8017235e200c58e8b73078a45d461bc7bf00593086424884b0efe368a3d9c7b316062a4e14c8dfb239e1eac5a5877d03d240ec58e83330a562df4443876916f62e0c1e28fef140224cc7168c4f1006376a532c0bf00fd1ece14c8dfb13ce368c3d98a151695279e3bf92788f6714ac3d98b8313630a646fd876916f61d345be88870e020fc467d89d313a226f447e87351ad6216c125913116691ece29582991bf61b247e58b830c0f2cd442783c116fa0a644438dfb07123bd484684ef129e253448588fd06da35ac12587830e8e0fc2295c2991bf61c1c3b9843f1c6a14ac4498da310a20eb477a85e9993a4382295c29910161c1c6fd87730d96078c21f8b030d9238d45bb852b16960cf4401880517062dcc5e787b3163a19945008933123e32a47168ca10b0617a406781ed08ae2d7c3778445145a18ac7a5807e88f3115c23c909716e517a6444870522c914ae14c8cc71bf50a665bf87fd16fe17a45c1829916f214ac5bd91cb16062df43038b7710e61bdc0c38b750cbe22fc4008e628c0f2de48e58b030a562df437b82990072061c5ba8b83142a22745c083550ffe219c4c38b7311062d7a2f4cb7f0a562df48e58b0316f20a645bd8b4b0bd22c7484889bb127217445c145e990022dfa295d1cb030e2dd45bc829916f614ac431889b11322e0c5a58b770cbe374c5008933100217465818b1d1cc6323a295d1cb16f20a642958801163a398c2e88b810e2e20bc1968355170648cc5a583c510d63ada2e8c52b1002472c2e883551fc630822e8cb4b23962c0c58e832f16f2398c3ff8b73030e2dd414c8015166a47e4653893314022e0c919866f10c114ae3ff829916f6061c5ba859b16e6472c5818b790a562d7c37e8461007a2e0a295d1cb030e2dd45bc85e30bd217445bb880115ce26c458143499a9233da14cc29918ee0d248208b4b1c0a2cd45c091cb16061ffc3fe88011706340c5b9818716f22c744358b750c0e335a1a4d0ed06922a4c4f3871d0bc62e0c4008b1d225a3e745a587b916ea1ffc3fe852b16e62de45be8e6314c92a4e63b835b111a388418249e7a1da30da4d8ce63163a0cd44d84349869207a463b81eb00de22345738b0316ee1ee45ba87fd16f2) (q (ReplayFast.packedGroup 6 0x223463d42ab88c200f2105ca7b144507be43a8d6a837b223c1868c21076a23b2004c0390ff61fe40048bc1178600545a081bd174e2cc44478b9b059a2f143ff8b8d0cde07bc91d880115e62ca42d1928b142a2d5a0f7cb8d0de21c2438e8f7321bd06f601c80090ff22f040de87b91736197c5e241bd807200243fc8bc10ffa002401c87f917821fec5e181bd15e616d45e280151682061c5cd861d041607bc48f83ad1122280440089f1079e2ca2105c6910ffe200452941efa34a2d5c6808ef8837b002401c87fb17861fe45e08015168206f4431889116ae2f1477c8a01126620043fe91cb204d06f601c80090ff22f041ad86910ff62f0c16687ff251e382c3fe91cb21be49cc5d8400980721fec3fc8009178e1ff438b81ef041622643ff89870aa6178c91d83551ed606f2105c1ef00721fec3fc8bc70ffa061c5cf8bb5175645dc8a7820b0ffe4a048e58b9115ee2c4c06d8ebf066a07e4543423581b62a1c75f420b80721fec5ad9177229e2eac0f787f9178e1ff40c38b9f176a1c5c8a882df08fe28048e589331e56467c87841ef80721fec3fc8bc70ffa2ed45b781ef10c6226444d8bab1002454401c87fb16b61fe45e3914f078a1ffc4c18b9083df00e43fd8b6f0ff22f1c3fe8bb5030e1c5c400914f02f22bdc0268f191626290c3ff8b9082f31ffc91d8b91239639249308461162649ec4c740cd980a232c0f781ca80131dcc00480ad8e2e117436440098ee600e43fc8009015a23645d940ad8da600e43fc80cd03c607a45888009015a331c63181d50ee61b2401580390ff22d645e4921707e102b666380390ff2318c5d482cd1dee218c383802b0e322a2c5e48bb3173a354c5b684af015a197c2d885ff132e247c8258eca801303340f581e900721fe43628009176605e43d2823482f300e43fc8773198e07ac3628bc903d22c445ac8c6317760b744028b2b1a1205e45158eaf09ea200c777860f0c562a5c1054179865e00e43fc8ba91522292c5688b9d1aa6197c23f8a0113fe24cc4868f9319420c642ff860103ea05e405284b7096a2fda004c0390ff21dcc66380cd03d62f24004886303d22c445ac8c631752078c0ea86d3015a0aac1f88a2b100e3f2c03d43f180721fe45dd879517522a445258ad10ff62e746a9865f1ba627fc485890d0bfe180425884b7096a049c0a08b43078227d4096812b06da295c1c581cb07e10b762779173086e0b7426b42ab8d8a07ac0f48773046a1e9c15588c31f52497a155c3a31f9636b41c084fb13bd08d666387731c0e2fc43a18eaf186a28ac7d480890a92082e17987ee815b1b4c5e48b59165634240fc832f19423adc499879514022eec23f8b9d245602b2066c0cd0ee61c6436540cd8ee603348b986cb00721fe43b980cd08ba00245e488631b722ecc6638b5918c62ea45488a4b15a200ac5458b9d1aa611cc5dd865f07120e8c6e98b4313fe0f0473940cd8ee61b3a05fc3bb19ae46c449889351266242c60f893f06da1e64330825308bd00e605f8299101637ec01c86f100562dd40668b771706197c437820b07460eb459a8b4b1df22804654823516fa1c6c38c8b03086a414211ac0bf0532202c01c802b16ea37ec10583a3166a2e0c1d68b4b07820e240668b770cbe21bc77c89ff12160dbc096812b06da281c4628a011a321bc45bc8a2f156a29d43c5908d0dba1b7c58182ab03921c8422f8b5e841703345bb8299170621bc05f880b007200ac5ba865f0de22de46fd823516fa1e2c42c8a0113fe346448686df041622a42ae8b351b2a398c4a081272402174630d86008abb0a644058235019a37ec01c820b11520fcc05f8b790de22e0c5be878b16ee21bc0158b750cbe21645008d190dbe1b745028d5913fe26f4486890b0fee28bc55a8a751c9a15745bd8ee50c3618042ff8d39025604b4286843116be295c3908b028abb1e2c80384a90aba10266058ee111a625141ca836f025610222aec4b508ca1ce430281c9180912a63a9824f0e69102646588d31caa235c4a28251072a0db20fdd0070dba18042ff89f5025604b428684b703f508d614c80cd0072202c38c843516be1c6c5818b77170621bc05f802b16ea37ec66390ad1696186c19e897313c6278448688fd18d63f5c59a420b9092212c47686c32351033605f8299101600e40158b750de22de46fd8a2f156a29d45c1820b019a0e241d183ad166a2d2c1e0887110b628044ff8a071a32242c46286df0dba0dbc1b6812d02560aac0e4845f16be1c8438c8b03211a2df2066cb8300720a646fd80cd06ce2d2c11a9185160610243b989b088130a646fd8849053200e46fd80cd06ce2d2c11a830b060a0d1c92a80bf16f22e0c4498b7d068e0cb419088070702383459a83c1124908d65c1829910e237ec05f8b7904161bc440581d503d21b0c0f586c51606368c19e8fcb10a23b9459a889316f60f046b58b7d0e5611245008a03124a0b6c22b80031aea166c3e782350a6201042524367912e0d0c18286c303d61aba066c2991bf602fc5bc820b17062854066420b97061e2c6318b7c819b2c745a583c5053221c45eb80390de202fc5bc8eb710b6398c50081e90e4232a4182881906ae102201cc0bf16f20a646fd8a2f156a03345a5820b0e9a1da43b9877d21ea2dec01c8b7d1dea221c5c189b1160607a481d8f5b163a) (ReplayFast.packedGroup 6 0x33206ec00900721fe40178bc901d22eec3c381ef13fe26f42548a031aea242c16d83c110ea12c425a84b70d222a445258ad104a61cbc60287cb0f9a0dbc381838d1e61005e01780390ff206dc5ce80dd01d22eec25884b7219a005c6d1800917921e1c5488a4b15a21b2c126829313fe242c4de84a903f6094c6028cef06dd0a4e3c381ef1fde2d64431884c849b2f241e083cf16b22cac1d6836683f700bc8668cef06d9037601780390ff203a45dd8009219a2f243c3874d11da1b1c06889ff03de0912068c14b005e00e43fc80e9177612c425a84b700122f243c38a9114962b4448689bd09521cd4465825304a222ac60288d70cea18042b180a701a2037457a8b2b018a461a0dbc02f219a005c6d1800900721fe45e480e917761e1c3488a4b15a2493450a886316b207bc4ff8a03137a35d425481b70e9a23b442086c70e66052c25781fb16220b6c67d91250e06082e26d85051e6107ee01c802f01d200243de87fb230a055430741b7801200e43fc802f219a2f240748bbb0f0e28545ac81ef140e23144ff890b1402000c1e0924d10c62fe400b8da30d222a445688eaf109e3614365844f09de0e2458881d516da20ac30a836f06da0b6c38186d7171e09442018d651dd5005e01c87f9005e43343bf89e7002e02a45ce4017805e43341d9877f002e213a0c4c72106ae409200bc61b00721fe401790cd13ce0ecc0f5806900da10f40048bc901d22eec3c38a1516b207bc50089ff1b3e24cc48689bd200e082c58880170e16462c17c830b08f2201c0588f150ac9005e01c87f9005e2c4430d90cd076607ac03682771522292c56880090f7a1154395801708560be44018b2b171e3e4c3378c050c0103a601c87f9005e43345e480090e5a1da416683b110c62d640748ee50c6e19346d1864b173a09dc0f589e71d4a1bc40c481fb168606dc588820b8e42115400b90c683f7471481b85271f5106de00482db00721fe40178a4b15a21fec1e081ef13fe280c4858d7519f61f3c272875d1392234c1c6812906dd06263c1878b14b62ecc385917281d300bc01c87f9219a0ec45ac82cd10c62f24004838907460ed45a183c101d22bd40c48b1105b60cec1ff894f129a242c47e836d1ad6092c3c18c0e831300e43fc802f219a0e8c5a183c107121da400481e9239e36147718bb30e42082a074c02f00721fe486683b116b22f241d18b4307820b3442183b50712218c3b4800901d206dc59581fb162207a41ab81891dc62ecc105d1730f161d240f7824b1d2d07ee1c482db1f5a408c4a6824b11fa303c3c18d6a836f00bc01c87f9036e06fe4028bb2836f00e43fc802f219a0e8c0048bc9059a218c1d88b59108603a45b68b43078236c42308eca81d30e8c5a183c11dea0ed41d983890ed21794516844f0a9a47cc3858ee30a022c445d981e305fa0c0c26382db1c9e1e2c03f8b2b03de03a4503811f118a06642014179909625d4424413186de0db476181311202240c459824d117105ce06d833519fa343472f402f80121ef401c87fb005e05cc8e58b1302f20d6c94787ff0ffa49bc4318b91176a061c8a88a0f0dee2e7c5d28fb082f31ffc01780390ff62bdc5c8817900721fec0178b5b0b4620048a791511a2a19bc3dc8b9e82f300bc01c87fb15ee05cc1aa8179113a261a0bcc02f22a200e43fd8b910b4600243de90d30ffa20045da8187229e283c5cf80db095505ce3fe80390ff600bc3ff8b9102e62dbc5da8187036e20048a7817915ee01345218f19162506de01c87fb030e2e7c5da859f0012218c88f915082e700e43fd802f0e122ed43788b6f00121ef43ff8b910b3e11840b9898f183e283c628417380721fec0c38b9f1be64542017c7ff005d04be34d89a7134a346448689bd1c9a07ea02dc7bd0a1606fa017c80100b604bc0db802e825f0d6c1d68307018a23b41ae402f80b605cc01781bd00121ef48b18b4d16a204bc5a441738e3a05ca097c0390b3a19940048d67025d06de01780151a0606f400487bd22c600e43fe8187224239245008a051266247c6ac81b70e3a1c7c7058f8321c645fc0cd8d250c3a2c1c66b8b96836f06f401780090f7a458c00a8d032242280c6ba8a011a32247c49981871c92016c1058173036e438c8e691cb00121ef46a2819b200239a43e9420b9c1605ce4f38c7b076a223202dc7fd005e0b740048015037a431402d81730cca1ef48b18d0300ae280448f8a410526061c7df8adf2396082a0b9cd030f7a458c85b893314021ff4890405b85ba06f4862802f002a00243de8891235a0b34724805b05f62bb45918b3b079e315467e405b9c920fcc86280090f7a00e43fd87f910e606fc50089ff140a247c485890d137a35642c38d57148214f4728805b14ee18747268ab70a6e1ff48e68173164e12a4204417390e633f48cb89f502e50b7601781bd002a002401c87fb14f22ae45198b87166e2c7c43982dd07e622448d682cd1e6639245c5861d19ee1e1c16fc9ff121624344de8e4d0bfe12a480384b508110b7600a8b37005e0f3c00481bd170e21cc86287bd00721ff40c391211c922e14502861d1ab23e92017cb930ffa00ba0c4c1e9239e23b44208512805f06f400487bd007220040c482cd002a0f0c8e5802e8313061c00a87bd10c622445d690d5176e106c0c48b710e3a0bac78d89e70712))) (q (ReplayFast.packedGroup 6 0xcb41a382db15ea16e40d3814d168604bc80c84070e6e0efc1c5838d1c7e0c4c34f843d135206dc6ba874d1fc21f42097c0390ff200bc00487bd219a005c02d80dd06160c141a3814d168616e457a80b10d46354c5ac8ba912a225546cf8d590aca27dc21e8b6d025e3a6c5d9412f805e037401c87f9219a06dc47686cd0de2052c3a68ee317762d6400b8ba900b60c141a38af5034e16e4004918516220b6c19687bd0d46354c5ce91b71522292c3c283ed025e446c4ea89db0cc20e2c68c8d59214a496a097c0090f0a00bc01c87f916b2005c5d48af5034e16e43de90cd0d46354c5ce91b71522292c568812e831323b40c4420b834e0cc44d741fb8176332202dc02f219a016c47681b7805e0024866801701ba06263de919b0d9d016e01790cd0012005c3de805b029b22a400d405b80721fe40178b43029a4334595801700121ef43518d53173a2d648db8ba91522292c5688bc9115211fc32f82cd13fe016c5dd890d137a2db43c389f50e42375c39a414d805e037486683b50d2e05341b28c30829b0ed4062830a81bb037401780390ff2078c0f58017175243340048bc910e605343c1878b0f0e2ecc5dd87690872497c3a28b9d1aa612bc136865f0bfe02244868fa9134a1ca46928b6c829b002401780390ff2005c5d48bc910e60374866814d17761da421c925f173a354c2578c18829b00bc01c87f9179203745a1814d00721fe40178bc9002e2ea45488a4b15a2433400487bd16b222a41e081ef249a27fc5ce8d53121624344de865f13ea1cd469b836c829b002401780390ff2005c5d4887301ba2d0c0f48b1103d643341f983ad01d22e74515884f0efa402457a814d2196201c4018b2b17660f3c19a849c829b00bc00b80390ff207ac86683ad01ba0fcc0748b9d1456213c3be90090b722bd4476814b0e9a00245d48873168607a45888a9114962b443fd8cf7140227fc5018a05123e242c4de8d751ab212a439987351d0e12bc1288b6d029a189c74988b912860e540c48ee108dd0626257802f002e16e436180390ff207ac8668a2b00121ef4281850d2426160c74e8171a38e2e3a0a6c69b1e721a62074c009005e00e43fc8017175221cc5a18a9114962b443fd861d0cbe0b7c42c40dd805e00e43fc81e303d6005c5d490cd00121ef400d83a301ba1da43be8f711776229c3da8127173a354c18388a91792104432f878710be180447189c281bb00bc866801b002e00243de88a900721fe4004802f219a005c00d81eb1f9628ac5ce861b10c60e8c0f48b1103c62ea45e4865f01ba322413a83b9082221741838a01140a05a468c8d5900de349427d84f116da1b243a1870b0de21e0c5d98d2712822caa06ec02f00721fe400b8ba9219a3f2c5158b9d0cbe186c00d88630012049c0af860100de243427889ff10b233dc066c7830e862eea00bc02f00721fe486680171686006c44b8b5910c60e8c0048bc901d22eec3c38a4b15a21fec0668fcb0c6e368c5ce827703d6279c367830b060a0cb40c48b1105b603744ff8a07137a2314803814d07fe3f041c9414d87460c2c1dc8d09191202ac17c40dd80721fe401790cd002e2d0c0668fcb0c6e2e7400d889710c603a45dd8bc900123fbc5148ecb1a11033601790cd00721fe400b8b430036218c1d18009179203a45dd87870e9a1df43bf80cd0d8e0c2c3da8c89070a0ee41258fef10aa1cd2066c02f219a00e43fc80171686006c476889710c603a45dd8bc9001203344e08a031fde0ee46848c89027a2e745148eca819b00bc86688ed029600e43fc80171686006c41f877f0efa1d3444b8b5910c60e8c0048bc901d22eec3c38a4b15a21fec42f87350772092c7f78c3d070a281c5ce92010f6a231480386cd060e07a41968b1105b60ffc13e8392802f005c00480390ff200bc8668bc901d22eec3c38691019a1b2436786f1049a07a40f58b111b460a4c4ff8a03140e242c4de8d75118a12a40688b5910ea33ec3a88cef00120b6c01c87f9005e292c568836f07fe100c19d814d02e22332068c3ad112e2142066c02f00721fe48668bc911da033406883b907820f3c5ac8b2b112e06e464640d180721fe401781e916224334476814b0efa3bd43a680d1001200e43fc802f179203a45dd87870d22292c5688fef0fe627fc501890b137a35d425480dd19f60b6c381820b0f99037601780390ff203a45dd90cd17922a445258ad10ff62d6444b8bed173a12d42588408819b00bc866874d002e002401c87f9179203a45dd87870d9a1bc412680cd1ada2c4406e8fef140635d467d824481bb00bc866877d1dea0342066c0390ff200bc866824d0efa3bd45d9802b173a0334068c8631841033601790cd11da1d3400480390ff22f240748bbb0f0e31743f980d113fd005e01c87f9005e433400b8bc90782091200bc017005e00e43fc81b7173a433421e8245001200e43fc802f179203a45dd87871522292c568887503de1fcc4ff87530ea224344de873904a2033430286030cea19cc31240cd805e00e43fc80e9177600245e48787137a1ce412882531522292c568812b02523014465843311ae118c2328b8f10062eca00bc02f00721fe40db8b9d001243345e480e917761e1c5488a4b15a212dc25a84b1002e07540f48b11142a2d641e081ef13fe242c4de84a901ba0db41ba814f0256) (q (ReplayFast.packedGroup 6 0xd3486780c71796283c25580c1019e177c08f45138a2627822aec769176a009c5e38eed0aba2e442cd91830b56158c5b7455d8ed22f1c2ae85db219d15963db8b128abb3bb43b48761178e01ec5cf855d219e158e063864908a215da2aed07d16de2e445e1911f179515264f088fd15562f2a29ecb9b173e219c5d04537973e2eac32e8b908a2723f4281d0b9135913b65cd8ba1172e2d8c8af8b8489bf2f0c5e58bb5173e2dbc57b8b9109af16b488f41fb83f62bca0a3c66f028d12a67d884611a9911e65048bca88bb2eac5ad81a715ed0c9690692090b0a1f0406d8ae4857319244db419f94f62b8c57f8335163102be0f181d2804f20043b580af1c0a3bb401383250701009e057819f0ed6381415c87ff1dda009c22e82690e7e0fbc0c88f4b00fe11e48a980cb001111e636386c3087612042e9800888bb1dac0578e051dda0e14192c15f1cc2002215cc26b03c637448938aae833f3bb40b4c6ad001102be77680af00c605a48d483070d8e20940cdca73001102be776876b015e3d6c3638663001104ee5e58b45165a2e44589817315ed039e21482b9084502be8e588010ffe3bb4196835b06aa209441180af12260022057c7690ec244bc6758d031fea2da48908a0112663f3c27685fb22be1fec0cd85d3232901ee77680af00f604ec07389ef01d6032c3638571104a0c2209dc7fd00f704ec40280af0276201c3b48eed0ec201ec5e18bcb176a030422e800880f702bc09d88070ec2003477687f700f504ee3b48761015e434c0068eed0e9a04ec0cf87f70649117622880ea864b2ecc5e08bc916862ea4595878b17f6280c6ba87fb16fe03ac2288c5f16d901ee5d9807b17822f245d48b8f01d611448af8b6c833f04ec3b48761015e434c00685f71dda052c3b58803064a1fdc5e08a911792292c5688b4317522cac8658b8f079e318450089ff140a247c4858d590ff62dfc07580cb08a21b1c5b6916f0a7e3c4c3168b590d3a0e3c0cf8130864b2f3c88a84511e1504ee3b48b2d00121da40068b45178e02bc5d58bcb0ec22f0c869876d1dda1d3476d80eb01961b1c228857116de2a0c61c86ff0a7e2d6c6da8333141e20645da89e111fa24ec072c803172103063c58bab17222dbc6898d80815f1db4006800908ba039422a80c1005634b4776876b01d6032c36380af00fe1f84185880902ba0c948998616815f032c09d8f5b015e0c9c404446f827601fa231c7e114ca0c1a072c76d1a5a1dac33e86130f6a0392102c1dd040903967c7800881830024060876d1a5a3bb48ff84630d160046072801088c71db469691ff1dda030467c873f0022084407586c703a503063b68d2d001a3bb4004913508ba01fc09d80c118a63e3c4028e27015d1176268844b0565115677687fd030e032c4d040e584ce28f2006ceed027a1db422a873f0c321db422a873d1dda04f43b58e052142363400780e5001a28fc2948d95158e29548d4821506aa1b0c377880888ab1904782400d801a1dac7768e051b2222040b483070642009a21bc56d18523b6a1c9c5df1a410ae615c906683f704840044185818e18fc2b841198ffe0d840dd898d220e0462090c5e1019215cc219880101ee0484064835b0bc233647c4839303ca01fc22386bd00dd04860f481fa81ef03241ad804f0afe03dc2298f890a9e0c2207bc12106b617846a08185175e423c07b44358192461a219c6310011106e4ff885c88131784045863d1e12031c38844039db615bc2b890a3089a1ed21f8c1872396013c26f857f0bc23d0c0648fa287db2e8c75d8bac87871c941af8a3511360bc42ee824701123112079c3590bc2032481c914501e60c221b3cbbf06ce2f121ccc62b0ddd0e565919189163d022e045800887270d645f5436796e2351c5db408b86ce23840458fc7103a3c22045c08b11c10d9e31e8367185a15ba1b3c81d11c21ee21aec69d1a7a33f2189cffd1b521dfc8064067911e019a161c2c304350c363c58aba85f7475c5da42f9a1061ae216fc65f1ba50b7625a8fd8859b11847c287c085272c1c3378b1484db157c004424d968e2be47078b5c848b0f3c60a41b7810e02143dd4189969e0f0459c414d815e01fa097c5dd001103a65c4866f172d02b63b980ac81bb1764004405b8cde4a2a01cc7191e5500be27f80630731005e32386d8801300bc86680dd00b60eb4885802f219a0374004877d0d9e00bc86680090efa04bc02d83ad01ba005c5fc8472801300bc866805b075a037400b916f060a0d4c92a80390312002201cc7691dc64464239400980b600e43fc802f01ba45bc86683ad060a0d4c92a8bbb00121d3447691a902990026097805b07e600e43fc802f219a00245e4878701d22e7488780a9243904be06e86cb00721fe4004802f219a005c5d480dd00b604bc68783ad0e9a1df4476877f221a1a5c366844500fe1f848b791a9201249540a68189949a006a0a6c009005e00e43fc8bbb00b62f243c38017175221cc59583f30f7a1fec5a180e9079e2e743f98155210904be6878bbb075a2db429f86cb0e9a1df4476877f221a2cac45a8b110e060c148b791a92012212c208925510c632245e48b430f0e36d202dc0dd005e005c866800900b60ed40c4405b80721fe4017805b002e00243de90cd0d46354c5ac91b701ba2ea45488a4b230a0c2c1828b110162) (ReplayFast.packedGroup 6 0x1ff44db90f693bf3b6c31f91be93b728c400749c98e3e00aa4e1c5c721ed27062b68567110126de31e800893631c1c01549af8286305a252c5c5211e3c3c2b98a73009601fc037847109491a2e3648cf50f0116c6385802a87a3032c476417788a211cc0abc575019623b463c885082a705ac0b3868b09a2053202fc705103227b446289e111fa27a464080431972054c02f805d07a2216c42e81770b623c844f48c8100861c1402e81d702ae2fd21e8c705103227a4640804307a60f041e88ee103ae055e48882af04660714011415382a6055c08749ad8c7a213a4cbc3c50059178e2f1912c931b356c848498795e62d5c5948cdf171913de687876924be1b247d4844f088a022404e84d2849b2be45c98b2f16ba2eb472482e5049a00545e544a589ee12924aac9551c2d25d6064888092ab02b48b14945975a2f148b18cd08b8f2c542198b7100121ff45db86fd100203dc57c87ff0b8d250e367844b00fd250605e85708fa720042198b7100121ff45db87ff162a1c0c2e380f715f1179e2ec8c0d0572256a2e3cb930b5a2e4c59780db08c2494a124c1b30491134e3a287490a4e134a1f2c7d30f9d0d9e470818685d70dfc1f383e5001d06f617581bd04da2e0c2e382eb0bb21ff440091cb12b6179c1d481eb245d0bae13682eb21a62f2c5d68b830c622efc3fe8bc50e9e0d9c4a042eb975a2e0c5e288b501161ff45db8943162a0bac3ff8b711726392437a923692872edc0458bad178a22d437b87ff17263924318923716e125063ff8b929243036406a8bf6920302248a4424d95f216a412648e38a521bba105c3bb0415234e0678127029922d645a87fd239923367a689aa916b2f143fe88b4917316b41a548b598fa2eda457cbb517861e145de48a7941e2ed2449cb29164e34ec592488d94ca0532440c30903d6320c18346718fee20fc5ad466d8cda19c446d485f88c216b471c43779b220ddc26487650c76185c2708144907f20fc239cda9076611ca41fc83f10af23b406583b5200520fe41f904d242120fe826857488e736a40f584730615194622586ce88e736a40f5865111da15b436743138626215c6d4863d107e07ac23986ce90af0c4c7e58773115121564019122909b23b4428484183ce090a3c7cf6701f51e363c7878c905706cc0074827867639f23f7ccfb0fa735247d847c19132176441747b9879237da158c6e105621b723dbc3471f111ece05492428d2f200434b872501ed1e6665489728ee31a0c342800e8ebb1a24343800e8e7b1fb429087ba8e6f0914397cd1d12751b966238a0a897b227c31584bd0dc91c4644f86830d0a1b96315800f05d21fb21f1c3e107c6003a36cc89f2082108c21081b905de01ba106c89304191b5e386802a8dab19d41e4885c8d5f1b2c4a581eb03c60ae234fc7fd0d3d19ae3358f968cef19dc648469f8012200434f46a38e3a31fa34fd1cb15fa2c5c59e87ff0c622cdc59980f714862b8234bc5e120b1198630f864d8cba342c76a464b911e191c2ec913a8c83497c90544098dea220a0c2c5e1030a022c20491431e121dc418180a91a1d155e07981868a3f155c043851f19c1109e0dd834d084d145e28b82a911ad18de1e48db68c4f1e4c1e3885a8c4b19ac005869a8c3b3bb44a546158b8a3482303c7631b09180e45988af11b642a487745ef9e6e191c0638c6d11da256c0f080bc8ba7176c2b88c6d01790d263a787870cbe0d2467445b5975614fc5e140bf8dfa02fa2d8c33b104d167633289f88aff222c5614049a5020122060c0c117950c962bc832486bb16a41ae430d90ea0c32105c88b041515968c991fc85cb401417242bd8df60af22aec87718d515262dd86d487d304fc4fe40c390160fa203fc0c300fd04e609c807e826704cc03f413f827e01fa05cc0b900fd02f605e807e817702ec03f4145828a01fa055c0ab00fd027e04f807e883b2c4c4908b6e85f32bdc5898cbb16dd047e00480418ed201045ad8761004e2f1c20e811f17862ed4379807b05f2166c2e485c315ee2eac19f851310310be608f8041004e01ec776876b0ed21d843a68a7308a22dbc5e3841d17862ed43798a0f11460be45d5850308cf352467442f98c923e3c0b082f88083047c77684670082170c4894041823e119c3b08769004e41f45e18bb51dda1dac3a68a0f17562f1c379854914e610f42288b6f0a7e33a42dd89d51b2632a424a88190aba010419681b51a8115265d58bc70de6166c2e485c50aba2dbc73789e888cf1da401390d0823f1da43b0802720fa1da45c88027023e01ec5cf876117862ed4776876b0a922e445e38af70b5e1bcc76790cf05c2119c5ad455d978e1bcc86782e108cf032c8d0411f8ed21d845e18027178e2ed4379807b173e3bb42ae90bf175614dc666857f0b3a06d4867811f10320cdc2b2411f97222ed456a8a4f13c222f45128c5b0052477c23380cf184a27ac6ac89e919021bcc06385df08a242747d5811f0aee2c4c020832d0c360d3c11987c30d3116762bf8769004e2f1c2ae8ccd00f614dc3b090bf17862ed43798eed16b60ccc40c89e1117a477c00485df0dc915fe3b48b2d0aba009c3b087690afe1d34776807b217e2eac5e18bc7176a1bcc5078503140600246ba80c7016630422bfc769004e2f1c2ae8ccd0ec242fc5c8807b173e2ed45e18eed036a)))) (q (q (ReplayFast.packedGroup 6 0x7e455290290dba15ec247c80715710f961f28c6315810f9656c807100e6014c03a805100aa030c2e6822b15a21bec43783e5190227a440c80090b3616ec2398ec487cb2b641158ad110de01c4039805300ea014402a80c30b9a1bec049808f04663ac40fc81d5154a0d9c55683e5147a0e8c4a68aa911fa0f042ae8c5d157a286456443e580e201cc029807500a2015406185cd0126023c1158ad10df608cc0fc8aa51d62075456c886f01220c14185834701622a742df8cbd10310d9e1d6910a845700241158ad5091e2b04325822b15aa123c560888f01860d9c55e807100e6014c03a805100aa17340568acd15b21e2c37b8093012a2ab451583e51289123e1158ad5015a2b342478ad88bc7201c552448f90e601c4039805300ea014402a80c30b9a08ac56a80ad159a1e2c37b8f4113aa34646938442845710cc3ff8ab904562b344fa807100e6014c03a805100aa030c2e686f71562123c560915f15b1123e038807300a601d402880550b9a1184049808f012a2b643c58f4107ca275455e8d93030e490c21e848e845f1e2c1f2422b84562ab410f8801154a178c558804f045e166c4db87ff02322ae42d68a9c845f01c4039805300ea014402a80c30b9a08ac5568801154a178c55881f900e201cc029807500a2015406185cd0dfa024c04780950ffe2b6455c902113e225bc564891d0d1e075411745e38122025439185e325021ffc5608a9d15722b64332886906b9171e47c8964845708ac1978442845713dc1158d8b10022902115c4f700e201cc029807500a2015406185cd0126023c4a8894d000623f456c85c71002075455281f90455171e038807300a601d402880550186173434789911002332c552444390022a9221cc89515b22b343c38fef1a923d021d9c4430add030e4e180c313922b343fc8ab50a462b644e48acd10c621c44378865155a2b0456a86470ee641fa061cad901862ac438283b303aa014c03a805500e60144038843913220ed456687871e8227540018eb1066e201455243b580121fdc2918ad50ee611cc75740c381861ff4568880510062b645528ab9109a0cdc1da8ac1212a171a1dac091012a169c332869d134e32a41da86608187270c566805300ea0154039805100e210e44c8870110062ae40048d770e9a2b34049909515b22b0406186651bbd213643188651a522b521d9c9c30cc20ecc4f38863147e2ab41d68009019611cc42649e7945a0ecc4f389ee947b0e241d690e7155928b6196833d060a0eb455649ef8162023c04883b513d227ac4b58cb9021e2a7406288ed0d9e1b2c21e86f10e163d521dac81912e61c040048ab11b8a2b321d9c9e7147a2a741a089ef0fee2b547e4830b155a0e241d983b521ce2544654881912e61bc45168ab0947b279c51e8aad067a28fc3fb8ad506160e2487389511952002440c89730de22ac472d817694832a941e28ad8947b0d4c18449e7901628f43848ab10fee2b544ac870b018a279c51647098b6e170438449ef93de2b5418583ad155a28fe4388ad8947b166c3fb8ad506160ecc6418008945f41043228c1a8f3b036c086443988722b543fe87f715a11af61bf82691ba2309c0a281430f3a003c27e89d889ef21ac56c44ef8ec21e943a244398d7a1da43fe8ad108723f2c23985c68873343c21c89e70ed21b2492f84f709de45cc6d48eae887348ac21c4a2b90ea2b624e4c86d15b1270e3fe8ad0936f2b042d289458ffe2ae243cc5af0b421c2655a80c915391af637887090e0e1c2c5688ab1100a200c5528ab9066e16ac5668ad10126023c04a86bd13d235d4640896b1d6212540ea843d1dc61b3c83e8dc08d7b25cc43188790012316456a46618fee2b522e3c7f91569100e02490f687e3098c1c2435986a2330215cc07b0b6231fa0dec06f1b0632b2024c0090092171c0de835910361b24365845303ba079c15c806e86b301242ec85c71386345a0dec359037a1ff401343598b8e1c7c02489c30f8101263fe8049037a171c0138d9a809300242e38661015a0124079c36301923e2481c80f3049b15cc35e90f8809301242e38661146a2d740568bcb175a2be43fe83590ffe20041268b93165e0fc45aa84031e6a2d1a024c049049a01244a280ad0b8e19841b185710ae613ec32a86bd060d2516064824d8b8e198451a87ff10020932024c5c70cc226dc2b889451cf21324065806f0ffa0d644008049139125164db86610ae2171c0658b0d06ee368483c90b28cc31ff433085c706be2a3a330c0090cc202b40de881d18b119865d680090bc22be45ae81a712aa2edc2ee8b710abe291c2cd85c7179619845d089b7145606f44008b2f16aa33c45a389a7161a40fc32d894494572f2c2e3872524ba171c00485dd0bc20d645d6859b0abe291c5b8895515f22d740d38bb70cc20fc45d04a2399261ddc90c49f18dfa27c250cc7612415283e3a686ca884f227c2134a099522292c5fb49f98e3640b243dcb9d10f62e524fac86715b127c62308795199d27be4328ad893bf2b044348ad8809302b42e385dd146a2d745d68bcb0e4a2cbc3ff8b9300922be45aa8b0d168d272639280f3009a32aa4e1c3590b8d26de4f789c9138626dc5e549c9805627242e349c393be27bc4e19105030e06f476d807b03ce482a4e1c8311385277e41889ef21ee171c4ef818693df) (q (ReplayFast.packedGroup 6 0x2a841b1882f18ae1bc4049c0931599123e1e883a515a2030c5508557157906161d28ad10012123c55e852f030a2a72297c48b15720e94568848f157a0024470888f158246b45568ad909ef4014221448f80120e9456880ad159a01c4039805300ea014402a83d10b9a2b64117c0930dea18c4558409389162ae404c807100e6014c03a805100aa0f442e68093012a08ba245c3a50ffe2b4204cc3a515a22514038807300a601d4028805507a217341d28ad109162b540568acd14562ab456c88731582030c550919d15621bd43c591ad157a02643258ab48917277c1d28ad101862a8427b8aad13ea2b34392835f0f8200221e8c9c3074b030c55083d1074a0f963908c7f00110e960618aa1156207a42978acd00e201cc029807500a201542be85cd0de60f444e483a507ca36143678239087a123c2458f548afb0f4406191cf1541123e0618aa103d21c2418443d181862a842478aad06a207a400487f706120f4456a448f8a5e2b344e483a503da123c55283e5012602442be8aa9077629a4653457d801215f43be86608afb030c55081e922a6032c47686608a5f14bc3b986608a5f030c0cb8aa0802f1dcc63a8016887f19147a944398bb617ba1dac4730aea114c77a830a87631c845f043a5874a2aa41d883b500e201cc029807500a201542e6848f154a030c5508ad9079e26bc56687f7087e2b521dacad910de21944368ac115aa318c56643b195b20ec443686bc8763200c55c83a515520ec455885ab076a27844788722876b2b642478aa510062ae42d5887914020f3c048809307ca25442028aad10ba030c550808f012a300472f82450b022a743b789e912d6124c37887c48763123c55283a515522b641e7880315720f941d88aad1b16212c4a8894d126623f472f857d1df10ec61d28aa910062ae421c80c31542123c5528ad9079e200c55c887914022fec49d878315821a945668fef07610e960618aa1074a0ee41da884d155a0f741ef800f15b226442978ab10d062b344d78ac510061c5423b8ab90dde21e43c18dae8d070e941da83b9109a2ab43fb8cc715a914be1dc884d155a2b644c883dd07be003c247880b0a5e2ae4404887913aa28040168abd0d062b343bd86608d07024c04a86ff0fa23fbc3a689d9159114be4c8884d155a0f940618aa1011e01d4039807100aa014404a80531006173437c89af10322b344f489e113d60bc44b588fd1ab2124c62e84571592300c4cf87970d06152c88e852f0d1e380c39f839b1eee25e23cbc991158239443fb8c730cb61e5c56a484d87ca21f46c5884b12a22134558487d911221f444388f890970f946c5895110f22ae400485c514590ed6004859b076a2b042dd8a2d15610ed62cd80c3154228b455885c113cd0e9642583b5074928b60618aa1136e00224d7c093012a1bcc3c58d7e874b0e940618aa1135e2ae400489ef8b8a26da3cbc797157926be247880b0af220221dac84b074a0f94049809110062b6455c83b5159a21b421c887912a22804202802d1fde2ab455e8ac91fee132434782c10e8627640078783135e30bc1ce8ad490f323d465487238e461dbc54e443981862a842cd85a1136e2ad21d2c3e515620e9456085bb08722ab44448d8b12a2213665488190df21bfc56286bd876a2b3221cc3a515822ac42dd87f715aa0f941ce8381109a218c44a8acd15b221e437f8ac50872206456489e10d7a23f46398abc90f30f9404980950df220644f4878b1af921361ce8065005e21221d2cab113de0e94426887d110e21e2426c3e51b16254465487f710322b5437f884c93df030c55085b70b822ad44f3c1e5153926de3908d20932321bc432886d11f32b0443ccad5109b330c566484b891e2a940618aa115b20f146ca8aac8f3b04e4037476f87ca030c55088190de2313a391c48f154a0f9404780910f391a3e3b78660874b2ab41d286608cb3176c83180c712b50e9644b839d074a00bc425448f891e030c550800903d210d22f1c66515b1123e0618aa1100e123c2bdc3450cb1123e54e88051562123c1f280c31542023c03a807300e20154048805100a6173437c918112de239408780b10165123e2bd8a9d0b5e123a2bdc0c31542201c55c85a70b422b040f28ab487cb0f9456085e3155a0ccc552857b0b4e123a2bdc57b159a0cb40619099154115ee2f18aad06662a942478ad90bc62ab41998aa507ca2b04444832d01862a8404880950cca1a744d4857b0dfe196455845e38fee178c56a457b9aea15ea2f1c32d075a0c1406181e9154115ee2bd8f4087630ec456443e581862a841f28a9d067e2ab400487f70106191456a877d01a115ee3c5880515890f960618aa1045700240f2c0c919b2079483140c384562b441f28337067a0d045528aad153a15ec55c80c30b3616842d585a710f22ad45588ac1145e1eda061c57b157208ac56883e5067a2ab456c8091012a178c560886f0cca1a744d48d750ff2030c55a87f7159a1de456a45e384562b441f28341153a1fe455a87f706fa2b521d8c3b10cc1030e56c807100e6014c03a805100aa030c2e6822b15a21bec04980950f161f3a2bdc22b15a20f9419b85e287cb08ac568857b07ca19822bdcad900e201cc029807500a2015406185cd04562b4437d8093011e2b34436878b1e8227544e880031a3232a447e82331032) (ReplayFast.packedGroup 6 0x18c40338b1b16460e5489c4247878628d41af82f10f521774123422f90021ffc1ae8395164608bc594800900922c7c77d87fd0c622c6c2d28363164e009c1bb85f50f4e2c843a1904b0c3e12bc827898a86ef1ff44008363164e009c1178b2922b600243188b1b0e2e0d7459187ff163e3bec0248e7f06ee472c1459279019618fc35690e1103a15c21bbc5a5164228e482587830dc90d8e400835d16461ffc58f80090c622c6c77d80490f2a3c9437e91cb15f50d76400822f16520024194c5d912260a2e38b823b9926252a117c00910021ffc58f8efb00921ff443386311636457c59185d92396244c07b895b15be07ac26b8b21030a26849219111241631b430e912d053a0a44115c07f1f8e2004557912706fd061e37e8c50830b18cc05a4177872e20a20abcd831f1d053e33781728267255490b40dd87463ddc0bc40c38df62ec204ac80b2211024e1cb922081230ad4145403781220ea401b40918012177c0649009089a15ca02cc36d06ea053c76c4037a1fe002201ac429052e0bd2018c091152200c404a4033936a04cc0b64031806229b40048059150a00cc01a8d77006e2a3444a85230e0e31d493b885105de36a201bc033150202445488059150a002401a8d7714e216ec0188a6d110a1bfc7298965075a11cc47e8ee5135a2a2453e8a1b153100d60198a8100120164542874d0ee61da45468a8915321e1c0499089006a166c01b8c47153d024e0488a91110a29c42dd86ff19d245b4729408f8dfe33a201ac00914f20164542870b0c2900ce0188a1514d900c60488a91012a024454880c314ce00d401980930012023c0488a910186299c1998059150a00d40188033126a320406e8a8d1de637140ea8a710e0a32fa06ec08f01222a440618a67066600d401887011a09023e004808f152a298c06e8a5f01222a440618a67066601645428035006200cc18d893712b207a465c810b01620ed206eca99001203240618a6701222a4401a8033078a410c49b893311be28041158a8108fe29f40478a9520623c2453c859b006d023e048808e818701644028a84806f00cc01b85890cca2a62048c0590ffa2a1202cc0910186016453c8031006e2a4400487f7152a11cc0bb909314e2297c37c85c1138e26e44b68491087a055a061c0911522030c06e88970129037654080dd01222a4402c8a790ff229d42e288ff08e6025206ec18501ba02445488a710b76394c4b28c3f138d06160488a9101862a3444a8094826b0d4445b81078e3607a41d58c3281bb030c0488a910de21bcc37c86fb151a29c453181e906a222dc82087751c11030e0488a9101862a5406e86f10de61be437d8a8d14e2298c3b981e91d8e002206eca6d01222a4406e8a67066600d4019803713ca1b82079c4730011037602c880714f1030e048808e8127410c1e28a98812301643ff8a7880b32a64048805914fa00d401980370cde162c4c78c1f19622a240498a910de61be45468a710ec235cc004409380b229f401980370cde162c4c78c1f006a32c454480910da6009c00486a314e2366c37e8a628123016453e8033006e02444e3405980b22a440498a810b4e3e5402c8a9101262a042d38a99006e00cc3328589006a263c60f8cb115121be453882b9001102563fb8a94812701645488093152a02540618a710b563e52061c05915221fe47938a748133237c2c140958de60ca4546409380b2023e3fb8a9080b32a6404786d3006a00c401b818700b217649218633087a024c546878b1e92297c04a86e3137225b447f8a710b5a124204ac6f511fe29c2049c1870c663d240c3880114ce1f0419689a1016215e401a80310066297c04990c114e1024e44c81870c6626842ec85531ef2151c0b0823b1ed901663698187153200d401b8a810126263c4c9891f183e24e45008cb11512016454680ad152a21a402b83b9012a20045334095953200d40198ad306ee1a7a02cc035006e0162049ca991502199401980370b15023e0478a910de200d401b87170e3a2a340498a810b8e0252049c08f15221c745388717151a1c7c3788035006600dc3e9878b0dc626e446f809314ea444453e866f0b15025653885a51ca5024e2bc859f0b0d02464dc88df0b1619bc54c408f8de200d401980371f0e168453a85af14be16ac53880758b3611445f4407388de0532038d17516c216dc5b9405584d6098c09f8135098e01ba029c6231721007e028801f006224a2028c3a515a20f440498abd030e02640288f27156101460498abd074a2b441e881870132490c21e89a1016203cc2458ab900e201cc029807500a201542e6808f0122025423085ad091a25bc472810701b6110a04cc3a515a20f440498abd030e061456a8ad901e6122c55c809900e201cc029807500a201542e680c315422b042f185a91ca2268c47e8a0b0f061e2c56683c309ee2ab2049c0f309162ae404c83a515a2024404a80931582178c1ae844281270e9456880dd074a2b4456c809301862a841b18ab5045e2a6c566422f845e2b62049c3a515a2030c55086f10e4a024a1b1c3a515a2110c079848b1572168c1d28ad115b2026406d834b078a44b455640f3953a002456c848f074a2b442f080c3154206141b1822f159a2264079422f80e201cc029807500a201541e885cd074a08bc5684363891e0e9456885e10186))) (q (q (ReplayFast.packedGroup 6 0x3dc5d14057816a1ffc0138e4900ce01243fe805717462d9405688591402247c07bc85f21c61a5c57640ad91360d5405a87ff004e3924033804910021ff43c183ed015a247c500898510ba0e5c4cf8f910772469c1c0842302c21ed405584c71c5d02b65b28ba310be438c576824701ed015e02b87fd002a2ed43fd8b7901271ab41454057816a1ffc0138e4900ce012402b88591402247c6b88ebf15ca1a5c004405791360d5405a80150ffe009c724806700921ff43c1809316de0b9c30f80ad131626944ff8ebf1276015c572869f077238f41cb84231c163e6a056c61f016a1ffc0138e49121a17fc25781691c5d024e44d8355016a1ffc0138e4900ce01246b8898313160ee41e7890d0d3e2ff40498cc1072e049c1e6837f0c0a073c146826f095e38ba00ac009100202b414987ff016a009c72480490ffa25542848a011266005416482fb054242dc5c342fb8bf62e22150ca01123e0a840568933002a1a7c40087ff0592261c50388c5140635d468c802712aa019c02486310f160bec37a8ce908e631443a68ae9109e0cc41c4896885f7022c5b042c98bc20d6c6f28f8b108633b2150c0b500ce1ffc3fe8b4d169e2d4c76a8ebf16922b8c2ee8cc506b633b2149c891001232543278da918ea1dfc4244027804e00220cfc28103ad04661d281d281d307e4197830c804f0ca42ec80271e6e223c3238c210542211a013d1cb004e44bc03380490ffe1ff40748b89171a2d34582878b078a0cbc24e40e98232067a029c6310ffa351405a806700921ffc02980e90b8d067e013912f016a18c42ec80670092200448980f71102256c0cf806d04e607ac225835f1eae0c1403f8d03051e02bc26981ed116a3ada08cc6310ffa3514013912f016a176403380490ffe207c41189132476187402988b5059216dc074c1f90b99009e1aa802680a72c142d38b0716162c3c56e84d71601009e01388b50bb2227441786f1016a192c03380490ffe20043fe86310e3e013c08c805301d20b241498b01161e2c1458384d715b90b265b38b89172e2bbc06d85ad09550a4e3fe87ff00ce02d432585d9113a20bc37886310e3e20040248027009e046402980e90baa2734360827312b503a6024853d05f603a42d3405380a644aa013c5d9113a20bc378864b016a019c02487ff10021ff4149821f004e14f417d81f90c62013c08c80e91722014c4538b6f11762bdc2d682c881d307e4024928710ce19bc0fd8b6b21b216b482f88530591009e149821f016a22742ec806700921ffc40087fd0c62009c02781190baa2d9c5c48b9701d22bbc06d85ad135605cc255891f0d3e1e0c5008f910bcd1756318882f0de202d403380490ffe07e42e385cd171a2d84574878b066a010c36f8067009226ec60f891d1272280c118823300f2216c0ea82cb0d3e0ee4367842108a60e6a2e6c66f1f4e2d8c5cd8aeb1b661e2c8b445c78c62019c02487ff0ffa16dc3c58b8d03f62dac86c80db066a010c2d688c7110223c455345b783f24072149c64b0bb202d403380490ffe20043fe85b7161e2c142d38b0716160a4c5558a010c62247c0278b0110be046456e45b78bb2227468b45a7961e219c58945a5962621a4584431d81b60cd418e405f8c622d92028c051141100c6018805100bd168e01880510cd9168601880511241162e01880511fd9162601880510f19161e01880510c050b76028803105b9145e02880310a2d001601880510009160602890c8826300c4028813088bf00c4028845e817f00c402880be82ff00c4028817e8aff00c40288eea8afb00c42bf4557806201446a1454780a246d2071c05101c514be01880511875075e01881d689ef0144018867a879701441e5448f80620144602448d806201443cd448b80a2296222ac0310ba9110e0188e3e87a30144018893e878700c445943a5806222aa1cec03100a22fd21cac03100a2236a1bbc0510062235a1b1c03100a2334a1aec03100a2234203bc03100a201da030c05100c10aee02888ce8457014460541d380a2232a0c2c051183902d63ff87fd016a200411581851342490c2ec82bb21463f1c0a1835d007e0a7414d829106fe4444636912d015642bc0e9435d8ffe1ff405a822b2486061415d90a30bb226843d9815b18da256c0f080aa857708ac3ff87fd016a115488886ae84571ffc3fe80b505760d741b1829d05220a6c182830b10460d5467a844b04550d8e117835d85761ffc3fe80b51db60d741b18617214613cc53743638ffe1ff405a8edb007e208441287e106be03ac2ba870f01564174715860e86bf114c3638f5a86bb1ffc3fe80b52416078c1ae8bf92146112c237894a86bb24f436442bb8ffe1ff405a807b24160aec76d84e1003a4174264806f0196078c039846f22b22f5215dc07b045f07ac905408b9692401457240678ffe20043fe822f165a019c15d80b50116238440d88c285770124400822f165a02b4594835d057621cc50a8b2286bb20043ff8b1f00922c8433780671df608bc59680ad16521ff411e8a01123e34641ae8b23111e10cc58d84610dea49844498c5916390d764008b210ffe2c7c1178b2d015a012433787fd00ce08f4500891f1df63b542198b1a80cf20041178b2d009202b4594806710c60aec439839d18422c8a033c801045e2cb40568b290ffe2c7c77d80490012) (ReplayFast.packedGroup 6 0x84c3638047a2de45ea022c65b0772202c87b80090fee324c30786190c66018c21b8edb114243ac84782970522372c1bf842522f500163fb8cf70a1e3fbc1dc8181001200141568363073a25dc25c8a29011602a4476814b016a08aa002c74d0fee33dc287878700121ef439a89bd13a6001415386270f961f3433886ff0a8225f44b884b90bee28a40458a1510aa3922002c7870e9a1cd44de89d3137e23d43fb8cf70a1e166c7f781810012157c1bb8363073a001446488e7120a25744be896312ee009425c8a290bfa022c054846b11da052c11580450dfe1c0440a8541008e1f3429786710356028450a8aed006e2d92022c07712920ddc4be88c90e6a26f44e989c511f626fc6548d9310321f2c3e4913d05b20a0c2a0837309220f6419c8044800b166c0048fef077233dc0c0874d0fee1bcc043878b06c60e744bb84b9145217f404588ed029602a411580b50e6a26fc4e289bd1a3232a447d89d319ca20643e582d906220a0c1b98004816b092c127902b056d02a651d85c31465022e5c885c31755009626e8024810f1e2c1fa8859140227fc68c89bd0dba143470e40538f16021c5018fef054e0ab40298e1e810f1e2c6ba8c1f0f960a9467240818c663dfa03ec8b5010100fe3ba86d0804f019c01384531c09009e01f808700ce022c8518145027a009c1bf825f128d009e1908026807f021c033808b214605140f18304804f021c033808b2146051401380b5027a196c006807d01ee045c0548f6506160c14044867f0a5a14a42b59109007e1bbc0f688450772103c2088e1321ee055442e8a0112661fdc57a8b8f16220c74595403f822a1bac8f2803e815307340ef81cf00de0dfc27e82d507ba02a4471800e822f076c1ac40f7804e202203ec08700ce022c8518145004e04f408b826506fe3acc044800d00fa202489381df00de113427e847d01ed045e006800f07de2abc29685291bc6097c03784fd101203de05486ee816b38f40648f430f6e0c2c54b81cf155d009e3ae808700ce022c851814504ca0dfc343800d004d022e76d863b0c120e7c07b4067810e022c33f86870a4a02d40338edb0c76182407bcbb912f601fa033c087105a019c049c1e3012502d6045867f0d0e0e7c76d8575105a0c0c049c5b10d99022e006800f011642ec2c790a10ade0e7c76d408b801a003c0438a970c6615d403f8265015e083c1088808810f0034043865b089603ac715800f011634bc08b8a9701ee3c9c5e48bbb16b22db4090843b016a024c240806f0d9235b4291874d16222f043818c42824318342628378822f163c2cb84ba81ef00342258e2b01ee003c04580eb152e3c9c08b880500561204387843a822f112c07588091ada0d94139806f0a461fdc0aa40f79e86423c346408b872e0f7485082ff06fe04f412d82b500de111c85d856f152e1aa43558424810f0034043808b01ee3b6c30580b481ef41ec251839f001e0fdc175408b8116183c76d80b5889633d472c80938dd200aa045c087027a003424b84cb0c16131447783f720f638142ba837f07ba09cc38786d71a65021e0068bd50c320e7c8508496810302045dd400d8286021c05a808b001a3dd41c38edb17aa3bbc0c9809309aa0fa427981cf2415024e0a183811eea13242f5815300dd0036049800d180e13841318eda8127006405a808b028627f2045c14307ce0f7c0ca861317aa18ec5dc81eb1eae34cc2b686d70d99019e0a2861680bf1d5c3aa81d280a742ac4e94027801e01f415f80ae802b002409080091002009c02987ff002a3fd4049802700a6005402f8e1700ce01243fe8ae315de2bb41e289830c62022a049c05f004e00540298e17016a019c02480db012618c407b82e50b5200a448f8a010b3903de06d8b5116ca0f1445c4093972a0b945a7405f804e00540298e17016a1ffc724806700922e1c83a8b4d046e28146ac805f15d23e9486285bd0c622d8202fc015016a009c07c80091d923e2c064824d1bc9014e004801500a6017c07c83611d9203da02fc05300be1ffc5748015172201240138b8710d202d483a87fd171239245c680ad08662d8202fc7ff00a600545c8805f01261774861409380be1ffc01380930bd9017e44d835500bd02b63c58c691d15017e38b882e80af0984037405380a6015c04980b500a62dd400a907280af005405a8b9f0ffa009c5ca87ff086613b2029c015004e019c02487fd00ae017c4538009015a3a5475f81fb00a61e2c2f08aee815b009c00a90d3016a1ffc724804910021ff44c5891f121a280411e8d4f072e404202fc0b5002a0124013805721a61ffc72488591402247c03380ad0b3600240298ebf0b5a017a029c027002a434c1aa87fd01ee2bbc8e5805281ef40e471e80c9167e37f2056c0b5002a0124013805721a61ffc72488591402247c05680091f1603242f0909b1bc902b63ff80b5004e392440087fd08660c9202bc35500ae04bc7f1405791360d5405a80150ffe009c724804910021ff402b80ad10d22ed45b78d71123e280407b88610772474438b8397070220bc8d38423022e372a07bc7ff016a009c72487fd002a01240568869176a2dbc6b8898f183e019c8a380f70b4a1bf40fc8c6e81ef1ff40138247001102b600a87ff016a009c724806700921ff45b280ad131e307c8e58ba308c234442d240ad96ca)) (q (ReplayFast.packedGroup 6 0x423c57b41ad8fee04545898337001a028c5b7800912e6278c4f489bd1aea307c39a87cb227a42441518bb517d203945898b6f15ee010c19b897313d632e44f088bd149e288406d82dd05f2054408641958fee2c4c5b78009086a2bdc2e0834112e627a46ba8c11221a01b44ad40a38fee045400684af001211440ca874d035a028c2eb81a50de21b0c38c870b0e422fa45e18bb5008222bc5898af700962ef425a84b103b616bc17089e9069e35d460f8b2d182234ec88684570d41076e3fb80090bae06943908b130d8611445f48af706821c643858041139a2ef44578bb517861bc4348874d090a2e442b9895b024201b4148807f1eb602bc0f6915d136626ec68c89bd1272275439a8c110f961f2415183430a822cb44be8c13063605f41bb40a3835a06543fb81150012114400685f71756028c0d286f10d861c6438587210a2641ac064830b00c615da0d2cd210011028e08a87f7175606b40ca800908a200342fb859b0b8a177c5c88537014606942bd8b1303b611741088701178615d40658c928423012c3a6845105c227a44f089eb1aea22f46ac90970d3a115c29884a70e321c2c6088041115d076e3fb8b13101600241a18e3b1dda324c5de8bc30e020b844f088fd153e43da0d2c7f715ee2e440048b2d1e8a0ce406d899311be239449c89eb0636206437885750162042c366822902f707a458940a3801a17dc08a87f70012171429b8b910bbe166c5d581ad032a12bc30d84ff0ad2018c32a814b02be05ec853902f1c6e028a0bdc7f71756002422e81a5134e247c18590970052078c0c940a38fee045457b8b91001a00242af90a7162640bc5968f4501b6262c4c9891f11be24344728939134e27ac30083191ec20c6c34c881902f608a4282810b073a028c78b41ad832a04540048451101606b40ed420f8fee2bdc5c88a4f165a3d1406d898b1326242c48689390c020c6418d812b025a0da40f88586835b00240658c9320f9065608a800908a2202c0ca81ad03be07ee065849f00dd077e004845103b715cc2eb9108835b01b400484511ae642fc2eb8d830add06563fb8115001235dc5da814916261bec228800d095e0654035806d035a078c2528b9103b6032403f8af718fe39642d7845709360b844ad89e1175622f484b41db8fee01b4004814908a217dc0d681e3094a2e446bb8bb516261bec2ba85730c3619142cd85df175614dc17089e313c2243445e8601212e00a40938192835b002422886ce832b04540048451001a12bc36787f7001235dc5da814916261bec22881eb03c601bc25280cb14e62e442ba859b0bae177c0af8bab05c2278445e90970052064e22b80cf02d339640a64155877e04ac774908c82a701b4035895a825f166c00484730ade15c422980cb1dea23b4427412188e2396208bc5fd06dd04562578047801211cc022804682031c6476340f78a2214346b140b588ae3962054c4530a01024e4428d390b760402047c1a7067e329432b404780123abc2298092801b011c00684af011e024e00484730ade15d4065894b0d9e07ac0f1830300de01fc42885011cb21f8c24c86b10a3a156a047c00d008e0024239904c808f0034022c00908e6215a00ec6c70ae900363fb880b095e00245cf801d008e003483e8d2f192603ac48986c7187100363fb80091016011c7a18af7095e003400e80450ab22dbc2e0804d00f62ef43a690f7011e216c50089ff1406281c48f8ca9137a35d4462873501262f0c37f82e10cae1f2c0f486d7065a37b2049c24b0fee00244058f4315ee01142ac8b6f0b821a4403d8bbd21ee1ef464987770eea032c0758913187a1b1c0458b4506123fcc64c8251049e0c2c8b7832d06ee0e245ad8973125606b41ff408f80f62ef4257808f0011011e257800d003a01143fb807b177a202c87b80092202011c047d1d30e62324c3ba80cb01d61b1c8a9830b168a0e240ae836d0c22242c32d841a808f202c87b91010fee2eac022807b177a1d34004885b140227fc5018a07123e32a44de8d75118a1cd4125804719261ddc3ba80cb01d630f42b884510d8e2d142cd8b6f06120c2c8b7832d07122d6c4b989691626332457b4047901643dc88087f7175600245e1808f16de23fc22890bd1e1e16c42cd8575172243ac7a285830af6024c34584570096110403f40458fee01ec5de874d101643dc004863309fe18fc5d5910119262f0c8e98fef140635d40478b6f08a216c4345401d808a183c00687f71016002432d8045008e482c0f48b13015202d4065801c816b202c87b80090fee15c42ba859b08a2114c5b7806f1c7634bc5ad885d067a138a054c1e300120c0417e85710aea1144229844b00de11bc039816d0b22044c35585f2808f01144058069003901160238008801b202c87b87f700120ee402280a9001a45ec8e883431c76007431d8edb03d6443200ec0092416252c0f58bf9136216c4037856f0a021a9c712400d804e003417f82c1003a003a054c0090c1e011e1178eda808b01143fb807b177a202c87b80471926474c5e1874d0772002481489ff137a1cd412580a906fe009c031860e8153202c87b87f700f6011c649800922f6474405480b500da0aca05ac78105364432054c4fd0d8e4432023c00900d6032c07586c722a6011a022c80b21ee1fdc004865b008a01ac31f80cb01d6) (ReplayFast.packedGroup 6 0x123c1ba4247801207b41048239176a38d430e88af0dbd081e7ab91eb1f3207b489b4203822a1fdc004808316b62bdc19f80a3009a07a40ca80b1019601fc03781c3014e076e8c28345038b081c89b40a78af204543fb80a316de2bdc2e08a4f001a2cb47a280db0bfa3d8422c80a70786168a0cac1e90166454c5968cdf1689010600281e90d9e04543fb84af000a06645e18d6d176a00240518b6f03b607a4348800d0bee01045de84b5032a06b407d8c1f13d220641968be70fee15e426f41ad8fee0024045856e832b1fdc0cc8d6d001201044578bbd17862ed40ed81e90d2213fc6c1806320760a4459681ad01922bdc19c865713d2307c6048fb303da115c0578194835b1fdc6b68bb503d2293c853821122a62d6c2ab8b44833307a438d86cc8063018c2ba4005895e0024002803102aa06643bb8212833300242ba849f1b0504663ba86450231055600480cb19261b3c0f58d8300de04662a88500806300143fb81151626028c5b7880b095e002421e84530896046401880b1019215b4065856b00fe2bdc1708c9300de252c0f18043068227a44f089eb1b7225ac47e8cb9176a3a7c778810f117614c40cc88070d7e43dc54587e5239100c60028119101604543fb800908a610f43de80a3009e2c4c3488b6f149e00340aa8af705c2010c1a089e913c227ac4f68c8112d622f44628e9f09b614142a2897d12fe260447481ad22a645bc5a28b5b038a09dc115803121ed0716527800902ae01bc5c8814b144201841bb83bd050d06b63fb80090896114c5898b6f0abe07540f581e3083a0abc0ab806f013e0a945c8814b00422bc41bb41558012176c0aa81eb20c505563fb8b13001210d48a9830b22de2cb47c08b4507122d6c4b983bb13c227b460088c519ba3fc42004119822a1fdc004845316261a440518b6f0b36205c2e08af7207225d40648a23068e0d4c6c18b2d16b607ac6dc915306162ed45a2838921e246c41dd8a45126224cc28682cf121625441b7857f080100163fb81151626028c5b784af00122f0c00287830232071422981550b36170457b903912ea032421a83531b06454c1858b2d16b60a745a28389051e0b6c3a390230e622ef20aac80b022a1fdc00481c50896114c21e84af01462dbc5898bc3000a04642888a4f001a055405880c9019601fc17c8af705c2070c021834113d206b4640896b12963c84778872b0862200c2d08b9082ab1fdc004830922a645bc185832d168a2d6c1c4897302aa0b6c4f489ed190225ac4628fad211a2cb41de8435072a2bdc1fd80431de2080c36d8d04838b12bc08a87f701462dbc5898bc3000a046400481db038a25cc170832d17cd07163fb8115014612bc5b78b131786001408c86cf001227a44f089eb190225ac60088bd197206b418481c5045f176c2b941c5822a1a44108832d00121fdc0518b6f03b614445e18b13001a2bdc0218f21004a0abc11981c514420e74488802304ee084e6c1857484231fdc004808b0ae5009608a87f701462dbc021832d0a2200242af87c305b612542498671085a00941a1895d165a0ddc76b8fda835b032c77691d3177904663fb800903aa07ac0f18d831e922bdc2e080430682195c4f48c8112d60abc3e181ac800b04543fb8bc31626028c5b784af0012001408c81d503d6078c6c18f4915ee170402183410cae27a4640896b055e1f1c0d6c495092610f422b8575032b396403f41198e9a00243678453101604543fb800901461d3408c9041221a45bc87f8b2d0162032c57b82f91296036c072872a823304543fb8bc316262d6c16d833d0012202c051874d16de1b2c395811912e62564064843522a60c2c5968b45071229744a688fd1b7a43da08cc115001a1fdc40589e111fa43dc7d880e4800f307c4f48656800b1fdc08a80a3095e00240028bbd000e04643678ea51dda360c33141198fee2dbc405800908a604643b691c5168a43dc0ca910d165a084448b8bfa832b2d6c65a8c1082331fdc0048453162601bc065830902ae45bc1968b91182216ac3cc89d4800f04543fb8005177a2f0c58980a316de293c257800903aa07ac0f18d831e922bdc2e0841d05c227a46ba896b18221f2c3e482d70a62136c2828119087a114c2258ef1208201bc03f809f0862052c817800703e22cb208cc0090aea032c776850100dd001608a87f717862c4c34880a316de293c0068009096e12d4258800503aa07ac0f18d831e922bdc2e0841d05c2278c4f489bd1aea1cd43e5913d0546072408c856f0aea022c05885a105f10466229844b00de027c0a58118800b04543fb8009000a06542cd85db05c227a46ba8c1118721b3a0cac005022a1fdc0518b6f0012065453981ac832b1fdc0048453032a0844596843515ee17041704195801227a40ca8d7500de3044065916e84231fdc58983370012114c5e1865715ee0324185916f22a60e245ad8c1112a62d120cacbc313c627a44de8d750e6a30443e5824b20823e32002c00d096e1cb405187f7022a293c00489cd000a114c225806f04ee0a74148830b016203242b5807f05f22bdc0ca81c3015e2cb40f680d3083a0e944878022800b1cb408a89cd001a12c425b87f717861a440518b6f101600240ed81ad0bb60b844f088fd000a43da0d6c0090fee04540518b6f03b62f0c0ca81ad1659076e2d585c11722))))) (q (q (q (ReplayFast.packedGroup 6 0xeec01283ff08020b2c22e824302ae07b41048b911f32027c94589310bfa242c1e54025965a2d6c5a283bb149e25444a7893312163e641b6836f049e07242474005822a1fdc0518b6f001a00240028095023a0094065808f1626038c8e78c930ec6076c5e140e38fee04540478b13004a02c400680051756047457b80e3165a028c5b785bb012a0ce440c89e113d632e447e85f7176a042406b810e82132bdc5d5810908ba04d4281410f8fee04540718b2d023a2bdc19c80a316de00145d585bb012a20644f48c1f13c230040bd8025149e12bc00480d3021e039428886dc82f737e40ff410f8fee04540718b2d023a2bdc069802501462dbc0028bab0b76025419c881913c223f44f48c1f12d6293c00684af001201dc4e780e50dc21b7418a818518e612dc2178d7b0f45039622b80e4811f009405881150fee028c5b78005175616ec04a80e3165a047457b8339103227ac65c89e1180227a460f896b1902293c00684af0012010c65d817d021e035c06981a7011e2ed46888c1308ae0ff4072ce5908be070c03f408f81ae1fdc5d58b6f0b760ce440c89e1117a3afc47e880b0da6023c18a8c7321ed023e3fb8b6f0086087c2dd83391032278460089e912d6320420e82331bd20a041b181d712c614fc7444025801a04543fb80051756047457b80e3165a028c5b785bb012a0ce440c89e1117a3afc0bd81ad011e2c4c01280e5176905f628685050925023e3fb800903d20d445ad85950c3615d42299153168a0c2c1dd8389011d009608a87f701462dbc0028bab0b7602540718b2d023a2bdc19c881913d632e44f08c0113d2307c4b58c811016087c02181f91826349c1b28533083a0c6c119817d07fa00941f9819e835b04543fb800d000a2eac2fb90b882f704543fb800d000a2eac08e8af701c62cb40518b6f0b76025419c881913c222f475f8b91061207540f4841d162607e44018bb4823b1fdc08a80e3165a0024064811d065a0cdc0bd8308823b001400685f7022a1fdc051811d0a6e2e4400480c9012a2dbc5d585bb095e20644f189e1121a22f40149097035a033c22b86711cb20d4c71d9061014e05342ba81270ba106b608a87f701462dbc0028bab0b76025440c89e111fa00340718b2d101611fc87b411d801203247fd85c92126114c22588810caa0d5c8d48165009e078c01d811c81c7025408a87f701462dbc0028bab0b7600342fb800901c62d6c0d68bc303b603240e080b30a6e2c4c19e881913c222f440291de83b72d6c5d585bb15ee117419f881913d635644fb85f90a91070606483470b9222020d6c1150fee028c5b78005175616ec04a800d01c62d6c004880b02ea2c4c19e881913d6356465c89e1117a23f42fb855f21ee42e436a81c10aba21645a2851106ee239c0d683470012201c6b7852323bd06b65d58af708ba010c31080a082eb1c6c08cc3451d05038e40587f716de2eac2dd85f700120fcc1a18e3b0276114c08c902f072e2d1444085750c36038c29190f7217205d40cac8070be505d65b78bb51b1e002407c908f1722477c441864d1306262c3d08175121a393422a40e390161fdc00483431c7604ec08c84530aea186c8178397168a02cc589830f16de2eac2dd85f7178616d487b90b9012634e41a089a7134a26a44d18af7123e24346ba88fd211e180472b86691f862e4409680e3005104ee710910c82331fdc5d58b6f0bee04643fb8009019217dc402880709bd04663fb800901920d0c71d8c930a46065c5da906b13c2201c45e90b91ae22e4204ac005022a0252053c00908a64104614806e800b04543fb880b001a0024002880f032a2c4c08c8b2d014e114c225813b019601fc0378d2f2082202c3fb81e321ee41f41778c931b3a0a7c6dc8bbd04be2ed415e8b44827706b4004844b08a63e3c5c88d2f22de41040f581e321fe01bc0dc816d027243dc337813a835b0024229856d1b0607ac8b78d2e814f0654408880f0d22045440584af035a029c108815520f9029e00681150fee00246c181eb1d4a2ef425a84b7165a2c4c0518b6f03b602c406480a715ed076e2bc880b0fee00246c181eb1d4a2ef4322861b162615cc8a985db168a083c33790f6835b1fdc08a81951626204440781150d2206b43fb8b2d01462dbc0048f490aea2bdc05880a78086036c0858fe511e623c40f88c01117a029a08cc005022a202c83e880b022a0014257800903b6081c1a18e3b00de114c08c4207901604546978004840700240aa857483b701b40f5910d1a5d065608a880b032a0d14741871b20f9065640581150fee07a4407869101462dbc0068009165a01046c181e515ee076c0cc845300de020c0658b5b06163e3c8a9838917222d140ca928b077624c42fe8e8083b71fdc405800917864644041835108a63f4c6b681ad177a2ed406d80fb1ab62fca020c06900da07a44318009010607948c8804d0e36324c1768db903c2090c10e87ec800b1a4408a87f701462dbc405800d001200140f4804108a6112c0418b5b03ca2bdc02685c1067e20644f189e913c2242c60f88fd180222f4101808b1226256c0ed80b30616454c14a8b2d07122d147cc83bb03da0dbc12185fd0e1a1c6c11e90f683b709dc08a87f70012020c5ad81e9149e003403f81c303b62cb41038247015e47941258261168a2ef41dd84b70962) (q (ReplayFast.packedGroup 6 0x25d41a98b59207215cc37384fb0d8a1b045e491530e862d0c26c8bba81bf2b3c0a640a78a7e275c6744067891e0dba00cc00500120054401880517922e3c5958115178e006403387c51622029c75680df21fe0d4c03189c10d91037e0048af512b20cd40b98cfd1686264c49c8c1507722ff4017815f1295029e0048d830c9233d42b680a680cf001400a88051656200c5c78bc900122d647ea8d0900ce2bd44ac80db200a0d2c5d486331739019e30d8015000a002408983931622019c88a803280cf002406490630c923ad44a54033865e00145b68b8f17523ab45ff88c10a0a2804499891f01bd006600a8115000a2f1c4028b2b10062e3c5e484af001200645ac8fd51a12067c5008933123e262457a811307263d245888b6d222a3ab419780e28033005408a8005178e00644028803001206b44ac81af00ce06fc228844b00fe15c418580a70be600cc0dc907d02da045c2378726837f00243648cf51cc201ba033c015000a200c5c7880516562bd406d811512b22f24257800900d6114c291861d0aea41f403e87ad23b2019c30741af8012410422986cd060615d20d6c009019243fc8238574834700145958bc9095e2d6468489891266280490d819f846e00b432d815b8c1e2e72071cff301bf3c4c06f4019895e011c00c8015000a200c5c78bc9100a12bc0048bc703c61f8436686cb08a2114c3a68b6d01c603241a9830b22a62d647ea829d1be20edc0ae8b4320c6185c5d48e47154627cc7b740e3865a078c00a8b11100a2cac4018b8f00122bd44ac836501b6010c8b780b101963f9403781ed052202ba00cc019100a200c00a8005001208240ad8bc71ada473c3e281e3022602bc2288453052201340718243021e1d8415a915304e1056e0ee80450d95045e004815b1b4a04e2039c11500e5023e75c807e80e71bc40398119002a01cc0028b11011e2db437e81be811f001400a8b1100e61bc4004808f019631fc6498bc10dee06fa047c005002a002404786f1034a177c57a85d70b8a3ab45c7859b08a201cc2ba811703d6078c76d81310d91064e4d389a5123e24342c288d30c0104c630d8005175212bc004806309fe40bc32a8b592376057c0d3869b134e247c2c181930b09045e00484510aea3b1c04ac063061501ce378800900e6044c1c98094822703241ab81e906110256002801516da002403980c90de22c4438186fd17822ecc2918e3520c6025480488a501c3438493b8fa10aa9025600480730de2001400a8b6d16221c0c5e0808f0dfa2ecc71a80c90226418c291806f009e2cac3638761012a03ac8478bbb0b362e745c78ead096e12d40708b431c7a35bc8dd832d21ee34247dd80de81c300248478ead171e03242ba816501d6391c5ce8ba916da2cac07083cf21ed038600480c91496038449b893311be35641e8858310661222070c0df065a089c08d80cf063d037e18b831903e207d406f80e100a1044e5b68b110dfa2ecc00487031782148c3788e3500de052c0648b2b14961b346dc91530612112c3a68b43065a0d4c5ac8fd123520eec1c7815d022e2ea48dd90390b3617240898b8f1d5a0534098831703da08948e080ae82630e3c1dd8931126e245448588df1ab23dbc3338f130c5a187c0984117a0c60022039c005002a2cac04786f100122bd408b8b11033e2db438186fd17822ecc2918e3500de032c019830922de0d92019c0090a4638d403780cb12b2001425781e3035a112c36381d70ae2068c2e190f700e63bbc0d78033075638147ea872680e72cac57a8b8f01b612f407a8d091faa01cc1a58b9c83af00240f181ad0896148c71a806f019625643248edb02be0534884880301ea1c9c0c88ede835b00242918e3500de032c04a85750c92068e40185f2833f0cd40028a4b0de212bc004855f08a206942e285d70b362e3c5d48ead01b633f44c988e51272305418d8f6103f207c41148bb31dae04340858fb70d9a3ae40d180b103c615d404f8edb00422e74473837709660e9208bc6f1001207a428a801503d2001457a8b2b0de212bc004804d033e35b44ac860708a6112c5ac8803171e06b40878e351866454c1858df102ba2d0c1c483bb2516337c32d89310c22242c08b8b9c835b005404786f101c7403c0028b8f16562bd45ac833112b212bc00490f71a12401468a80e31752196c9128726833f001400a8b6d011e07a459586f100122ecc12086f5065a0d445e08b59007e043c8a98b43077606145c7811d237601040ab411d800a2cac5b68bb304820cb41a88b59001207a45e0803f021e454c5a183bb030a2e3c0848ba9023a186c7c7418588c20faa08ec00504820d445ac800903d22f0401f810f22a62d0c59583bb065a061472182cb048607b418b811d126106165a1835116b2253c48a8f6f0e9a065a084c00516b200245e0803f021e454c5a18b2b0d22069c0848ab3129e047648a8a0f1edd043e00480cb186500fe229803e82132d647238839143243dc68489571775038e0049153019601fc30e806f00fa42c48f240a388fe34746504095801229cc11d408f800a009600a8bc6801b0a5c420400580121fdc006811501462dbc00286f1101a205440987050dfe1be45898bc3176a07a40ba85231b721ddc3b08d6d165a324c3b18bbd0896032c5ad84b7096a12c4664915306162bdc0268b450712) (ReplayFast.packedGroup 6 0x247c3c18a010e862f248848dd3177502560048005004e2e7400c8bb300e612bc06480cb00fe29fc0378e59100e2f2422b8481171e00f45088bba805300240f181eb1b0607a4015800500322ecc03984af094a2e3c75680290192032c03f8a6100de00e472c8bc91782115c82d4029801207ac6c1800503d2078c01584a51d5a2e3c2428ba91622020430d84af008e2f1c0138b9d00322ecc52580730ae6166c2ef80f715ea012c09881df012a07cc0fb80cd0052262c48f8915134e188434c869b09b6069c0ce8b5906ee40bc4be81d30712150c3ad883c819b001400c8bb300e603dc0138b9d149612bc06c80d50b42122c25b80cd1ac5025600280090ae6177c57a859b03aa009c5ce8019176601cc2578095019e03ec51284571cb2064c0a6869b024e03fc07e8601046224744cd40fb801201cc257898b131e243460f86010dc2049c22b8168812b00140138b9d00322ecc03984af00523e1c4c7891f08ae307c4d386df0d321e0c29884a70e321d0c4564081805600140138b9d00322ecc0048b2b01022db40538b1103f202540f581e31b0612945d48b8f01c615cc2ef8af5066a08d2071c005171e01cc2578009019201fc57a8a611cb2036c22b8f86812b00145d980a7162207e45ce8073095e002404a80c901962bd436783350e9a3bb46498bbb115a2f0425b84b50f0a26cc4dd89bd12721cd418d8c13055a035c06d80d300a22e3c0e1812100fd025604a86ce814f1c845ef4081800a2cac01584af008e009c5ce80191766002424280810af211840538b11022607a457a8db3131e307c07d85f30336038a07dc005001206646c18bc123c202d607d8bba814f11840048a431a222bd44dc80c911be3b541178ba8810312140028b2b005612bc00c8bb3149601cc0048b8f211e2bd404080a716220cd40fc8043016a056c0ea8cbf0462035c0698919187e30046888d2702f61e0c22f874b049623720adc6cf1d521b3205ac4af003200ac24280b5000a00248478af51622011c0138bb314962eec05f81d5022b46a4071c65509fe1b3a05fc04303f20cd40398cbf0462035c069891b123230fc6008d111a4e05ec39881cb08bd02d605a8008814f00240f486cf09fe020a040c005005600245c7908f15ea2cac5ac83310102191427f8ba9000a009c5ce801917661b3c0f48b1103f2028c5e44081800a2d640158009211e2bd4595861b095e011c5e38081177638446c1806f1752032c05381e90d9a454c38d8b4317820e3c10540a7805600140408bbb1c2200248478d8317522cac57a8b59066212bc0238027173a00645d98b1103f2028c87b4081800a2d640158009211e2bd42428b2b003212bc0408b1106ca029c05ac5c31b0615cc0aa872b19e9029e021800500322ecc0fc872d0662186c2578047178e009c5ce8a4b00e600245d4865500d2032c0af816b0612418413a81d5168632fc1c780d3017d02062578047004e07a404091a90ca902060f48005165600ac004908f15ea2d64198804d0c3612bc0238bc70332170c6c18041178215cc3a78cf50d9e018c148829701020e4411f8b4303da0eec7b78f03062d0206004800500322ecc03984af047207645e48d0900fe02d4224402b800a00242288453089615b44e08b6d065a00ac8d4915322de0c2c0378b430712018c147827700cd01ee01e90f680cf12bc0238005004e2e7400c8bb300e6134c5dd84b7096200cc5958807179234bc5c78795110500ce5ac8a4b07762f246978c5d0f2a27fc75b890b03fa019a018c46100120eec0c291b115ea044c588402b80122704196844b000a11445b6856d08a6009c5ce8019176601cc0ea81eb03d2078c6c1806f16222ea40af814d019e0c9c59581f9063632fc49b804311be2bd476a803b171d009e00c800900560454013863f1db618ec0f580310066324c03184370d1500ce4a58008806301ec9054027822a00145e48019005600245d98073095e183c32d80271cf247642cd857508a22db40188bbb0f2a39a40b8403180f61902013c60f1efa18740134019802a200c0028b8f00662bd404080190e161c345b68b11100a2cac018833501b6010c2cd8073000a12bc00480b10ad2042c7f288f711e207c44b588bd02fa33f422c865b01c6056a018c0330102006438585f3000a2e3c00c8173100a1c1c3868033010200240538c390d9e00c41854173801207ac3628212814f001457a800906ca068c18481eb1b0500ce04080090bc217242ed85df022a001400c870d16221c1c5e090bf100a2cac2cd8bc7014e2d640b980c90aea2fe4723803282e7166c30d8033806643da053c00517522db429f8ead171e292c00480c900e612bc71e835316860c240f586c30d8a497c41682b31776186c5ce874f1a46029c4d389a513521e2448f890d1aea199c7268f2305b900ce1e2803281030454040411780fe15c2071c005066a036c0858fe511e207d445e8cfd144217f446a80508103001400a80190e162db43868b1101c62bd402189590e0e01cc2578009100a200c5958b8f066a036c08b80b10196042c7f288f711e207b40fa81f112d6300445e817d182a33f422c8db30302196c756845700a2256c72c809f11aa01b40f591e50bfa02045ce4117801222042b8857306ca13ec362916e81c7001400a80190e0e2f043868b11178e01cc25780090192))) (q (ReplayFast.packedGroup 6 0x2f2c03d8b44811f1c2c63f808f11da11447db8da90cc5023e3858d210bbe012c08785dd212a18542288fb70d9a31fc0f1808f0c3a1dac45080cb0aea018c0b2815f060e053408a8109100a02441b2865301e90456191908b20ae10941b2410fa12a11443858c7f17de3ae428d9212811f1c2c22886cd03c63edc63f8e85139a15d4387808e82131c2c69085dd212a114463f82b902121bbc23b8be282131ebc90986ed094d03fe3038113206503f600285fe81bb0e8c0bc80dd2352057c0e7814081f71dcc779870703d614aa07bcaeb16720ce412283cf1fba162a076c5390d2a160420040e7800a1cca072c1510355038e38c84510bae154c06c84ad03ce012a06cc5d701af360c47f40d5818a30ca069c9eb1ab2278447e8624819b0d0c2a8854b07c61b62060c2f11e5d02fe0d880ed024502de10c821b05860b1472040b5916e35b42279040814f120c27a851e81470c64497810a812b04fc1c04081810202da041c79303ea3ada040c35d121101ee3978e5e80eb1504030898080e703045e14067839a085a029c0050fe5011e4058bcf14c201d45e94041a23a152c2a88249001d00ce1ea8f3c80631ac435980e68057470c229808280531c640d24027831601fa002c0150009008e0e38022803b1e2c3f7401983f2028a002c00500322ecc03984af001200a40158b2b003a014c5b68f4915ea009c58881f914860cd45c78f8f0b86032c636895b00fe07ac5e48031006626ec49c8c1300f20ee435b8b428067349c73d878314b62eea018c01d001200a40028019176600ac5958f4915ea014c5b680271622290c5c78f8f0196170c4ad81eb04ee15bc2298c6d066a0d947e88f5b1eae0e2414780671685009e0028019005200ac595801d00a62db45d9800903d2009c2ba83091f1e114c1968351171e454c5ac80311685009e0f48019005200140158b2b003a014c0048f49009a2bd42578047178e009c5ce8bb3019601ec5c785c318da15bc4ad807f08a601040418bc916b20cc401981ed061a2f0438d811c806700145ac8277178e47940578b4304c20e3c5dd84b7096200ca03dc009019607a40028f4915ea2cac0298b6d176601cc23080db0b5a36cc7c3898f132607b460f893900f6114c037844b00fe020c057825f051e3354182407b8012032c00284af04061b3c77680b51781014e2ac8008803b00140158b2b005200645d9800900a607a40f18b1103f200745b684511e1e038c2ba401d800a00ac595805303d22c4400c8bb3005200240fc807b15ea0cd40ea8a4b00e612bc05f8043177632fc11880d701a6246461f8c011a22349c0bd878301ca00743a1407b80e6001400490bd20722db42cd85c9171e3ab41664053800a00ac595802900322ecc004805308a2114c5b6807b01920c248b79153065a2d645a180311e1a2e3a03dc00515ea0024029800508a22db42298027095e011c5e38e47175200ac5958b9d00322ecc039807b01022f046cc8095019618745dd834917910256185916f22a60e245ac820b168502060028ba9178e1ef4087830922de0cb48de810880f70024029844b000a11445b68453004e12bc0238bc71c8e2ea40158b2b173a00645d980730d822f24884865f015a2f0438d8b1103f20cd445f80a317762d643a1916f20821f5c065807f1b3a01ba029c027000a12bc0238bc7175200ac5958029173a00645d98073001215d406480cb15ea1b3c3668c931dda2f046cc8bbb00a62db41a490f680a700247878721171e2c444c68ebe8057001400c8027095e011c014807b00560204004843515ea2f1c5ce8bb3149601cc2ba856f0196166c40386cf171e20b4756874d19263bb45e491090af62f045dd91cd095600f40298b11117e036406a81f309150206004843515ea2f1c7238ba9173a2ecc228845316da29fc8868b59237a069c3268eca805701ec0028027173a00645d98073001207ac0f481e301021144229844b00560254027806f1e5a0d1c3db816302350206040800903c607ac03d8029095e15d42b7809500fe3d1c36440818012078c03d8029000a00645d98073095e1b0c36385750ade201c065807f0b362e3c7568bc90c3a324c72c91cd159501ee0148005004e2e7400c8bb300e612bc004807b03d215647a4802b0ade029c2e18081171d00ae0f48b1115ea2db4021802a814f00242ac82030e561b22040c0050052002403d8f4915ea15645b684af008e009c5ce801917661b1c1018bc1179241f426b407b805200242ac8009086a12bc0238005010202cc1a291850196201c03d8bbb1fa63b742298a2680f700145b68027173a00645d98073171e2584230807a810300145b6802900322ecc03984af00122c44040815b0d9e1b345dd872b02aa324c3ee87db0aee0c2c7c781630d76166c5c7865b22822f22040c00516da002421a8af50086009c5ce8019176601cc015c43d16da201c5e48b8f12c2412c2308efc805312bc0238027003200240158081005246a408a8645014e1b3c3668c9320761caa053c005010200a48d480090032009c257804700560454322813b16b2360c7528b9d176601cc05385d71622069438c86cf178246443a68807179231f43f78b8e8053020401584af008e00140138b9d00322ecc039800903d6078c6c18ba900522db404a85730b3606542e487b7171e3ab40318ed51cd2) (q (ReplayFast.packedGroup 6 0x4094053401d90ea007208cd12f182103fe08c80fe80330cbc00c42398dfa1e3a11bc41d004908d617c8024846744bc75041bd8bae06f2117c71b1f990246239809081271bfc049400180021682103c3a3040d08a643a8626844f21dc3354225a19e009210fc5df0ac508762eb86a0843743f4012402384f6008a10cc76d24f1085e66680248427460c01242118c22006a107c619003507d60be8195027e3ffc0b940b982fa04fc0cc86f703e900ee01d80b8802b00547684165802a0592106c0151d59014600a80508417005490d4207802a0c4a101c01512c107fe00a895883fb00542dc41f5802a22b20f8c0152315077e00a8d0883b7005441641d9802a17c20ebc01520f9073e00a9108839b005450f41cb802a3c520e3c0150ac906fe00a8fd08363005487941af802a44520d6c0151a5d069600a8f588347005453f419f802a29820cec01506c9066e00a88a2833300545884195802a2ea20c9c0151495062e00a8b58831300544544185802a2eea0c0c015165505f600a8bc082f700544504179802a22920b9c01516d905c600a85f282c700545c7415b802a2bd20aac0151011050600a872a827f00545d9412f802a40cc5958a6b16b101563a280550e8502e605c814c8243005445180a6823700545c78f5919f902b643980ac822b123c30240fb9116294207bc0431e3d035676a80d5131503ce3ca80ea81db27fc48680fc81d7197c06a8e5c81bb03544ff409789fe025a06ac90d0c3e03f2069cdff00dd02d634f8b42809301245e440a19b2e1d243a28aaf0a4e0baa048c575076a114c3638eae811f39046e1876102121d0c02a8380808b1d843a28d730e862b5c84f401b808a2ce400a80f7003605041d183130011011600a8b9d00362d3c022833d067e2c1c575806583d233640044045811e2e7c00a8b9d01ee2e5402285b30b7616fc5ba8b6315d611cc85e4045801201940478b9f00362d3c00a8b9d01ee2e544448ba1078228dc022881908e627844f589ed01a623f46ac88c51ad63be46518e491e22424c5b18aeb034e004c20280ed05520e72032c08f173e006c5a78015173a03dc5ca888917420f0430d80090ff20194022881913c227ac4f688fd197223143dc8d6b1df23924349909308021014575838907160e34154851711ce24ac04880a0808b011400486f1024236145834091802a2e7407b8b9500362d3c4448ee51e222e645b18fef22f101ee2e28efe80cb03dc5ca8015173a16ec0238f1116c5006e00a8b9d027e006c5cc83ad01e63b9200dc0fb0036045405a8b9b002a2e7407b80dd170a1cb45ca814100ca2ce40488b2101aa2bac7dc833900f62e82048c8050229006e07b8015003621ec0758b9e80372e8400a8b9d027e037407b8b9500362c845c28015173a0eb404889e111fa046c4028b96812300545ce87f9025e024200dc015173a03dc06e8047170a2e540478b9f00362ce40758ba11c9624ec500891f195233f43fc881915d62dd419b815a81d703dc5ca8015173a22146638b9a8037023c5cf8015173a03dc06e8047170a1cb45ca801b00ca36544318b9b160e2e8454f83370f7d03760758cc7028103563788015173a00dc5b18705160e041c85381e901a9019644a80650ef20372075cb9b01d602d408a40eb81ee2e5400a8b9d173622140aa8141075a03ac5d0816313d2278460f88fd1d322ce46ca8b072122200c5cb4163802a2e743fc881916ea0ce4239909315d504565cb8015173a04543798b9a82ab201c5904115802a2e745cb86fb022904be07b8b95002a2e742df808f10322e7c1a0816306cd046e437895e81f703dc5ca8015173a21bc5d040f7802a2e743fc8b7501f603dc5d04109990e381207dc11b02122d3a07bc0f71642201407d811b169e00545ce887102aa2e5c3c5812f13d2278447e8859183e05c442d412f96c600545ce86ff10e21fdc40c812f173d05c607d8b970f1605c400a8b9d02aa2d8c08d8b4f07920f1c3488d7508ea14d40c384f682e305545b18015173a03ec37f8b7501ee2c8408d8b4f10e22c1c08c816901660d143868aeb01962e5c2e08657124a27a40c48c1f19363cd45c2816b8b86256a07dcb9b01ee2c8407d8175160d03ee5cd80f71642046c5a78015173a21c40aa8b6316ea087c382816915d6195c4f088fd027e046c5a78015173a21c466180fb041a06245cb8c5d173105a62ed834712e903de00a8b9d0fee05545b18015173a05a437f811b169e0f14199887116ea1a445cf8f4f06fa2bac32b89e111fa3fbc5cc87691f9603da0b4cb9b011e318c5cf416586160c1c0f48be482c707a4583415b82262c1a0aac015173a1fdc0aa41178766045a0aac0091e9e15620a0c015173a04fe3fb8b9e8263154c38c87ea80ab09a41318055001e130c266879c82470f743f44121802a2e7438286fb16c6018c5cb411d85e20d44210411b811e046a05ac015173a1c0437f8b0716c60d4405a411b942a2e7a08ac135160d03de60088fd002a2e747da80f6821f06ec2ed843f208243fa084c015173a0cf419f8b0703ca2baa075c015173a16cc2df809196ea43fc575408f802a1fdc5ce4063933a1c2c22886cd03c620143858c7f011e1d8464987731a42177c2ee859b212a185422880cb01d615d4031815f060e0cb48848f710e4e1fdc5968b9115ee036c5968b911756) (ReplayFast.packedGroup 6 0x2fa042c017030a201409f80850f2a0122042c0170e9a01c444f8137100a021400782e9019a1fd209bc54b0a5a1faa042c185027e196c44f808504f61a140db873d0092058c4fc813105de06640b986fd055648541018659053104ce37887070e3204fc734817281fb03f409983e281fb03f400781338a9625e409d40fd913e06cc645405f802e017c03840f385d20b143f840c18e0e12f2051c7fb0531027e136829880bf0f6c44f8343072e330421081eb03c60ba41378fc48083087c038889f030a064c3a68783002a1c1c25e87ed0fd605bc1778551091a01bc0a5805e8043196c148401780120604038818503261d342af80f302e6005c0c580411bc2009406085230e0e36e48e780ed129638d40f18199054201fc0a5809f02ae0594831854702c6080c702815b11d6036c05a804300420eec05140c18e9a005c02080f3027e062c0b98181032e066415086fd03f204fc0c0804903be00546114041802e062c0c08071030a1d3410f817d004a191c02481df04163fbc5008933008241342b740418c8e170c2ed816302b6337c7e580b4802f01c400b821f142a009200bc0710082054c020874d002e07ec2b940418e9a005c46c80f302e6060403885c30bb6058c0ad813f1486062200bc0f300e206143a68453002e00943ab8755008241040c085db02b6170c0b1817301fa36e409f8a430182066207ec5db02b6170c0b185670ad6166c229818103261b1407e82f105de066403783350086052c0dc816d0456241c024814b0d8a060406d83f30d2204cc25e816f026e06ac46640fd81b6166c44f85210fda1fd447786a70d6610942148123058e0cb402480b5001e09140c68937028e0842020c07101e61d34823804908a603f409f889f02e606040c28015026603040cc86fd03f239ec4dd8c1f1272280c36581a903fa01bc14f80410ada45ba020c89f039a06cc0dd815b066a01e405a825b0082003c3ea91fb0d6907f60dc8649039b109435c83b9196d06a644f82ef0fce360c71981b90d7d030644f80c10e360bc44fc804d0e7a0b14121413388a6227c362813305e227e4117873d058e37aa099c6c503aa04fc229844b113e06040c281990dfa07e473d89bb123a04cc3f6873d058e10940dc894a82670b2c177822d00de0cb423140fd88961c1c6dc80fd0c92252a07ec4bd0366021444f86b90d7e3aac38887d905e2419410a86ee81e701c4071821f1892009201dd08f08961724847903909f60a548d4815f03c600ea048c307061607a40ce4071809200240ca81850e9a01c404880250362087c07980b5026604fc00a8d73039a05cc378871b035206640b1914d01f9073609f8d7302e604d40cc86fd129638ec19681cd068606020e6c3cf189506a609f8f250dfa062609a8198826736e40f1870701da148c05a81b1032a200c0b1894b1c6a01fc8208e3b201240bc196815b0e6e0602079c091004a087c038874d01e6200c6ca811580c6148c38380ed100a0e6c6dc811507be0f743158215073241946d584150fd504563838db91bea03b41c08139129503ce0488025043e06c40388195030a1d3409f801501e604540b1895f140224cc71e8d9504be056c0cc813305460602099c1f9243d045609f874d026a066408a8d7302e5045637e81151366307c4de8a0318ba0ee4002873904963f1208acd2701fb201c0c040f3827e06c401280f3032903b622586c8812302440d4807080c301844ff82de80c3197c0028795121a26f407e86051c9a1ce4275812b04a209fc129836b00c208ac221811510c20e7450284650a3102460388185032a0a1c32f861b0ef205f40e680ed19ed01c6099815b00e200940648090826701c40128133032a06143a680f9040e11cc80f80b503fa0624144813f0a463aba144c2af03160f040d3895718ba0e3450282891ab23b32144c7bd03260a9c1448060854f062c1e081930f7a0abc030896904fe3b9a038c835043e1d34038815b1ae605cc41881790316065408982a7033204fc00a86fd1e4a058c0e0818103be0a846254071830a087c3a682a9055e20dc03842af81f2062c097833b02ea0662038c83102f20a9c09f818b032a069c099807112ad0ab64038162854f018c8e782a680e3062c0ca81a70266077c156869b134623f46e98070855b077c403820c855303e46b981a2854f36e4291870703d60382152c7530ea2074a030c06113961d7a12fc28d051601bc0f582e304be250c8a942818de21c1c14042a3868638ec09d84530ade35cc15141fd8b3607f447f81a28547201c0b842819cf604fa124c2810492003a038c805027d011e023820302d201c211bc23715ed087e0c2874f02f9038e071821f0203324c6b940e381c603643bb810085432f6c0c0832f03310a763e584e50f9d0a6e13482ea803b1bdc00e40eb90d203aa07fc70d01fd015682a8054852f01a420f42958bee195200dc61700350a4e307801a8523184c00d4145828a006a147c46f00350a3631d801a851718fc00d4137826e006a09ec13d0035050e0a1801a850f18f400d4283898a006a140c689003509ee340801a84ef19fc00d42738cfa006a138c6390035099631a801a849f18cc00d424d899e006a124c6870035091e260801a8483134400d423f8992006a11ec6f50e9e21fc3c2853f0f92274c4de80051c39020e1ea8082814f)))) (q (q (ReplayFast.packedGroup 6 0x5ee0e6817a82f307340bc426f839a2cb2012c1cd004909b60e68b5a84bf073457b425b839a2e0212cc1cd178509560e68bb484a707345d54251839a2f2a123c1cd16dd09160e68b90848707341db422f839a2c4a115c1cd1689063614687650319088e08383812142048c124824d041d08562e1824f04e636ec7f58807013508463378e1a818303044ed42098e8a1d9c3f682b505e504460889016840f0ba40074107827a380c08341338526090409942059006058a0dac6fd055504961a981b5018a04920fec44b051d079e124812b82560a440a1800e81370a4c14880ef013507761e7805283b30d1481a41cd907e00220e5c1df10b5070e1418500836f050c13d829080eb0a7403a41ab957e003a0d4c27b001d0686147829080eb01d43e7409584d602520c7c9310f06242c80d4021824e00820c6c23f0036041e08381431805062610486ee82cf061400b805282af059c0ae81530ae9016e0c0804902b602d402d816282a7006c75182908297197432f8b92828f0f041a5414582e215c209bc28300fd04c600a8052825b0a845ee818a82570934149400d8196473c3868d6d08a6112c037807f04120032094c23f0e91015602a8bfc823b0e5c0608a310246003c0a18380820f04f407e8e31028903f612087428023030411f8d5d00360a4c0c7801081b31bd40958129025a08ac15d85891baa0f0c22d86dc81a30b04007827b052502f61268297017903063d780c0818f14d43c88d4b0ced03061268742817b02fc054c24d04ee0a4a04cc95b018e055a042c23f052501c637b86f3033100f612785588003088c47a8d19021646340004027937a039a00bc74d00e2005c013821f004a09b414c864700922854427820b100a00f4403813f142a062c03e81850c8e05f40b18c4902e61bd46288461183e265450183c123de3ec405a865b20160e9c1498291048e0a0c0a1837b028a0814007403d8e9a01c400b8027043e00941368299030a2014323884f07122854105818b009201f4403816302fa066416d813f0dee1d340248647032631240b9814118a2118421c89bb183e26540ad88c514060f1c1e4803d080e19dc1bb81a10549017e03f8913015e09644ad40418b36170c020403d867603440c54027802e201c3a68071004e0214060803d00be0a640248163027e038c0b9865b185600940c2818b002a21ac6e98a011a32061c0cb819880bf1d34038808500bd00f606081850e9a01c400b8027010a30ac0128757027e062c04c8863009200540ba81990152002405a816301c605cc23086fd0892047401e83b90b36080c2b7857118da114c0638d87017902a60b1813f1ad6280468c818701b1026606081850e9a01c400b8027010a30ac0128757020e026405a804902c604fc0c5801510d635ac5008d19248206640c380fd02e502660838163185600940c2813f009206b400a80a902e6118409881370cde3ec4500891f1a3249846288099053104de0c28293026e176c2b786b50a9623ba09bc291027a0a4c0b98461053245cc2cf803d0de21bf4368819903ce07740378283026504c60b1817308c2080c01e8099014500f636e8449007a26cc1dc89bd06fe414c149410782c630ac09f8107009206b400a813708c205cc2a981310d761ad40db85e520e104de05a8163004a062c0c2811d00120266378816301c603b40b986fd033227ec099866f1f62281404c859b1282080a099c1450521047605a86dd089226cc60f83c7079226f45018a1d1f621fec1ce829305220a6449184af02ba1ce412a81c3028a0a0c2a78650820f058c6158185027e017c14c80e302ea05cc0cc84610dfa062c02481ad0782112202fcc2b00bd03f60cb85530e3238d487040f382c63ec468d818681b302a40b940c1900a005a054c0e3001102261a38d6e810b0024013801700e21d3412786471b06201c071808502d2058c0b98203009206b433788591402247c825813f03d636e2042c805002a0122013c26d053201c401380170c92191409d402784da0a640428071002e1d3406c802707c20f8c20584130a96447429380a901f901061558162804f005c403804100e203640d9889f002e009c00782e906861082013c0410e9a01c406c81b3018209b414c8085113e36ec00b80890686442c08e902f00ce078c013832a808306143a6807101b206cc060813f04da0a64042889f1fd605cc20b80f30d6a1fd488e859b0b861bc40b180410a4e0124155829281e701c400b854b100e010206cc26d05320214038889f002e1aec35c854b0b86010444f86bb0a960f8c2a8842505d203f205fc26504e201ba02fc7fb004901060208163010a01c444f8017030a0a64024805f019a043c82083a901b2080c32281070a46114c0b986bb033204fc0d986fd0aea0aac20682908083157c0b18085002e01c43a68049075a03348208025008203cc05f859b17a2072a079c89f0d76076420b8cf2817f012444f826509f619bc46c8133193e1fac17487ba810b01c450a8017004a021437887190e0e04fc38d8199009e02fc4038049008205cc038801707c20ba4213815b0086061432d889f0e9a058c10189f1075e14c406780f306860caa05fc18502e6196c038889f002e1d343b8804902c6010490a8299017e003c2a582770a5a3d441558d830b36385410140bf84f60aac2cd8203069a) (q (ReplayFast.packedGroup 6 0x5240ab8bcc83ef027400441a1900a003a0c1c00f02ff018c004416f91fa00b40a9c803048903860bc85e901c10526147815280633d8c36486cf1c22360c2ba856f00fe07ec1808303098e00c20a2c3530bb625d2018c0311ebd00464a58011024a01bc16782610dd602ba090ce611dd9015e0089041024204941678bcd0dd6032c02b80ae824b38440fd82c50ae9048636580ed129608640f1807f0516200c804814482331c1c3e240f18b3604940ff409d8a4641043838e3500de032c5e682d505160c1c2b88353100605c204dc7071c6a1e942778ea71dee03c404e880312021bba045c5c321263e3c090856e802301b4146801080eb4904885902f0282078c076807e80c303242ef8efe8053017c122400f813606b43fb825504560944143800f0576096411986f3124a28045018a070012166c68c8ca91aea23148aa86dd0052044c4db82e080530964379826d04f608bc08c8475211a0b6c0fb82850a0e121c1c6857d00e9003e3fb825101360a1c136822b04aa06b4007800900c2091c37c802904de052411782af056607e415e8019127215e475b827104a6022c4f687831226256c32b81eb04be0324154830a8293026c3fb8255001e00240d6822b04a20a1c030824700521be463281130542097c73a8dbc805305d4014822e80c3002412a827b0e32038c22882531dee0a84138806100a500a637d8251035a00a432b82d702d2097a014c9e111fa201c0d5400f8fee095404d80090052003c37886f90df6091c11780e30c2a47cc15c400f8fee00a4137800904a2026c143822b04aa06b400782a104e236f415e8053140208bc3a68ca902260524170400f805200243fb825101360a1c12a81ad023e31946b982af048e0acc4998939140227b400782d6805300243fb825101360a1c136822b04aa06b40ba822f0df605bc15082711ad611245008ca91032166c0148807058105be12a8175045e1bec3de811f100e35cc12282470582011c4c189731d82094c4f489e102d225ac60f88fd04be0ac4164817e820305a40f4857b01661b3c2b5812081fb060c35d400f84e615e43488dbd192e328c3c187a101fa1d143a184f7047e09340b7800f04ce097405f81a100dd026e00487f704aa040412c86f30576075c04d82510456069416c826f05123a4475b8a0103f232a411782cb02260b86123865704bd0b663fb8251013604040eb82bb04aa096437981a502d2097c4038245155616bc3df41a584a6197c42c8a0119520b8440c410180121fdc09a822f04aa040402f80e3021e0334122824704be290c13741018fee04d4117809b04a208ac12a81cf04a6197c080826f0e26347463041018fee094404d82530cbe073c12a8135045e1bec40382170202206467f829c813700243fb825505b2096437981d704a20b8c01e824f048e3d2412f809b0cae06944f48925183e0a24151811085c71fdc16c825904a2095416e8289124a0b8610b826504350b760bd825504b21bcc15d81d704a201a409d8453051a15bc2cd881913c223f442c880705490b663fb822b0012095409a822f0df6094409b826f0e260af449c827113da047c6b9824705ae017c0aa42d7839e458412942a3868638ec103813a826f04dc151829e840f114c036876b037a070e4a586cf03d205020d9c453051a15d42b78c7f1ec612840e1807e819b227c1a180cd1c76324c09d84530c8a3d8c2ba850100fe12fc36783e30606108c21081b3040d04061a18e3b02010b560fe823b19260b54167c45308961b1416742d5849e1b3c2ba81fb00fe15441418f5e83fb093c0dc83ab019605b42ba8bcd03f904de06683431c76093c649813b08a63d8c28081370ae907460e8813a853f0d0c71d8c930276114c1468d7303b5030e0618b0e848309041474069868601a41d590db24820bd20e8c06d1dda08fc6ae405f8b86244c4ad806d02760ea40f5889f19260bbc328829f03a245bc02f81fb0ee230cc2b68a171056405a151c265068638ec649813b051a0a8a167c07f22dd09961a985c912e9045e2eb811681a30a347ae4085851a092404240bd84ca1dac11f80bd01a1002e0059048820b041479441b7836e02a400742cd849e156404d42cb8bae26da164c67907a6217212dc9b7048d07863fc825a82c321940b041ab850e00b4122416184a20a24432824504be11b4137411184aa091c12282a11a0d03be07781ab02a903be12780e3100e170c7c7827301360b241498161013203bc0f081110b31026e12788070b8609cc04d4161992605843ef42c9849e170c13985d301350b1e3d28208858b0a2c03742c3839e09541528dd304e1034e4cf80d28357093c0db8107015206aa0acc24f036e02a43d8800f024605620e6c48d06ee0f5442d403b839a00ea11bc1cd046d086e0e6821a824307340904073839a01ca045c1cd01150b060e688ba857f07348e942bb839a229a11ac1cd04690ae60e68ff4856f073423c4217839a085a15ac1cd222504660e681188567073456d42af839a43c2109c1cd042508ce0e68232855307348dc4225839a0892100c1cd04010a9e0e682e0854b073487542a1839a451a0ebc1cd03ad073e0e681ce853b07348ef4297839a45f214ac1cd23450a260e691d0850f07348bd427f839a100a0d8c1cd036106b60e681ac84f70734527419b839a066a138c1cd1779) (ReplayFast.packedGroup 6 0x24e44f48a03039a0014153890f06361ce40118103046101760078d95023e019c05b803101c2190c167821880971fdc1288029057600e40078d9502ea00d40d2804b072e095463882a3100e04ec138824500ba01cc1558246806b00a43fb8039001e36540ba825104be00d40428297183e27a41538657043600f41234085801e047c032806703ce021403ac0890ada049201ac039001e36540ba839705ba0d0c63881570156037c4ad80750d561aa401a40298fee00e40078d9502ea08bc12a825101fe041c13781f9021e0a8415a81a50cde00a2087c255001e3654117826f03f20e5c01c811f016e35cc321823703aa250c185410781fe1fdc01c800f1b2a05d412883db18e2033464981a50f06015415040ff8fee00e40078d9502ea094409b80c30126017c14b821b07f103f63838c650ec201640bc82c681f3381407c40ab872e31c4817910b027642040f180ab051a0a0c14940f987020dfc09e8a12812f02f41278e05012d02863b08de718ca041c02c80a103ce092410784f11c0903862e1891302d5037e03681eb1ead00fe0f4871b032e00fc64980cb22a503260838059031a05e40228edf07ce300a062c5c3122622044a181eb02d5030e09b8154811b02242ba4067801e36540aa800f00ca0e5c01c910b06860f6c8408067011a0caa02cc059073e041c1f880588153066c07e409781520a6c0db40958256006c458823f1dbd024e0c681071c0a42841c281e704c60b12040c39702ee0f7c04a406587ba09a47e2403980721fdc12c8065012e1c048f4822e80cb00e43fb80ff04da082c049826f00ca020412280c513c223f4061408180ca003c04c800880cb1fdc0408065045d03163fb824501fe024c0d080390416089440c80610b56091a04cc0990075020607f87f704da00e412c82db0126068410580f9018a095440182450102089440c8129042d020615b825113c227b447e88c519460202062c7f701fe0944137803904b203a4136408184de09b412882b7045218dc4608fc101021012061c99704a1024e049800900721fdc12c80ff04da044c0b4806102de08bc129824705b613a2049c74d001200e43fb825901fe003c089816903821edc06f806102de094c08482470296186c04940bb819202ec0368a0c817705946c18108812f00e46af91f3012e030a044c28d051638848a9403981fe003c3fb80390112043c0f04089811200e43fb825101fe06b412a8117048e02ec12282c10b56002417b8169056d02ee01c800f01320022044c0390252002201cc7f704a2003c05d80ff02de08bc0d682530072197c06282550e0e38d408b824701c21c1416b877513c2022447e82b710b9045e0308008818b094c37d800900c200ec123824505ae33fc76a4039801e02ec07f8039018a045c3838e3501c1045e00780bb01fe1fdc0b7822f0072091c38282d713c223f44f48c1f018a045c06f8008822f05e412881ad056e0a5c42d878302c102860bc81071bce058405082490e82083a087c8050e0e38d406485231c0a059204cc5cf0192423c04c8453141903163b08c93074204f40628bcd1ee1037e04487b7051a042205dc3572131016605f8116807305e48f980390ec2043c083805902c202ec06f8c0280731c6401c8e351c0a01bc09e80c5179a09d2094c24f1e91045e083801b036e08fc1bc410f820e09ac4cc8e050eca04a201bc03702a903fe0078e3d001100de1cb8222801f003c01b81830012003c01b8065025e0cb40f480b30af6490410086510196013403f81c5048500de01b8008812f1bcc8364037812e003c01b87f702e901ce32285d700c63c442a6821d022e31b471181e30832442a01bc097021e003c1968037009e03fc13287f703b601cc402825481ff06ec65940978012025c07f800e812f002404b81a9001e07940d540978012490482083ab0352043c16582a308a6025c0e185c30e9a09fc8e687f7022209c4013c027136506a63d5800f00ca06a40d5c7f7039106a6032810f02f615ec92080692082201c0b88009012f114c04b81c2821f06ac08781a9001d07de1458570821f06ac007810f0fee076e117833704dd0726137833904bd043e08c810e835720140874175845e0d0412f410f801e043c0ba81a98fee0686136833304dd05d6087800f02ea060e3fb816f84da0cf411741618e861d14104823f049a466484f410f801e1fdc087825f06820ce4117817504dd043e3fb800f021e09bc19b8135045d043e08787f7006e002412382530b76201c3db82a52082001414e829f08a6262c0ed890d1899055e12785d7022e15bc2b8844d222d051e13b81a880f3227c10a40598e32373a007c0590fee003c0eb81ad04a2073c03c82450306091c2d581a103ee0584087c10f001101e6401800e80bb091410985af0f6e097a02cc7f70456003c128814704b2060c12386ff03420a2402c8803048a16ac61b405984de1bfc1288803048a16ac40c89e313c2242c47e8c011aa23cfc1648fef00f2397c1ae80771206249c02c81c904ae09f402e8468828f1fdc128800f0306091c0ab81a104de0a240b780090fee09b4115800f100609140d585ab028e036c500825f1952044c4b9822e82df091c08c822f009e1c140f087071c6a148c0b7806f13c203c440c415783060024007809b0e0e38d4291806f01960a2c2ba844b0293))) (q (q (ReplayFast.packedGroup 6 0x6640278bcd205e03c40c08049002e05140708d830372056c0b1857502da053c22581390169005e003800300c61c1c01785232082012481781811c6a01bc08c804f01e2066404e81cf2012056c00b816302e2036c0a78571069602d40af8f1c802f200c0014015800e08340ca815b033e34aa001c009001a001c0108017009204fc01f8199000606b400c801501d60654071817301e600340038049002e006400a80eb032a000c010803f01c20e7c0f58807037d00660038003035a008401f8199002e012409f87611ae605cc37e801902c619bc2308025005a1e0c13c402d800e058c3b08d73133e41546c185d3011e080c1dc82f6804b001c024866f0ec235cc0b981ad032a00dc76a87831cd90066003813f004200fc0cc87610006062c00b80490132201c0c080b7033a190c06280190329000e0068007004200fc0cc8017009204fc71e8003030a0054075819501c6017c0b9803502c5000e0038017009204fc3b08d73004a001c010803f033238f40ad87611ae605cc021813f0dfa005c024805f100e06540e781810cbe07e419a802d0f06300c42c80811402194400185ca805b1d0c02a8ad70246440c71d80d28043002400380b5009204fc0168021031606b46b58a011266346401d80390066058a01dc00700920f040b34033800e062c6328199100e07c2010c00d000e00b400b8049027e04d401080330332058c0c280eb032a038c0a28173006b080c0da402d800e02d400b8049027e00543b08c651ae606640b98033031606b41e0803502c6118401682f7140206bc101893302d207c201ac00700920054019818b18ca06643c180b5002e00d42e180e1122607ac40382a9037d00d60068007032a00ec32f912902b500ce00387611ae6005c024813f004200960b18025000e1d846b9817318ca06640a280cd02b6290c0c04025800e00340b1866f02e603540ca4021800e02d4403805f04ca06040ca81cf004a056a00bc009000e00840198163027e00fc0cc8035008a061400b804702e6009c0c340478e321144017808c808b008401980c30192055201ac007004200cc06180490f0600540778036804300240038049016a00d40c583c1035a00cc0b1813f004235ac5008d1902ce00e6003876118ca35cc0cc818702e500860068007009202d401a818b07820e3c0198163027e1e0c00a876118ca1d143a18d730332092c11f8173024a1bf4230843d006e04a4127815b04063bc44b389651216231c0108370806f05e402240358012030c019c009000e012401a8037014200540c281ad027e00fc0cc8807039606045008d19006639ea01bc007006a06b40c58049016a0f0401b8185002e04c201bc00d000e012401a818b016a0f041c781ad027e1d8463288070332060409681f103f2063c75b40358012001c09a8199009204fc09b807904ca06040ca81cf02b607e40028025016a00dc0c28017002a1ccc4df8d190dbe00ce14086fd0c2a05ca012c007026a066419a813f03f20fcc02487bd079e0c5c75b8935126600543cf87a1190228043b08fc31ae601dc0b9892d0dfa03da007c007032500360128007800e1fdc00782590e0208bc0068008801f00243fb8033000e003c031803f048e1c14117400d801e07a401991cf1ada13f48a9803900c601340064033800e003c3fb82550de61bec12c822f007e0782017c0cb047500a60c8888c804738141d0820680170e5c776802f1cc1001e00487f704a200e412f800703fe008c13781c9001609b40d6881913c2300440189890489002e3fb803900460724137800700c6091c0ff825104be09ec0078d95045e010c014825903ae20644f489e113d635d44b588fd117a32e4019800b006a09c415f8cf7227a14ec082837703a6011c06d8152808f091c12f822f008604340a88234806b003c6ca80630072097c40182450422036c0ac811d046a05c477680b103ed00a60078d95072e018c01c87070a4638d403788030196045418586c70ae615d4324817080472014003c7f704a200e412f8255004609b419f802904b2001c13782b7124a03a42cd85c104b608ba003c02300521fdc12c803904be09b40d6825504a2001c40382451d9e245c5554007806a00a401c87f704be008c136833f035a011c01e82cd048e001c14a40478fee00d401c825f004609b419f81ad04a2086c40c89e111fa201c16140358fee00a415d8023035a09b4128803904be003c40382451d9e278447e8fb110b2025c1524029804606b43fb826d04aa094401c800f007e00a4137819d00960954007803f045e09bc0fc8039023e02dc6b98643046e07544a18308805300a401c87f704be008c136833f035a0954128803504e2011c07182470b820aac4038244808f1fdc12880390436094c40c891705bd00d601487f7004606b4136825504a200e412f811f100e35cc12282c1008e3b3c3378e768053003c01f87f7004609b412a8251005209bc01a804b84e20a5c68d8c66806b00e4007809300b20ae2014c00f004606b43fb826d04a200e412f80c9100e091476789e913c2307c47e811101c60b0a011c7f704aa094401c825f001e365411780230362075c06680e300be09bc1238a430489008e3fb8039001e36540ba822f04aa094412f8029057600d40d2804b04de07e402e8271052e0ad44d989bb183e19d433989bd123a) (ReplayFast.packedGroup 6 0x140cc81d7009200640c083cf0022062c096838f05b6164c041902312a2253c4a6824b1266242c47e8f9319ba32846df8ca31fbe033c0f68127014a1fec0578051053210ac03f814c8023001c02480b50032060400a80110012001c0008005033205140ad81ff029e0812008c007002a027c00081fd1dda004200ac003001a001c00c8181009202d40eb8195002a197c06e8c60802b000c0068007002e065400c8181009202d40eb801502e6006c14c8629003a058c1068f9f1275007640180008037000402b876b1dda4104145812080332014000401582fe0002009c0bf026500160008007001a1c348e781e91c323bb400291530196028a002c009000e000400287ab0316076408981ff1006016a002c0090002473c77687ab1ada076438680630226112c065828b012215c4401815d0522006c713858d0e76062444640018012005c0068007000604fc00281850f0a087c00a800104160124007c1df00a500160068003000e005c00a81810002062c09f8005001e06640e38071025a0b6c0fc801302e6050430e821900d6032c1d0915302ca07540ca822d13ba339a009c003001a001c00a8001001e071c05b864308a238442528154801f005c001800d000e0014089815b0762003c0b981e9002a0604000818b041604fc024819b03be1e2c42d8a0113fe33c448a8163011603842e1861b0c8a38440538f6f22a602d2007c00702e606540018007002e04fc37a80150002082c02481df0f16119c42d4005800e0034001801500021d3400781c7000a006405d80230282067430e80ed08c5001600b8003000e00040c5819905b60054096813f0302082c02481df0f1600142b089d103e9003e3a681e902260f943678013001a000c003800f002e114c0b9815b0eb21d6c00a81810002082c09f804903be1e2c42d8a0113fe3464678890b02c6022c127856d0122454c1c480b501b236fa009c0070e9a07a4367843d1b0a1bc41f2817300020054089812f02b606540d18003000e005c00680010316069c29f87590eb600540c0820b027e01240ef878b10b628045028a071b26356446284950026089c75e82d30c5e007a00ac009001a005c003813f009200540b980010316007405a8025030a009c0cc82390559009e0068017000e000c09f801502e6012400e80b5004a061411e819502d21e2c37a800104160d140f480b324823cd47ab80cb01c2360c4ad81630212010413c84f909e6196c054820e804b000c0068007002e00540b98001041604fc403816322be06540b480970406447a00ec003001a005c003813f00921e2c000818b04160e3c1e081ef0076281c462801d02d2056c0138199068a3b7401240278006001c00b818b0416209a012c003068a04044e08fd2803b005c003800d009204fc00a8173032a457c15640158012005c0038015027e0124000818b059600f40cc8019003a0ab200cc0070006003422885d7043e384406b40158012005c0068007032a04fc024878b0002062c2bd819900e20b6c0028ddd055900160018007002e0034030815b033211440ca818b04161d3410f8f631c2212940b18a0b140a281c6ac88c5002a20ec07d40018006001c00b800d027e01240eb878b000205cc37a80190302001410f8185004a36540138198804b001c00b81810f1600860ee80b4800b000c00b800700320604002813f000205cc37a80490f16075c010819903f200942548162804b000c0038001027e05cc0028021028208640248009000e003400b826501c2056c0ca865f0c3e02b200cc003000e005c002800102e604fc024878b03ae201c2048162800b001c001800d002e04fc00081730dea01243c58019043e06140128199000a009c0c04005800e00640008173027e201c0028162804b000c0038017001a04fc000817300320614024821f03ae1e2c6ca80b5000a058c40381dd03010016003800d002e06140028382803300940aa8017000e000c09f8021033200940c081f900020504024878b03ae0024003818104ca18740ad828b066a006403281e6804b00340018007002e00040108141043205cc0eb8049027e0d0c40387e102c6457c0ca80bf05460a642cf8d670cb604cc148829304820742010c02b001100060018007002e003409f80490f1600840c08001043e0614012819900e2009e0138e7a804b0ec400440018002002400182cb08a2175c0188e111dda360c06585768043000400483431c7604ec03681bc8003005c0068007027e01243c5819501d600040044019800e060465780b48003005c0068007000206040ca813f00921e2c030815b0032058c106819f09cd006600b8003000e114409f80490f1627bc06885c500f606640fd8a7303f21d3477680b9004e0612000c00302f601a409d8009001a001c0018017089e065409f80490f16075c030857b03660344146815b033e0664038874d0ed6058c10685751bba06148f780b105a2021c45f8a0103e6088400040178006001c0be40038012001c00187071c6a009407081630042005c0c5806302e600bc02481ad0cde00640c089971402247c08d906302b50096003800d002e06540c5804900320604010847f0cbe0372010c0030a461c1c71a806f005e0a2c2ba844b0292005c001806301fa026a00cc8050005005e00380030a461c1c71a806f005e018c08c809d2082)) (q (ReplayFast.packedGroup 4 0x2c00880070032012403e81d7001e00240018005000e0004006800b0022005c009880302c636540cc83f300320604024807d03ae018c71e817302b607fc38180c71bde010c06d833500a6039c04183d7137e0d7447a8909021a0394085401380060014003800b002200640c0804900fa075c0104011800a001c0c2400b800a00340018007043d001600480030002001c00680170092002c0c581d70032077c002812d03320b6c00e8163002206044cb8a07118a0ffc1c48a051ab2280448f866f00c606fc0b981eb0236056c32c81950c3e3ef2008c007000201240058011100a004c3b58eed1c0a03e409e90a1070a22c439f820e8027000c0008007002a0a64008880503020074024800b0316075c0608a310286006c0b9801f017a051c7028aaf1332098c009401f800e003400b8163032a083446086290a15006e00080110182050c385872904321b2c227844500de078c01480f8802b004400a876b1dda38141458e60802b001c0008011100a012400580c11462050c04a828d00e9002e0048003000e000400a8019030200740b1801103ae38f40ad81ff01b60d2c25583b90f06002c02a40158002001c0068019003a00441cb811d0ed63bb43b680f9027a40241ef8123133203d4126888d08f6396405140118006005c0068007016a) (ReplayFast.packedGroup 0 0x3000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473586 : (runProg 6 (evenMask 217) (s2473586,get4 s2473586 0) p2473586).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h58 h90 h114 h123 h127
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473586 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u123 (R u121 Z3029 121) 123),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z919,Z3883,Z919,Z919⟩,Z1610,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨(R u71 Z309 71),Z3279,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1069 6),Z3963,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1797,Z2412⟩,⟨⟨Z534,Z3445,Z534,Z534⟩,⟨(R u90 Z1309 90),Z4036,(R u90 Z1309 90),(R u90 Z1309 90)⟩,Z1952,Z2665⟩,⟨⟨(R u7 Z706 7),Z3696,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4121,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2188,Z2803⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u123 Z3086 123),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z956,Z3910,Z956,Z956⟩,Z1635,Z2333⟩,⟨⟨(R u1 Z370 1),(R Z3311 u127 127),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1110,Z3981,Z1110,Z1110⟩,Z1842,Z2463⟩,⟨⟨Z577,Z3515,Z577,Z577⟩,⟨(R u123 Z1355 123),Z4068,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u71 Z1994 71),(R u114 Z2689 114)⟩,⟨⟨Z751,Z3757,Z751,Z751⟩,⟨(R u90 Z1513 90),(R Z4139 u127 127),(R u90 Z1513 90),(R u90 Z1513 90)⟩,Z2226,Z2824⟩⟩,⟨⟨⟨Z141,Z3199,Z141,Z141⟩,⟨Z999,Z3928,Z999,Z999⟩,Z1720,Z2363⟩,⟨⟨Z454,Z3335,Z454,Z454⟩,⟨(R u71 Z1152 71),Z3999,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1880,(R u114 Z2579 114)⟩,⟨⟨Z619,Z3596,Z619,Z619⟩,⟨Z1395,Z4086,Z1395,Z1395⟩,Z2033,Z2742⟩,⟨⟨Z789,Z3806,Z789,Z789⟩,⟨Z1538,Z4162,Z1538,Z1538⟩,Z2243,Z2866⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3237 u59 59) u61 61),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1037,Z3944,Z1037,Z1037⟩,Z1754,Z2386⟩,⟨⟨Z493,Z3390,Z493,Z493⟩,⟨Z1190,Z4018,Z1190,Z1190⟩,(R u6 Z1918 6),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u70 Z670 70),Z3645,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1420,Z4103,Z1420,Z1420⟩,Z2135,(R u114 Z2780 114)⟩,⟨⟨(R u114 Z878 114),Z3858,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1565,Z2265,Z2900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u123 Z3050 123) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z928,Z3895,Z928,Z928⟩,Z1614,Z2306⟩,⟨⟨(R u71 Z313 71),Z3283,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1077 6),Z3969,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1805,Z2421⟩,⟨⟨Z550,Z3472,Z550,Z550⟩,⟨(R (R u90 (R Z1319 u89 89) 90) u122 122),Z4040,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R u90 (R Z1319 u89 89) 90) u122 122)⟩,(R u7 Z1967 7),(R u114 Z2675 114)⟩,⟨⟨(R u71 Z721 71),Z3716,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1481,Z4126,Z1481,Z1481⟩,(R Z2195 u59 59),Z2810⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3096,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z961,Z3914,Z961,Z961⟩,Z1639,Z2341⟩,⟨⟨(R u65 Z396 65),(R Z3315 u127 127),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1120 7),Z3987,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1849,Z2467⟩,⟨⟨Z590,Z3525,Z590,Z590⟩,⟨(R u123 Z1366 123),Z4073,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u71 Z2002 71),Z2693⟩,⟨⟨Z760,Z3761,Z760,Z760⟩,⟨(R u90 Z1518 90),Z4144,(R u90 Z1518 90),(R u90 Z1518 90)⟩,Z2230,Z2836⟩⟩,⟨⟨⟨Z187,(R (R Z3206 u122 122) u125 125),Z187,Z187⟩,⟨Z1003,Z3932,Z1003,Z1003⟩,(R u114 Z1725 114),Z2368⟩,⟨⟨(R u90 Z463 90),Z3351,(R u90 Z463 90),(R u90 Z463 90)⟩,⟨Z1158,Z4005,Z1158,Z1158⟩,Z1886,(R (R u114 (R Z2588 u113 113) 114) u122 122)⟩,⟨⟨(R Z628 u69 69),Z3611,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u90 Z1405 90),Z4090,(R u90 Z1405 90),(R u90 Z1405 90)⟩,Z2043,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z804 1),Z3816,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1544,(R Z4166 u127 127),Z1544,Z1544⟩,Z2253,Z2880⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3267,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1045,Z3950,Z1045,Z1045⟩,Z1763,Z2390⟩,⟨⟨Z503,Z3413,Z503,Z503⟩,⟨Z1198,Z4022,Z1198,Z1198⟩,(R u6 Z1924 6),(R u123 Z2628 123)⟩,⟨⟨(R u70 Z677 70),Z3654,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1431,Z4108,Z1431,Z1431⟩,Z2156,(R u114 Z2784 114)⟩,⟨⟨(R u114 (R u90 Z886 90) 114),Z3862,(R u114 (R u90 Z886 90) 114),(R u114 (R u90 Z886 90) 114)⟩,(R Z1582 u127 127),Z2269,Z2905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u58 Z3065 58),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z937,Z3900,Z937,Z937⟩,Z1620,(R Z2324 u105 105)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3303,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1093 70),Z3973,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1823,Z2435⟩,⟨⟨Z554,Z3489,Z554,Z554⟩,⟨Z1327,Z4045,Z1327,Z1327⟩,(R u7 Z1974 7),Z2679⟩,⟨⟨(R u71 Z729 71),Z3722,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1497,Z4130,Z1497,Z1497⟩,Z2203,Z2814⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3158,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z975,Z3918,Z975,Z975⟩,(R u1 Z1653 1),Z2354⟩,⟨⟨Z421,Z3320,Z421,Z421⟩,⟨(R u7 Z1129 7),Z3991,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1860,Z2478⟩,⟨⟨(R Z602 u5 5),Z3574,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1381,Z4077,Z1381,Z1381⟩,Z2011,Z2716⟩,⟨⟨Z772,Z3784,Z772,Z772⟩,⟨Z1523,Z4154,Z1523,Z1523⟩,Z2234,Z2845⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3210 u122 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1019,Z3936,Z1019,Z1019⟩,(R u114 Z1733 114),Z2374⟩,⟨⟨Z475,Z3376,Z475,Z475⟩,⟨Z1170,Z4009,Z1170,Z1170⟩,Z1895,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R u6 Z644 6),Z3616,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u90 Z1412 90),Z4094,(R u90 Z1412 90),(R u90 Z1412 90)⟩,Z2051,Z2756⟩,⟨⟨(R u65 Z830 65),Z3826,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1549,Z2257,Z2885⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3271,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1054 u69 69),Z3955,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1774,Z2395⟩,⟨⟨Z521,Z3432,Z521,Z521⟩,⟨Z1207,Z4027,Z1207,Z1207⟩,(R u70 Z1940 70),Z2647⟩,⟨⟨(R u7 Z688 7),Z3661,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1452 u61 61),(R Z4112 u127 127),(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R (R Z2166 u105 105) u122 122),Z2788⟩,⟨⟨Z900,Z3868,Z900,Z900⟩,(R Z1586 u127 127),Z2273,Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3077 u59 59),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z948,Z3904,Z948,Z948⟩,Z1629,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3307,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1100 70),(R Z3977 u127 127),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1831,Z2456⟩,⟨⟨Z569,Z3508,Z569,Z569⟩,⟨(R (R Z1345 u25 25) u59 59),Z4064,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z1979,(R u114 Z2685 114)⟩,⟨⟨Z739,Z3739,Z739,Z739⟩,⟨Z1509,Z4135,Z1509,Z1509⟩,(R Z2218 u105 105),Z2819⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u58 Z3177 58),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z986,Z3922,Z986,Z986⟩,(R u65 Z1679 65),Z2359⟩,⟨⟨Z448,Z3327,Z448,Z448⟩,⟨(R u71 Z1144 71),Z3995,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1874 u5 5),Z2484⟩,⟨⟨Z612,Z3579,Z612,Z612⟩,⟨Z1385,Z4081,Z1385,Z1385⟩,Z2022,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z781,Z3791,Z781,Z781⟩,⟨Z1534,Z4158,Z1534,Z1534⟩,Z2239,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3232 u59 59) u61 61),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1031,Z3940,Z1031,Z1031⟩,Z1748,Z2381⟩,⟨⟨Z481,Z3384,Z481,Z481⟩,⟨Z1178,(R Z4013 u127 127),Z1178,Z1178⟩,Z1905,Z2604⟩,⟨⟨(R u70 Z661 70),Z3620,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u90 Z1416 90),Z4099,(R u90 Z1416 90),(R u90 Z1416 90)⟩,Z2061,Z2767⟩,⟨⟨Z872,Z3830,Z872,Z872⟩,Z1555,Z2261,Z2895⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3275,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1060 6),Z3959,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1780,Z2401⟩,⟨⟨Z527,Z3437,Z527,Z527⟩,⟨Z1214,(R Z4031 u127 127),Z1214,Z1214⟩,(R u70 Z1947 70),Z2655⟩,⟨⟨(R u7 Z697 7),Z3680,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1457,Z4117,Z1457,Z1457⟩,Z2170,Z2793⟩,⟨⟨Z907,Z3876,Z907,Z907⟩,Z1601,Z2278,(R u58 (R u57 Z2949 57) 58)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u123 (R u121 Z3039 121) 123),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z924,Z3884,Z924,Z924⟩,Z1611,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨(R u71 Z310 71),Z3280,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1071 6),Z3964,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1798,Z2413⟩,⟨⟨Z536,Z3446,Z536,Z536⟩,⟨(R u90 Z1312 90),Z4037,(R u90 Z1312 90),(R u90 Z1312 90)⟩,Z1958,Z2666⟩,⟨⟨(R u71 Z714 71),Z3707,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1478 u125 125),(R Z4122 u127 127),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2191 u41 41) u59 59),Z2806⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u123 Z3087 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z957,Z3911,Z957,Z957⟩,Z1636,Z2335⟩,⟨⟨(R u1 Z373 1),(R Z3312 u127 127),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1113 7),Z3982,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1846,Z2464⟩,⟨⟨Z578,Z3519,Z578,Z578⟩,⟨Z1356,Z4069,Z1356,Z1356⟩,(R u71 Z1997 71),Z2690⟩,⟨⟨Z752,Z3758,Z752,Z752⟩,⟨(R u90 Z1514 90),Z4141,(R u90 Z1514 90),(R u90 Z1514 90)⟩,Z2227,Z2830⟩⟩,⟨⟨⟨Z161,Z3200,Z161,Z161⟩,⟨Z1000,Z3929,Z1000,Z1000⟩,Z1721,Z2365⟩,⟨⟨(R u90 Z457 90),Z3337,(R u90 Z457 90),(R u90 Z457 90)⟩,⟨(R u71 Z1153 71),Z4000,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1881,(R u114 Z2580 114)⟩,⟨⟨Z622,Z3602,Z622,Z622⟩,⟨(R u90 Z1402 90),Z4087,(R u90 Z1402 90),(R u90 Z1402 90)⟩,Z2034,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z792,Z3808,Z792,Z792⟩,⟨Z1539,Z4163,Z1539,Z1539⟩,Z2250,Z2869⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3264,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1039,Z3945,Z1039,Z1039⟩,Z1757,Z2387⟩,⟨⟨Z495,Z3401,Z495,Z495⟩,⟨Z1191,Z4019,Z1191,Z1191⟩,(R u6 Z1920 6),(R Z2619 u59 59)⟩,⟨⟨(R u70 Z673 70),Z3651,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1421,Z4104,Z1421,Z1421⟩,(R u58 Z2136 58),Z2781⟩,⟨⟨(R u114 (R u90 Z880 90) 114),Z3859,(R u114 (R u90 Z880 90) 114),(R u114 (R u90 Z880 90) 114)⟩,Z1566,Z2266,Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3052,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z931,Z3896,Z931,Z931⟩,Z1616,Z2311⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3284,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1086 70),Z3970,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1820,(R Z2432 u127 127)⟩,⟨⟨Z551,Z3477,Z551,Z551⟩,⟨(R (R u90 (R Z1320 u89 89) 90) u122 122),Z4042,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R (R u90 (R Z1320 u89 89) 90) u122 122)⟩,(R u7 Z1968 7),(R u114 Z2676 114)⟩,⟨⟨(R u71 Z723 71),Z3718,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1483,Z4127,Z1483,Z1483⟩,(R (R Z2196 u41 41) u59 59),Z2811⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3097,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z972,Z3915,Z972,Z972⟩,Z1640,Z2342⟩,⟨⟨(R u65 Z399 65),Z3317,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1122 7),Z3988,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1850,Z2468⟩,⟨⟨Z596,Z3545,Z596,Z596⟩,⟨(R Z1369 u89 89),Z4074,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u71 Z2003 71),Z2698⟩,⟨⟨Z761,Z3762,Z761,Z761⟩,⟨(R u90 Z1519 90),Z4145,(R u90 Z1519 90),(R u90 Z1519 90)⟩,Z2231,Z2838⟩⟩,⟨⟨⟨Z188,(R (R Z3207 u122 122) u125 125),Z188,Z188⟩,⟨Z1004,Z3933,Z1004,Z1004⟩,(R u114 Z1727 114),Z2369⟩,⟨⟨(R u90 Z466 90),Z3372,(R u90 Z466 90),(R u90 Z466 90)⟩,⟨Z1163,Z4006,Z1163,Z1163⟩,Z1889,(R (R u114 (R Z2589 u113 113) 114) u122 122)⟩,⟨⟨Z633,Z3613,Z633,Z633⟩,⟨Z1406,Z4091,Z1406,Z1406⟩,Z2045,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3817,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1545,(R Z4167 u127 127),Z1545,Z1545⟩,Z2254,Z2881⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3268,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1048,Z3952,Z1048,Z1048⟩,Z1769,Z2392⟩,⟨⟨Z504,Z3415,Z504,Z504⟩,⟨Z1200,Z4023,Z1200,Z1200⟩,(R u6 Z1925 6),(R u123 Z2629 123)⟩,⟨⟨(R u70 Z679 70),Z3656,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1442,Z4109,Z1442,Z1442⟩,Z2158,(R u114 Z2785 114)⟩,⟨⟨(R u114 (R u90 Z889 90) 114),Z3863,(R u114 (R u90 Z889 90) 114),(R u114 (R u90 Z889 90) 114)⟩,(R Z1583 u127 127),Z2270,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u58 Z3066 58),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z939,Z3901,Z939,Z939⟩,Z1621,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3304,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1095 70),Z3974,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1824,Z2439⟩,⟨⟨Z563,Z3498,Z563,Z563⟩,⟨Z1330,Z4046,Z1330,Z1330⟩,(R u7 Z1976 7),Z2680⟩,⟨⟨(R u71 Z730 71),Z3724,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1506 u26 26),(R Z4131 u127 127),(R Z1506 u26 26),(R Z1506 u26 26)⟩,(R u123 Z2204 123),Z2815⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u58 Z3171 58),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z976,Z3919,Z976,Z976⟩,(R (R Z1661 u41 41) u49 49),Z2356⟩,⟨⟨Z425,Z3321,Z425,Z425⟩,⟨(R u7 Z1130 7),Z3992,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1863,Z2479⟩,⟨⟨Z607,Z3575,Z607,Z607⟩,⟨Z1382,Z4078,Z1382,Z1382⟩,Z2016,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z775,Z3786,Z775,Z775⟩,⟨(R u90 Z1525 90),Z4155,(R u90 Z1525 90),(R u90 Z1525 90)⟩,Z2235,(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3220,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1022,(R Z3937 u127 127),Z1022,Z1022⟩,(R u114 Z1736 114),Z2377⟩,⟨⟨Z477,Z3378,Z477,Z477⟩,⟨Z1172,Z4010,Z1172,Z1172⟩,(R Z1900 u69 69),Z2594⟩,⟨⟨(R u6 Z647 6),Z3617,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u90 Z1413 90),Z4096,(R u90 Z1413 90),(R u90 Z1413 90)⟩,Z2054,Z2757⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3827,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1550,Z2258,Z2890⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3272,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1055 u69 69),Z3956,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1775,Z2396⟩,⟨⟨Z522,Z3433,Z522,Z522⟩,⟨Z1210,Z4028,Z1210,Z1210⟩,(R u70 Z1941 70),Z2652⟩,⟨⟨(R u7 Z691 7),Z3663,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4113,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,(R (R Z2167 u105 105) u122 122),(R u114 Z2790 114)⟩,⟨⟨Z902,Z3873,Z902,Z902⟩,Z1587,Z2274,Z2910⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u123 Z3083 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z949,Z3905,Z949,Z949⟩,Z1631,Z2329⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3308,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1102 70),(R Z3978 u127 127),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1833,Z2458⟩,⟨⟨Z574,Z3509,Z574,Z574⟩,⟨(R (R Z1346 u25 25) u59 59),Z4065,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u71 Z1988 71),(R u114 Z2686 114)⟩,⟨⟨Z745,Z3741,Z745,Z745⟩,⟨Z1510,Z4136,Z1510,Z1510⟩,Z2223,Z2820⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3178,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z994,Z3923,Z994,Z994⟩,(R (R Z1687 u105 105) u113 113),Z2360⟩,⟨⟨(R u90 Z450 90),Z3328,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u71 Z1146 71),Z3996,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1875 u5 5),Z2485⟩,⟨⟨Z613,Z3589,Z613,Z613⟩,⟨Z1392,Z4082,Z1392,Z1392⟩,Z2023,Z2729⟩,⟨⟨Z784,Z3792,Z784,Z784⟩,⟨Z1535,Z4159,Z1535,Z1535⟩,Z2240,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R Z3233 u59 59) u61 61),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1032,Z3941,Z1032,Z1032⟩,Z1749,Z2382⟩,⟨⟨Z484,Z3385,Z484,Z484⟩,⟨Z1181,(R Z4014 u127 127),Z1181,Z1181⟩,(R u6 Z1909 6),Z2613⟩,⟨⟨(R u70 Z664 70),Z3623,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u90 Z1417 90),Z4100,(R u90 Z1417 90),(R u90 Z1417 90)⟩,Z2062,Z2768⟩,⟨⟨(R u90 Z873 90),Z3831,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1561,Z2262,Z2896⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3276,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1063 6),Z3960,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1784,Z2404⟩,⟨⟨Z528,Z3439,Z528,Z528⟩,⟨Z1215,Z4033,Z1215,Z1215⟩,(R u70 Z1949 70),Z2656⟩,⟨⟨(R u7 Z700 7),Z3686,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1462,Z4118,Z1462,Z1462⟩,Z2175,Z2794⟩,⟨⟨Z911,Z3880,Z911,Z911⟩,Z1607,Z2285,(R u58 (R u57 Z2952 57) 58)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u123 (R u121 Z3040 121) 123),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z925,Z3885,Z925,Z925⟩,Z1612,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨(R u71 Z311 71),Z3281,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1073 6),Z3967,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1799,Z2415⟩,⟨⟨Z537,Z3469,Z537,Z537⟩,⟨(R (R u90 (R Z1317 u89 89) 90) u122 122),Z4038,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R u90 (R Z1317 u89 89) 90) u122 122)⟩,(R u7 Z1962 7),Z2667⟩,⟨⟨(R u71 Z717 71),Z3708,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4123,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R (R Z2193 u41 41) u59 59),Z2807⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u123 Z3088 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z958,Z3912,Z958,Z958⟩,Z1637,Z2336⟩,⟨⟨(R u1 Z379 1),(R Z3313 u127 127),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1116 7),Z3985,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1847,Z2465⟩,⟨⟨Z579,Z3522,Z579,Z579⟩,⟨(R u123 Z1357 123),Z4071,(R u123 Z1357 123),(R u123 Z1357 123)⟩,(R u71 Z1999 71),Z2691⟩,⟨⟨Z755,Z3759,Z755,Z755⟩,⟨Z1516,Z4142,Z1516,Z1516⟩,Z2228,Z2833⟩⟩,⟨⟨⟨Z162,Z3204,Z162,Z162⟩,⟨Z1001,Z3930,Z1001,Z1001⟩,(R u114 Z1722 114),Z2366⟩,⟨⟨(R u90 Z459 90),Z3339,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u71 Z1155 71),Z4003,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1883,(R u114 Z2583 114)⟩,⟨⟨Z625,Z3603,Z625,Z625⟩,⟨(R u90 Z1403 90),Z4088,(R u90 Z1403 90),(R u90 Z1403 90)⟩,Z2035,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z795 1),Z3809,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1541,(R Z4164 u127 127),Z1541,Z1541⟩,Z2251,Z2871⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3265,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1041,Z3946,Z1041,Z1041⟩,Z1758,Z2388⟩,⟨⟨Z500,Z3403,Z500,Z500⟩,⟨Z1194,Z4020,Z1194,Z1194⟩,(R u6 Z1921 6),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u70 Z674 70),Z3652,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1426,Z4105,Z1426,Z1426⟩,(R Z2139 u41 41),Z2782⟩,⟨⟨(R u90 Z882 90),Z3860,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1571,Z2267,Z2903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u58 Z3063 58),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,Z3897,Z933,Z933⟩,Z1617,Z2317⟩,⟨⟨Z315,Z3301,Z315,Z315⟩,⟨(R u70 Z1089 70),Z3971,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1821,(R Z2433 u127 127)⟩,⟨⟨Z552,Z3479,Z552,Z552⟩,⟨(R (R u90 Z1321 90) u122 122),Z4043,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,(R u7 Z1971 7),(R u114 Z2677 114)⟩,⟨⟨(R u71 Z726 71),Z3719,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1484,Z4128,Z1484,Z1484⟩,Z2201,Z2812⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3098,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z973,Z3916,Z973,Z973⟩,(R u1 Z1644 1),Z2343⟩,⟨⟨(R u65 Z405 65),Z3318,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1124 7),Z3989,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1851,Z2469⟩,⟨⟨Z599,Z3550,Z599,Z599⟩,⟨Z1375,Z4075,Z1375,Z1375⟩,(R u71 Z2004 71),Z2700⟩,⟨⟨Z763,Z3763,Z763,Z763⟩,⟨(R u90 Z1520 90),(R Z4146 u127 127),(R u90 Z1520 90),(R u90 Z1520 90)⟩,Z2232,Z2839⟩⟩,⟨⟨⟨Z189,(R Z3208 u125 125),Z189,Z189⟩,⟨Z1009,Z3934,Z1009,Z1009⟩,Z1730,Z2371⟩,⟨⟨Z469,Z3373,Z469,Z469⟩,⟨Z1167,Z4007,Z1167,Z1167⟩,Z1890,(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3614,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1407,Z4092,Z1407,Z1407⟩,Z2048,Z2753⟩,⟨⟨(R u65 Z821 65),Z3823,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1546,Z2255,Z2883⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3269,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1051 u69 69),Z3953,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1772,Z2393⟩,⟨⟨Z506,Z3424,Z506,Z506⟩,⟨Z1202,Z4024,Z1202,Z1202⟩,(R u70 Z1935 70),(R u123 Z2637 123)⟩,⟨⟨Z682,Z3658,Z682,Z682⟩,⟨(R (R Z1450 u25 25) u61 61),Z4110,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2161,(R u114 Z2786 114)⟩,⟨⟨Z898,Z3864,Z898,Z898⟩,(R Z1584 u127 127),Z2271,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u58 Z3067 58),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z945,Z3902,Z945,Z945⟩,Z1622,(R Z2326 u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3305,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1097 70),Z3975,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1825,Z2444⟩,⟨⟨Z564,Z3500,Z564,Z564⟩,⟨Z1339,(R Z4047 u127 127),Z1339,Z1339⟩,(R u7 Z1977 7),Z2683⟩,⟨⟨(R u71 Z732 71),Z3735,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1507 u26 26),Z4132,(R Z1507 u26 26),(R Z1507 u26 26)⟩,(R u123 Z2206 123),Z2817⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u58 Z3175 58),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z977,Z3920,Z977,Z977⟩,(R u65 Z1670 65),Z2357⟩,⟨⟨Z434,Z3322,Z434,Z434⟩,⟨(R u71 Z1139 71),Z3993,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1866,Z2482⟩,⟨⟨Z609,Z3577,Z609,Z609⟩,⟨Z1383,Z4079,Z1383,Z1383⟩,Z2017,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z777,Z3787,Z777,Z777⟩,⟨(R u90 Z1526 90),Z4156,(R u90 Z1526 90),(R u90 Z1526 90)⟩,Z2236,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3221,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1025 u5 5),(R Z3938 u127 127),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1741,Z2379⟩,⟨⟨Z478,Z3380,Z478,Z478⟩,⟨Z1174,Z4011,Z1174,Z1174⟩,(R Z1901 u69 69),Z2600⟩,⟨⟨(R u6 Z648 6),Z3618,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u90 Z1414 90),Z4097,(R u90 Z1414 90),(R u90 Z1414 90)⟩,Z2059,Z2761⟩,⟨⟨Z845,Z3828,Z845,Z845⟩,Z1552,Z2259,Z2891⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3273,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1056 u69 69),Z3957,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1777,Z2398⟩,⟨⟨Z525,Z3434,Z525,Z525⟩,⟨Z1212,Z4029,Z1212,Z1212⟩,(R u70 Z1944 70),Z2653⟩,⟨⟨(R u7 Z694 7),Z3666,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4114,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,(R (R Z2168 u105 105) u122 122),(R u114 Z2791 114)⟩,⟨⟨Z903,Z3874,Z903,Z903⟩,Z1593,Z2275,Z2911⟩⟩⟩,⟨⟨⟨⟨Z35,(R u123 Z3084 123),Z35,Z35⟩,⟨Z950,Z3906,Z950,Z950⟩,Z1632,Z2330⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3309,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1103 70),Z3979,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1837,Z2460⟩,⟨⟨Z575,Z3510,Z575,Z575⟩,⟨(R Z1347 u59 59),Z4066,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1991 71),(R u114 Z2687 114)⟩,⟨⟨Z746,Z3749,Z746,Z746⟩,⟨Z1511,Z4137,Z1511,Z1511⟩,Z2224,Z2821⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3182 u61 61),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z995,Z3924,Z995,Z995⟩,Z1693,Z2361⟩,⟨⟨Z451,Z3331,Z451,Z451⟩,⟨(R u71 Z1148 71),Z3997,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1877 u5 5),Z2486⟩,⟨⟨Z616,Z3591,Z616,Z616⟩,⟨Z1393,Z4084,Z1393,Z1393⟩,Z2025,Z2730⟩,⟨⟨Z786,Z3803,Z786,Z786⟩,⟨Z1536,Z4160,Z1536,Z1536⟩,Z2241,Z2859⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3234 u59 59) u61 61),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1034,Z3942,Z1034,Z1034⟩,Z1751,Z2383⟩,⟨⟨Z486,Z3386,Z486,Z486⟩,⟨Z1186,Z4015,Z1186,Z1186⟩,(R u6 Z1912 6),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u70 Z667 70),Z3632,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1418,(R Z4101 u127 127),Z1418,Z1418⟩,Z2063,(R Z2778 u50 50)⟩,⟨⟨(R u114 Z875 114),Z3832,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1562,Z2263,Z2897⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3277,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1065 6),Z3961,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1794,Z2409⟩,⟨⟨Z532,Z3441,Z532,Z532⟩,⟨(R u90 Z1306 90),Z4034,(R u90 Z1306 90),(R u90 Z1306 90)⟩,(R u70 Z1950 70),Z2657⟩,⟨⟨(R u7 Z703 7),Z3689,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1468,Z4119,Z1468,Z1468⟩,Z2177,(R u114 Z2796 114)⟩,⟨⟨Z913,Z3881,Z913,Z913⟩,Z1608,Z2291,(R u123 (R u121 Z3027 121) 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u123 (R u121 Z3041 121) 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z926,Z3886,Z926,Z926⟩,Z1613,Z2304⟩,⟨⟨(R u71 Z312 71),Z3282,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1074 6),Z3968,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1804,Z2419⟩,⟨⟨Z549,Z3470,Z549,Z549⟩,⟨(R (R u90 (R Z1318 u89 89) 90) u122 122),Z4039,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R u90 (R Z1318 u89 89) 90) u122 122)⟩,(R u7 Z1965 7),(R u114 Z2674 114)⟩,⟨⟨(R u71 Z720 71),Z3710,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4124,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R (R Z2194 u41 41) u59 59),Z2808⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3095,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z960,Z3913,Z960,Z960⟩,Z1638,Z2340⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R Z3314 u127 127),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u7 Z1118 7),Z3986,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1848,Z2466⟩,⟨⟨Z580,Z3524,Z580,Z580⟩,⟨(R u123 Z1358 123),Z4072,(R u123 Z1358 123),(R u123 Z1358 123)⟩,(R u71 Z2000 71),Z2692⟩,⟨⟨Z758,Z3760,Z758,Z758⟩,⟨Z1517,Z4143,Z1517,Z1517⟩,Z2229,Z2835⟩⟩,⟨⟨⟨Z164,(R (R Z3205 u122 122) u125 125),Z164,Z164⟩,⟨Z1002,Z3931,Z1002,Z1002⟩,Z1724,Z2367⟩,⟨⟨Z460,Z3341,Z460,Z460⟩,⟨(R u71 Z1156 71),Z4004,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1884,(R u114 Z2586 114)⟩,⟨⟨(R Z627 u69 69),Z3610,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u90 Z1404 90),(R Z4089 u127 127),(R u90 Z1404 90),(R u90 Z1404 90)⟩,Z2042,(R Z2750 u125 125)⟩,⟨⟨(R u1 Z798 1),Z3810,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1543,Z4165,Z1543,Z1543⟩,Z2252,Z2875⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3266,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1043,Z3949,Z1043,Z1043⟩,Z1760,Z2389⟩,⟨⟨Z501,Z3412,Z501,Z501⟩,⟨Z1196,Z4021,Z1196,Z1196⟩,(R u6 Z1923 6),(R u123 Z2625 123)⟩,⟨⟨(R u70 Z676 70),Z3653,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1428,Z4107,Z1428,Z1428⟩,Z2154,Z2783⟩,⟨⟨(R u114 Z884 114),Z3861,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1572,Z2268,Z2904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u58 Z3064 58),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,Z3899,Z935,Z935⟩,Z1618,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3302,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1091 70),Z3972,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1822,(R Z2434 u127 127)⟩,⟨⟨Z553,Z3488,Z553,Z553⟩,⟨Z1322,Z4044,Z1322,Z1322⟩,(R u7 Z1973 7),Z2678⟩,⟨⟨(R u71 Z727 71),Z3721,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1485,Z4129,Z1485,Z1485⟩,(R u123 Z2202 123),Z2813⟩⟩,⟨⟨⟨Z88,(R Z3104 u122 122),Z88,Z88⟩,⟨Z974,Z3917,Z974,Z974⟩,(R u1 Z1647 1),Z2345⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3319,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1127 7),Z3990,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1852,Z2473⟩,⟨⟨(R Z601 u5 5),Z3572,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1380,(R Z4076 u127 127),Z1380,Z1380⟩,Z2005,Z2710⟩,⟨⟨Z769,Z3764,Z769,Z769⟩,⟨Z1522,Z4153,Z1522,Z1522⟩,Z2233,Z2844⟩⟩,⟨⟨⟨Z190,(R (R Z3209 u122 122) u125 125),Z190,Z190⟩,⟨Z1013,Z3935,Z1013,Z1013⟩,(R u114 Z1731 114),Z2372⟩,⟨⟨Z474,Z3375,Z474,Z474⟩,⟨Z1168,Z4008,Z1168,Z1168⟩,Z1892,(R (R u114 (R Z2592 u113 113) 114) u122 122)⟩,⟨⟨(R u6 Z641 6),Z3615,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1409,Z4093,Z1409,Z1409⟩,Z2049,Z2755⟩,⟨⟨(R u65 Z824 65),Z3824,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1547,Z2256,Z2884⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3270,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1053 u69 69),Z3954,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1773,Z2394⟩,⟨⟨Z510,Z3427,Z510,Z510⟩,⟨Z1204,Z4026,Z1204,Z1204⟩,(R u70 Z1938 70),(R Z2643 u113 113)⟩,⟨⟨Z686,Z3660,Z686,Z686⟩,⟨(R (R Z1451 u25 25) u61 61),Z4111,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,(R (R Z2164 u105 105) u122 122),Z2787⟩,⟨⟨Z899,Z3866,Z899,Z899⟩,(R Z1585 u127 127),Z2272,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u58 Z3068 58),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z947,Z3903,Z947,Z947⟩,Z1627,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3306,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1099 70),Z3976,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1828,Z2453⟩,⟨⟨Z566,Z3501,Z566,Z566⟩,⟨(R (R Z1344 u25 25) u59 59),Z4063,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u7 Z1978 7),(R u114 Z2684 114)⟩,⟨⟨Z735,Z3737,Z735,Z735⟩,⟨(R u90 Z1508 90),Z4134,(R u90 Z1508 90),(R u90 Z1508 90)⟩,(R u123 Z2213 123),Z2818⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u58 Z3176 58),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z978,Z3921,Z978,Z978⟩,(R u65 Z1673 65),Z2358⟩,⟨⟨(R Z446 u26 26),Z3324,(R Z446 u26 26),(R Z446 u26 26)⟩,⟨(R u71 Z1142 71),Z3994,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1869,Z2483⟩,⟨⟨Z610,Z3578,Z610,Z610⟩,⟨Z1384,Z4080,Z1384,Z1384⟩,Z2019,(R Z2724 u61 61)⟩,⟨⟨Z778,Z3789,Z778,Z778⟩,⟨Z1531,(R Z4157 u127 127),Z1531,Z1531⟩,Z2237,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3231,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z1027 u5 5),Z3939,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1746,Z2380⟩,⟨⟨Z480,Z3382,Z480,Z480⟩,⟨Z1176,Z4012,Z1176,Z1176⟩,(R Z1903 u69 69),Z2601⟩,⟨⟨(R u6 Z650 6),Z3619,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u90 Z1415 90),Z4098,(R u90 Z1415 90),(R u90 Z1415 90)⟩,Z2060,Z2762⟩,⟨⟨(R (R Z870 u26 26) u50 50),Z3829,(R (R Z870 u26 26) u50 50),(R (R Z870 u26 26) u50 50)⟩,Z1553,Z2260,Z2892⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3274,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1057,Z3958,Z1057,Z1057⟩,Z1778,Z2399⟩,⟨⟨Z526,Z3436,Z526,Z526⟩,⟨Z1213,Z4030,Z1213,Z1213⟩,(R u70 Z1946 70),Z2654⟩,⟨⟨(R u7 Z695 7),Z3670,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1456,Z4115,Z1456,Z1456⟩,(R Z2169 u122 122),(R u114 Z2792 114)⟩,⟨⟨Z905,Z3875,Z905,Z905⟩,Z1595,Z2276,(R u58 (R u57 Z2947 57) 58)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u123 Z3085 123),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z951,Z3909,Z951,Z951⟩,Z1634,Z2332⟩,⟨⟨Z368,Z3310,Z368,Z368⟩,⟨Z1105,Z3980,Z1105,Z1105⟩,Z1839,Z2461⟩,⟨⟨Z576,Z3512,Z576,Z576⟩,⟨(R (R Z1348 u25 25) u59 59),Z4067,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u71 Z1993 71),(R u114 Z2688 114)⟩,⟨⟨Z749,Z3756,Z749,Z749⟩,⟨(R u90 Z1512 90),Z4138,(R u90 Z1512 90),(R u90 Z1512 90)⟩,Z2225,Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3198,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z998,Z3927,Z998,Z998⟩,(R Z1718 u50 50),Z2362⟩,⟨⟨(R u90 Z453 90),Z3333,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u71 Z1150 71),Z3998,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1879,Z2487⟩,⟨⟨Z618,Z3593,Z618,Z618⟩,⟨Z1394,Z4085,Z1394,Z1394⟩,Z2028,Z2736⟩,⟨⟨Z787,Z3805,Z787,Z787⟩,⟨Z1537,(R Z4161 u127 127),Z1537,Z1537⟩,Z2242,Z2865⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3236 u59 59),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1035,Z3943,Z1035,Z1035⟩,Z1752,Z2385⟩,⟨⟨Z490,Z3388,Z490,Z490⟩,⟨Z1187,Z4017,Z1187,Z1187⟩,(R u6 Z1914 6),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u70 Z668 70),Z3633,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1419,Z4102,Z1419,Z1419⟩,Z2117,(R Z2779 u50 50)⟩,⟨⟨(R u90 Z876 90),Z3854,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1563,Z2264,Z2899⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3278,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1067 6),Z3962,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1795,Z2410⟩,⟨⟨Z533,Z3443,Z533,Z533⟩,⟨(R u90 Z1307 90),Z4035,(R u90 Z1307 90),(R u90 Z1307 90)⟩,(R u70 Z1951 70),Z2664⟩,⟨⟨(R u7 Z704 7),Z3690,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4120,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2179,(R u114 Z2797 114)⟩,⟨⟨Z916,Z3882,Z916,Z916⟩,Z1609,(R (R Z2297 u41 41) u61 61),(R u123 (R u121 Z3028 121) 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473586 ok2473586)
