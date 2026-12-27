import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2223158 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 69826572574799) (lf 155653) (lf 155653)) (node (lf 56628540137507) (lf 3473729) (lf 56628540137507) (lf 56628540137507)) (node (lf 106115691372719) (lf 131954281152576) (lf 106115691372719) (lf 106115691372719)) (lf 136903762043033)) (node (node (lf 1695879) (lf 827445) (lf 1695879) (lf 1695879)) (node (lf 7315365933) (lf 3473785) (lf 7315365933) (lf 7315365933)) (lf 1613893) (lf 53332690001951)) (node (node (lf 88520954929301) (lf 70927023841377) (lf 88520954929301) (lf 88520954929301)) (node (lf 4094074917) (lf 12214255623) (lf 4094074917) (lf 4094074917)) (lf 8560262142083443753096) (lf 15369789603)) (node (node (lf 14966579355) (lf 3244303) (lf 14966579355) (lf 14966579355)) (node (lf 1414164371881812010) (lf 119856968712216) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 132506252353737) (lf 128108608659625))) (node (node (node (lf 172037) (lf 16040911055) (lf 172037) (lf 172037)) (node (lf 8486285992611741450374) (lf 3342667) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9371810785588483047582) (lf 126458199326806) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 52232909840411)) (node (node (lf 1812127763) (lf 17114833147) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 1105925) (lf 7449485359) (lf 7449485359)) (lf 47834058006599) (lf 123710025162911)) (node (node (lf 1269787) (lf 70926620958785) (lf 1269787) (lf 1269787)) (node (lf 101717107859607) (lf 15435874311) (lf 101717107859607) (lf 101717107859607)) (lf 6241787981) (lf 1062977070778040484)) (node (node (lf 87046201075363972919820304) (lf 3277083) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9224227824150620029082) (lf 125355600674856) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 14564352197) (lf 9150666052579048063176))) (node (node (node (lf 1122313) (lf 111225898279995991998988336) (lf 1122313) (lf 1122313)) (node (lf 101716168335497) (lf 3277149) (lf 101716168335497) (lf 101716168335497)) (node (lf 106115691421873) (lf 138553498501216) (lf 106115691421873) (lf 106115691421873)) (lf 9224371956382669815962)) (node (node (lf 1237015) (lf 141304224653533) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 12483338298) (lf 1450033) (lf 1450033)) (lf 127008023044291) (lf 1843297)) (node (node (lf 120409073868947) (lf 141304224686273) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339772715033) (lf 12214255633) (lf 31339772715033) (lf 31339772715033)) (lf 5436465227) (lf 127008828350631)) (node (node (lf 2886000675) (lf 3424553) (lf 2886000675) (lf 2886000675)) (node (lf 95509714816837451367415836) (lf 16643981364) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1540282755513507910) (lf 1126030764565872842))) (node (node (node (lf 1679505) (lf 8892402629997261095088) (lf 1679505) (lf 1679505)) (node (lf 11745468587) (lf 3342701) (lf 11745468587) (lf 11745468587)) (node (lf 9445602264933595545760) (lf 139654889193596) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 139103053766813)) (node (node (lf 118208171532435) (lf 1720444884026638398) (lf 118208171532435) (lf 118208171532435)) (node (lf 106114751766697) (lf 16107217008) (lf 106114751766697) (lf 106114751766697)) (lf 128106595147973) (lf 141302345490593)) (node (node (lf 14832345237) (lf 3350935) (lf 14832345237) (lf 14832345237)) (node (lf 101717107875993) (lf 15436226662) (lf 101717107875993) (lf 101717107875993)) (lf 16040714439) (lf 66527500755017)) (node (node (lf 88255274414894044026257412) (lf 3408183) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738356244511) (lf 109963645616186) (lf 35738356244511) (lf 35738356244511)) (lf 53332287348761) (lf 15906676941)))) (node (node (node (node (lf 1204357) (lf 13503521126143398363182) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 3178821) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140200686117023) (lf 117661166649416) (lf 140200686117023) (lf 140200686117023)) (lf 16711885001)) (node (node (lf 927837191354318982) (lf 8120901689) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906218155) (lf 3219847) (lf 15906218155) (lf 15906218155)) (lf 13490495683) (lf 69825364451415)) (node (node (lf 101715094462601) (lf 70927023808577) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638441930775) (lf 12885426183) (lf 34638441930775) (lf 34638441930775)) (lf 13758980291) (lf 1859779)) (node (node (lf 8191210140627843104918) (lf 3162391) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105016045559987) (lf 131951596797976) (lf 105016045559987) (lf 105016045559987)) (lf 8855446076609906933904) (lf 136904835915977))) (node (node (node (lf 1220741) (lf 140203773452495) (lf 1220741) (lf 1220741)) (node (lf 26940786663433) (lf 3408215) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738356260897) (lf 139652339056726) (lf 35738356260897) (lf 35738356260897)) (lf 1558297154224209946)) (node (node (lf 10403111059) (lf 2089211) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 1187845) (lf 7449600047) (lf 7449600047)) (lf 56630687883331) (lf 140202699612375)) (node (node (lf 50031738707987) (lf 141304359002337) (lf 50031738707987) (lf 50031738707987)) (node (lf 855785096552530070) (lf 16643981319) (lf 855785096552530070) (lf 855785096552530070)) (lf 14027432139) (lf 1892455)) (node (node (lf 123705863954585) (lf 3178785) (lf 123705863954585) (lf 123705863954585)) (node (lf 1548349) (lf 138549740404776) (lf 1548349) (lf 1548349)) (lf 14161584277) (lf 9150666052578913616040))) (node (node (node (lf 6198790635083801870468) (lf 141303419363565) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6789194545579406164104) (lf 3440993) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115691389089) (lf 136354743648356) (lf 106115691389089) (lf 106115691389089)) (lf 53332555816989)) (node (node (lf 47830836387863) (lf 1153060609606910172) (lf 47830836387863) (lf 47830836387863)) (node (lf 62126769446959) (lf 13422862408) (lf 62126769446959) (lf 62126769446959)) (lf 8486466154191170060422) (lf 53332555800657)) (node (node (lf 1286173) (lf 141303956119745) (lf 1286173) (lf 1286173)) (node (lf 35737953542169) (lf 12886089792) (lf 35737953542169) (lf 35737953542169)) (lf 7449731147) (lf 8781695141208057757862)) (node (node (lf 11476983971) (lf 3162411) (lf 11476983971) (lf 11476983971)) (node (lf 139100906021037) (lf 105565330604086) (lf 139100906021037) (lf 139100906021037)) (lf 12617996333166656798742) (lf 1126029664382959786))) (node (node (node (lf 918828892453732484) (lf 2056419) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102816082649251) (lf 3375473) (lf 102816082649251) (lf 102816082649251)) (lf 1597507) (lf 139103322218701)) (node (node (lf 7895918115861830975622) (lf 141304358887615) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7084346957107568115856) (lf 16912523388) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 119310502125705) (lf 141302345441489)) (node (node (lf 2214846491) (lf 3514795) (lf 2214846491) (lf 2214846491)) (node (lf 136902151184553) (lf 16644186232) (lf 136902151184553) (lf 136902151184553)) (lf 53331750412361) (lf 62129454227529)) (node (node (lf 125905692598437) (lf 3522871) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823350956087) (lf 125356808634426) (lf 69823350956087) (lf 69823350956087)) (lf 66526963769417) (lf 139104396091621)))) (node (node (node (node (lf 1335431) (lf 16175194319) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 3342663) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200551866543) (lf 126457259802696) (lf 140200551866543) (lf 140200551866543)) (lf 123709622395033)) (node (node (lf 401425) (lf 141303956054201) (lf 401425) (lf 401425)) (node (lf 12684992677) (lf 3359103) (lf 12684992677) (lf 12684992677)) (lf 13758963909) (lf 69825364418639)) (node (node (lf 101715094446217) (lf 70926889590897) (lf 101715094446217) (lf 101715094446217)) (node (lf 1396149973103861782) (lf 14362001415) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 14698537163) (lf 13134568226422339960868)) (node (node (lf 53328528793625) (lf 3375385) (lf 53328528793625) (lf 53328528793625)) (node (lf 103916399648923) (lf 11274715176) (lf 103916399648923) (lf 103916399648923)) (lf 1728707) (lf 132506789388489))) (node (node (node (lf 73735) (lf 70926084202605) (lf 73735) (lf 73735)) (node (lf 89464347826477860678582308) (lf 3539287) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 70922862469153) (lf 131956025983066) (lf 70922862469153) (lf 70922862469153)) (lf 122610379350171)) (node (node (lf 14161240211) (lf 2056379) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 10201636888) (lf 16040468655) (lf 16040468655)) (lf 98531217821735768159698950) (lf 140202699579599)) (node (node (lf 102815008792731) (lf 141304358969537) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515577) (lf 17046683655) (lf 1515577) (lf 1515577)) (lf 14027432133) (lf 1612345848116068390)) (node (node (lf 123708011454621) (lf 3309861) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723839311931) (lf 12885426228) (lf 68723839311931) (lf 68723839311931)) (lf 14832672917) (lf 15906660555))) (node (node (node (lf 368657) (lf 132507192074417) (lf 368657) (lf 368657)) (node (lf 8560118009301034123400) (lf 3539297) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 141300197744801) (lf 136354877866086) (lf 141300197744801) (lf 141300197744801)) (lf 15101305051)) (node (node (lf 47832447049751) (lf 1153060608667254972) (lf 47832447049751) (lf 47832447049751)) (node (lf 62126769446953) (lf 14630821978) (lf 62126769446953) (lf 62126769446953)) (lf 57729796874311) (lf 106390194929471084095537184)) (node (node (lf 10805813403) (lf 9482761497348356702400) (lf 10805813403) (lf 10805813403)) (node (lf 66524279119897) (lf 14362484822) (lf 66524279119897) (lf 66524279119897)) (lf 14027448523) (lf 1908841)) (node (node (lf 15235113123) (lf 3211569) (lf 15235113123) (lf 15235113123)) (node (lf 864795044787617948) (lf 123157516910646) (lf 864795044787617948) (lf 864795044787617948)) (lf 999917878962176198) (lf 62129722662989))) (node (node (node (lf 647199) (lf 1859763) (lf 647199) (lf 647199)) (node (lf 837765199746654370) (lf 3482023) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624713411) (lf 9298167940976811278492)) (node (node (lf 18143619768341) (lf 1153061709118554334) (lf 18143619768341) (lf 18143619768341)) (node (lf 8855301943827363070096) (lf 1105937) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 128107668906181) (lf 8302034753247350751392)) (node (node (lf 4228112407) (lf 3178765) (lf 4228112407) (lf 4228112407)) (node (lf 1116998273120780456) (lf 17046839422) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 62128917192781) (lf 57731139051561)) (node (node (lf 1026915284316102788) (lf 3506491) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 69823216705591) (lf 138550948364346) (lf 69823216705591) (lf 69823216705591)) (lf 15101272279) (lf 139104396091565)))) (node (node (node (node (lf 1597603) (lf 132507192058031) (lf 1597603) (lf 1597603)) (node (lf 127005338427555) (lf 3457353) (lf 127005338427555) (lf 127005338427555)) (node (lf 7084410014100092207262) (lf 139651399532616) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1794139)) (node (node (lf 1450129) (lf 140754200232120) (lf 1450129) (lf 1450129)) (node (lf 1433647) (lf 3473791) (lf 1433647) (lf 1433647)) (lf 8412634141899923931268) (lf 140202833862875)) (node (node (lf 7969822190145161576596) (lf 70926889525313) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015777091763) (lf 15033171975) (lf 105015777091763) (lf 105015777091763)) (lf 5436448843) (lf 130307766132901)) (node (node (lf 53330676293661) (lf 3490073) (lf 53330676293661) (lf 53330676293661)) (node (lf 105015911211163) (lf 109962437656616) (lf 105015911211163) (lf 105015911211163)) (lf 14430134419) (lf 128108474212521))) (node (node (node (lf 1122439) (lf 62129722499121) (lf 1122439) (lf 1122439)) (node (lf 101716168335525) (lf 3473755) (lf 101716168335525) (lf 101716168335525)) (node (lf 96718788228421268288176160) (lf 125359358771296) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 9224371956933029675210)) (node (node (lf 10268876947) (lf 68726792364093) (lf 10268876947) (lf 10268876947)) (node (lf 12819226791) (lf 1089588) (lf 12819226791) (lf 12819226791)) (lf 127007486189767) (lf 9371954918371161194654)) (node (node (lf 120409073885339) (lf 141304224751857) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524279136309) (lf 11274616849) (lf 66524279136309) (lf 66524279136309)) (lf 15906480325) (lf 128108608643271)) (node (node (lf 8265006124671624773776) (lf 3260711) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 68723839311925) (lf 15033172020) (lf 68723839311925) (lf 68723839311925)) (lf 118761350267028) (lf 16040878283))) (node (node (node (lf 630789) (lf 132507057856689) (lf 630789) (lf 630789)) (node (lf 10994520702001000833058) (lf 3457383) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 141300197728417) (lf 138554572243056) (lf 141300197728417) (lf 141300197728417)) (lf 14832853197)) (node (node (lf 100615985504407) (lf 1720445434923434046) (lf 100615985504407) (lf 100615985504407)) (node (lf 97318524526761) (lf 15301910628) (lf 97318524526761) (lf 97318524526761)) (lf 99135754527527676485877768) (lf 123710025212121)) (node (node (lf 10805813397) (lf 3219847) (lf 10805813397) (lf 10805813397)) (node (lf 66524279021593) (lf 15033573472) (lf 66524279021593) (lf 66524279021593)) (lf 13893198023) (lf 57731273498665)) (node (node (lf 29140078370853) (lf 3424565) (lf 29140078370853) (lf 29140078370853)) (node (lf 1135012671898615964) (lf 136351656640566) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 999917328870719638) (lf 16980517101))) (node (node (node (lf 1433745) (lf 991333) (lf 1433745) (lf 1433745)) (node (lf 4094042157) (lf 3375481) (lf 4094042157) (lf 4094042157)) (lf 15235342531) (lf 69825498701915)) (node (node (lf 84628054252200188107210772) (lf 1148555359906676926) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12550824099) (lf 11274616839) (lf 12550824099) (lf 12550824099)) (lf 7969930299079227113608) (lf 9445746396616225063072)) (node (node (lf 12819112095) (lf 3293453) (lf 12819112095) (lf 12819112095)) (node (lf 1531963) (lf 102264782405656) (lf 1531963) (lf 1531963)) (lf 132506252353743) (lf 66527500509225)) (node (node (lf 30239724216359) (lf 3350935) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691405495) (lf 119859653066816) (lf 106115691405495) (lf 106115691405495)) (lf 123709622509769) (lf 1957999))))) (node (node (node (node (node (lf 286725) (lf 69826572574767) (lf 286725) (lf 286725)) (node (lf 56628540203047) (lf 3506497) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115691372703) (lf 136352327729216) (lf 106115691372703) (lf 106115691372703)) (lf 15101272265)) (node (node (lf 1433759) (lf 2039929) (lf 1433759) (lf 1433759)) (node (lf 11879686315) (lf 3506553) (lf 11879686315) (lf 11879686315)) (lf 55530236715075) (lf 69825498701903)) (node (node (lf 84122774184073) (lf 70927023841345) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557072917) (lf 12214919222) (lf 3557072917) (lf 3557072917)) (lf 1663051) (lf 1892579)) (node (node (lf 12819095703) (lf 3260687) (lf 12819095703) (lf 12819095703)) (node (lf 1414164371881811994) (lf 123155503644696) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 8265082710607389065360) (lf 136905372803303))) (node (node (node (lf 303109) (lf 16040911023) (lf 303109) (lf 303109)) (node (lf 8486322024707362447494) (lf 3457359) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 9371806279240076607646) (lf 131955757547606) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1558297154291458122)) (node (node (lf 10134659219) (lf 2072827) (lf 10134659219) (lf 10134659219)) (node (lf 3154468903) (lf 1089543) (lf 3154468903) (lf 3154468903)) (lf 56630151028807) (lf 140202833862863)) (node (node (lf 17044376608787) (lf 70926084087873) (lf 17044376608787) (lf 17044376608787)) (node (lf 100617327796375) (lf 15436144742) (lf 100617327796375) (lf 100617327796375)) (lf 7315529805) (lf 1044961022799544484)) (node (node (lf 88521357631641) (lf 3408159) (lf 88521357631641) (lf 88521357631641)) (node (lf 9224227824150619963546) (lf 126455112319016) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 14564352149) (lf 9150666052579048063144))) (node (node (node (lf 40134926082057) (lf 111225898279995991730552880) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402121) (lf 3318163) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691421857) (lf 139653010145376) (lf 106115691421857) (lf 106115691421857)) (lf 1810525)) (node (node (lf 30238247673875) (lf 141304224653501) (lf 30238247673875) (lf 30238247673875)) (node (lf 62125695688749) (lf 12885426181) (lf 62125695688749) (lf 62125695688749)) (lf 127008023109831) (lf 53332690051105)) (node (node (lf 837756402579759250) (lf 141304224555201) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279136297) (lf 12215001142) (lf 66524279136297) (lf 66524279136297)) (lf 5436465223) (lf 131407143297191)) (node (node (lf 11208532131) (lf 3457321) (lf 11208532131) (lf 11208532131)) (node (lf 106115557187757) (lf 16912449588) (lf 106115557187757) (lf 106115557187757)) (lf 12617996333166656798742) (lf 1126030764565872810))) (node (node (node (lf 1417373) (lf 9445818464107209818288) (lf 1417373) (lf 1417373)) (node (lf 102815948431523) (lf 3285391) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595480224) (lf 15101305037)) (node (node (lf 118209782145171) (lf 141304358985967) (lf 118209782145171) (lf 118209782145171)) (node (lf 132503030833321) (lf 16643981317) (lf 132503030833321) (lf 132503030833321)) (lf 110514274869385) (lf 123709890961617)) (node (node (lf 14832607389) (lf 3416479) (lf 14832607389) (lf 14832607389)) (node (lf 136901614297257) (lf 16107044881) (lf 136901614297257) (lf 136901614297257)) (lf 16040845519) (lf 66527500754985)) (node (node (lf 95119098552483) (lf 3424567) (lf 95119098552483) (lf 95119098552483)) (node (lf 69823350956091) (lf 117660227125306) (lf 69823350956091) (lf 69823350956091)) (lf 66526426882121) (lf 15906676909)))) (node (node (node (node (lf 1335429) (lf 13503584176538181550126) (lf 1335429) (lf 1335429)) (node (lf 96218610196643) (lf 3342661) (lf 96218610196643) (lf 96218610196643)) (node (lf 105015911309487) (lf 119860189937736) (lf 105015911309487) (lf 105015911309487)) (lf 14564270233)) (node (node (lf 1187857) (lf 13872528070709319761976) (lf 1187857) (lf 1187857)) (node (lf 11879686309) (lf 3391869) (lf 11879686309) (lf 11879686309)) (lf 125907571876035) (lf 52232909938719)) (node (node (lf 119309428007063) (lf 70927023743073) (lf 119309428007063) (lf 119309428007063)) (node (lf 31339772698647) (lf 12886007872) (lf 31339772698647) (lf 31339772698647)) (lf 14698520779) (lf 1859747)) (node (node (lf 1318945) (lf 3211543) (lf 1318945) (lf 1318945)) (node (lf 105016045559979) (lf 136349643374616) (lf 105016045559979) (lf 105016045559979)) (lf 8855446076609772716176) (lf 136904835915945))) (node (node (node (lf 1351813) (lf 140203773452463) (lf 1351813) (lf 1351813)) (node (lf 57727649128487) (lf 3424599) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738356162593) (lf 123159932829786) (lf 35738356162593) (lf 35738356162593)) (lf 122610379350227)) (node (node (lf 12013723795) (lf 17114816731) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 1089553) (lf 11879702699) (lf 11879702699)) (lf 56630687948871) (lf 122610245099679)) (node (node (lf 10404224882845128286226) (lf 141304359002305) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 828762948696850582) (lf 16644104312) (lf 828762948696850582) (lf 828762948696850582)) (lf 13758980293) (lf 61029808136231)) (node (node (lf 123708011454623) (lf 3211553) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738222026805) (lf 139649252048936) (lf 35738222026805) (lf 35738222026805)) (lf 14832836805) (lf 16846282989))) (node (node (node (lf 7379382255801213173892) (lf 132507192107217) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034123428) (lf 3473761) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 141300197744825) (lf 138553766936676) (lf 141300197744825) (lf 141300197744825)) (lf 68725987057741)) (node (node (lf 47832447000599) (lf 1153060609606910140) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737416605737) (lf 14362001413) (lf 35737416605737) (lf 35737416605737)) (lf 8486466157489772093574) (lf 53332555800609)) (node (node (lf 2214830107) (lf 141303419248833) (lf 2214830107) (lf 2214830107)) (node (lf 66524816023605) (lf 13422362641) (lf 66524816023605) (lf 66524816023605)) (lf 7449731143) (lf 1044962122311188646)) (node (node (lf 12013854883) (lf 3195179) (lf 12013854883) (lf 12013854883)) (node (lf 139100906021021) (lf 109963377180726) (lf 139100906021021) (lf 139100906021021)) (lf 1540282755446259734) (lf 1126030763894587562))) (node (node (node (lf 253969) (lf 2056403) (lf 253969) (lf 253969)) (node (lf 11745452195) (lf 3408241) (lf 11745452195) (lf 11745452195)) (lf 4765294659) (lf 139103322218653)) (node (node (lf 7896026202252887867526) (lf 141304358756543) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8855234388183685070992) (lf 17046683653) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128106595147913) (lf 123709622460577)) (node (node (lf 2214846487) (lf 3547567) (lf 2214846487) (lf 2214846487)) (node (lf 136902151184537) (lf 16912449553) (lf 136902151184537) (lf 136902151184537)) (lf 62128917192783) (lf 62129454227497)) (node (node (lf 774711505958748292) (lf 3359035) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 69823350956079) (lf 126456320278586) (lf 69823350956079) (lf 69823350956079)) (lf 53332287234073) (lf 132507057823949)))) (node (node (node (node (lf 1597575) (lf 16175194287) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 3375433) (lf 127005338443943) (lf 127005338443943)) (node (lf 140200551866527) (lf 131954818023496) (lf 140200551866527) (lf 140200551866527)) (lf 136904298930329)) (node (node (lf 663569) (lf 136904835801273) (lf 663569) (lf 663569)) (node (lf 15906218149) (lf 3383707) (lf 15906218149) (lf 15906218149)) (lf 125907840344261) (lf 69825364418591)) (node (node (lf 119307280490633) (lf 70926889590881) (lf 119307280490633) (lf 119307280490633)) (node (lf 1396146674501730326) (lf 14362402902) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 14698504387) (lf 128108474425541)) (node (node (lf 53330676293663) (lf 3408153) (lf 53330676293663) (lf 53330676293663)) (node (lf 103916399583387) (lf 100066832859176) (lf 103916399583387) (lf 103916399583387)) (lf 1728659) (lf 132506789388457))) (node (node (node (lf 188423) (lf 62129856946257) (lf 188423) (lf 188423)) (node (lf 89464347826474012186542088) (lf 3359067) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 96716463925156082222497824) (lf 136354072559706) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 121510733439179)) (node (node (lf 7748434236364146507923) (lf 16846119099) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 11274616837) (lf 11745452199) (lf 11745452199)) (lf 118210990497987) (lf 140202699579551)) (node (node (lf 120407194837147) (lf 141304358904033) (lf 120407194837147) (lf 120407194837147)) (node (lf 35737953558581) (lf 17046757502) (lf 35737953558581) (lf 35737953558581)) (lf 14832771277) (lf 13208364209916567142438)) (node (node (lf 123708011454617) (lf 3162407) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723570860085) (lf 13422362676) (lf 68723570860085) (lf 68723570860085)) (lf 120960776290500) (lf 15906660523))) (node (node (node (lf 630801) (lf 141303419363505) (lf 630801) (lf 630801)) (node (lf 8560118009301034107016) (lf 3375461) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115557171361) (lf 138553901154406) (lf 106115557171361) (lf 106115557171361)) (lf 123709890977997)) (node (node (lf 84023517546408279781031942) (lf 2089087) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 91880723694654925561987088) (lf 15033171973) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 99135754527527676485877828) (lf 106390194929471084095471648)) (node (node (lf 10537361557) (lf 3162371) (lf 10537361557) (lf 10537361557)) (node (lf 35737953443865) (lf 14630469649) (lf 35737953443865) (lf 35737953443865)) (lf 14027448519) (lf 62129454243941)) (node (node (lf 8338730055520019054755) (lf 3309873) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1135012671898730668) (lf 125356540198966) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 999917878962176150) (lf 62129722662957))) (node (node (node (lf 647215) (lf 1728691) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 3506545) (lf 1417261) (lf 1417261)) (lf 15235326147) (lf 1826911)) (node (node (lf 31338296188951) (lf 1153061709118554302) (lf 31338296188951) (lf 31338296188951)) (node (lf 12550856883) (lf 1187975) (lf 12550856883) (lf 12550856883)) (lf 119310502109321) (lf 9445746397716005191840)) (node (node (lf 86441664369572614550798358) (lf 3195149) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1116998273120780440) (lf 92369177608216) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 62128917192777) (lf 66528037642313)) (node (node (lf 1368103) (lf 3522875) (lf 1368103) (lf 1368103)) (node (lf 69823216705583) (lf 139650460008506) (lf 69823216705583) (lf 69823216705583)) (lf 14564384969) (lf 139104127590605)))) (node (node (node (node (lf 873787397950718084) (lf 140203907735759) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875298467) (lf 3490121) (lf 127005875298467) (lf 127005875298467)) (node (lf 9371810785588751548590) (lf 119861129461846) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 52233044189259)) (node (node (lf 1712273) (lf 136904768684216) (lf 1712273) (lf 1712273)) (node (lf 3288719403) (lf 3506559) (lf 3288719403) (lf 3288719403)) (lf 1630279) (lf 123710025195679)) (node (node (lf 7969822186296669536392) (lf 70926889394241) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107957927) (lf 15033491552) (lf 101717107957927) (lf 101717107957927)) (lf 6241755211) (lf 128108474179749)) (node (node (lf 53330676293657) (lf 3522841) (lf 53330676293657) (lf 53330676293657)) (node (lf 102816351084699) (lf 117659019165736) (lf 102816351084699) (lf 102816351084699)) (lf 14698569923) (lf 136905372803273))) (node (node (node (lf 1237127) (lf 62129454063665) (lf 1237127) (lf 1237127)) (node (lf 128104447402149) (lf 3490139) (lf 128104447402149) (lf 128104447402149)) (node (lf 96718788228421268019740704) (lf 126458870415456) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 9224371956933029675162)) (node (node (lf 10537312403) (lf 14020102025498287898684) (lf 10537312403) (lf 10537312403)) (node (lf 16040452263) (lf 12214255621) (lf 16040452263) (lf 16040452263)) (lf 127008023060679) (lf 9371954918371161129118)) (node (node (lf 102815008776339) (lf 141304224751841) (lf 102815008776339) (lf 102815008776339)) (node (lf 35737953558569) (lf 11275477032) (lf 35737953558569) (lf 35737953558569)) (lf 15906611405) (lf 128108608643239)) (node (node (lf 8265006124671624741008) (lf 3309863) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 68723839311917) (lf 15301640244) (lf 68723839311917) (lf 68723839311917)) (lf 120960373522580) (lf 16040878251))) (node (node (node (lf 9887797121271134814212) (lf 141303419347121) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1342097980676988962) (lf 3506535) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 141300197630113) (lf 139654083887216) (lf 141300197630113) (lf 141300197630113)) (lf 16980353243)) (node (node (lf 118208171548823) (lf 1720445434923302974) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751783081) (lf 15435874309) (lf 106114751783081) (lf 106114751783081)) (lf 99135754527527676485861384) (lf 141302345490653)) (node (node (lf 12684894365) (lf 3252619) (lf 12684894365) (lf 12684894365)) (node (lf 106115288719529) (lf 15301640209) (lf 106115288719529) (lf 106115288719529)) (lf 14966972619) (lf 66528037642343)) (node (node (lf 55528357437477) (lf 3473717) (lf 55528357437477) (lf 55528357437477)) (node (lf 1564735) (lf 138550679928886) (lf 1564735) (lf 1564735)) (lf 1777753) (lf 16175177933))) (node (node (node (lf 1695889) (lf 991285) (lf 1695889) (lf 1695889)) (node (lf 7315267629) (lf 3408249) (lf 7315267629) (lf 7315267629)) (lf 14161633475) (lf 53332690034719)) (node (node (lf 84628054252196339615170568) (lf 2105473) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12550824083) (lf 11275395112) (lf 12550824083) (lf 12550824083)) (lf 8560226109437932765320) (lf 15504023779)) (node (node (lf 14966595743) (lf 3326221) (lf 14966595743) (lf 14966595743)) (node (lf 34638710399003) (lf 105563317338136) (lf 34638710399003) (lf 34638710399003)) (lf 123709085556937) (lf 132506789404901)) (node (node (lf 56628003282983) (lf 3375425) (lf 56628003282983) (lf 56628003282983)) (node (lf 106115691405487) (lf 123158187999296) (lf 106115691405487) (lf 106115691405487)) (lf 136904298930391) (lf 69826572574823))))) (node (node (node (node (node (lf 548869) (lf 69826438291535) (lf 548869) (lf 548869)) (node (lf 88858040197222780681601030) (lf 3522881) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140200686117047) (lf 138551351017536) (lf 140200686117047) (lf 140200686117047)) (lf 16711950553)) (node (node (lf 1695903) (lf 8658034777) (lf 1695903) (lf 1695903)) (node (lf 11611234469) (lf 3539321) (lf 11611234469) (lf 11611234469)) (lf 55530505183301) (lf 69825498701855)) (node (node (lf 101715094462613) (lf 70927023808625) (lf 101715094462613) (lf 101715094462613)) (node (lf 11363464596172608667668) (lf 12482723847) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1486230763086635074) (lf 15504007363)) (node (node (lf 14966579351) (lf 3293455) (lf 14966579351) (lf 14966579351)) (node (lf 1414163272302936090) (lf 125354526933016) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 8855378520966094717072) (lf 132506789404873))) (node (node (node (lf 565253) (lf 17114718415) (lf 565253) (lf 565253)) (node (lf 8486322024707295297670) (lf 3211601) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581121) (lf 136353804124246) (lf 1581121) (lf 1581121)) (lf 1558297154291458074)) (node (node (lf 10403094675) (lf 16980599003) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 1106053) (lf 4228243495) (lf 4228243495)) (lf 56630687899719) (lf 140202833862815)) (node (node (lf 50031738724379) (lf 141304359002361) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642742935) (lf 16107044871) (lf 105015642742935) (lf 105015642742935)) (lf 7315497029) (lf 1062975421309026468)) (node (node (lf 106113677910173) (lf 3440927) (lf 106113677910173) (lf 106113677910173)) (node (lf 9224218816401005428890) (lf 131952670539816) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 14832787653) (lf 8855486620552901755048))) (node (node (node (lf 79790579942186610048679940) (lf 111225898279994892218925104) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716168319113) (lf 3375457) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197744829) (lf 126459138850916) (lf 141300197744829) (lf 141300197744829)) (lf 53332555817037)) (node (node (lf 47830433718291) (lf 141304224522429) (lf 47830433718291) (lf 47830433718291)) (node (lf 35737416622121) (lf 12885991488) (lf 35737416622121) (lf 35737416622121)) (lf 7896134315035445444742) (lf 53332690018385)) (node (node (lf 981871590655615122) (lf 141303956250849) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279136281) (lf 12482723857) (lf 66524279136281) (lf 66524279136281)) (lf 7449747535) (lf 1071984270166999238)) (node (node (lf 11476967587) (lf 3506473) (lf 11476967587) (lf 11476967587)) (node (lf 106115557187741) (lf 17046683700) (lf 106115557187741) (lf 106115557187741)) (lf 1540282755513507862) (lf 1071986468854513834))) (node (node (node (lf 1679517) (lf 9445818464106941382832) (lf 1679517) (lf 1679517)) (node (lf 11611234467) (lf 3309935) (lf 11611234467) (lf 11611234467)) (lf 9445602264933327044768) (lf 16980386013)) (node (node (lf 118209782210711) (lf 141304358985951) (lf 118209782210711) (lf 118209782210711)) (node (lf 132504104607917) (lf 16644087928) (lf 132504104607917) (lf 132504104607917)) (lf 128107132035271) (lf 141302345474257)) (node (node (lf 8117414157133615939732) (lf 3449251) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136901614297241) (lf 16107315312) (lf 136901614297241) (lf 136901614297241)) (lf 8781650092566125297862) (lf 57731273269289)) (node (node (lf 125905424130211) (lf 3473719) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738356211759) (lf 119859250413626) (lf 35738356211759) (lf 35738356211759)) (lf 48934106505241) (lf 16980484301)))) (node (node (node (node (lf 1597573) (lf 16175194343) (lf 1597573) (lf 1597573)) (node (lf 100616656707747) (lf 3227975) (lf 100616656707747) (lf 100616656707747)) (node (lf 105015911309471) (lf 123158724870216) (lf 105015911309471) (lf 105015911309471)) (lf 16711884953)) (node (node (lf 139273) (lf 141303956185305) (lf 139273) (lf 139273)) (node (lf 12685025453) (lf 3416479) (lf 12685025453) (lf 12685025453)) (lf 13758931139) (lf 69825364451407)) (node (node (lf 88520954912905) (lf 70927023743041) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638307581975) (lf 13422362631) (lf 34638307581975) (lf 34638307581975)) (lf 120410416439491) (lf 1876069)) (node (node (lf 53328528793629) (lf 3227927) (lf 53328528793629) (lf 53328528793629)) (node (lf 105016045559963) (lf 138548666662936) (lf 105016045559963) (lf 105016045559963)) (lf 1761491) (lf 128108608430249))) (node (node (node (lf 1613957) (lf 9372026984762097385646) (lf 1613957) (lf 1613957)) (node (lf 57727649128485) (lf 3473751) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738221944865) (lf 125358956118106) (lf 35738221944865) (lf 35738221944865)) (lf 122610379350219)) (node (node (lf 14161207443) (lf 17114816699) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 1187973) (lf 11879702695) (lf 11879702695)) (lf 98530627489893313900199942) (lf 140202699612367)) (node (node (lf 10404368998033204142098) (lf 141304358969585) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 855785096552431766) (lf 16912449543) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832738507) (lf 1612349146718330950)) (node (node (lf 106113677893785) (lf 3277089) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738222026797) (lf 12214255668) (lf 35738222026797) (lf 35738222026797)) (lf 14832836757) (lf 16040960203))) (node (node (node (lf 7379454313395251101828) (lf 132507192107185) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560081976655523119240) (lf 3490145) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115691323553) (lf 139653278580836) (lf 106115691323553) (lf 106115691323553)) (lf 68725987057693)) (node (node (lf 47830836371475) (lf 1153060609606779068) (lf 47830836371475) (lf 47830836371475)) (node (lf 62125695672361) (lf 14362386518) (lf 62125695672361) (lf 62125695672361)) (lf 8486466157489704943750) (lf 53332287299617)) (node (node (lf 4093911069) (lf 9482770506746634698944) (lf 4093911069) (lf 4093911069)) (node (lf 31339638497305) (lf 13422960712) (lf 31339638497305) (lf 31339638497305)) (lf 7449862223) (lf 1071984270166769830)) (node (node (lf 15235080355) (lf 3260715) (lf 15235080355) (lf 15235080355)) (node (lf 139101174472877) (lf 117659958689846) (lf 139101174472877) (lf 139101174472877)) (lf 122610110881991) (lf 1941613))) (node (node (node (lf 385041) (lf 2056371) (lf 385041) (lf 385041)) (node (lf 12550791339) (lf 3441009) (lf 12550791339) (lf 12550791339)) (lf 5033746499) (lf 16980353229)) (node (node (lf 7896026205551422750854) (lf 140204578824415) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8855301943827497320592) (lf 17046741118) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 119311039013061) (lf 141302345441441)) (node (node (lf 4228128799) (lf 3383707) (lf 4228128799) (lf 4228128799)) (node (lf 136901614182553) (lf 16912621692) (lf 136901614182553) (lf 136901614182553)) (lf 53331750395977) (lf 66527500738633)) (node (node (lf 1026913085091496068) (lf 3391803) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 69823350956063) (lf 131953878499386) (lf 69823350956063) (lf 69823350956063)) (lf 66526963769369) (lf 132507057823917)))) (node (node (node (node (lf 1335443) (lf 140203907735783) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 3408201) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200551833775) (lf 136352864600136) (lf 140200551833775) (lf 140200551833775)) (lf 136903761928345)) (node (node (lf 1187977) (lf 140754200363224) (lf 1187977) (lf 1187977)) (node (lf 15906349229) (lf 3408255) (lf 15906349229) (lf 15906349229)) (lf 15369576645) (lf 123710025195735)) (node (node (lf 6789122479188201341064) (lf 70926889590849) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11437260579666835849238) (lf 14630469639) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 981897982156300482) (lf 130307497681093)) (node (node (lf 35736342732825) (lf 3424537) (lf 35736342732825) (lf 35736342732825)) (node (lf 105015911276715) (lf 102265856147496) (lf 105015911276715) (lf 105015911276715)) (lf 14698602707) (lf 136904835899593))) (node (node (node (lf 319495) (lf 62129856946225) (lf 319495) (lf 319495)) (node (lf 89464347826477860678582280) (lf 3391835) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 96718788228421268288241712) (lf 138553095848026) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 121510733373595)) (node (node (lf 1220629) (lf 2072701) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 11275378728) (lf 12819226795) (lf 12819226795)) (lf 127007083520195) (lf 9371954918371161194702)) (node (node (lf 102814874558611) (lf 141304358904001) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339772813353) (lf 10200743953) (lf 31339772813353) (lf 31339772813353)) (lf 15906513101) (lf 1612349146650951718)) (node (node (lf 7084274890716363292816) (lf 3211559) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35738221977645) (lf 14362001460) (lf 35738221977645) (lf 35738221977645)) (lf 990910679371776148) (lf 16846266539))) (node (node (node (lf 237573) (lf 141303419347177) (lf 237573) (lf 237573)) (node (lf 1400875) (lf 3359079) (lf 1400875) (lf 1400875)) (node (lf 141300197728441) (lf 139653412798566) (lf 141300197728441) (lf 141300197728441)) (lf 139103322218715)) (node (node (lf 100615582834835) (lf 70927023726655) (lf 100615582834835) (lf 100615582834835)) (node (lf 91882494582086001678942224) (lf 15033475168) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 99135164195684672269221896) (lf 106390194929471083827036192)) (node (node (lf 12684861595) (lf 3187075) (lf 12684861595) (lf 12684861595)) (node (lf 66524816023593) (lf 14630920282) (lf 66524816023593) (lf 66524816023593)) (lf 14966989007) (lf 66527500755045)) (node (node (lf 1351717) (lf 3375413) (lf 1351717) (lf 1351717)) (node (lf 1135012671898730652) (lf 126456051843126) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 972895731106496662) (lf 13429788191944442740780))) (node (node (node (lf 9961593105864873607174) (lf 137454121795762) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3020251173) (lf 3539313) (lf 3020251173) (lf 3020251173)) (lf 13624729795) (lf 53332690034775)) (node (node (lf 48930482233367) (lf 1153061709118423230) (lf 48930482233367) (lf 48930482233367)) (node (lf 12282388643) (lf 10200743943) (lf 12282388643) (lf 12282388643)) (lf 128107668971721) (lf 9445746397716005126304)) (node (node (lf 10805829787) (lf 3244301) (lf 10805829787) (lf 10805829787)) (node (lf 1116994424628641944) (lf 10200973336) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 101553901283135817486237712) (lf 66528037642281)) (node (node (lf 30239321546787) (lf 3178813) (lf 30239321546787) (lf 30239321546787)) (node (lf 69823216672815) (lf 109964048269376) (lf 69823216672815) (lf 69823216672815)) (lf 16711885015) (lf 139104127590573)))) (node (node (node (node (lf 1089541) (lf 140203907735727) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 3539273) (lf 127005875364007) (lf 127005875364007)) (node (lf 9371810785588751548574) (lf 123159664394326) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 52233044189211)) (node (node (lf 1204243) (lf 1153058409375531192) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 3539327) (lf 3288719399) (lf 3288719399)) (lf 47833655337027) (lf 123710025162959)) (node (node (lf 7969822190145161576584) (lf 70926621089889) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101717107957911) (lf 15301640199) (lf 101717107957911) (lf 101717107957911)) (lf 7315497035) (lf 130307497435301)) (node (node (lf 87045020344130017658339344) (lf 3162395) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7010609527555859234970) (lf 119858042454056) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 14698569875) (lf 136905372803241))) (node (node (node (lf 1368199) (lf 111225898279995991999184976) (lf 1368199) (lf 1368199)) (node (lf 101716705222823) (lf 3539291) (lf 101716705222823) (lf 101716705222823)) (node (lf 96718788228420168508112928) (lf 131956428636256) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 9224371956933029609626)) (node (node (lf 10537345173) (lf 141304224768221) (lf 10537345173) (lf 10537345173)) (node (lf 16040583343) (lf 12214902838) (lf 16040583343) (lf 16040583343)) (lf 118211393151171) (lf 9371954918370892693662)) (node (node (lf 120407194820755) (lf 141304224751809) (lf 120407194820755) (lf 120407194820755)) (node (lf 35737953558553) (lf 426001) (lf 35737953558553) (lf 35737953558553)) (lf 8707854109071898132676) (lf 131407277777095)) (node (node (lf 8265006124671490523280) (lf 3375401) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 68723839311901) (lf 15435874356) (lf 68723839311901) (lf 68723839311901)) (lf 120960776175764) (lf 16040681643))) (node (node (node (lf 1286289) (lf 9445818464107210014928) (lf 1286289) (lf 1286289)) (node (lf 96218878664867) (lf 3539303) (lf 96218878664867) (lf 96218878664867)) (node (lf 7121298999747529801888) (lf 138555109113976) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 14832853149)) (node (node (lf 118209782161559) (lf 14093889002892771967038) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030849705) (lf 15436128358) (lf 132503030849705) (lf 132503030849705)) (lf 114912455614661) (lf 123710025179345)) (node (node (lf 14832378013) (lf 3285391) (lf 14832378013) (lf 14832378013)) (node (lf 106115288719513) (lf 15302008932) (lf 106115288719513) (lf 106115288719513)) (lf 16040714443) (lf 62129454243913)) (node (node (lf 55528894308389) (lf 3506485) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738356244535) (lf 139650191573046) (lf 35738356244535) (lf 35738356244535)) (lf 53332287348809) (lf 16175177901))) (node (node (node (lf 1302663) (lf 1024101) (lf 1302663) (lf 1302663)) (node (lf 4094009381) (lf 3424633) (lf 4094009381) (lf 4094009381)) (lf 15235375299) (lf 53332690001999)) (node (node (lf 84628054252200188107210760) (lf 70927023841401) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 837769598262853778) (lf 425991) (lf 837769598262853778) (lf 837769598262853778)) (lf 8560262138234951729288) (lf 1876195)) (node (node (lf 10671579287) (lf 3162383) (lf 10671579287) (lf 10671579287)) (node (lf 33539064422427) (lf 109961363914776) (lf 33539064422427) (lf 33539064422427)) (lf 132505178579145) (lf 136904835916005)) (node (node (lf 56628540153895) (lf 3408193) (lf 56628540153895) (lf 56628540153895)) (node (lf 106115691405471) (lf 125357211287616) (lf 106115691405471) (lf 106115691405471)) (lf 136903762043081) (lf 62129856897103))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 69826438291503) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811084653856798556166) (lf 3547567) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200686117039) (lf 139650862661696) (lf 140200686117039) (lf 140200686117039)) (lf 15101272217)) (node (node (lf 1695919) (lf 8121032761) (lf 1695919) (lf 1695919)) (node (lf 12684992683) (lf 3187075) (lf 12684992683) (lf 12684992683)) (lf 11953940561512599404548) (lf 52232909938767)) (node (node (lf 101715631349911) (lf 70927023808609) (lf 101715631349911) (lf 101715631349911)) (node (lf 1499191) (lf 12483354682) (lf 1499191) (lf 1499191)) (lf 13893214411) (lf 15504007331)) (node (node (lf 14966841503) (lf 3326223) (lf 14966841503) (lf 14966841503)) (node (lf 1414164371814563866) (lf 126454038577176) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 8855446076609906966672) (lf 132506789404841))) (node (node (node (lf 1122437) (lf 17114718383) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 3359063) (lf 1384489) (lf 1384489)) (node (lf 35738356260913) (lf 138552827412566) (lf 35738356260913) (lf 35738356260913)) (lf 12765570287955624935450)) (node (node (lf 12013707411) (lf 16980598971) (lf 12013707411) (lf 12013707411)) (node (lf 7449468967) (lf 139269) (lf 7449468967) (lf 7449468967)) (lf 47834057990211) (lf 122610245099727)) (node (node (lf 50031738740763) (lf 141304359002353) (lf 50031738740763) (lf 50031738740763)) (node (lf 855785096552530086) (lf 16107233392) (lf 855785096552530086) (lf 855785096552530086)) (lf 7315628109) (lf 1062977070777794724)) (node (node (lf 106113677910169) (lf 3522847) (lf 106113677910169) (lf 106113677910169)) (node (lf 9224227823600260169882) (lf 136350717116456) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 14832787605) (lf 9150666052579047833768))) (node (node (node (lf 110512261243017) (lf 132507192107241) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160357) (lf 3408225) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115691389105) (lf 131956697071716) (lf 106115691389105) (lf 106115691389105)) (lf 68725987057755)) (node (node (lf 30238650343447) (lf 139104127525053) (lf 30238650343447) (lf 30238650343447)) (node (lf 62125695688745) (lf 13422362629) (lf 62125695688745) (lf 62125695688745)) (lf 8486430125394151096454) (lf 70925010329633)) (node (node (lf 981886983818403986) (lf 141303956250817) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35737953542185) (lf 12885426193) (lf 35737953542185) (lf 35737953542185)) (lf 5302214727) (lf 1071984270166999206)) (node (node (lf 12013838499) (lf 3522857) (lf 12013838499) (lf 12013838499)) (node (lf 139101174472891) (lf 102266795671606) (lf 139101174472891) (lf 139101174472891)) (lf 1540279456911376406) (lf 1126030764565676202))) (node (node (node (lf 1679533) (lf 9445818463007429755056) (lf 1679533) (lf 1679533)) (node (lf 12550774955) (lf 3342703) (lf 12550774955) (lf 12550774955)) (lf 9445602263833815416992) (lf 15101304989)) (node (node (lf 6715326495144419672198) (lf 141304358887647) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132504104607913) (lf 16912449541) (lf 132504104607913) (lf 132504104607913)) (lf 128107668906183) (lf 141302345474209)) (node (node (lf 1302559) (lf 3482023) (lf 1302559) (lf 1302559)) (node (lf 106115288604825) (lf 16643981329) (lf 106115288604825) (lf 106115288604825)) (lf 1712209) (lf 66528037642341)) (node (node (lf 125905692565667) (lf 3506487) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738356211743) (lf 123157785346106) (lf 35738356211743) (lf 35738356211743)) (lf 66526426882073) (lf 16980484269)))) (node (node (node (node (lf 1204359) (lf 17114734831) (lf 1204359) (lf 1204359)) (node (lf 127004935774371) (lf 3260743) (lf 127004935774371) (lf 127004935774371)) (node (lf 140200551866551) (lf 125357748158536) (lf 140200551866551) (lf 140200551866551)) (lf 136904298930377)) (node (node (lf 270353) (lf 141303956185273) (lf 270353) (lf 270353)) (node (lf 15906250925) (lf 3441021) (lf 15906250925) (lf 15906250925)) (lf 15369543875) (lf 69825364451359)) (node (node (lf 101715631349909) (lf 70927023611969) (lf 101715631349909) (lf 101715631349909)) (node (lf 1396149973103861798) (lf 13422878792) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 13893198019) (lf 59930162274341)) (node (node (lf 35736342749209) (lf 3277079) (lf 35736342749209) (lf 35736342749209)) (node (lf 103916399648939) (lf 139648178307096) (lf 103916399648939) (lf 103916399648939)) (lf 1794259) (lf 136905372803301))) (node (node (node (lf 1105927) (lf 1974385) (lf 1105927) (lf 1105927)) (node (lf 89462576903014139050622984) (lf 3490135) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 70922862567457) (lf 126458467762266) (lf 70922862567457) (lf 70922862567457)) (lf 138003676373211)) (node (node (lf 12013756563) (lf 2056411) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 10200743941) (lf 12819243183) (lf 12819243183)) (lf 98531217785703672605851654) (lf 140202699612319)) (node (node (lf 87421711769747) (lf 141304358969569) (lf 87421711769747) (lf 87421711769747)) (node (lf 855784546461073558) (lf 16912539772) (lf 855784546461073558) (lf 855784546461073558)) (lf 15906480331) (lf 1612349146718330918)) (node (node (lf 123705863938201) (lf 3178789) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738222026781) (lf 12482723892) (lf 35738222026781) (lf 35738222026781)) (lf 14564237461) (lf 16040960171))) (node (node (node (lf 237585) (lf 141303419363561) (lf 237585) (lf 237585)) (node (lf 8560118005452542083208) (lf 3514795) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 141300197744817) (lf 131956831289446) (lf 141300197744817) (lf 141300197744817)) (lf 12839492372788972978204)) (node (node (lf 47832446984211) (lf 1139548160517701820) (lf 47832446984211) (lf 47832446984211)) (node (lf 62126769446957) (lf 14630469637) (lf 62126769446957) (lf 62126769446957)) (lf 1646665) (lf 106390194929471084095537232)) (node (node (lf 6241394717) (lf 9482770504547611443392) (lf 6241394717) (lf 6241394717)) (node (lf 66524279119913) (lf 14362001425) (lf 66524279119913) (lf 66524279119913)) (lf 100949364644900102929465414) (lf 1071983720075411622)) (node (node (lf 12013887651) (lf 3178801) (lf 12013887651) (lf 12013887651)) (node (lf 139101174472861) (lf 119858981978166) (lf 139101174472861) (lf 139101174472861)) (lf 122609976533143) (lf 68727060930661))) (node (node (node (lf 647185) (lf 1859795) (lf 647185) (lf 647185)) (node (lf 12550758563) (lf 3457393) (lf 12550758563) (lf 12550758563)) (lf 13356277955) (lf 16980353181)) (node (node (lf 1253401) (lf 140203773386943) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497287824) (lf 1187847) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128107132035269) (lf 9445746397716005191888)) (node (node (lf 2080595991) (lf 3227913) (lf 2080595991) (lf 2080595991)) (node (lf 864792845495894168) (lf 17046683665) (lf 864792845495894168) (lf 864792845495894168)) (lf 62127843418185) (lf 66527500738601)) (node (node (lf 1026915284114751620) (lf 3440955) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 34638576148511) (lf 136351925076026) (lf 34638576148511) (lf 34638576148511)) (lf 66526426767385) (lf 139104396091597)))) (node (node (node (node (lf 1597587) (lf 132507192058063) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 3424585) (lf 100617059360931) (lf 100617059360931)) (node (lf 140200551833759) (lf 138551887888456) (lf 140200551833759) (lf 140200551833759)) (lf 9150593986187843141784)) (node (node (lf 1319057) (lf 140754200363192) (lf 1319057) (lf 1319057)) (node (lf 8707709976289488486564) (lf 3441023) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15369609413) (lf 123710025195727)) (node (node (lf 7969714099905612644488) (lf 70926889525345) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1396149973036613654) (lf 14630838362) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 1679437) (lf 130307766132933)) (node (node (lf 53328528777241) (lf 3473689) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015911276699) (lf 105564391079976) (lf 105015911276699) (lf 105015911276699)) (lf 14430134467) (lf 136904835899561))) (node (node (node (lf 581639) (lf 62129856913457) (lf 581639) (lf 581639)) (node (lf 89464347826477860678565896) (lf 3440987) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 96718788228421268288241696) (lf 139652607492186) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 122610245001371)) (node (node (lf 29139004465171) (lf 8389369917) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452267) (lf 425989) (lf 16040452267) (lf 16040452267)) (lf 118211393167559) (lf 8265145767599913156766)) (node (node (lf 120407060603027) (lf 141304358772929) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339772813337) (lf 10201735192) (lf 31339772813337) (lf 31339772813337)) (lf 14832738501) (lf 131407277777123)) (node (node (lf 8264866511433774596240) (lf 3227943) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 35738221977629) (lf 14630469684) (lf 35738221977629) (lf 35738221977629)) (lf 120960776290452) (lf 15906463915))) (node (node (node (lf 368645) (lf 132507057856721) (lf 368645) (lf 368645)) (node (lf 32438747504683) (lf 3424615) (lf 32438747504683) (lf 32438747504683)) (node (lf 141300197728433) (lf 136355548954736) (lf 141300197728433) (lf 141300197728433)) (lf 123709890977949)) (node (node (lf 118207768879251) (lf 1720445434923434078) (lf 118207768879251) (lf 118207768879251)) (node (lf 91882494649641645491191824) (lf 15301640197) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 99135754527523827993837576) (lf 106390194929469984315408416)) (node (node (lf 14832345243) (lf 3195139) (lf 14832345243) (lf 14832345243)) (node (lf 66524816023577) (lf 15033171985) (lf 66524816023577) (lf 66524816023577)) (lf 16040730831) (lf 57731273498697)) (node (node (lf 29139809902627) (lf 3391797) (lf 29139809902627) (lf 29139809902627)) (node (lf 1135011022429847708) (lf 131953610063926) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 999917878962077846) (lf 16175177957))) (node (node (node (lf 1302673) (lf 1024121) (lf 1302673) (lf 1302673)) (node (lf 3288703013) (lf 3252619) (lf 3288703013) (lf 3288703013)) (lf 14161600707) (lf 53332690034767)) (node (node (lf 48932092846103) (lf 1153061708313116862) (lf 48932092846103) (lf 48932092846103)) (node (lf 12282388627) (lf 10201653272) (lf 12282388627) (lf 12282388627)) (lf 8560262142083443769540) (lf 9445746397715736690848)) (node (node (lf 10805829783) (lf 3260685) (lf 10805829783) (lf 10805829783)) (node (lf 1116998273120665752) (lf 100065759117336) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 123709085573321) (lf 62129453998121)) (node (node (lf 56627600613411) (lf 3277117) (lf 56627600613411) (lf 56627600613411)) (node (lf 69823216672799) (lf 117660629778496) (lf 69823216672799) (lf 69823216672799)) (lf 14564384921) (lf 9298240007367613317292)))) (node (node (node (node (lf 73733) (lf 17114718439) (lf 73733) (lf 73733)) (node (lf 6715398561535624495238) (lf 3195211) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 9371810785588751483038) (lf 125358687682646) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 51133398212635)) (node (node (lf 1543675923) (lf 1153058409375531192) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 57349) (lf 4228259887) (lf 4228259887)) (lf 56629748359235) (lf 140202833862871)) (node (node (lf 7969822190145161560200) (lf 70926621089857) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015777091751) (lf 15301927012) (lf 105015777091751) (lf 105015777091751)) (lf 5436448837) (lf 1062977070778040516)) (node (node (lf 87046200935750735069642768) (lf 3195163) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9224227824150620029098) (lf 123156577386536) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 14832836819) (lf 136904835670185))) (node (node (node (lf 1630343) (lf 111225898279995991999184944) (lf 1630343) (lf 1630343)) (node (lf 128104984289447) (lf 3178845) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115691421881) (lf 136354475212896) (lf 106115691421881) (lf 106115691421881)) (lf 9224362949183415074970)) (node (node (lf 702645114753925252) (lf 139105067180253) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 8781505959783715651750) (lf 12482723845) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007486173379) (lf 9371950412022486253726)) (node (node (lf 120409073901723) (lf 141304224686305) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524816023607) (lf 1187892) (lf 66524816023607) (lf 66524816023607)) (lf 1695823) (lf 131407277777063)) (node (node (lf 2617548835) (lf 3408169) (lf 2617548835) (lf 2617548835)) (node (lf 95509714830349899919622172) (lf 16107044916) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1761367) (lf 15235375275))) (node (node (node (lf 1417361) (lf 9445818464107210014896) (lf 1417361) (lf 1417361)) (node (lf 102816082665643) (lf 3309933) (lf 102816082665643) (lf 102816082665643)) (node (lf 9445602264933595545776) (lf 139654620758136) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 139103053766861)) (node (node (lf 100615985488019) (lf 14093889002892771967038) (lf 100615985488019) (lf 100615985488019)) (node (lf 132504104607919) (lf 16107044869) (lf 132504104607919) (lf 132504104607919)) (lf 119310502125765) (lf 141302345490649)) (node (node (lf 12684861589) (lf 3326211) (lf 12684861589) (lf 12684861589)) (node (lf 136902151184567) (lf 15435874321) (lf 136902151184567) (lf 136902151184567)) (lf 14966972615) (lf 62129454243881)) (node (node (lf 88255274378863047984037892) (lf 3359031) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356244527) (lf 105565599039546) (lf 35738356244527) (lf 35738356244527)) (lf 66526963769431) (lf 16980484325))) (node (node (node (lf 1433735) (lf 1024053) (lf 1433735) (lf 1433735)) (node (lf 7315234853) (lf 3449251) (lf 7315234853) (lf 7315234853)) (lf 8338874188302428700867) (lf 69825498701911)) (node (node (lf 84628054252200188107194376) (lf 70927023841393) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 33538661720085) (lf 1105972) (lf 33538661720085) (lf 33538661720085)) (lf 8560262142083443769480) (lf 15369789635)) (node (node (lf 12819095707) (lf 3211535) (lf 12819095707) (lf 12819095707)) (node (lf 34638576050203) (lf 117657945423896) (lf 34638576050203) (lf 34638576050203)) (lf 132506252353741) (lf 128108608659657)) (node (node (lf 56628003266595) (lf 3440961) (lf 56628003266595) (lf 56628003266595)) (node (lf 140200686117051) (lf 126456722931776) (lf 140200686117051) (lf 140200686117051)) (lf 119311441666201) (lf 62129856897071))))))
set_option maxRecDepth 524288 in
private def p2223158 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34c4c5898d131e2adc4ac895b12ba267c4c089b90256346c4ea896d13d601cc03a82a507020ecc1d58ae71586347e49e8d1d86be225a039cabb03e610bc571875100062a7c039853f041234843af876515862b7c563819b0bfa33a45694d1383e610bc5718751018207f456d8ce5158e1dc43bb8ad715be344637d89a1901a1d1a218c5f5112910be3b189a115b510b6115822703e603cc0c5816f0182015455380230042007c0008a9f0862032c55d837f15c62adc2168237137a26fc4b689631522275c6818abf02560bcc683899f06560cbc29f895906be0f6c207897f15862bac03a82a7060a10bc46c4d03956e2aa40118021060a0ea41d583b311022b0c5738ad706be348449e832b112e021c233886d0f1e232c3fa82ea885b07cc55d8d13053a2adc02a8aa700022a7c216807512fe25644cf812b1a223474681442d8a7e341c2168abe9a0f0bcc68f832e885b14fc6908ac3085a10ac6818a931a0d34865548aa106be0cb420184010111347e5548aa1081a102c0444d1d92da27ac1c04d1592562322218c22b01e605bc06080550046007c0008a9f159610c455d80d3131626344ac895b133e2604095837f15c62adc68d89d712c626fc68a82369a37008c010830510fe0eac5738ac30bea346649e8d1786be226268ac1f3156e2a9c54f829d00ea3444681896d1a0e344e1ed842b065a0d7c5614d118582062c1d4842d07662b0c573835f127a119a683c2c1031627ac5488381075210b4561835f1a0e119a687c4950a01343626b8a0d93922712218cacb045607cc07a80f302de030418681fd03f22b6c218837f15c633945638acb15b601545538025003e00140008a9f1a1e01d44bf898112b2256c4cf8a0d025612c426b8a1312da27ac1c0842d15862adc1d98ae7110224f46864d0f804600844e68a13142a25b44b18a9113ae339c2168ac31a0e2adc4408d0d95ae342e2fa8d098efa2252683c8fb1262251c5758adf1002236267ec4d7139325a450d437f90f62ada12cc7df1146232a115c2a304560dfc12c87510ebe1d943b18adf158e2b8c55b887f15ce182449c889486fb182444a425982de09641be80f30046008400f823719de26fa1bfc22b02de0a8c12c837d06fe015c0018a9f139233f2680cac303362b4a67fca2b14fe2a5a4e4cadb03e603d407980c1004600840658acb08621d444d08ae319ca2b1c3b8877715ae2b7c37d87470ff2205457586c7152225b468046c791b2238447d86c7112a17ec56949a18ea21dbc3bc8ad7158e1bec25d874a88632b2c56d8aa7004a008c00f8005153e08dc4e28969143633dc56389cd09ae01d4258898114ee2832115c16f054609641be80f501e6015c02a8aa70006000454f89a1025a08ac4e48acb19fe340c4b68a270d0e01d4218897e9a0b2b1c25284d68d0f1a1c25585c09a07008c0108d0193aa339a67fc2a300ae000c54f8cfd841210c44da4cfb8b82126c3a586fb19e3220456b49c98546015c0018001153e16fc069898b086325644e5825a845701540b78001054609644d0812d04560dfc0f980f501e603045538025003e001454f80cb03fa2b2c56d8cf115c6272403a897d130225544ad8431141a222c2588a8112ce286426b8cf9958e33de25d8cf38b1a17cc2ea49c981962b2c0fe8adb04560a8c0f980f501e6030402b800304b61c0c4e489550862222c53c8a8112da259c5488a19139a2b1c25d8cf30e9e236c40f8aea99e719cc33b85d70bf22b4a678cacb15b609641be8aa7004a008c010801f000a2a7c6728ac719e601d44c0895b141a12c467884d699eb19cc66e4cf3804600844e68cf1942a33be4b189d719cf0c1455b49cd804a007c67349a18546015c00189a112ba273412d4ced83360b445698adf0bf633ae3c18ce9928a2252218c9cf1352015c02a8aa70862068448e82d699cf135c2a184da99cb12ec3c485fd0e9621bc2ea425980ae01540018001025609644d08a631399338e5498a5499c3058c338852d0a761f2266fc92f0c262262662c52d198933762c685f50ba5336e39187210a721fb40344cd18ac2334266cc82b0ac2022266bc26f0f953356107878b0e95334e40687ca91fb23f446c4cd1857a0222667c92d11e133361448068999708c4664ca55198f2a4c4de4cc58a5e2322661c873072218ea660c4130822022265fc70110e932f640d892711e132ee06880cf190532e64f28cb794e2296265ac4130d6623e2659c163074132c61d081870c7532be0a0863a995b032c1884cab83fa0c3a654c70310e9329e392871f0f2e07aa652c65f00d1328e1e58c8c99430be417d801a993f1f0c3e582950a5e01a264ec827104a022264dc97f1933016c4b9c95912e5254e4a98006992f1c2428987c8992b001c02d8953150e25c2649ca7919232a4c4ef4c8f94aa1cb2646c7e70fca01a2645c5110d5a18e2644c87118e9321e1f888d8990b12ec2e84c838402080c640c00700ea255c544897e98ff25fc03a4c7d952629e263dc47308e21f0263cc5970b32006a63bc0dd0ba931d610a874a98e7123c2dc4c71977a1d6c5df4c6f86962f22636c355172531ae6358c1d0bd23022635c5df0bc63032634cc6717920d2c5d64c6786720cfc5d84c6598ca3124628875318ad31966328c450eb6311a632c7550ece313a631c029014a054c0a1807700d1) (q (ReplayFast.packedGroup 6 0x2b9c69e8cdd0bea16341e783cd0d6222542ea80690f2a1df4263866d091a16ca69ecaa9003a22844958d37919a232c336866f1a031fd40344ced8f160da444b4a8b91f6251c46b880115bd1396565818b01822aa4550819b15a6283c5758d6f09c9283e0b7805500022a7c1f183e90256034c4cf8a891315263e40a88f28d8f19b446444ad951a2a2a002cacb00e603cc0b7805500022a7c1bf8ae3000a2b6c2568ab30d8e0c3c55d80d3131625644cf812b131e2b0c1af8ab7110235b24d4c6fb0efa1d124c7c023003e33b411789bf13132adc4b189d71a351b1e2568ab30046007c4ef89e312da25944de8a97045e08cc1608ced0ea22b0c4c48aeb0d8e1fe441b8ab715be220443f894710be2b5c3f48ae6931312b45598023003e08bc6768ac304661d44498843092bb17ec388c949112912b63c58d3715a6066c56183691aed068649d8d30800b0dfc5718acb00e603d4079816f018201540008a9f0e521c4455d80d31ab626244c5898d131e2bac4aa895912b625744d4899f1302283c095812d03422acc2568ad3033619e4561835f0009294e69389d4895b008c00f85fb156e346c43f89d715ce258c49d89bf112a1d4411941a195961ca46ad8aeb00aa2a9c1b18a531586068433c8005800a20144708a9112da275468d8ab6800b2a9c0028a9f00ea201c4708a9712ca295c39787350ea212b444b875d1acd294e1b1819b15a617ec6a3889a90671e5c67847118046007c18789df12da26f43888ab31a0208ca388c30f13ca259c52c89df12da294c50980250046007c6a4872f1af62b0c1b48d3d0f3e1e5c3ce8ac715ae2b7c26d88330e2135ee6a38d389aef17d444d4d7586c635d26adcd5b1aed35e62fa8898998f331c5484d7783162a842728ad303362b0c1af8931080a0ca4196846505ea0ab411044e58bf624bc34f86f70ba6175c2cb8553112a13942634d75842a1e2c1958d13098232226b9c8fb128a23643fd8ade9ae331e435085d29ab70d8c0c58aa11ab62b4c0cd8ac3126210141968465047e225a6b7c5fb125e1a7c37b85d70de6154c25d8533112a1e0c2c24d6d95ae35ae2fa8d698efa226a6b3c94715bd34063a8875f0eca2b7c56385fd112a25144a38d009acb17d46b1c58d0ba935863a8875f0eca2b7c563892d1abf17f444a4d5d914a18ea6adc5fb125e1a7c37b85d30bae154c2cb88950f3e131a6acc9071aaf19e446d4d558ce6174a6a9c233137a35464b689df061d353667c8ada85b71aac2ec42058d3e16342f885d280e7030403982db0196353410249b98b1e26e26a6cabb156607cc1ed832d06c626de1bf8ae2840b03040b780f301ea01cc16d80cb1a9a1d4455d8ab303e6062c011802106fe2b8c1b1832d06562adc436887105e6225c55f88fb136e0c1410289d515b625b43a38a910ff223a446c8aea9a9f203c4784d4d95762acc0f9818b004600841bf8ae306c60cac1968ab710da0bcc1ed8abf136e0c144eb8963142a35341028ada9a9b344c012801f0f16322424d84b509ae2b1a4dbcaa9003a0ea41d983ab15ce2b0c49e88cb119a119c29d82e10cde01a2102c055154e008c010800300022a7c18289d512da27ac5138381054608144da89b712b2256c4cf8981025a1a1c03a49b98ca218ea16dc9b9159601cc559812101820dfc571875103e603bc5548aa1003a352456d8ce500962b1c16d8ad70ed22b7c2278ad303362b0c6a5c36905ce0942227c5fb19d10b6e0778aa115520074672804b031634e4561836904a20b6c2274d498ea234e45618369112e226c4a385fd15be1d745634d418d6620740444d29879a01a24dccacb00e62acc0f980f302de030402a8aa70006000454f8d411576034c4c4898b131e25544ac895d1352267c4dc812b040a0a941518ab710f62b8c1b18d1b065a27544b689eb15220e041d58ac3034234a42028cf50f3a2bac56f890b11b535065658073156607cc07a812101820c341bf8ae31a82351e3cb8d3e9a8b2b9c2fa8d43927a22626a0c18b01de2aa4550801d1a722b0c1b48d3d15b63394025825105b6113c69fcad711022ada227caa915421bec44d88970e96113c26185cd0312022269ec025003e226c44b85fb0bfa24c44a38ad3158e2bac56f85730ff6136c3638d3b9a4e284a69cc19b15a634de2fd88951a6b24ec699cab71a6321fc5734d2f891e16ca696c4950cca16ca695ca791a4f2a4c5484d2594fa29fc5364d118d521762216c4a30e5908ae43c8ad680e707cc079816f0182089c115842d0ea201cc0658abb1a222b8c693853f03e62adc0c58121155201545538023004200740008a9f1a4a2afc09582f3133e0cac197895906be0f6c207897f15862bac03a819b054e2b4c6958a9112da275418283a907722b9c49d88a7199b23341d288cb0cd614ec6664d2b91c22364339868911f624344818acf15be2b9c32a85790de9349655b818b1a0627544b689eb1a522b0c0cd83ab1a4a2b4a694cab706be0cb41ed8897070224f41d98ae69a4f2adc0c58d211a0e2b0c55f819b0756340c56989d512da27ac692c38107c62bac4978d238c0a2252688c75103e61dd43b1876f15be2b6c6888ad69a272a8400e842f85ee0bd400d4209954e000c54f80750412260453b89b680e710b43a8822b03e603cc0b780c100aa2a9c0008a9f159610bc5718d131576) (ReplayFast.packedGroup 6 0x368e3f8806899eb163467a4d538046007c44c889506d21d446a98ab29b1f32444de430b800a05bc0608021003e23ec6d1830b1b1e03fc4c8896d152236d45698dc300aa2a9c0008a9f11b623643418679054e36626dac943129237026c7c22b158e176c6c78dab99e612ec56d81fd156636ac1b4889a9b4700146d18db49b872bac49589311b832b9c43b8ae29333293c4cc4db59aa20cdc55b4cfd91b62b1c67e8a9a9aa3008400f80ff1aa226426d1c0c101ee368c57589311b2e2b8a6d1c58d0bb623ec67a4d8f95c617b456989431b1d33d66da85d2845717ac2f78ad312922b8a039cabb159600140b7812101822aa45508055154e00740008a9f00e608ac67a83db141e0f941ee8aeb157e04ac456899f12b225fc03a853f1b4623cc47a869f0d662b4c04485eb056e2b1c1d38cf3096632826d1cd9715c623ec41b892d125e2b9c56f8ad30bd615ac5638cf319ba126c25d86730d522b6c56787fd0c8e1b4c39a8ce3148933d655d8acb19ea0cf46d18aeb1aff365c57185db0046007c102889515a61d442f58ac70f361e7c56f8ab3124608cc16889c31afe10ea6d1c4251b82368c5714dc18bb60cf46de4dbf8f3622526decaa119ba163444a86730baa157c6d788db1b77240c486890f15ce2b7c569879b0f061994263846f0b6533d655d8cf5159536e624a872299f317ac67c4db78976175a67ac33d1b4e2b8c6db8ae711f6366c67a4db791f620dc5758cdd1b6b19cc46d8daf952e25944f1830e9b4b12442d94cf5861e10dc677c9df152627ea115cacb00e6176c55d833d000a03041868cef045636945718cf515ce362457589031a8f337444a86731b1a351a6c4c5db1b1136b62f58ac699eb176c67a8aeb1b1322546d58ac70bd636226d5c1f319ca36b26d2c4251b47368c6c74d9d92ca29f2115cacb11f636945758daf15c636ac565812104562b9c47d8abb067a36726d7c1210456363a6d2c5db11d616342e9422b91f62aec19e84251542007441b8aeb04562b8c49d8ad30bd62b1c6798cdd096619cc0c388db083a108454888a719420ad44b683a513f60ea421b422b8bb617b42f78ad3158e16341154cef8bb60cf46d28cef15d633d4573858d1b5d36ce53e8db194fe27fa6d7c9031b3a174c4fd86731b1933d62ed833d084a368c57188951a8e25b45488da915be243467a4da98f061e746d48ada9a8f26f46a34da38bb603bc55485ed0bde2b4c563858d0cca16cc2db858d19e6174c26e86a10df205640da4cef867a008c0108d9715c636bc5738d9b1b4633ba6d7c5db15522a8445088f311ea22542b1869f0d662b4c04485eb10562b1c6d6cadb0f3e36a60fe8ab29b4b0cf409088fb1b4a2bac6d38ae31b522b9c6ce8dab93f625b45488cf599ea236a6d4cda515d623ec19e8aa1003a24ec56985eb158e33cc66e84b30ce6236c548896d13f62adc21b83ab07522afc4538ca10741369e2ed85ed0bde2b4c563858d1b1e08ae33285b3092a08aa6d2c8fb067a008c010883715ce366c677c43719de27f26cbc5ed1b13081456948379252249456985ed15c501ce55d833d000a008400f80ff132225b44ef807307b60c3c1ed899512ca27fc4c8896d152205bc41b8ae71b1223ec48a891b15c62b4c2fd8d969b130f6c5548aa100aa2a9c0008a9f086e10ec1d8829d157e04ac4cf895912fe01d429f8cc115d6153646d854d11b120de4cc8969150626544b289ff132225b45488d8906fe2b8c2fa8d9680e726644b48a83132a25944ff899112da2a444ef816f106e01cc573899312c6275c6d24da3922a246c6d18ae29b4b008c0108d9b19cd364645683a080e701cc6c88aeb1adb0fa4187407391f635b457583e911b210ec1508072906f05bc060830d106e2b9c6cf88fb122a240c48d8ae315d6368e569869f0bf623d46d0c86b0ba5367e4ca896513fe367621b8d9b87722ada41bc99912d22a0c4ca896513fe26444b68a9100aa2a9c0008a9f1b123644575883715c6365c2fd8ad3121e10ec46d88d9053a153433c8d9980ea04b44bf8a89133d365e4cb8967138622546a3cd951a8e2aca6cac7510046007c0fe823715b60b443c18ade906f242421d88d911160b043fc8751106e21e456f8ad70fd2217a6c8caa91542228464ec8f311ea1acc64e4d8991f610ec14e807315d635b649289b680e723ec02a8aa700022a7c46d88d90a9a01d44bf8959133e04b433c8ad3127624fc5718adf106e222a002c0f301ea01cc00280cb1ada2b0c55d8d9115a60dfc5718d3306be0094011801f127a225c44c8751156e220456b86090f2e1e3c5638ab315be15cc1198a0d09b508fe11f8d889b27203c4794d9195862aec1bf8ae31b0b0d7c4a48d849b1f21dc5734d8d92da2a4446d4d8b86c636261178ab29b0f0bcc1944d858c0a22626c1c233156536064e184351aff259c5004d7d996e1cc2666c8a7155200746664d7b8d4635be41288f09adb066c569818b15520dfc5718ab7110221fc56b8ae71276181433288950de61be43ca878f0aaa161424b87f31acf16cc43588c89ab7125c0344d49914e0e826a2c967138534de35384e58a221902002cacb018200141bf8ae309ca2b0c6a48aeb1a6e2afc1f88abb06be2adc43f8d449a6f2aa400e8ab7110221fc56b8ae7127a229c1e38d369a932aa4550801d12622adc440887f15ae))) (q (q (ReplayFast.packedGroup 6 0x33d456341a1993a2aec56580f701ea000c0608001153e06840b880d3156e26344ad898105360f6c55b88fb0bb62a9c54f83eb07c601d455f853f05e6341c19481f306c62acc41b896d152208fc34688d6931735c4044468d900a200456d8adf19f22514569423f8ce61a3411f85d2906f008c010801f137a275411784270609068641b8ab71a822acc4c58adb19f206824c5cab711f6262c6988ad29a83176c1b18833113532765658aa9154235046a383db07ba0fa455f8aeb115a32726a3c0f701ea03046a38aeb1b1235fa6a3c0f70bb6030444a8d47121a2b7c6d48dbc9a8f03dc2ed80c11a8e176c6de4d419596000c0608d4107d220da6a0cd41106f2bac41b8d329a9336c44e04d4191f62adc69881a183422b4a698c5db0bd62b1c2c68cdd0ce6236c54a8963146a21fc4408ae715ae12542d986430cb61894567498b91f635cc4a28a9115be25b416889fb087525fe34188de847f16545674003800626da02ac4950e3d00163f78da2800700140018d1b01962aec060805507b62adc11f8ac306be04b41968abf13120dec44b8993069a25fc559896d14aa262a4c4c93d1a6108fe1ed81210692264c1d4837b07722afc57382f31a91015600180cb1576001468d816f01820154198823f15d626242a78ac3080a25fc196896d156e29541a6889713162aca4c4c0551262262211fc0c102de001400180cb1576346c02a8331047e153c561897f12da295455b834d1566225c67687510f3e1e7456d8ac715be1294682c7fb0e59267e3028ad293171d440f982150f3e2b6c56384a50e6125fe1988a13156e0d3455988970ea2009400f8ced0f3e341456d423f80aa0cc447d823f1586252449e894715a62b9c56f867f11b62a444b68a450daa15cc563860911361e544acc87d15ad08fe2a7805480e712942e040558046008400f80ff132226544cb896d12ca259c54889ff1386358455b899307520154575807315860d7c202845f065a0b040f9823f112d015600f802101fe265c4b389c3132225b4548899512ca27fc6b08ab713162b0c1af8055112e22644408ad70c0a1e3c569890b15bd04b61fc8d8680ab01545538023003e000454f88db1a82236434886890ff204b44cf895912fe01d41538807100608bc56d8adf15661e0c3818d91842a1d1a039c121075233340398abe999b0bcc2078d909317007c01080ff132225b4548899512ca27fc6b081211b32240c4878ae715a6262c55f8ab70756264a4c5c2f3199a0ea44c54d999a8210ea6b0c8fb1ac22b0c4a4893115a62bac6bac67f11b5358647d84370876350457589251b362b9a6a0c055154e000454f88db11b21a4434482a11b31346e2ed85e70bc217945718ad3158e34d467a4d138ac22192507c6b106ff20a4478400386fe000a4c5c993156d04ae25d874480e70eac55b40579b4e2b2a001c05502de000454f8073060e034c4c58959133e04b40958acb000a0304571800306f62adc02b899306620d341a48ab3158635d456d8d7911f6252449e8931128e2b4c5738aeb15be19e432387fb0da227d646b899d9a4e29124c9c0230042007c07f83051446264a02bc0c100e62b8c00183db156e000402a816f153e0c1c069898b12b2267c095837b131a256c4c08acb15522a8455380230042007c2ed80f7060a275c4b189bf00ae22641b1835f15662b0c1ef8a0f00ea2bac29f8d5115b63584119823703e60b441978adf10da23cc6a088f480af000402a816f153e01cc18380d3131625644cf800301822b8c55b812d0c322b2c02b8ac3141e0a6e57588371a61000e571805502de000454f8073060e034c4c58959133e04b4095898d12b62604565800500060a6c198899d1af127ae15c808893972594524499d85362a9c54f88fb1312252449e8931128e2b4c5738aeb15be19e432386d1148a25b454888dd1002200c03a49899586153e1a48ab68537008400f80ff1312264a12dc6470da1000e571805502de000454f8073060e034c4c58959133e04b430c812b13962b2c00280c10bb603dc001835f1132015e1af8949126208ac5638cf3096633742af8d130d76100c194400395c62b2c02b800315862adc68d83ab13aa275c4b6896313d627f41c084330536096a1dfc78311290c2e0c38cdc80e72b2c002816f01822aec0398ac306160c24186854f136e2b0c01280230042007c1df80ff132e259c4e18a1908621d4469f8233158e2acc26d83690f3a226456f85fb0ae62b4a1dfcac30046008455b8d83137e258c4eb830510fe0dec02b8055000204ac4ce895513ea0efa6c1c5db0046007c6da8ac70bd62b4c4ae88990ea20da46c14db5912a34fe011801f0ea21e7c6c14cf5912a1e5469f454f8a9e26da511ca8d13ad153e47d812100aa2a9c010801f00022a7c4a4893d1262251c5698ae715d62b7c1fa83f1157e04ac4cf895912fe01d434188010ad62a2c5488a9912da259c4c88a45144603fc369822b0c86191c5638acf0b1a33cc459849b0c7e140c2a7430b861636d467a4dc389b615cc56f4db59b6a26da6e0c6950ba536d62fa8d969b5b36b46d38ae29b5b176c6cbc899112a0da455b8ab303fa2b6c3be8cf09aa3176c2c682050baa2b4c25d8dac99eb0c2c0028cf51aa20cc41a28d7915c533d618580c10bb603dc6a98ae319ea365c5754cf58bb6354c571888519e9) (ReplayFast.packedGroup 6 0x153c2e08837137908be33f88fb0046007c1b2836d111e2aec559898d07d20b445488a9712da25944de89fb14d228ac11b854f045e10ec3bb8adb03e62b1c37d8cfb0e8e125436687f90e3e1f34420499f95860004557860d01822aa4550801d19ba267c44d87950f2e013408e811b02b205ec0dc499f818233743398001155e008c00f836506da2aec559898b05a22a444b689bd046e153c3bb8d4c931b19fc4c5c3e911b5262633f8d7512c733fc2e0496194fe28aa4adc5db113120de5498a2690673654119454f8046007c3af84d585a208da214c18b0239109e3ec88c887e71294396429b8dfa21d2000c001136d08263eb8720804b01d44b08986800300041988025156e0d345598833112d08161d9838280af15cc36a4025956e0d244c48ac2800729545498a128003007c0108057018200040658abb00060324102820905362b0c1af83f301fe2adc4cf835f112e1d440c5812d157e009400f888115ae18243c787970efa2b1c56f8adb0ae6129426d8a13142a25b44b18a5513ae1cc40f98d0287e7009400f899712ce286455b889711021d4456b86090c0a1e3c5638dc315a50a6e14d819b133d0a6e010801f01fe26444b68a33156e264c14d83a907562b9c55f88a7119a190c302865b15a62b3c33a862484132aec10483f303362b4c0c58ab7004a008c010801f1132225467a83630ea22b1c5598427046e26fc4e2896312d2275c50d830509b60ee42b38ae70cca1be2213c2d115be1e3c6784209957608241f9cd171585082600f802101fe265c4b38a1913862aec01280231132225467a83630ea22b1c55989cd09ae08cc11b82c5094a0822102c2051a6a2b4a14dc3b91325081655d820511220fcc14d801f004203fc4ca896513fe26444b68a91084e0ca455b82f313260eac55f442791f60f6c21b8d7515d624942078ae707622afa102c20507e7066c14dcac3127a34ca11fc8710f85081600f802101fe265c4b389c3132a2594524899112da2a4447d8abb040a2b0c498894706be2bac56f889b025a19fc55f88db0daa235c54583f30ae61fec1048d3f158d081600f802101fe265c4b389c3132a2594524899112da2a4447d8abb00462adc4c983b907562b9c55f8939124a0bcc56f8aeb0cfe236c36a88d707b60fac213856b0ff60ca41048d8a81a716546e040019596015c060800101e6034c2fa83311131034e2fa88fb0a9e2b0c4a4894715a62b7c1988025003e163466e85d50ce6226c24d875101a62b1c2b984d70daa272c50b40d38f3e2acc1a68ab680032b2c2fa80011596015c06080d31586345c55d8205061a0094011801f0b1a33d42ea8899112a2b1c24d83690ea22acc6868232840b345c55d8d971aa5034e0008acb00ae03040118021003e163466e85d50ce6157c11f8967132e276c07f819b15a6081457580d30852339a11fc8950ea216342ea849b004a007c50c84d70535034e24d8895154236ec069422b88de131a069c8950ea2009400f8cf519f9000656585f504562b2c02b80c100022b0c4a38adf12622bac49e8ae712922b4c47d8aa91542009400f858d19ba1754339849b0abe034c563857309aa285c4b28a490d9e190c32385b3159e11bc35584c7011208fc55d821d1a4108fe550801d07e22afc65088b31951034e66e858d0baa157c24d86730976327456d400191f62b2c02b80c10042007c0008aeb125e24945698ae7033603fc4ca89651492337433986a90da2191c5674001845605c41ed88fb1596015c0608aa1154e00740008a9f07c60fa41f58abf1576034c1798329131a0cbc55b836312b607cc5598981106e01d44b6853f047e2a443468adb1316086c5698c79033617544c98741077221d44538ae68d1b201446b422b91f62b2c02b80c104562b0c4a48931128e2b4c5758adf0bea1a345638573004a007c2c68cdd0baa19cc24d84d51b1a284a4acc8af10e91a3666e8cf30ce6157c46d8a91152e25b44b289bd13c627543468aba84572b2c2fa88fb00ae008400f822b15d624bc4928ad315ce066c6cf80fe845723ec56580570182008400f858d19ba1754339849b04562b1c4ac80ff004a007c46d8a9112da284c26b87511a7125666c68990845719cc2c688fb0042007c46d8a9112da264407f819b15a624ec36d8ae70b6612544ac40579a36015a07bc7eb00d1015e07b805715c506864b589c681ef2b2c07b85db0182008c01081a1158608ac55b8d17157633e41868d83137a26fc4b6896314aa275c2188305075221fc4408ae715ae16343be878f1a7a175456d8adf15d6126c39ac7fb0e6933e62ed80c101ee08ac6d68d528457176c47d89491262251c1158ad315d62b7c5638cf919e612dc66e8adb093619cc64ec7fb11ae2a4454b896d12ca26f452b89d5157636ac3998d3f0ebe226c1b48ab293ab0d7c690889b03e634fa346cdab061d068656580f701ea176c0608aa700022a7c64e8abb03421a345698d3115d6341c1ed817107d60f8c0698abf131a0bcc4ad832f130201d429f89d513172aa4550801d043a086c4c54d319aa22752683c5db1a0e243456f88950f062752683c5db11320d8c55989d50bb62254011801f0ea21e0c56f82d10876352411b49c194fe27024eac68d15a6176c0778aa1003a33d42c68cdd0baa1a74263801708de16e42d98667017d1a362ed85eb0537)) (q (ReplayFast.packedGroup 6 0x11b428c81690a0a28844fc898700ea07ec59d879304a139063a887610e3e12545a64e3f8b1a17425a4c3e311b1167e2cf8b490c0a2da271ec8a30f8138ee3e48a8d04aa27b41c04e278ff612944b188d69c2f37241884b499692167a6f4c7810e3d26064c080749bcb203c47b4de38ef61c7a63ec81f11e12d2643b866516d9167e5aa805d00c219c4713859e949b2a4463e888a8b3f2d642cf85db03a2190c59b8df316d218242fa8b4d16a219d470b8a4d1bc624e42ed809b01322d8425285c1145e293c54d8db112722dc404d8099012e1fe446b88e10fb2243c1ed88671692224c2324de3901a37a2526cb710cea01e402f8aad15e62d9467c85730d9e29245238a4d14fe2a345278a2b146a2a6c6de85c10c46235c5a184a50a061fe45b088a30e06379443a87cb1942378a70bc5f516a218245a685db1142249447887f9101e2d9470b881f16c238e62528e378b8228b452cca7114b21cb270bc5f516a218245a685db0ea21d743bb889716c22cec676836316922d0c4918e169c6b032c5a84e338fd23652718c779111538be4ce86d09c5b0fc446d8e2b9bae0c42714c19b12421b444e5c9cb1115389e3068e209c4b293c5264e238b1a3212710cdf316d1387e4398513192e0e6c3204e1d891e386e38f873d08fd386613783a69c2f18343028b3716b238560cd8dbd1c27383c3684e119262026404b840506be1192707c837148938364078d8883a3381c0e8807b00ee196c33286b69c172a44704ca9314d137f641687c083a307446fe8e0796da381643f8b3e9c0722c46544e0191360d7c4a64dff86ca04726fec07b00ee196c33286ba9bf724742b985e90d9d37e609086249bdf0f6c479496792ce1f345378d8283a337bc5b2805d00c21a7c354867116b2163433986431be62da449285f5113222540e88df596ba277e4408b3e92d325a4526496d87b637d441f41d18ea20cc449288a10efa1e543cb8b61169a2cec2b98b3f03a22d241af836b16862cdc0fe85eb0086277c4b68991137a284c11984d90606126c07d80c10ba907462b98331124a228449182d103a229a4537896d12ce292c36785eb166e0d945a181fd13bd0746492884510861f343fc81d093bf277c52a830f0e5e37de1ed8df58ff223ca6f9c87b167d37c63ef88ca9bdf0174030869f0d5219c44938db49bdb037454f4deb8f760e9a6f4c09b013224e43c188649bcf1fe446b4de580f2017c00c87090f9621d417982709bc70bd41384de18efa20b26efc5fd113537760fe872e9bb715cc3674dd9921a0fa46d7898a9baf2a5c4f1ca7f13c5375654b8dd394fe295a6e8c7f90f81373e38187c09b9b037408e49699b0625a45394dcb80be2ab40e381ea9b9328bc52789e69397272c53e4dc783ba0c126e2c2d10469370e24d84f89b8320dc53c40b1816205126dec0cb0b890746454807b00f2017c47988f1119623246de838b04e2073c0e883d50f8136f603d80610f8e1f0c3168dbb88fa14526dac09b0132203c6d8c7d910c536b6168883e9b571fe43964da986c634d24c6c90f1319369e32d86389b470d8c1954d9f84361d3a6cdc21b0e95366645286551199365e0cd80569aaf0f8c6ab4d959142249c4654d8d9142249c4644a05914223224b5c96b1409362e33f88d69b1322b44794d878ae620f26c1c9230ae621126bfc483093a135a6b9c0cb1ae30f741884d638c8612042dd4d6183fa1cc2649cc930621354e4ef8a931321354649288c89a9b229c1cf49579512255a6a4c19b0879351e0cc8c9b993601d26a0c00309a5323e5498c8e9a7f064c1f3843a9a6f066c36a4971875610da4aac97100b5254e4aa895294cb22bc2ca8d36901301d44048985148629921eac87508f6341c31988c887a70f5403183d28fdf163c31d46c7928234f469487ef0d8d34f646688cb0cde001269cc0ab01cd34d610a82509a530f3c6944d338a6a14c438f4d319032348610c87469a1b343468dc6690fe62322686cd011192232c3358d289a0f331428a49db8986276a567cacf1a062e643b58c0e9a071ddc3b48ba099fb00ec01f85d9162533ee60c877118992b3e5678c46994b31e43f987f5194933e65b2890b16e133d637d872299cf31e43f887ef194b2b0c0348c9d879e233263cc8c911960f345614adf869a010c07f4ad38bea30a2567cc130ee22e92565cacb18221dc45d14acb8eae1d645cc4ac79142229462f867918652b0e3308ca4957712e43a24ab390de16e2553c8150e892a7e2fb8d62951720343a24a278f0a1d1a50dc20d065528665388a1893b7205c3a249d78f9a1c7a4eac21b06551b86370811c939b0fc46ba49c7852201a24e1c1f30e8d267e3818744845f2b8c117899f0662000455789b78c1a22624cfc22f15c6267c55b888110fe2b5c5738797127a2acc1a38ac2933f0cc40008aaf0a9f183444d422f95c600045578ab7045e220456b860d11320004557860d01820d941b5836d15762b0c55989b7159622543a887950efa153c5638adb137a12944cf49b78b1a22542ea87510efa153c24d8adb137a267e0fe896592da29543984833901e333a2a7c023003e1d44419422f95c62adc0008aaf11f6220443f8ad715ce183449c8925127624f456f8aeb15a62b0c4cf8acb0cfe08bc2a7889a8d9b1c7c46085b28a9f1e543cb877d158e2acc56d85dd094a) (ReplayFast.packedGroup 6 0x386a65dc0331975320e01a8c829d3700fc74d4ce79282339a11fc8b1047d3b8637e8eea9c3f22bc70f4edf86da3b7a70bc77f1c2d3a9617a8ea49a631c1c6984cd9807e336216bc09105ad334e3818cd285ab024416a419d811e06720cfc08f033d078601181e083bf008c0ef4207806a081a258c037096112be01b84ae997b228465e4c8b915e322a66ac70719a9011600f80448aeb024c2ba4cc390da330a761c8a9195136c649e8ee09a73026c6d84833915220ca115c03f045532d601d8d388b13026c2c444cd807e1332262c03f0989132601f84c8899700fc26544c7807e131a026c0390099162e4568cb48b0f026c2c545838136160a2c2c09b0b0d02fe04d8584805300a405f42eb81320baa174c09905d10bbe04c82ee85e3026417841b5812e06d20ddc0970375012601c8048837b025c0de404b8072012a0dbc097036d334601f8cd081cf00ec07340e9807603a2075c03b01d5088e01e8222843f00f410f40ed807603b2176c09905d907c601581f08373025c0dc4225807a0892110c03d0441325e4578c96893300b424c41ef805607ba0f6c02b03d907ae01581ea9cb7025c7614db59cb636d2789c79711353c462f38dbc9e1f0bcc7574f0d83360d2421b4f0b80ce0f62784c5110c713c1e28887c89e0b130c3a74f038a221f02780c5630aaa219277fc85f0aae219a770c8a71dc13bf61ed88d89df7144438188210f813be619b8cac9def20546c44ef588de1d2a779c047023d3bc60f9849b0e9529fe1b48ebe93b329fc4ec4eef82a21182776c67f12e53bae3f087c10a561c7a3edc7db0fba01a2774cc8d11953b9e133839e92fb25f403a448789b2136c23584869dcb0aa4153830e94e31a1446d497980b6290c4bc4a6f8d121702375c6eb10cd27465378a71149525ce0658337062637242e4495792ae001a169c2d300b625cc4e8423f847e0e7a771c29f053a0c3a770c3c711953b7e3cf8edd8c2a227a76dc81f11e53b6624d84fe9daf1bf43904ed589361d12769c7030e8d3b4632186d09d9f33fc6de4ecd903e23e24cfc7f9133d3b2e0f983129d9309bc1cf4ec789661752731c2fb1cc53b1635488f89d8705d40a881b69d831e7444b4ebf8f2e225a515ca7f14561712704c83d14ab382452a4ebd8f3e377a44ec79f11393aee3cf889a9d73143c23f4a6b895a29aa75bc3a7073e055464f4eb58fbe1f0a07bc7ed01ed3ace03a897d139d3ac645787c29d5f08541934ead8ed636b2755c3f107053aa664388d91d4f0f8c5e44ea584360cba751c58f0cb62334750c7ef0c720a540aa8cc500d1385e37d84b90e9510760658e171d3d0c2e0c1830a88371074041841a9b371c1c6cd4e9f819617942e34e9d94b2236252bca5714fe2a5c46c40b185e621d41cf83a5081a02c274dc4c50aa615844304e998cde19b40344e978cd219ac0344245848e09142804e9588aa11141934e9380ca019c1e84e7f830e107a72dc8ab11662fca6dacc37115a2f926d8c5350b05359619d8cfd87ba0c3a660c1e50e411d360fe8e7f0e5911063a68db1125a35946da88a10b7e1104354859511ea391467e8cc1103a022420b81831cb51d366d88db5114224b440a8e5f077e1e0c47986b30b9a1d344f5c03d13d511066d88db5114224b43ec880f1b2a23cc220838b19821f1c0098d069d23207420888f29b6322843588cbc9acb17f46df4857851a0f42220c92d086224b46da88a111e623c435886b308821a7c3cd88571b621054044803b007e35926d8c419055e36c2552c58d0bea16da42bc8570b0614cc46444419142101c1e683cf08820224552800500d2232429988629b6b24b46da4e8f882e1acc47a4e8d96560222745c1830bb1396e72d85d89d13055431f497d950e25f2743cc330c12302a742c029005a16ea741c40f065d3a0672e85c09cff32e41874e7d924a391273dc92d112939e616888449a1f18246874e7785e621d273aca97132b29fc4ca4e7387aa196c7034a5994b22a626a7c8ab1a9d39c649888989cdf251c1df4a1794fe285a711c5f31c4527a650389e89cdb1efc1d34e6b815e050a217caad15e610ba734c7f90f85399e1b3845c9ccb196c1ea4e6381520e82730c87916d1397e49388151c89397665b8a2c9cb7131c00b801908f20bf443a4e599c8628021eac3d51be9395e3a98d051baa236a6edc5dd1bb5395628a87c09ca736744454e5187b60c9a727c2f31c9b1bf445888749c971df43a34e498bde222a1eac3d51c0d343e3ca8d0e9b8337044454e478e0232fc0e3872487ab0f547104d0f81360254687459f893617021eac3d50b3d391645088f09c8729c45374ca18eba2a462ee8987894a15cc269459f80be2ab403d806111461f7c37e87c10a2a00642388ca687ab167c0e8807900be2ab4579807b00c2261c37e8df316d21f7c45183d5105a1df438f87211522123c2d2851510ea1f24650827087ab228c02f805d00f62494465889911ea10fc1e8838b07120f543e44a9180f6018400c81c50a2a1f224c3c7f90b3e2d540e8809b012e190c3f4880f101a1bf45b88b6114fa2da45488b59130e17a45a68e418f220152548c93f0ded29f63f4809b013224e43c78866930f19e45778099012a022c48388d7152e2a545488a7f151a2a4c52b8a7d146a291436786d11c82222c198872f0e5a188c31281f30a86)))) (q (q (q (ReplayFast.packedGroup 6 0x2f727fdc6011f113fe62ff84bb0ba93fde10d84c31fd131e64528c789feb17f47c14ff38ff62ffa7f8c79511293f661b58fd8845b20f411688409fdf1f7c4644fed8f1e225a7f5c70b04ca3ac2751c8a51d453fa6009800f00793f8637d87d71fc13f9e37e87e30e493f9602184da9fc71bec7f0c77b0e413f7e3ef8c4c9fbb1f442b8883c9efb1f7c5ae4ea1914a233475088c89d473dcc32f86611ef93a16452865b11921f7c7424e89934a0e0a742c8a50cb6233446482950b1e3a147518e8902be01a4662863f014a3cc2744c2950b1e196c74288a50b6e16ec3048539093201a42388e889fb70a440f549a5934a2a727ecc60111313f5e61d87fb18793f563ef87249fa71fec6434fd197fa1df45ff4fcf8ae617ac3674fcd8ce6030466e44b188d612c27e5cb5f1642326a7e4c19b01f93f1e2c685f71f8b03742e94fc383f607dc6404fc18bee16ca7dfc6451f7b15b43674fbb8e461c7c14981ea9f7334cc2c14fb785a210d27dac17b0d753ece06e83289f630b445624faf91461f7c7d78e9911913ebe3fa86fd1146232c14882870e4a1f0c3e4848f0aba341a7d6ce250d9d3eae24081d519e93ea67078dda9f4f33fc46b4fa59aea3c347d1c96b15393e86168834708693e7e1b5889e9f3b0fc41884f9b952a235a7ccc56109893e5e3ef871e9f2b1644247847e9f271bec38f4f918aa6160a7c7c87106512b965728b691efd3e363c188969f1718347c4c36511313e1e0948c949eeb18347ba4f858ae613627c1c78911293e06049808f0da93dfe4518f730cde19b47becc8d1ef734a44654f799872307c33a8c2c96ab2d54009800f002227e27bbc2d115793dd61b588989ee7228c46488cd079e32327b8c2f504413dbe0ce895f135912be01b8547095e28460038a109edb228c4644f6b976e19d45da4f699ed20d541a58b909ed32e5c1a78bb086873da41a1834f17593da65c8833917250dee1bd86249ecb3d947b38c2b0d1230727b3c6790cfe306a7b2cc43185219d461b4ac7958e30fa7b1c2610f8d3d862dc846f0ba93d7e61f864718653d7635886b300253d6e2aa855f09fd3d6679d84790ba93d5e1ee83b108693d565cb876b18013ade1378eb69ea715c42b58c9a9ea3032c2e44f4f830205127a6cc430c8e30da7a5c17b036d3d2607b8069092e1c927a3c2b70576074a7a2c2190e9d3d0e13787db0f853d063ed87c09e7f021c2ad8f3d8f962b241384f3b807e00ec2ea4f3983361b4a79bcb891cf22dca79ac55f09993cbe7538f2e9e670f8c1f88bc89d4f236c7968ea69e6306040a14f2f97be262c5e34c63801a22bc37e8af318c53cb61f888da9e5715cc02184d89ac32eac62a8d6117b93ca635a85630d76020c0c2882d0e7a1752793c563105a1ae604186bc8d6b1ae404286b49e4b020403e86bc9e47213c42a87c09e43164438488749e3f06140744f1d9b920c4a78dcf1b1e3a17a42f78b829e3b30342f68b7c9e3730fc5c585eb18292cae24884f896372cac58d40958e0a1d12026c09500993c6678b8b93067a2dca78bc35306762dda631c58f0dfa123c28985bb0f822b2431f87e118c53c5661c864718593bae5c080cb179d2cae5958c1d0bce2e0a72ac019039e14543e54d0d8e121c2c00d4d0599ce19c42d94ce78b7205842d94b338b2621d2579c1d10cb22bca597c0e306512cae2ef85ed16fd2c9e4fc8647150d2c8e238848d16152c7e3e78bba963730fc61285e117152c5e5dc8bb50bbe2f02589c2fd007600f41964b0f807e00f43a74b0b8f822b243fb4b0783920c9a581c725158307145604aff96ea0d945d64afb8ea62e8a57bcbd306ca2e12579c62d0cba2b240344af18b1e144c285862d093216ca576c60915d31e2444d4ae187ba0cec21a4add97960bd417b8a4e95ab144c23f4ad18c122b363ca889a95931f0414487ca958b066c1a9843c95830a140f54abd87ba0cec0fe830f157333bc21a4ab598f61bf424b8e549563250c6864aad914a339a555c9011b152a8e3a98d0480372b8400d4aa1959a2bda549cac515e52a3655e8af095132ba45504a8795aa2a4a53bcae51519298e5768a88949f2b245434a43957229da51dcab114c528d656e8a4e94672b645214a2f956a28ea50fcac1146927e65688a3281132ab451740399556287a013c027007100be551802e803b00744fc404d804e0132024c0270091012e013804a808b023401880448027004c044401180220222007c00f0111006e593801a95ef2c4c00d4af39616006a578cb0300352a86597801a95272c6c00d4a8d9656006a544cb3300352a1e587801a94ef2bfc00d4a6395ee006a527cb230035290e58f801a94772bec00d4a35960e006a519cb17003528be579801a943f2bc400d407f80fe006a03ec07d003500fe01f801a807b00f400d40398072006a017c02f003527e6550801a8103020400d403b8076006a02dc9f900b5001e4fc800680eb290c03a497794c625da4afca6312bd25be53b896e940f2a2450f49b3950e26ca4f9ca8d146927b654689ec934f2a4c5194173940e05ca4d2ca0713e5266e503899a9347293c51d4985949e28ba0b9c9a702e5260e4d1817292f726940b94075930a01d24bbc98300e9016e4bd805a92eb25d402d495f92ee016a003c95f000d335e38588b119ad3ade4588eb69c3b1c1470e4e1b8e0a) (ReplayFast.packedGroup 6 0xa7421a4fd58dfa3f528cfc0c103e60c528cec67310651d263818748a3370b448ccc5731085465e13b8434a03f17dc80f51958f0e1d1a4bac9750089464e15e8420a32309b420883a6a31f228c654518d8772240c21a4c9586660f9c068831083b3076464a518b9b6610da348c691094217028c4c8a7119d25c619983dd12e1461e3c5889aa30b09b41d351839332280a8c0c899112a1e5c1b7517f914e23328bec0fb1aa60c4a8bdc1fd22f312944b95177992229128bac21f0e9d0fde1fb80c7062145ce32d91718b1e16ea4fbc95f13ed45be8a78a76a2db07cc78e516b93d20c4a897d12f148545a61b58cdea2cf21ac478516590fe290a8b1c0d10b8945866488312a2bf129474f497f900225fa8aec6751bb5053621d814d0869456e4948e44a2b30e3c13851579256232a8a6d14d14ed455634c88f4a2a719d488d5151928623328a7c87b1485453643b8a88a2972a341f182f3143d452613687c2a28f0ad43e55145830e06041d151438d4632f28a0c9c9140544fe3a2874b1032087a89ec60122770db444c513985a208c289bccb5010a131a89ac2d115c144ce3a291318e96208c10f512f90fe2a22896c11f023644ae0bb81b8a2532204521506789fa419c280512787fe24c447a51258f9e006a891c86d10e606e40ba911d0c7544862ad863ea23f209c4795091a12210da88ec17b0371446e4918ddaa16717c485951198fc61f8403451178b8e397672e8730a22b07f406584a50eca010c74f8a2d146235144cd89e9046a03f42158314a22711dc2a984cca22312a42558c80938f232c464872102c6271a887c3c907963a64034853911914436742865b119a23241e483cb0a7201a2885c881092a3132884c1390c7d441e43f8c60a20b0e8414383a6a2070ec47bb510185a21dd442150ff915e163c8628651207a18ec578863ea19b199446488cd052a433403485350dde1be422990fd82f606d2866c15b02be433287dc8ad081e0e7a87ccb590022003c5434a8b8e062a2a87bc6b1105223e287ac17d01cd43ce18882a5062543c610a8363049d405e4a390169ab716dc2dc81631ab543be02384fc9e7b21b44388f3ca1db124484650eb8cca1bba874c011002600ea873c495201216f4439811102060ca2872c5d50abe08aa871c5ef0bca3092870c5610455437e24b8de2a1bb024c04684db1695436e3448c1ea1b315fc37c50d7814600a286ac2e510c5434e4a48f74a1a303f44cd8a30a19f252468b50cd927619942de86f90de61554298889509de02fa852c3e32149432e55285b90cc6432627090c788de1262862c58f0ca216da861c4750ab21312860c66b119942fe37986f90aaa02fa855c347215542f66e983f29fe3183c7f8402d9ee619ac01650bb8d421a747f450b98ace1bda85bc031006a2c740ee8232a163024c04888429a031fcc680425984b200ae37e802a83a342c404b809b03a21be285ac665216716342db402d9ee63ba41e68e96805700ac0168fd4a163025c04d86f69dd3228c77450af914a329212cc8a304b20f3c55850ad90d616da81ac6fb206942ae1f190a521533e8c46d50a7869e0d1c60150a587563eda851c6030ca2163c80450a18f06226a816c353205912c62f584b0a07f0bd481f509f8ae617ac7e78fbd0daa1934835509d85420a9c11a509b8f221bf402a509986a6066c21d41f783ee1cba84bc471212b14ac24c5093a07a16ea813c3e3204d40863bf9020956718243ca849515661c8a4bac96f12e942464b58a50a0ef41dc26945718ae2149441e508f892a42362c685f30b65422e37d87a6a11317dc2db50878b1e196c2db50338c8625de4519032833f25dc0cf50858c2a2b32841c52b0c7d29662c6858f1ec91a3640284a314b21a32840c4950b7141fe3a8889aa0fb390c420507b92c2172a7a9c0931ea541e62e49077906e284a574c61515d137fe06e86011bfd41d617b82f5152532162fe8c84a0e7030421449a7934e2912838c3e31f430eac7d0506f8b3e1d2a836c3e311b541ae0c88c9aa0d3140438f84fd0a6a419e2a98584a0cb15cc7f250638c124022830caa5207a402a823d0470c71417e3eb871ea0bb1c9482dcac10f9141662ce82f710e9415e3bd86fb0fd21c82827c649209d41561f1905387563c32828c5dd029f15cc6ed814f0da9413e0928624a09b27cc314504b8086135a824d03d0c7d411e0c0863e935b06744bbc9771359411617a90438e1621d2290c6d50a421b42820c21d0e9d40fe10b8326a07b054c0528028a077054c2dd5039870640de4f689fc8963010c26c84b109b53e1601b80311f0a2c3281ac77f025540ce3ef88cea06308a4399502f808a13622b4c56909421362816c3e320511dbe3a8876f0ec61de45dd8bbd20422eca815c5290b0540a61d89027833610da59fcb3f001e004c0088a42a04b1c0c80150238ac220b2810c6fb00a9407e2c685b8a03b0044517501b802229da80cc9ed07053ef63258fbca02317dc80850178f1e347280ac9ab18fe0674809c5690da9404606e8329153e0cb417a82f70b6611bc01e500f8bea18345bf40018042007c00080faa01b1254393500b915e1fba804c4950b6532560eb8c94a00f2efc3fd8bbca00b229446688cb0fea2b0a801c785025540060e482709aab278454a831111b603046aa4fff8c2a3fc27fecc0707ba)) (q (ReplayFast.packedGroup 6 0x3f64073528991462532943c1d11bea01dc03d88750ba222bc35d470f8ee2010c1a9819b05a215cc36a8a491496270450b8e43046e3f943878d82a50b09ec140843c8a4f149c29186d6a0271a0c809528383e2074a940c67911ad49fe4538e76a4fb1f4c4aa527b86761d640fe872f14ba27a46b64a2b94562a5a93cc25304a2070c0f75277921e19e44c5527588ea131a939ca450da949c64588e7683a30744703526f8d1201ca591c48f164549b64168eb0a4d70d9444d510d859244327b8c3291ee20cb2934c40511e9499e3be8896a4cb1e0c54552638b3621d2349c0c90d2617127bec59d028222cc31d4f6d8eee1356021835309a9275e24089d69cc30be404441d183a224ec7104c758a2618e24b6c78118e90f564b6843483a30f547be8e610c0a07421eac3d51ed949861f48cac87ab19541ea525f88f2131a92ec4790999496e13d8434a4b324a446648358f9a20d446783a90869495e0f9824ca4ab05041d252538bc638e2928ccb715322aaa6fac6fd1be9493e3ae8d86a49b050431f524b88e61262924c881167d491e2399128a48b11941ff83d6a48702b40558874a48321fc59f523f90f62cfa1fac3f51006237a91ec8370d2148ee0f9874aa473047c08e80a301d948de3ef8b6ca46b20dc039523385ce217a918c79d06c6225a76dc8a91db548be48288d6a12b31ec84a522d953a25ac21a51a78656469c1944ae187ba2b8481b8380a45722c413787c894cf0094533522985f20bec546522793462a6a912c5e51c71488e2c685f50b65488629d816300d1487e90d88a70cd63a5c002921d8792232a90dc8a7119a23241e58004a433160430186eea42f1e1c90ac2130e8d484e20488f4a42320ac20388f2a41f24c4676520d9686004400780131519482e7118cf7030a039a904c5090f9144862c791210fdd481e59b80110026003c51d520586660c3a889c501222613f2901cc2317c630745fb89231f4147f65c88bbd175a2efc5d88baf17722af61688923157947ee6558c20a21b0b3c64d400980124432887c009221d42ee00490baa1d300248744d018012340288cc00922313ba60048ee89eff00247bf49c78012271a6adc0091ab5433600490cc9d430024750500580124012808c00920213a8e0048ea298f3002463c4ff780123fda7f4c0091fd13d260048f489ee700247b94faf80123eba7a1c0091e853ade0048eb680ff002403f4f2580123c927a0c0091e812bce0048af280fb002403e403b801200ea589c009162502060048080807b002401e4f3b80123cea01fc009007d2c3e0048b0e9eb300247ac4e9980123a6207bc00901ed3a5e0048e96a15f002485747db80121f6a69ec0091a79001600480048d8f00243634ca580123292558c009156134a60048d28955b00245564ac380122b0a66dc00919b5329e0048ca680d300240344c9f8012327a646c0091919328e0048ca2a3f3058c0ab83a2a3eb16ec8a5c15f005144a629c849891bb44a43ef88dc9ef71a2446b48dda2de23743328a870cda47d400d80891ef62a4c8fb892322962a828fbc00910e647ea8a5c00911ba19bc03e8665011219b47bd81b915262a1c04091f50b0a196c4fc8643003621b401d803f004e19d48fb8a4f23da182427f879f145e0b4408b8a3b033617841a986d114a225ac21e90990752452c465892514c53dee004886d127a3dea8fbc00911ba196c4fc8665150e19d432191f5003621c401e803f011217742b98ddb1492292c4b08e4300e628d43a5874f0ea21e2c3fc8843145e0b44549893d1efd237600491f5003621b44398871007600fc46488cf11f647dc54991f913f245bc492893b14c647f454391e52296176433c88dd15422a5c54d89611c4a481452785dd24061702902c87320c644a68948a32a407002447d8871007a00ec01f8027094a15cc51a86d50e96062c0cd888d111e047451d52018a5614528acc28722b147fe14682eca3f321b446491f9127645ba8fcc00900fa21b446791f9119247dc8fa91fd124a45ba8fec00910e601f4040894f0d7a47ee2fa8f3aa3ef00242228455078e2c4a8fac86d23ea47dc46451f990da21cc31d8cc302aa050a8a5c3e9229547d6004808910da47d469e91f7927245ba8fac009010219b432d851501123a64436887123e70a1c3e451f18cca47be49f88c8a3db16c42d684f8a3d70a1413851e5801247928f4c15908c5479e6ca88cb114e108a8d5c703235547963fc87fb161e28d28f1ce431b054786381874e805b002401651df8cfe1b3a8eec929140900b64a1802c86b70d6c1fc8f0ea3b70d6c19651d9819603e28ebc79b23ab183c44a51d38c1e3e0a8e8c5550b05473e3ce889ea29322c438188232291473649388f2a39705f407451c98f0e36428e3c8a310e9455e45491569da71fe40f98ed295b319d42e041db8d56174a015c4c70bb10036064868b0b89002e16581db04610026004800d001600ac8948ad8a38b039419751c382ee11928e0c6890b8946fe06083db065146f6302892f113146ee34488daa373228449388f4a36f19d42e251b590fa2a228d9c8a911e546c649e8896a1e31e2c87851af8c72158c3e051ad904a1ab447c51ab903e1d3a8d4c2af05d9469647c884f11e900ae01591a4a34f0ae411051a580160024006912ea34709c43e551a1926a101447942a5854a) (ReplayFast.packedGroup 6 0xfc418b5191817e1bba8bfc3e3176145660c98f52a22b17ec2e85111843a1d1a880c291073d35c61998d70a1f722045f450f597622ebc1d891fca1d3060c20c50e78c8218e40ab8142a1bf02a40a150b580ba23d47a288f0a0ab2ec45d68b75175e388619e83dd1c4140c602e800f21d140b62b087c0a05315442948584a04f08441935015837206ec0ac8047023540460af83d8a0030d8c1d381c904413fa60c28f3e9f97105488f4fc38812104c60283ab17e13e563588d6e9ec301740088013001e2a227acc2af04a13d160c18cd09e7f0aec0a74efb81ca174a0a7c05d029d3a462f28e909db30cf49304e1d90da3872702c5ed1c092cbe17b8b2e906b01740a98068906320c441a4e9186764452739c0372221399601a8fc29cc31d849294e558c16439a71ac90f205938a648790269c43246c81449ad811e26b2591c473164538764388e549c2316447b04e0795b63f2a702c3571c5137d648c92b492ff242c4bf47eb8fd6437a6f9c91f2201372e2c690109b57243c82a45698bba15a2257c46d095d35462b18f3e95e718bc5794d4790de3d62692c5911c39343e40c921699f322bc8d64b71916246425b6c7071e892da64568e9096cb1c2c9154b61915e3bea5aec5f121692d6617990fa96a31bfc7ca4b4d856640025a1c55924e91c5638a92469677073c8ac4b37838a47aa55dc0a921e92ad627e85530a012a4e02e8011001e004c51a4a7d80ba00440078013152527ae55d83d693bf02a48e543d780ba003c0098011161d074602e89ea829f00447f4409b83d61c92045ced90b8101861b2908480bb277c5ae805d169a37cc0304089878e45fa03dc4950b7501e61f8830e80c3343c5b4405d80ba381a02fc3e903fa481202ec9df16ba017453e8e2080bb01ec03c806103a24a2402e8e051ce62344703405d80f6018402f805d11460f6203dc9df16ba022c24780791c0a018426781d11bea017c02e8e071cca233c464894f00f61df4390809b10ea071c1e882fb0111026e2c6814e80f701e45b881d116b22d942b9808b09022d843ae87fb00f616345a885dd156901ee5b2807916e22d843fd875d00f6133c045822b03a201844ef8b5d1c0a381c73288c9129e233c2478b590ae6120404d8ab516a217d41eb8aa4956b1294217c4d3191e284a1ebcdf500be01742ea8875014639841e8409b93be2d74045848f00c207445ac8df500be01742ed85eb0b6e2cdc05c808907a2026617c887480f338146f98b6900f2381a04bc1931a8d01e64508e731aa101867028e2113be2d7404d809900c21e3c4a3886680ef34ec7f2406196862cec6fa807900be01ec030882d00ee21b43e181cf01120bec138407781162cec267807b00f201844168b7116c22d943fd875d045607445ac857319f201dc04b886b115e228c5aa8b6d0cf2235c54b8a9b1ba638941f98aa916a2176c943409793be2d746fa807b156a21d2030c061099e2d0c59d89df16ba38846fa807900be01ec3be8721085e00542c980971c9a21d41eb8271115e1fe428a87c4812f39cc43680970a4b24f446443d78b2637d41eb887511462db2217c9df16ba1df4739805d011214942fa8aa511360dac01443d783a22d645b28573167633e45b88e211ce637d403c807700f6164c43a88af16aa1aec32392af16a21774555899d23bd025e04c809700f201dc02f805d085e071c0f5808906d20bec1eb92929687277c5ae848f01152cee71089df16ba24c453f8e730116017459d88731b962d0c38b8d15248a224c2db80a7251d2d0e4ef8b5d1bea38143904b3b811638844988df5167622542d092b0967738847088b430116277c5ae893114fe2cec4fb8b37068207445ac85eb090237d43a8878f0efa2d945b0857303fa3f945098c9111520c4c5778e34956b163c55a4aef8b1a21d2554c6790c8e1b3a502cd25111514966fa807b0032070c262874a829f37d403d85930b22131404481c30e95022e04589df16ba37d4702871e811737cc5b4923716a2277c5ae8df5257e1d444ef8b5d0f1e2d943cb8b3b0efa2d840458b71094a37d438c8ac1029e338c4548dab0f85053e0e88b590bba277c5ae877d16c212943a8878f16ca1e5c59d808b16e201ec03c80771b961c647398a05158237d40a78a5b130a170433a8b55115608a62c78874829f07445ac85dd094a15cc50984d914d2022c5b88df511521f0c3fc90311085022e25281d116b215cc2ee8aef01162aa4485867f0ff6323c5228a691426053c36a8843107a136426982c705a20b342928043045232643999015196e05b454c88de88f711ec28a52bf8e4a38164ef8e0516b94af6179840f064d4aee2ee8072a573005401452379ce637cc9118b689c0b381491b52b78d0620049174d159142345295ac3b122694ace25984f8a56322a443a52af954a028c66e52ad915a21d2951d2a30e954aae1f49204a55309f413c8230a54f163c72752a58396087a951c4c500324a862478fbaa2d745ac52e529f928e3e7a4fbc9311ee90f064fb83c0a53b182c2db529b84de1f0a688c5951a21491604c809700be01749228466a5330834193529787fe23ca533c9e70625202e533880a940b07445ac88fb122e28145b64a27902a289a94ac80110854a4e211845ca52316f42db85910931363e1898d8f04654a3e7ba8028a51b005c014528b9a2e))) (q (q (ReplayFast.packedGroup 6 0x3c129bec013001e00445504739a61a0f5c39c886f0bb14dee1d78f529d8b22ac7624db38bda1dd46d990a4a6f30944127828b05d94dde454882511f14dd603484970b654dce0328159017e1bc29b8c7070e0a00ea9b7c78d0e914db610e8415252621a43a3536b8aa613129b4c60725c616da9b3c829105640c29b2cf5d0b2e17626d9cdb311154afe20788ad11f109d634d92be83bf204c16e8860837f06fc151827503bd396e4fa86d2917f072c0e3824c85d714ec45f893d05d6118c22f815d06d601a414483a3073e396c0ba82fb0caa0512175c53b117e0a3c03491f905561f64175446186d2117c23082e102ba01a29b1c40911e54d8610a832aa6bf2a94911815f0a7201a29aec0bd00d14d6e2c789af8fde18e409c850b00d1077e10389af03bd4d661b2836300914d5e2fa8e3e9dcf22c41e48ee6a4b319944509258a6ab1e7c3048363113543f637c90fd0ddd4d4e680871702be16f29a8c6090f3639ea9a2c8a710e9429649190a49c530794391437b8b1a163c9968c250b261644550887310d621bc4698e2907b60f8c1f88bf7179a36141af83271eca07cc0e481c3041a086c5cd8c2106f64d143e187f9269b4b8446b53458ea21d643908c1e86f716342c98591154238a41f88bcd07b621cc1f18bf7265a30941af8327043630842c788d31b0a3d9460d93450f9a30741f88bcd07c62fdc323934d11ae2a5425689f306f622ea9a6c7fb1846405c98953478fc21df44d48747258207243e552038702403e12a87c29c5316349a5858d268e2fdc469858f265a30947148605201e30747b288db153a25ac6d58bb49c5338a42c6934711a6163c1bc932d184a226c44c893912763d9446d8a9d12d62ed49019351173542a629587c8a14b0b4484c4e298b1a2ed4198858d268e2fdc469858f265a30941d590a5269a18148078c1d1eca42a471450a587560cc446989391276308c60e8f6511b62a744b590a51c522e6c1b68b7ea69b16349968c25112a4d343c7934ea69b0cc42c6934717ee234c2c7932d184a21ac611934d179a0d8c1b28b9b219a42947b290a8a69b16349968c25112a4d1c5fb934d26a31e5c9a7c881183d4d3661183ab17363ddc4408c211a12307a9a3c58d268e4d2e9a08c26a69321f460f53478b1a4cb49a18c249f331d1c7cc874aa68b309c9a1c93d1efd4d0643f8bb4a67f252444c533d904e004299dc26b00214ce633291dca66f24ac7bf533584aa074a999c74f0e8e1dfc2625331905623ca997c21b041a1e9a996c58d265721ec5da43c3878a0f0c034532990d621bc39284970b4a4c9e467932587964c8e1e48068a643233446483cb1a013ad6435886f1d694c7e1e48e98a63b249c90d521f927e487a92dc26f03a5465e1fc8326901323642a6880885030a0492d427d84fa465a98dc33b03ea35b298cc14500d205fc1e48263073d4c5e43c8bbaa62b3234467531390fa21fc5dd522181724a7202ec05d2441487e02e921ea437017490d402d80ba00b2004c05d0011443e02e910ea177017485d4d0180ba340288cc05d22313ba602e8ee89eff01747bf425980ba09624e3c05d138d356e02e8d5aa19b01748664ea180ba3a82802c05d20093a1602e8e849d4701747514c7980ba31e27fbc05d1fed3d2602e8f489ee701747b94faf80ba3eba7a1c05d1e853ade02e8eb69e8301747a0401180ba0042007c05d001d004e02e80129ebb01747ae4e9980ba3a6207bc05d01ed3a5e02e8e96a15f017485747db80ba1f6a69ec05d1a79001602e80048d8f01743634ca580ba3292558c05d156134a602e8d28955b01745564ac380ba2b0a66cc05d19b1336e02e8cda80930174024404b80ba012a668c05d19a101a602e8068993f017464f4c8d80ba3232651c05d19454c4625c8748a61f30d48dd8c60a61b01740a7800f0026004401f8748944f20545138745097207426e6c3611b994c2e45187d90f8d4c2602e865d0cb201a2983c67500e54c161ab85e711154c0e14881eea6030d847d9501b80ba004c80d52ff915e1f02746c05d0d5a1abc74652fd8ce623d297dcc5b07d2300297ccbd103fa30ea97bc3e906213a763fd875d1d394bd637986f70a6602fa979c05d0f1213ec27b861500914bc602e8c8d0f85407602e801320393d1602e832b0e963d143a352ef8aba16543208d110c724bb60ab90de92234bb4488891318794bb661f891718ad4bae488891518014ba605180e6a5cf21c43a580950576087a972d0770b8d4b8e02e86630cce01a2970cdd50e5d4b7e32c863ea5bb243496dc3e911bd4b663e487c1056e09c296bc05d0022003c0098a1ea5a71f0496987c6a5ab01744078f410f8e23cc969c70b25a30ad413852cf97be24245f752cd80ba24f475152cb80ba1254804871f0e46339c29d829300d14b261b488991e2624f492352c794b626142ee867f00e54b1633f8e26a58707f43b28730a39f0da44a391cea583156423a8514a57f017428580690cae04cc31d52b581c60cba958c1e51e8d4a4e41588f8a1bf05f486f528f82b206d2944c2bd056a1f0a943c77b0e8d49d63bf8746a4c305643785253896e1742923cbbb136721f45e14345868a2eb24cec99d1ae926be4d989ae8adf15bc24284d2a48b206c47852378ab61f02915c409080e2cfa90bc69d0d422cfa8f5c0e100f9472e2a8902aa35b) (ReplayFast.packedGroup 6 0x163c10288af285a0af415a92890886378443881410a16425c1d284f10b6e02ec03483c92855488643f8bbea29b402c10288af285a31d465787ef00fe28cc040838d119e21f47b04f098f361e244164de1915e4bfc3e2886f073218fa221c2bd18f601fa102c8af285a120422187132512123c8058495092e08149108443091e50b424a900b115e1c4c9448481092e08146a8800f11fb4904544442f801e4532102c58f115e4a241ed87510fde18e478481212852050c2888a1f0b6e018c0aa81510bb64b444678eb115121fe42178a63167e08144f68a9511fa29dc3c78de0885f1fe47848a4f007600f401f88af0c72144468888e92356203c5508a93017e006c25286f521f215cc21752219192506c910545d8b2a5172784c8af0b3a3c24007509582fe01f42ce863a888722bc8058443212a233c46493fd088a4886475841ea12b110c805858f115e4ff4a3a8017001e44842b1942924424252a3ac443285a402ca3a8423083e163ca3b84f1091251740408f251b0a505c80d5477915e425c31f814300ca018c92592d8a8eb110ca16900b0b1e322c009800f27e1425684a947509314ff62c786390c76425ca14922189e216da221d42d2016163c4578087057a0ad4157947318f64254285807f09e2138427792210b6e50a405180bb0fde33cc03494770d7a51f43cf81ed052e110c87e893b27f9110e4a48442a8fb4c5ca3dcc4911022f0298bc87b262d51e6624887d18b951de15782b5080e23ac46493fd03da1e7ca20547580ce4b4aa39c2bd1ec64b4aa38c00f0ab64936459859d249951be2c38564a8db2fac3fd8beca3f72f348fd8b9aa86b0e0c5f753fd81760f4c14b8068955f4ff4a1a8919180d00060008aaea8d70eac1c15469810e1062a33c5f51e7551962c794610c79518e5ee833917895186a1485b6a8bf251c68b545d8d4e004c0078f3aa8b71384a2b545997d22ff46268ba118722e14a1dd43b20d9515e23784c4a7eb4fd4600891b187951565df8919176145d63c59174a8a7003c00d4c6f98de2f641998c0298df319c63754518b361674040444388861be2a27c15521bd50a60529428a89b316460289231881512e9ff8c6118b2242c620543f98c231644868c04a85b50b4805943f002151266278ba518262f5c5c4917b18455106a20944790ee511643f8bc0a8871734262544198ba21ec5e1500b830e05fc805543f8e1622bc944543d85a22ff2a18c869286150ee7d18e34a87309a40e954378822104c008543591fe4ff2a19c3431115503646d88d9280e1feca06543190da074aa17c417082a0042a16c58f0e1622bc28887c1271e18e2a15d313282150a60a98142a83b156ca0e4c6b98d6305461285dd187d509e5dc8901178950963a79423839621d2a10cc3b17d62ffc5de9053170d4be697c8b9ea83f16542e8463d915e18f2a0ec56325fd506e45294199a52233aa0bc87710f2312aa0ac44b088e218aa09cf691115504662588811785503e6308c270cfe31029fbd3f7183d503661d867f1841502e626940991022f12a03cc5b184619fc61e54058e0e21d2a01cfa32149500662784a518254ffe9ff8c5b120230f29ffc8ff122e310a9fecc5b120630029fdcc250cfe30fa9fcc8cf11920f1c4a753f78cfe30e29fac919122e2fea488c91118b2317448e8c40a7e70f2c03451e5a3ca1fec3818a34a7e33d8443e8a329e8301a42858f40a7df060c0be83a6a7db05f405480ec954f197455247c790d21e0c55347c58f8e21a43e253eb90fe2f129f4c49b094a499462a50c1823e3c4c0264f4391623d0a63ac8af0b3631d2657c59d195d2ac64a190c11561497e43786fb0baa174c2af925ea72700449c950d9929643629f3c5310a6e1be29f2c87b18bd4f8e32d8feea7c3218c42e82ab05061e4c17453df8cea177c2e04ecd91523b329d0c6fb041e4e829eec6fb0e8a1d3c3c0821e86ab1dcc1aa82d11409275e7218a19107a275c26953db8ba2174c26180db206125d60cc819b12e94f6647b88f9114225428acd1590875281648f85e9140a360a9ebc6fb0f021d1a7c3c1251f0d4dbe25d936ea7ab0ae410f53d39c4633dc35986b120614f4634f8e5ea79f016c53087d4a79b0bdc17a88dca7971bec3bf92caa7932e3462c8f2b18814eae35986b1279208749d5887105ea4eb43a753ab843a0cbc9d585cf16d94f2617b800f043a4ad29e3c88114654f1601e832ea7870bd403e53c18ef239229dfc3cf1a014ef6450881d2399494e2f99252a77716e46738028a77303747e38361276f3d74108832ca76b1b7c9da4c898f1a12d464453af86c24eba9dac6db0b65456e351915aa767228443a53b1a5c616dc9b98028a62320a498853af882e03641965195902a46529d6c4c1007d4d9e0729366a7574ea419792b526ce4dc49ce803aa753105c8e253a7a7161d1a9d2c3b9086d4e569c79394a7470ddc195496d8df625b29d0c7810e954e7e71286d4a73b13043a7539b8df21a7405f539987f20e829cbc0bf0df14e560c38563057a4e4e007801314c54e460c2938aa71f158c0c382bd002109f613e82cb046d4e36195874f2717208c4109030a713301c48f8c5aa70f219442e828f05d14d9635980e5082e020c752874326ca17642cc807ca70b205449a88f6a707144c96c53818982130c007803ea6ff086c38380111052)) (q (ReplayFast.packedGroup 6 0x131aa87c87f1779543662c8c53184e305c3779488aa174a3c37940a9815200ea7fecffd17e50b6e2ca82daaa132fac1f18bfeaa070614a81550794323f92a82c3e917bd4fee9fd8c5eaa0705f431e5501a9c6235aa7fd3e11d6153f61f98c24a97f317c43b8c609f8752fc5a48bf11f862f9aa7dc87f190e2eb28d7c8af235d53e605e85b6a35f14448d74c67a676319a7f9cff3180152d6a5a9428a89f1a542f8944ea9ef055473554858b1e2562a27c5950c76513c2eb545b8b2a22bc04294b50d5618ea995cdc1115e1a6ca5a863aa0ef0bd417b91649b8322bc28886970c71319e7588f3f290a20b250acf3f0659261e2c7947d1156510446788c911f647746c68ca50e26081424087511916285433986af0d52239ca2d8875298a3ac4a6a8b3b00fe0bdc24a8c6b130e313c6098c57184601cc6338dc0930f31ac4c38c15187e31446128573094a344683b92ba930f31ac6338986942b163c645947d1156510446783a9119223ec8ee8d8d194a1c4c10284810ea2357476686390242055429590df00d2536c14388fd25e21fe443a93c3092a131c688932b18d62fbc60a8c3f18a2309462b8c0317b215cc25283dd09a628544f69434a65731ac633888b150232dc4c38c4f18260fcc611498791164cac5408a1910f62ecc5dc8987177953d66108dbd170d09ee421827b107935066a08732a9e70ee45ef4eef82aa3bbaa78c371022953be5e5807317a947a60af91e89f033e045ab4375822e0dd2a76cc0107ba2f5aa1ed43d174153ae1eb8b6d161d080e10180cf1ce553a638594e7814600eaa5ec8af29ca142ca628eb104c252f2a72c7c1056e1f221a8c33906a22ddaa71d4e30ff62f5c7968beca9c72fac7968bd4a9c3209c7b1420b8416074aa5bc1e303a552d6041882d29694ff645786390a2216dc9fe94b729bf020c41654dd84ca074aa6dc82704c23ac2a6cc13d00f94f0e17b93c2a9ab535476654d79fd601a2a6ac70316c23b6c35788e723563ac415983d6a9a720ac109874ea9a31a5471f54cf90fa2f4aa66c87f1771532e5ef83e9178d53264d28380a98f17540518f3aa98b1c2c99d8eb0a9871c2c13287c8a96b04cc09e94b500d1530693d920ca97f301c5fb8d8b17f552f60348271017601faa5dc5d510ea038c385803aa97318e4a58863ea96f22bc31d93fd106a0294a5acfeb00f952ce6138c5300e6305aa58c181285152be6ea88e0a95b2dfc2f18b7ca9571a9c35585d5165e40c481f8f3a98cf319c6378bac8ddf2fc41f88bda89e313c427786eea95318f4378817528c9529e2f880d2a94b2fa41f18bfca947425c24c85370c7152565f883e3180952060ee8bc2a8ff0b7c43148fd801e050a211d055177108162119481292a108c45982050a6e5284a3f87130e361df43cb858f261223f4a3a54978b1e4d5ca4b85d491fb10441ff82ef11fa21d2a50c78f0f361262a4fc2b5055e0a5aa40c47308e2166c45987c9251231ec1cc8641030e5202a4ec4110d5a004aa4cc2670f91525e3539030a92321d417d82f91e7542a6438870b2151244e4898c4118ba2484602548b984e2f0c5ed8ef91719244e4898c03123630fa489c913122a2feaa0fc6a9283d51d6459928904ce3ac43e48511105945e60c19030957b2b0c1e4900491fb0e541c48296884708141ed947f0e2622bc9448abd292252543c7877d0f2a19442d8865b2612512c47e84230616402c43f948aa0172f145df8bbd176652245da4f0797ce2f1c5ca8bf3175e2f845f58be316f207f433f85dd22f123f62c788af251251d443a8f07201623f2a48c8af00320e346a8818700253f0e5558be2957b22bca3f871325120814a4b838d292a1e3c3be87970b1e194432e865b261221d4a4c8abd08123c1ca484abd8832526c43f8fc31579526e87a8bc2a933105c80582f511fb0bdc47e54978c5a23bc97f5495840a524e32d9440a92322bc17e8e6b09ca003a1c6c59b115e005c289838ca91b5234a478c3d121a2feaa47c90b121e3002a46cc4318b6248c603543f9212241460046578cae01a2557caaf287d522e60b8c2718a631646309489894a3a72a43cbe301962de237bc2bd11e11126224844b0ded52160e9807e994b22ac4958ca4a90730fc62b8923180536ce1ab8db2a5d7520c9758c571232300aa41cc0518ba247c62c54818ac6004aa3fc20528f3196ca155477a6263d82a3ac8af208a519a783c8af04ca00443858f06a8cf060c0bf807d05ee02caa16d3f117e230145e1941787562af29f8c87f21e94e5632d8442a29b0ecc1d88bb0a15302cc03e5083a10631044878c04a107240c4808bfa957b2fc46208bdb180a314c62c8abd1751402e17a82f70101110ea0b9478871b0e34320442f927a3f621c6c15702fe050a102d42d115e08141c6871325123784247858f201642a48419471010210bc3c7877d105a110c75850a98b1e22bc84188ef1d620e5443a50838b1e22bc3f783971c9937864bb83c907960e2c854806888870e54726438d840a22bc2c78443119e0f241e5838d210601a2221d3f1201608148a6844328e250b43a88de1091246d68da8a329bc3402ca3886730b1e22bc1ed90971bc218fc3fc8563272a0e6400987c9149e10bc3818a9311c22a5c6e983f328ce4df29f8d00b040a45342219471115e50b447588ef0d5a31ec46493f08887) (ReplayFast.packedGroup 6 0x7f46a05549989e23fc62a5481a9022ea2aa3d2fb17ad55165ff83e917a9550ea778bccaa831c4c43a553f8022085ca1cd439002154f64598b65010252aaa5ac69729574bfc9fed4e51059261e1c987c8862f08144c38737062e52d4452865b1192233c47d888d111e24e449d893d07523a4c86484990b1e421c3cf87892972057c9fe855b00d219cca558f0723fa43ec799951d11022a746238ba129e62ff2a55d4ab1e4e1af47f593c3030a469a35cc0870d7152d618b942aa4f71fec93d545990fa5162a42d097224722bca5c45259102311a18bc737130e1c34389878f0efa1e5c3ca804d062e22942c7865b27c6233c24b88750a4a23ec446888f12760ea42db815f014e46bc034912311ba00a4a5a811d05ea3fac6ae80c123fa3c1c3fc8673290a2e545f58bed17be2f1c0fe92dd07d254366eb9204a90b3ccc7548a97153a278c4b59485235a35c4a868fd0a90b52145eb550d83fa35c45cb548597263e845e44f0797e6315462d8bab180e3ddc5ee4317930e1e543cb804d0efa1e3c38d87130e6e163c18b85ab0b624c24328944b290a3c1c995945b2a7654341b58fd9023e046c22c845b01ae0a5c1328f3aaa772fc46298c5917522f0c5ed86ef03fa1fec64383351b5d5436a9494bd90fe2efc5de8b9116ea2eb40fe87fb06820fc46d78c86a8b7512c995950d268221fca2d8bb30bba2ee2a42c78f0ca21e5c3be8f0728594b1643f8bf09e0f163c4579538862f125c4c387950f2e1df43c787130e6e1d4478383170bb617d4302944b2656516c6208c53182e31649628c26a8b74d0443f8bb3177e2ef49628bb8a6574fac63043178b1e22bca9c91af017e16dc05a94b50fde19cc18b88fb28961be434a81b32656512447f8c53182e2ea46138bc317b652145c654499826308c5df8b890bca5122995d53b18510c5e457858f235e52d43f78673098e4caca2d85d5298e0304a6287f9297a314c5d48c6117b61bbc0fe88d71bae0c5aa5ed3eb11ae2a5c6e9887f177a2e446ee8baca65722bc2c791af296a1fbc33980b5009a4cac35e817b030a52f41b5811ca97b548ca9e8c4118a6305c61394bd18c154f6a91934110fe54ec5d98bbd177252f62ee8e26a65722bc2c791af296a1fbc33980b5017e252499586f9036206cc014800f297a1fe4a9e8c53182e2ea46138c6117862f6c3778b8d094a0cd420e553da68254ec46b8a9710fe2ecc85e8bbcaa7731545d58c19178a2f745c7948583fa010c19a80cb0bca45f2783c497130e1e543cb877d0f1e1c6c38987370b1e22bc8d784c72a723c1c2fa8aa528b653442ea8875129a32d499ec10511313c1e2c788af2a724cf430686051e0e54eca4d533d8b1e2abc4579539235e0f4c3a885b7296a1fbc3399485014e0bf40e78eb10ff220b4158829700d202f499e8c5318b22ea46308c0517b607f478b8dd8a67b4d0499e8f2f152e278ca9e8be1217a2faaa9ec87f177a2e445d88d65175954ee43f9416aa7321d417a82f720ee2a22a99c0bf010a1554a324dfd915e53948d78dfca67b2fcc62a8c5b1756301c8818bdc9cd7223c1b290fc8e6f261c10288ab2a724cf43be8789212e126403285370b1e39aca5c88750b6e1cdca995539930e24947425537a1f62ebaa9ac7b910e954ce44688f2a67b4cf4a155531988a54be4408bbcaa4f21f462254db90fa311aa27c87d17d14cf64c3858f040a22ac3898875289e24c447a88f30d5e1ab4a938d17267a4c2431694daaa47304c61e8c23177e1774a2454dba9ca530c00782fca67b163c2db80a7267a0bf2a27c9871156163c38988750f2e1e3c38d820522aa0f4ca9193092a5e54aca6d8bc3289e505aa6dd0771156530c17e80af0c821abc35694db001d54be455862d11f2209c3de82ef052d548e45589870b1e1c4c3c7879710ea08148aa95272a4554b65ff83dd17a9548e2c785b72a4654ae5f8952990fe2ebaa91c0a72a462f0c54482f5282d549e455888d112623d447986af0d5a209ca8a9525801e004417e5523814e21fc87a82f5148551369fa944ca82f505c6024e6b90e618fc8238e6aa2ab22ac4979154930f524c4c352e183fa4b8464354f392d63e824cecc3f18d630944ce91dea9131fec5a44d6583fa3592a27c2f505ee2a22a0fd41f1d8a15842634ae1a29a53cc5d74aad9f462d224c3d47d130e51043898aad0ef61e04a278ba718ae522462f8bef114a233c1d488c911f6300c168858f279a2b845ec544f955a51f43c0877b130e510445288c90e26513c4a79489892e506aa27c8a5119e0ea446488fb1286163c9f293cd10f62efc5d78bb117222eb41688ae1a26a2b844fd82551a4e3ac43fc8ea8a79b4f3443a53e5a7ca2f12556d47d130e510445288c9119e125447d8713155a1e4c2c78497235e34a4263894f289e548c5f78c1518a2317c62b8c03184a0f8ca4455238b1e229446488cf1a52253c8d784c7289e23eca64952110f62ec41f1900aaa4321ec5d7551f996e0fcaa8ed06d1fe6235aa64c87b17892ab645288c9119e12541d488fb0e361c4c3a887a7155a213c7588255050e163c7a4815502be357484386732a3a2fbc62f8c0307c65324836551d8bb619cca098a791a4e21eca8dcbc52a332ebc8368bb0a95b0c9c082832ea1c752b487185e71811545e5f083e317e954560a790310659544e2e995118abe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ac255ecabd11914a2e1e48ac2a4ab10342058010a4530bec92a51018b36144c23f92ff0ac252aa657c1412ad632ba27ac6f509ea1bca270cac109c207aa80dc00f2035195e17992288ca7194c32b50dfa20207aa6edcb430bb100ae0099031005531e6288881125fd273e32885b28c57222c43b8ba906b22e3216bc97d139e0b5a270c291074511ce37f87010075081645783170c560814766831718f21e243c5804d09c214dc32e858f0efa425c315864108e6437c2d885ab0932005c0a18175022e43249ab86510cb64c243c18643040a31ec64b87f9050e0a0cac3944b1bb6503c43e93f7189911ce18b8c7909c214dc2c7877d0f12492c84b862b08e549b62cd8013027e19027e1cf331ff93d2e02694f09a83501ca91431789c2196c18b942a946b4f1c59f4473aaca190218bc62b08e622ac1028c7911f21fe48d284e10ca216ac2c784810ea21e5c3ca848f2a82507c18b82f905e60bec914801b1542293c51a8a87145e17742b984a51a8111ce457862b09c249b432e858f1e960c5c00b847108e619040a1808529553d2e2708f4b24da08149848fc304ce325a7a5c4e11e9649b663c878f28f213827e1c8b30cb64c2431a88710e1644140a091b49e974c241028713091e0c5c31ac8b32932099c31a85112ae2441493683a29e4b00fc01d85d698f3524c2704737a89631e4a46462b8c5623ec9ca84e10c5e14dc10285ab0b62196c3288f250e6e1aa435590832896528400b928b1c213c9647d877d0f121e0c24c957328951cde27086510cb64c2432e85ab272a18ac47d86310c5e14dc102873711323c94a268fc313ee0da47a587a509120c5ca0e83c30506118a792d55f29411cde27086510cb64c2431588fb272a18b43178537040a420ca25958105ca1e6c925912f0d7a05ec8f984628c571cdc354869509c218c4317862b040a16ac9848f2509120c5c882957105f6555a792c4e1272a1cdc31685371e4a432492595592ac152d6a6d8c58a8b3488462c541d87860e8a792c4e126121a9c9ca86310c5e18ac102877d2a82123c11583172ac255c417d807e8e6f3c9427093090d5e1ab410286310c5a18bca0e873729c2004aa0ed10510e252627e1c4e1261208149ca91550c6218bc315877d2a82123c18b957105f62a1c00d8aa12ac628d2792c4e10cb63c9263cc93d18f13c96ac184e126123c9424493952b0a1e2c02684730b6216aca5a957f0c5e19cc321820518f6325ca0e87f904ce0a1c14186bd030a05ec08b95871bb7376c62d8c431852313460c8c0717562e3c2ee870e9bb73f0c54d8e2528b2310460b8c271bb63162ac3c463111e1172ac2d58309c24c24abf8f272b093c9627086310c5e0814792558589c218b43178c7b0f8a099c18b55838ca21382a5ad57f272a1384316862f0e261df4a5a8f270f81560627086310c5e081424793091e4b0c5cab8910505f63c92a5ad3950efa1c4cabf84e10c5a18bca5a557f89c24e543c79478aafb318443e8c4caaf73104abcc87d187155de5f08b9918222f2c6b28bf4aaeb0adc159874eaae71ab43579331002555be48e8c00a72b55bc270848f272955c617c8263074d55be2708205062e18b4317956d10e2559c3e4556d8c6218bcab5c3a72acf099c98455618d56525e2fa9496aabf22ac35686af11e62074009555d915e330a841d08318c2310c48d8c06aab322bca7244e1915e13842398471198553569c48c5f287f315c4868c02a71350fc9c454d3a9a6317c601890f187d534ea698909120e2feaa69cc431242301a991c8cf091a4c8aa1cd4d30f5145be5ec83e9180544be2aa856310c5330e2cd9047235e53940094c67925a2da2270d16f0b1e0c5c459820509c244bc65786390c7626bca6a8cc3027e0e4c1488c672a6a23e2633c52b2942144418b95590e1650e463355598a565284288807f1e123ac438991b4a25f13848b7858f062e22cc1029559225e0f2c1e488c900d22494446893b0a564934aabcf3b1e4944be10283172ab25574270955f2aae44baaafc205062e5564aaf95672abe081418b955922de163c459855b1cda425c3c4926d10e9557e10283172ab245bc2c787130efa46bc9368e4caabb13848b7858f062e22cc3c7879b212e18fc1c987c5109e0024aae44e1862e22cc1028ec9119e1384657912e9e1320b4784877d212d1386aaf8205062e22cc764916f0b1e55848aa84e10d52555c5438a351542006c5219563278d55a61cd87c8aac712043a887130f2e1e547268e77145e293c91485730bba12940fe84d312cb25945095561840a0c5c4598ec92ac2558cab3d24d236955963e4839b10e9558e459863707420bec8da5561aabe081418b88b31d9245bc2c787130efa46bc6fe863707420e8c17d826d00fa554aaafc3171166233caaed16f2aab1e3ca15516faaba081418b95552ab2163c8b7555991662d9431b8e18a2df5564736924d22dd39b643888b30c6e39b2764c2f91d91557618b88b3119e5102936c2fb071e01fc936555b92ee5102aacc9870a5655624c3c8b3130e18faaacd3252881386617c8e18aaaf1abc17d814116e251c2aaad4d5288151fe40e893528fd53562c78317116626bc762c3c9119d13865b0820529aa207c2708ec50989554e59f955190fe3d82aa7c55f0ac61d3aaa6c2f928731c1ca1c82190021552e13181d29a83) (ReplayFast.packedGroup 6 0x54e2b05c8af2add57feaff941682df0f740b75417a82e2fc26edc5951156376c3d05609801e28cab03cc590ff63182b02cc470ff63132a6fc08529bd580e29d87f6ac03163c32886050b65514e00894529bb723f444688f511e2376c7ca82bd005557fe49888f511e22094aed55c3801e570a934c93124d157f6622887d18a557e643e8c60ab2755543d043159bae0c52ab7c5f511f93fbe74f80cb0682564c5184ea38c263e22652c1c300792626252898891fb165447e85d29587005c07348fd8ba22d0c65247a18c6a22ac56188fb2bfa572c751865511fa3fbc3d04ea3ab9655bc62b8c3f12463a8c601556fab9653fc75192ec9d43163c32d8ea0a9ff247c4908c3ca5db55bc5fd51678fe6197c4644f03866a2f02652c63925da1902535c3b11b5a29ac45d4ac3abf20c5c8b38bef29fe315c628863511561bf4afe87df194a3c0c3928c0317820eac5618ba715823ddc64b8eb117b2209c80d93c304512b0e37e87df0e4a577c0f28ac3270629dc96c859d0a165792afed167288918ce56186330fce530aafdcc7529b23572afcd16728f557de3fa81e70e4957d66278c0117ae35945d255f39a02233c39295f185220f42ae9c65b2ba551a60429468abdf0d5c5ba51678b1e5104a7f91670f461f7c37e863511560c5c3928ac10f92142c32d95e592ee3574148815500d1459e31a88ab262e0c5caf248fd8caa13d48b38825104e23f431e87ad23b9459e32a892922ce3a82751c92b1d4557b628587c0abd730041d58bbe926f24dc9094f039156209478155e9996e3772ab2c58f2aca1f8c7f395e7850a325aab2c51318ea55949c155e58b1e577c98494f122e218e42858834abc7197498491191fce0a1475855e18a222b22aefc1e91fcd4bbe45592ef11e9558e2888b0aa5df0af445585951bb6558c66892ef206157760bc8183023944960078011224a28caaedc40708123d82aecc2e108b95736a1485b4ab8f571c62854ffab9a18d43c983172bb14b564558413195e01f263cc6fd18f1353e45586fd101e1f5c96a8d4f0f865314a7f90d528fe09c2aecc8ab0dfa203c3eb8b030f8523f60ba815111f90ece59f83b325ad575e40787d72ba157563f7917102fe50a2ae9c7ef285245c2ae8c6fd25121f0cae7cb370e49558645585112b925584645559d8a225672ae6d3170c6a110cae695cb277a3a32ae6d3170c6a110c49388ab2b9a3a3447782b5261618b421355cd8c6a572e493880f1c8957263ed8c78ab8f35945ec558b96be562c5a555c5a12e18e2ae1c011002628ca8d2c6a92b8622ac2ca95bb2ac652ac8d2881d22f1570e45585950d5256eca5591a5103a376c01555c1882a23ca6edc6a91156060c0bf86412ac6376aadfc6af2aa556f62088eb700fd353e6a786ad0b054b56032806725a9330e3848513198556ee45586a911e14b5645592d500d12b562cd8ad4ab73035c01d52d58a164b52adbc87b177d56d6a5c9170ab672a5c4f18ed88cc3323433088a52b63328c46655afa05216142ab87c0ab5b2ee42f68b74ab57375455155a982820202ad3c60b0b6556961f58f52ab47144c03f529d8b1e4a72ad0c50b2649567e05e90c486972ffc1a58bbcab3b2b24512559b8e16074aa44cc59180a52245f8559990fa309a815c86320561f12aa5c2f92a95565e17c83a4ab2b0ad41d0559393d20c5212fc25f073d5646452865b084d1fc63f883cd11a143e600990f8ab1f163c2d946358c6a51ec31a93168c632294561862d0c6256361e48267293221c41d2529985ea4a62ac5c093011a2d3c25284d8ab130bcc1fc83c3292556160d49428ab071c2c63c958300214e0e45780190e124e0aac1c8132989560602284daaaff1c242898ac8a6b7142c5b24a25915e4d6a2baca250ae93ade38582f91d6d32be17d8cae8da72014255872c8aeb31fc2ba81930da54d6e984935aa03b003c80e53f3a9263b9c9f95493915e0e841cf8139292503e606080f895ab1c2456a557383f6201c397549384ce01a2a1fc037006a1cc29c4c50b0a7942be49f88d08c6b22bc31a49cf81c612cc01f4635a7ca510431a88fb215e534cab59389287d18d6a208317292618d437e87df22021c94ab98c5118ae2fbc3fd957f0f3207940f48c1514ee4b64561859d0a1625dc464941b00d2253c60181551692357454b86730d2a258461289cf00e555fe3ef86fd174e55fc5f78c5718062d241f18a9d29e62f02ab9c31728821f7c37e87252926440431a957303ca07a496c8ac312ee142c034815f1586453c2ce85baaae70c5ca2087df0dfa1c94a4987a72ae61f7c37e957f95821f24285865b283555ce3ef957305222b0c46490a3129d05bea358d7102de02846415573919e401432a894e8c6b51043ef8634a927510418b87e90dfa1c94a4988c9200a0a44561556b8fd219548f755658c82055c88c5445a88a317206ac0d50075558e2ec84e70ba555860ab8640a05f25bc817555fa9e24c24849555997660ce45e549cf8bb6163c4e7555787660e021acc34f06b22dd2a9ec19519350c5e38b8316aa47236c46b95470ff655129ccc2f3273145be8b78c5ea9e34c243f754ab8d5a4912a3acc17094a309a55ec81b10c518d610294410dfa1c9455e9493220218d45618977079601a4285924d2a7918d637e829128ea18d44bb54938dfa1e4c42793959582)) (q (ReplayFast.packedGroup 6 0x3b763ca8edcad131c941028720acdf2dc467c966f26f946663ae9198ad0f2dc467c966f15255a1643f8c529d07053c0099031241a195c741502f943240bc4c056839166319c49694ab2cd629f435788f4ad032dc467c966f14f959fe43f8c40acfb15ccb3e49d78ae6275a96dc67f25b559f68868842acf712a43964f2b894a3caab3cc78f20bd59de35795a5882623d241dc9230692066c36a883b087a10ec1da83b722cf0fb4ad25005907e396421e429fa00a459c992416d853e20e463f816d0da9065e0cb86d088572a5c5368a4908561b52b3ac1930da910ae46f842b10854a2e1798da28cc319849455673806e00cc01a9116a51722cc464928b119559c67b09609882659baaded6092cde570c5b8d5bd05f605045b8566f827e3864b365609882250dc20980132c1159b604186af24da4b52b35c411082629f2b34c6152c271e7cb09526d8a2649b2adec8b3104e09b4ade87092ccf144c3e5500185e60ca4800832eaccb0ca419783630441080e19989e312c23254902831104061702b31c8db11ae0f6c3fc8eb6a4c71c249315599ab32307ab30d4cf17b5597e3099238acbb183c566565b90fa2ff2127c253049e0ab4112565983360cf46b98d5323b1417e37e905eacaf032c78e565592d6594e8528b74aca32e145e9964f9b7a37246b95643882a590a44ec369113959363ae83f2ac9730a447f8c2288cf0da423391ceac93372477c4d3990ca34e442f5647a6fa447e203911eac8b101cb21c92d103a23ca527c00f00260044527564186da3afab19d633185158fe37e87d725113b467128ed0ac4b005c00c82fcabef14d42c255e39ea61b52addc61103521bca807c7f9201d5036469940c9cd7224c7354de18fbe378298cc01526311c3e2f5870ea19b24ec866545d8d5651724bac08f12e936ce48e8db2a75710549d542eb85d636c2838c90d20e156363f3958caabb1d5c1f94caf916632ba854c70921514db6415936ca6bf144caae52b580ba4d7a7e5c8a91f95427e17b92b49a374f8c7d74a0f903e56ec38188a91db6283c47886b3213d2ac64a18ab11a3634a2a54c81f115224bc47886990e061a8c4798187213f07443a783d7056a1f2c944852f2581252e48b909e88cf252c2334a6b923229aa6a7cc791a9d4d1e383934695730ccc55c49898bba2622a1dc901287539ae1af8e6a9bc322c46f05319a632051a9fcc8a727f11c3e491870ea19b181486642d781220b5a991c8a726453c262ae8f08a84b1944a544975803e25d29d5c82b27554dce3839424940b1dcc5024739a0621ce2860c16126e5231e84290c085d7231c175512580264492ac6c8a32b1955ce37e95e2aac31ab4ab0553f8eb255ca936c8b324d942560c39094a15321bc854535385ea54fa973c8c726a53d064578f40935f22c44d74275915e09d22b7c7690add2aa600c92e6944f240455447858f0a289a004c8a50011567e303959eabc322bcaf055bd904e56f249bc6a5126d18ce4518632aabb1c24aae549991625262a55c8ab295551c6a388f7c871b0e3463a54e191525382a4ec18729394d7e14a935e884f228c2134d9f8e0e367a929c58d24a549d637d9274a5631c0495853078bba4c1a7cac8a91f294b7e2c792dea5e3228c978510f914e443a7fbc21d1fed3d0e3858f429f870de47e1558f884a58923f8c9410fe155ae38095f6a9ff196cac752eda9fe4bb28b3c8a522cd53de452956aa45322cc9144ec991623b2270cc8b11c31438e44190e2a887157ca2153e3914a4f8a3f5c6fb0fd509664a18258a4030e44a7b495388e2480202ec29500b907fe64c895518fe07fc4a94ed78fbe3b5ab1ec68103261b420ffc7ff03fe1cbab1dc7ff054a1cba63cc7d718f158e66068bf5176636ac5be49a587c62d244d2946aa9eb53d45ea49cf8bfa174c4e785d0ac6f180444d563590ce3bfc2c1563397ee243c60e563197722ec44878bc4abff57fc5df562fa0a633bc77c4f258b2a174c45786fd0fae21d439080ab038e3c92b16d62d0eca1d745d2562d98261d7c5cc562b9262225ab14c6132c4d49ae309926aac4f0db444f5625ac2a0cf45ba56238f9a20f2b08d4e52c2158866d58fa31ae9587ea3488f8ac3b05740c4561b838e1c82b0cc36d2109585e6778d729f3f25243098f9e9ae70cf46b946eb8936159c27b446785ce094412981c3260607bc23382930dd55856199833716f5584e1b6889aac232cdc3e44ddb8eca2e823d0c7a11bb622942c78e850cb622342db87ef0b66054c6468204ac1f311c4408bbeac1b30ec4918bfeabff2ec44918bb89d5b2eec5c88ead1761564e6478a69108554ce7d18daa9f1318547c4545ba58e0fca6edcddb2457543c62950f5aa6652a26edd5930f4250ac18b879728b622acb008ddb2bfe564c3d0942b28b6376c18b960111561e5c43f8bbf21ea24c447a88f1104a48aa6edc7a128560c5cb00858f2b261e54a2d8ddb11561e5c3a89269289a58345f88c171752309c5e18c41180a12942ee83ab2c1618342d985b9261202e4ab28fe703ce2a22b06d42b062e516c45590778b1e1bf4ab2907710e9515619a834d16ed48ae5d78b91175a48ac8a694551eee2ec2affd5ff17852ae655c9204ac1731641688c41171a4f24a9cd1411589516e3d0942b0f2a582c3d0942b0f2a0c5cac9858f2c02516c45786fd2aca) (ReplayFast.packedGroup 6 0xf4c50a804b0b1e22ac477841925de0ad415786fd10ea2bcc3e187cb23ea446431b80a702c952ae5f88c0518822f6c5c68bc32c5e309a977ce852855469643f8bb0a1cf46941838fcb21ce59dc2078cf91d05439e455858f234a3f2c74290e711ea33e4adf50e791563f2c20b92ef11e21e844128897001e0c64a9a90e6a5df105c3569552a34b0b74286858f11564bbcb3b866116e25b0c8d287512956455447a88f319f25a04b43944d0d521fe400790f9203a004c59f966f00360b4444095bd1ade293cb41c4a50ae6564aa55d2ef0cc20b7428688ab295623c441296eca9571ab4b7652efa5de181434c87a111294bbe28682dd1d0a50b28d2c895112e353e306836e91fb22ac21886a911e217d497788fc98cf425ca4b87c485bb1434455959129564d448d2880f106623cc357869907b6319c3ce92311cf6225c69c860d06620b749038f6126fa29f487c8b3f241a066c065891b0621319e455880f11e60f6c41986af234a4d44a55850d1a9e319cb4896831d06293c549901d094a35f60fe8765167e48146be89e4ac8b5cc49034d4f90661a6435793511a9e5644a155497a12e1c543e553a58c1a44ea52aca55233546968d2843086230c4467793a4a4272e5cb988bc880130024a7f4893891e3eec44993baa3eb1e5c45f82fca24f163c32d88cd001247d250ac6090f3e2252286c8ab1262484c2869211142a3826009800f029e0044b904a1591561ab41bf450d926222ac50a850d242624c4455911f001d35be3ca837c8a1b14344988f7f0dfa1c2c38491b48a1b24c4909850d1156447c0088a158d5a35ba286c8ab0b1e21d490989310a1a02bc455911f001e139635684e48a1b484c2c788ab142a1ab4040850d224e439a50ac8ab0b1e21d4a4b921313ee24c450a8f7f223e004c5498f6123ee006c5509645145e0da453f8e712c5646f489286090ea243e452789170ae638243fc88f307fe0bf2704ce0907e5591690689f7240e004c8fb8aa10196006c3af834103fa0c4c4f28cb72c8a5cccb988a4eae671e54b734f2b8bc21d7c7955645802647dc5508931112a0bf430483ff1b12293c3fc83f2942b484c49888ab24d210141af86a911e63c7c50a5497a42627dc49888ab29564d44b228ec1002240748188013001e293c903803f292e2a849868a931ee25cc45464f71880a0d7c7b85731894a07f41a080cb22d64b0a986c7832619484e49888ab0d5e484a90ac8232429558e45788212ac55cbe26296f2ae5b08541b18f451d5d5cae49d8894ae532f845f6877717295c9eb7884752de55c9641187caa61b20549865723980a2ea460b8c410e1e2e325b6c019002213144158b6cae4300fc8d5571f8e0600f2b8ec4112525582e6028ba92c16305ab8dc829097e1d12b8cc9471a395c5e4f196a2a49b33149264d319a620042b8acc0507d22f6ab89c55f0ac61d12b88c2f928095c3e35e93ad2de55c3615882ad0e8d5c2e15982b70e8d1b6636c86db11295c266148bc517ba3be45c747dd84ce1f743e15707961e144c5854f0b80ca3c2ab82cbfb17a248145dc57038aba15646cf426384c60e927dbcc071f6e2eaab80d6f303a233443a3403d807a00fc3a556ff927a33b2044c93d01115bf61688ab8adf7220462656f987d236ba96dc67f25b55bde44d84e904a15bd61b18f0ea5b7258c96d56f38e963cfc3a249eb904227aab78c55d0ab21d12b77c7470ac21d2ab76c41308220f6c59f94372cd63a0c009800f15263d8480e801b07720b440fe891915715bae4a2879d2c51409e1b19026add35b6c5c655e998aa316c6038bdd178a2eac1dc82d103fa2ae202fcc5318c231645ed805f1752581c4f2875f2bd1376e0fe87fb1b5d2b2e5658ddb181d119e4a2879d08ce58a40254ddb9bb63112b73d2492b850a4e14981eeacbf0dac0d9965eadcb1bf413391190f915b8e309913b2dc31e9444a56df92761982b6ed6d90e3e14bc03456db90fa2e129e2c09905e639dc37f847327895b6639182930e3d5b5e6138c53182e2e345d48e9117b532beb6a813f195e386403e56d58106021493656d386da3c4a16fc0852cd906de16f8401036d5b4603280630fed5b3e56b8b1d16b6326a760c369128e3b02175c93d05d60222b66c0dd06ca18c47d956cb883e5452b64cbe717f62f446b28b9ead8f1e74b5a40998e020262acad5950749017e6298bc3180a2ea402f8bdaad8b03948184ec79e76039c76356c385f2410ab60c93924615a762ca85d10ba62d0cb4e56bf97b65af643f8bacad7713fc27e85310b0957d6afa8becad732ff45e98d65174154160af8976a9c70c447ce95049d4f538c75394cb11bd5ade3cf96b586da58dab59c9750da95ac65f0919b17295abe0a79378ad5b0d8c75d56abac5a313c5d1877718215aa61b18ebea8bb1a9c355801128b9409e179840b204d5a9e199833b17215a96467853d26495a8e1998310ad4307a4393569f83d21c82b4ecabb0c815a6e14881f0ad330a4c0f856978562094270fc29507b1286e06e8a1a8c6307441954465807600f4195445f9166165417c82fb1e76144c22f8c8d1182442222fd35f0c62387a0dbc46508be056c0db4daf9b5e2362b4acc4d2c0a2aaaa28c51128a218fab49c36b21095a46633892d29564df4b3bc8b32ced5a3e2079298ad1b420c46b52d58d5e4b52b45c4a52585))) (q (q (ReplayFast.packedGroup 6 0x547e4939590947728ec3a4450d8d5a1abc5b686fb0a1a123c741549797ea2f2c89a8b98a83f2fc4a358c04a4db163ca21846f08ea52e48b951758d5a1abc1eb516585f22372873cbb9177e360c5d95077ad661362733c6fb091e02647338874a07f1c14b8d4e6785f600f2543c1a71ccd143635786ad0df65b643918e832de607ac31b8cd909cb084c9eb402b89ca18240158789112a24942c793cb2855139601588ab09ca1aa466e9357098642d449287031d9a0c2cb80877d28551396015850d0b1e22ac2728703103e40fc54386ad0d5e41dc1eb94572aea26a4a4b87c2950f207c38188ab1d9a2a1c1c684c523561d149b982b922e941de81f802b0b1e3b0c40f870311561ab43578af316da0f5c2dd94b9014e568a81fc02b161f163c761881f0e0622acb618b7105f64b54587863724d93a0e35686af2e5d33e610987489627066421b4add97f62ff45fa8ab58ed2361a550c19b17092a1e414961e94771c1426249cf925a3e32449c815199d1396015858f11560ecc381881f1d86416473b8b0f0a263cf45648fcb2c864c244928b232b690ece17a940485bf08549bc402b8b1e22ac272802b0d520b7c82289ce85bf00ac35493570bea13942c788ab2ade103c73b8479283d00ae272802b125a249449782df285618245668795092a4d6455a90e68633277c19742df89ca00ac4968925125e23ec286858f11560c646298c59180a31046138c17094a17743ae82df208a2fc4a8f86fd207e2f0c82c83ab1512582c247956506c656a218cc4e5060e00ac496892f11f614342c788ab1d064114a8f86fd207e21d482c8b1306c6223c18c96ab11263eec67c807f278641d456e801b145e28ec5438aa109020ecc2ee857305a254e47f24b13aa3e22ac27286fd20b2163c43a904500563a0c83b88eb11ce318c58950779156163c37e84e520b241147419077091e4592b0bc41511f13a0e18388ab081e2dc4b618cf91d05557e1a38b72aa2b163caaf53c585ea32fa81fc4e50056163c455860d06ca226c18b85b30b7202e49e287a10d5a1abc475862d099654545a8903f00fd4f1620793c4ab531ab435788eb2a2a0844196832705ee3c7a31bc6ad0d5e004a272c02b124a18dc27282df8b1e22ac5b896c305be4b547b044e58b1e18dc45595a9013221fc27255bd8c1a5b4aad4c6370b1e22acb6184e525aa2204ade52d58b1e22ac35688250a22567432087092b51139616f8b710b1e22ac2728b3f0e121ab4412959c948706e40ac815d0b6d13965b888ab25aa290c59f814109c93a0eb368e82ab7f30e44408bb8aa872ecc4408c0eaa4b2dd47acc881170918de015892d124a24bc28686370f423d64306889b06da50b27acc6370f4200ac492858f11563d642fa956f28c250aa7acc02b124a24bc47d850d1eb242f65f890bd18093d667ac951f0c1218dc3d0858f28c31bf49654f59809618dc3d0802b0a1a163c455951f2b7e3d6447c94610dfa21d4aa1864129e21eb4b4f54618c6e22ac286802b0f42012ca8f95bf1eb223e42c786fd19f2209ca9288749eb33d640bf94f103d21bf43f187209eb351a42c7841903a23d641578891049a07a4a78930928c156fe015892f125a2494286957990fe526aaa1c6fd026604f488c961b05f954d680e920d1eee4b5aa8fc02b29572494a15549d802e006417e8f20a6935abc79f96969eb351a420c81d11eb118de015892511561ab435788e7269218da8bbc58f22ed0b6613082d9057d4d26306858f28561bf443a8af30b6e02e405e82fd223253128fac0b90b7145dea5c85b68c6f00ac492850d0c6e45568d28c048c6f163c286802b11f624bc492892d0ce61aa447391550dfa2bcc831863717e231646208bdb171a309c60b819b0bc235cc2b991770da918de2c7850d005624bc49286730d52239c8aa86fd15e6418c31b8c3b183a2f445f38b83181a0f7419e8e21894a107231bc02b125e24b435486370b1e143447d89250ce6239c8aa86fd15e6418c8fa802b125e24b435486370b1e143447d89250ce6239c8aa86fd15e6418c71092ef90fe2dd2710d2ef1c4227fc4f18d7326814bbe0cd8bcb179a15cc2f286d514922584aa15155a2aa596c6025155a2aa2fc46208bdb171a309c2f0964ea2ab513c8aa9578a3eb2f8c5f58bc717c247d45bc5155adb6533c71089ff13c635cc9a450e78b1e182483184952596196492e858509ed42f65ed83dd295518de5c48bd7187a308c5f682ddac2e3882015d0e700563a1431b8fcb2d520d8c44b87a10d5a1abca3b402ba1ce4e9450a82dd0a1a163c45596770cc22dc4b61802b22aa23d44798cf92d025a1ca2690f90ce61aa43fc800f240e293c009819b0bd64df400d875d0ae642f452486d4805722ac2c796c316e21984b3b90e7274a285416e850d07b64bbc47887f9104a3a0c549800f240e293c009802b167e2a8400d875d1df2547c4f252ef8ce61aa43568699293a59ac7418a93001e481c9be8a4f21f2513400d91f58bc2066c25285731ea223f670786d48c6f14342c788ab1d0a18dc47a88f10f42209c44a841902fe190431d87b90cba16acb6e942a8c6f23f474290e7274a285416e850d11561ab435786990c6e23cc3fc882725ae3d849068a7d1526003c009920726fa293c87c80111c42006c3ae90bd13fd18de34c850d21ce4e9435781bb1d0a) (ReplayFast.packedGroup 6 0x208c3d69047002151c647388e90311514e2e885d50d621acc055803b2062209c70e5439904a207c2635421a4b247740af8d00a43324fc90c541f8cb619945f2867917cd4e0eaf39382a7e700ac31a85b524454f8e37d8874a75f4f2c5d9419f829a210c2a1819ea6672fc45f6891917bd4c460099452a5db103c47a419f85a207e40cf843aa5ab20ac47852ad903a5702943c475098949b672c90a4a46b27b4a3551d9a6ca4ea252aca551bb91fb63f68860a2eb1bec3bd8744a2c72ffc608919b17454566a969420a2975b2461d4de5926a3792877c1c9043d3d560fe82349e6b070c1124e2997ae0ce45df4d49829a456266cc96d042a34849d78cd89a4308549eb4cf98ee61dd45cc476d83362df23b3c76718ae311c3b68c128ecf1d9cab78c1499171bec9434c6d97ce2f441ee8bfa8ecf1d9caba4c6999b607a403446818d02458a19fc33f18d92bc6413961694ef0eb464c49b98df64cca455c4c50e9d216e3be86fb2de51ee6381878b24291ec67aa8bfc8f470eac55c47398ae612846c187390da91abe3c68cf88d5b020c0438ecd0e065c02155ca43022d025642d82ab0f8500ae0158af101291aa610a93108d33182c8774143882a085c17a832e812b025434c802b028519863e78bc28c6f311c61c8b85174250f45628bfc85b32f9c5bc8d4917bd0256015809505b21254a3e42d985b2196c64542d991560b64690809487af31bc6348bc086a31e6471442d980560b64a20434586a20d145ba42d98d5e1ab435480950056163c455865b29fe45cc2ed860b0c6e52e428983d7266e0b6437e95052be50b6653b9029016a4cdc3d182d9262e30fc5f78c0317b23094b2c8b8a85b34cdc82284e710ea1ee43d888cf1192057c8a583d111d6003c10882d889cf029c46e43d79d861c0c40f80a711ba0f5ca7584e7137118de31b86608aef15dc2ac86f1021a13e2798c1e904953a363bf86fb2db134862c795a71e492dc60cd833d23b12b5637d92ac937326e46904a7788ea3cd23d1c7a3009213ea4dcc7050e0e01fa09ec72110c20aac59b4095805626e45b8809515aa1e842c788ab1d1a3cc409e865b288904f663a86390c76142c099813d00d244645878a769e6300ac4dc947a9d1b025456a8b710f4222ac01589b91d1a51125b8c9b900562dc47989609203526e60158ad51372050e0a19440a29f2f845f4955d17c526e60158ad51372572ca2049b990ee453c01589b92881453e56a88ab144a2dc47988ec52ce13fae37e96d89e6320942888cd725a93c962c7863b207a45c2791cc1d2aba30e24dcc09515aa1e842c788ab0cb635744dc86391d1a142c09995fb027a01a4646870b119e2c3c1d4828d0522425c43a904522e216cc0e58029022621ec12691fc9d8b196c3f38ec49d1b163c32d95d318ea528c24b95e51dad2b5656a9337191700aca204ad58d3200ac56a88fb1226196c213838c95ab2b540158af1aa3e510256ac02b0d521a6463580950d5a132c33988ab15e230547468c3f18a2309462b8b71104e12943ae857318c6134c2408ad52881318e91a8a1295ab196c2c7917329fe2b54a5c86170a1602e405e807f191a535a578c02b2882163c455865b15e24f8c46488cd191a05540af863f212e45ca578c8e70cb61a64354802b1156322c2858c630c2e53fc8438af10dfa25dc2da8e8382be2bca631c02b012a19cc35486ad0d5e1a644738c8b0a16144c635858f18c63a0c84b86fd0fbe4ecca6288dd05ee31a47508761111621ec53c923517693a8643d8bb29d0745cc05c80bd191a01a47f5914e99174c5c37e87df25fd318e43d8bbc8c6f239c475865b0d5e163c4558b7128e25b0c31b88dd27664fcc73687e50f8a18fc1c988ce96db507c5e14b0f8e02079c3904af39a0201a446782910e4126e64958ea08e73064c886438da5da520a10ed10f1199025645580950d523b3439c838d043a2bcc4dc877b2bae16ac7924af3812a087435495cb0056110a3c3cc4117e230148298bc2843b025439c86a90f0e26e4328821c93733b34381858f1156322c31d95d502fe16d4b804787812a1aa47668739071a163c45594a316da1944a5389b90be2060cae64739903e1c0c35488ab2e3a56742c587388a1b4e043a240958b1e22ac04a86510d3226e46458c751d9a05fc26281d12355025640f8703012a1434579865d2ae60874ae494570f0d2bce587850d1d9a0e3440f87030b1e22ac64595d5098a1e1e2da87448a1b163c761881f0e062c3c35686af15e6143463184c529d616d40539170812b207c3818b0f0b1e22ac04a8ecd11e20e34a518b6d2ac213148d5874503a20ae43c3885502fe105c75894f104ca087a5b6cecd1156575410ec8ab103e23c4766870300564c2432d95e1043a254420483d6812b207c3818b0f005622ac35686af22ea2bcc5b695391a1e3c8c04a8e829e47207c38188ab1e46144c26291ab03a20acc76d88550f853c8e38197251e460ad476d4b6d8d5a1abc5b68703103e2bcc8ba8b0f0056163c4559439098a49b400b85132e0e18fc0328f30a87350e4b79526d898a11bc93694feaaeb1dcc607556f8ed23122ab2cc59175236b460245b58e2e081210ec82b252623c42038950828724a47504095809a163c00b87052e4e02543a394b90c7e11bc10e85b502864fb41b8861702a20452a9cc9352421)) (q (ReplayFast.packedGroup 6 0x40441d0421d914e199410e4f6393160fa477ad717152d3a9e45987ee8e832f4433c8bce81c331846208b8d17b62f0c6028bf108be36aa051d42b005317d4b0d89251276090c44d96b506c6028c90580e1005219b432d88bd0e0617d42c688750e825c4c35d81850baa130424c85b9014e4eea3a0c5f50b1a4d5c66e84c1015612649dd445f93f6349c4ff89e31e5e3f34a71402981c2090cb5a961b124a17d444d83631276028c905804b127a57542c69223154a425cb0f845f1cc611bc261849900ca019c01492af014e1aec04182ed049a1d048e34e638b1a17542e881852bcd117e11c845f0932492c77a445f80ca019c014801503dd0386121961b0bea028c2c680e10df6125c247845f154a3b5c0f481e500d202ec79d445f9d322304b4f40a38bea090c44d83632d6a028c070849521ca117c5528d71ac124ba222fce9903d23b5a070c2432c36488c74c88c12d41028e2fa824311360d8cb5a961b127624f449288fb2baa163407092230b7253fc9dd866d1d3240f400a80170146531c66e849b258219ccac68d712815038612196b50bea226c1b1961b2baa038422f4e57914e398a22fc47919e612dc4928cdd1276126c22f86bb03020c2c2488489127a23ec4518e571cc74c948b283a09caf3374339847919e6126c72b445f8ce611e4248893b127a249447d85f5210e1aac81e845f1caf35c48858bc49ae33a9c54b8a9d1ba625ac7318fc322b235c45dd8e57177d398e5f68be915462faa6b8d66d1d4e2a744b58fc322b259ac5fe8e571801138e6b88bd088bf229422f93252926565421040e18bea090c44d83632d6a0384843865b20c2061497440e184865ad42fa889b06c611e424483312c3624f4aea858d1cc64d5c27180e100c619bc55294e725d2020c17688bf1146410a754cea929962362070c4790922398c9ab92c124a62aec244893d124a01a47db92af01c202ac0078f63118a22f4aca841a9f6f17d42c68f3b005216dc45e88c129853d8e9ab849b24a60304492893b127a23ec95780e10156003c45e88c1220a33bc7b187f91f6e278c54b95231d52507a7dbd68129c62f545e98bc90ea65512731c0c1124a24ec49e88fb0bea1634339818525d2039c35d85b7010e231445e84211cc633bc7538a97153a278c4b58f4facee538c6b8cbad16ee2f246d58bc699df316c6038c43178a2f745f98ffd1ae233bc7db44798bea5444b0b90e48487586c49d893d124a17d42c687970f3e223c3c5965908f203747e394d721ca157c67394ff223a1aec6ff830b04860cb223cc93d0bea163423c8e9924462a9405e80b900d214e42468f3b11465b0c74988ce88f3249449d85f50b1a11e42ea85d101ae036c7a7567797722fecb3b8bd0ad03551c6008bbf2d462f5ab3bc3e92d453d3e0318c8d1e9e59c610294fe9e9f018c64688a31e9e1aec2ad958d2ce111e603385f50b1a2d0c86491f5244622f446096772986526423c8f3a84c70be4131567780ce432491188c1117a17d45a19670aa8b59dc54b89e31ba61cb4aa28bbd2d462f52b3bc8d71692507ab38c58d293a530c79d56598f161e7c2fa96592a2159be5a187c0acdb2e3c5c38b8517122de47e18e56acb31e7c3c590e50f2e585c071965926ae4324032866d00522a92b2cc58d0bea1e5c3cf90972c3e1e2c872961701ca586c447893b127a2494aea8f290d76021cb2c85b70cda22f44608c7b093159ae6d5888118715966071804b00520194031849924960bb400c81ef04920c8c8e3562f9f46414ab0fd0870cb6229482450e58bea1634872561b8bea163450a843111324e943cb878b06c65444b0b90e5a1ca3372b0bc5f50b1a579cb04c085030a57ee1159356abcf4ba407385b7002e19b424c55d58f3a24e421855118b1a16e49dd80a3002e3374a8885d4a6df032c2f091b6a417482c67b8e230146038484386bb1eb6158c120936ea3eb18342c991f4aba7232c46687e71d3144ae306811f023616f40ae912aa4fb1f4493e55cd919a1f9c74b515f92c2457a7d9cdff08a23ecaae5c0f7161e01a2ae4ca13106e4c1aad4c6052e55569e0e18f98ab471fa47204fb7980e0eac8298fb72cd22e3a8b2c2fb22c956760ea8304887b0ed43cf8349087a0b3c62d8609112a24e48834dbf893626a24d5c49f09463202161c9471b7d065e3248196833b15cc82886d502d626b40ce89ab19321f4c1618844aaeb4cb42d953b791d64eda6a9c8a7119623241e48e9696e33be42f08d5316e155be3c58896aac31c0ca9ec78b2e5954e66d68e0b1d5154b626f84c50b5e42ca776cbf317c62f1c5f38baf1dda2de2a8fc435086e0b14a9e54eb830a1ada7dcc6fb1b2225b42018cd088ff21c4439847e8d6f1adc01586bc9de706b47794635805618d277fc86d10d23abc10a8f4494c7232429a86f890bb16442c98a6289db36d438f8087056213b442e4db58e3e3bfc43384ed89da3ee2665c33b03fa332c6ee49bb98522b4c911889b1ad20c5a4dacbdd17e62f142df83ab07ba53ac47d8e84894f1b042df84a7186d19f660386c10b7e229c4598db518c2420c253cf650c8e3852103c207136a26ec4ab80750cfa129c2e054eb978a5c245c789e313fe3c32a6bc5f718ed38760e7886d10e238743e1852f0f9553164398d2ea94f00ac5f254a390fe2edaa41c1cb10da21cc43896ef0e8e) (ReplayFast.packedGroup 6 0x2322679c6652d3a16cc08793e7272d2cae27a8ef709e2293c00780110026176caba937d0bca481c1b68b3f007e2cac549885b278d2cae59f8ef709e2293c00780110026176caba937d0bca481c7ba8a7d0772246480e82d10bba43e4751920d2062009cb8d8895105e1ca40fe95352dc62ae4b3583db07d205149c988ad09c21bf488c8725092e254cb72806889eb13c452785db00260044007957526fa17742f290f9240e3bdc4979393111e0044009800f2e3e2a4c4a48a7d12763d8447d926b06da483459f901d03fa0fa41dc96fc89e320bc77b85db0022004c007803f004e5c9c278888f09fa5aecb95849528ed13c677b80130022003c6b791b52e4e20bc77b85db0022004c007803f004e40c427888a109ea2cac92c9717219a4c94694971b07a113d627885db1dee3e0c54980130022003c6b78a33142a4074818803f19e64df480d90f90d6e178473e92070ff23dd47c48a7d241a2cfc16881dd199513c62ed8ef700123e0c549882f2e4e285480e80130022003c6b78a33112a40c401f8cf326fa4e4c35f87fb09e243e42f092071eea3e24a608a7c89e3199427a84f10b6616f4435810f21995c9e0098011001e3bdc5688a34ae431a246ec571d87b64812b8dc0bd035e045ab8bd2590cca0a548ee4b2b8af62caab4ec6650b6d55d62c68f3aa037176c0088013001e00fc01387512e2e2a4caba901b0eaa1d84b4e5575ae2e2a4c3a885db0022004c007803f004e55d400d87530eba5a72abac0110026003c01f90312e36293c679971b149e176c0088013001e00fc01387512aea5c5c5498a330eb228bc27f858121f24df4b3485e1240d55d6b8d8a4f0bb60044009800f007e1d440139574ae375c5c54980130022003c3b28757145e570c2ed9707239e5b4c8c09207128a17ac87c57178ea2004c00780112e3d5a76ae18a4f2aeb125427e523f8bb6178caba52298fd2363277bd23f203534b63018d2c9d671e4482f4caf80c6099c9784abb94fa43e40168a8884f33acc44c40e1a8563104b8b8c05171a2f6c19e8c6107d2420c5e180e1230225343c7889b06de09e455d89e32d4603043c7858d2cf251848724abb97862e345ed83e913fe2a5c7869277075230d46578aba9d8f12949638aa29d67226c3ce894c995f0c2c3558cae957722c42c68abb1d665b0c7b0826d24524eec76380e721c93ace2af84b72d392aee2e885d50d561a9c55d9031196a5652717c5b90a6e2a9213cc78306622e345ed8ec1180a2f0c759858d0bea113c21882791cf6310447d85b70b723184070819b0c863bdc60b80a30bd6399c4598e2e9def33dc71180c10ce63d8a717cc61186a57547174eb397b63b046028331171a309c75985db0c0a22446209717005630d433a936f2c9e28c45f889e91dee0f6c6564eb38f065c8213ccbdb0f065c6c5e18ec1180a5c74687822706622e344178b6b165a17d422789db1cf631048418f6118c2066c0b383e901c25c9c4598c352baa49dc7b18a9715362a7406089e31c4a25ac67b8f0d0876305c13c8ee305aa17ac8098eb2ae4f17d42c688752922029c9dd848f0145038684180e0ae3b5c6c5e18ec1016a21a437d80a32e3a5c8673d83bf2e2e2514620571d984e30145c68bdb0c0a2244620971716e220546f7571b86622e3405a8bdb17525c6c00b836f128e10c444a8c270bb618240658c17008645f40f98f990df650aab8dcb8d17b65c74b8d802b1cf6205461a85db0bea18143a28747184e310424d81f30cea25cc5e1571d8e0a1c1c544571b816a2f6c5d48331171a0dbc4a38431112a309c2ed86090c0a032c60b940f008603ec8be899103e620dc3a5849b1ea13cd679a8252ae2f1b0489fcc27210644fa6dbc5f91b6d0e8e3038d2e873b0e8c436839c8b0734e42c19386ad8b036c06b8d3100754ac62e781852de544c637d91311351427e0248500807b25b426082150f021becb778d21213e00f417a8ea525625b12b84d32d0b6d5c1e1b18f12913b2524307889cadb701740b187090a6e11c48f98068ad930a1c45187c8ad67251c306836b113e1e3cb7d56af96a600ac5b756a18cfe19d45ee802b179d5a5e24b8670ad2317d42ca92230b6e439450592e90d5638fa7d6cfad15354a065ea8bdd12161fec9405687ab923caab40c2d10eba15cc021819b0dae292452589c1142e390c6e284d90e564662b36c7fb0eba4942b35c5b52c01494692883f2acb3181486245838b06019c1744dcf9152373ab0dc0630ce1585e9b78b84abcf066c5ef4a77875e29daaeacc610cf230d2aa2d2c10f8144fe89f8b8ca9af2fec5e88b831ae62f9a89fcc05227e2f6a7a6cf4d18c1532e60e8c270c8e306aa49c86f0b36167401e820f1f3144fe630940f227d507e5f192afab66263289fd5b3131528465c68ba9188230145ed8c35182e309c0cd936f0086032c86844b1933603f2235c705227d030e021819b132a278c50b80fd263613647f284b1018611ac508513f88de44fa717ce2f24ed482e3c18d23928a348a821c3a5073e05fc8c94ffd898a4dac04390429f873ff47e194caa38f2f7c4818bf0a2b33bac60d510b979e0fa45fc5043902e4e1a808cfc3061d372e8ba881710b5282e872822b010a4ba2318c3651f8e372c06e94d705ea157c185863094133184b0388d68a972824505897d00b6152c13d4fb7a20a)))) (q (q (q (ReplayFast.packedGroup 6 0x40740178a8d08ca479401c8b49143e195c77e832e80732a341b2834700360b4454e896b20e2287c32b832f07b6463454488a7219900be01f8a7d130640741a38011001e004c171801b05a23b449be801d2726009c87c84f1007200bc1f491e513f2481c30988950ea228bc5aa868923765c844af8a9715322a7406889611c8625ac0cf85c0945f003c008801305c6009c87c801d2726006c8f289f9240e184c44a966b278d26be0fe8dae930726bc906801d27260044007801305c6006c8f2898313f300749c9803f14fa0fa4768937d004e43e427880130022003c0658ef910fe279c4f18a89130a2a5c8e08c8713f25b7c50f49af803a00fc1b18464803b009c87c8605004e43e4497803f00260044007801d145e2cfc345c68b13074e94903468b94fa22a4768937d09e2226444a83630ea21e7c3c5920d149e2a4c06584a50b8e28b45188cb713d20fcc6fb96a2803b009c87c892f0022003c00982e3003a2a3459f88991d4621fc54488a121991216093818f07c21a2c064923513050076008800f00260b8c00d8e0915261d7c768937d007e29f4168802721f224bc2788039003a0cec0fe8485019e034459f89af1aca481450f83db07ca22b46c488f50ff219cc5198e7303ae332a519ce810e6526be768937d03fa0044007801305c6006c3af892f13ca351465b823103ba570c7f8968b149d12167048a9303fa00fc53e833b0022003c00982e300361d7c768937d05a2009c87c892f09e212144c285c50ce60c4c4f289e31c8627fc45488f511e20f6c3fc843b1086062c85c448583fa0cec533403f804e43e4242803f1c12216e3888ed126fa2a4cb7387950f2e433c8b48a4f203a5914906456f8022003c00993c6807f121401390f912922254768937d2726121401390f912920044007801305c6006c01f91e5267e0cc41b4835f06d640749069207019615bc52797311526216cb73495fa3821a247d3456f8ea23e0c54981fd22d61cba242c027033b181487c416d8d12389a038c58f0cb63b144d7402780e2293c008800f00262cfc9e386c105c60044009800f007e009c3ca86092d7501c6768937d0022003c00982e3003601c4549875d02da4e4c3fd945a82db0044007801305c6006c0388a930eba15cc76886c10d6e4df4278802b16aa19d49838a2d12c2390c52486cf0c862c9c4548a89124a39f446487f92c4501c6008800f002601c4517878b2e3d01c6008800f002600fc0a7807123564e4a038c07100860044007801305c6006c01f885b14661da42b98ed126fa13c401c801d005e19fc8f2819d02da3f942428d8b15322a6c7218e2504f6210c82886d5058e41aa0b6c67f0ed215cc5098a19142e349c5258a6d11be414413d8fdd108620f464c816c833b48f4509856880e30044009800f05c6006c01f885b14661da42b98ed126fa13c401c801d1c124e4c33f91e5033a01c491e84a1148a29a4509856f20a2404c8cd827b1edd0676768937d0cfe0044009800f007e216c171801b23ca235c008800f00260b8c00d8a330ed215cc768937d09e200e400e802f152e2a6454d89611c8638948cd827b1fba20f482886cf033a44944af91c11482193a51ac67913ea289a46ec35f080a0cb2171c0130022003c1718a4f0f36009c01f860909fa125451a42e38026004400792492b863e2490382e32b7a28ba171c00f0022004c80d937d007e4924ae18dcb1526129446e920d19e629f4171939307d235f27c4c0110026003c80d937d05c64e4c6798a7d11ba483427880130022003c0659241151224e4ac88b550d124704b278961143e2a5c90f927721f10b8e2678cf311ba004c008800f1f122a2459f93c7125a22843c787e91cf6225c46486050c1a3a64336836f05c658d27c4c02b16aa003c008801320364df46798a7d11ba4834278887d2b861e3c73d86050c1a43e45939207123619d470a4d4b8c2643e2679c9471f1233cc218937c99e733cc6a59351149d352e6798f8911ba48349868a93029e004c008800f004e352c80e89472e62481c1b588969f13053c0098011001e009c6a5901d11ba4834679930d152607f40158b5509e21d443cd8a4f1da24df42528731222e296c0658985240e4c1cb2f90f89da3004c008800f203533ce0a780130022003c0138d4b19e62cfa6a5c79d1a9533ce9c9901d11ba48344a380130022003c80d8f7526fa481c5958a4f19e643e430283bf2e622a4a679cb2b149e251c7ba9207001e0044009901b26fa407446e920d09e200fc33f917b24ca2a4a595c609058508263c7820891bb004c008800f167e237480b93c691bb2cfc0088013001e2cac00780110026406c35b883319e6481c53e90f90336003c008801320364df4818814f167e13c49c9890f1f1219fc43f8a8911ba0cbc1ed841f1aea486c7688a9aa03717d4aba4f89967e24e4aa84cf386ca11944968f8a89e3003c00880130bb63bdcaba937d09e24c4401f8027167e33cc87c85dd149e1e6c27e8495278d33ce77b8b3f001e004400984f126222cae4a2887f09ea2a224adc93f09eb199421344f1801e004400985db1dee55d49be84f1149e13d42ee90f91276554a232c0130022003c23282f32d9513d627a895b1ded13d627a84f1149e20bc2ed80130022003c01390312aea4df42ee85e521f2481cb8d8b2b15121994679886b191a) (ReplayFast.packedGroup 6 0x163caa89106aac71bf438f87212c222b04aa9c9530aba1f0aaa8c86b0dfa1f7c76b871f2c222b044a9855d1d6939ce6268e73296e163c42e95352a9f21fc7ef8c60aa6b09bc37e871f26ea254c5b24e739162313437e95bd06c60da45c78bdd180e54d4b618e4d05f601f42478e730e3e18145698fdf2232310c63084a70cba144c884553590ba53060f28ed7220d52de45886fd2d8639347dd82fb091e01f2a3bce671f754a8e44d88990f362532253c91b0bc2129a652d6ef25451cfe00c8015194a1cfc39048119022204c009545b84ea411a9e3c93b1d454eeeb088724a72f228c14153938b324f8a9bec93b119127e604289f899731f5c3ec942a89e732e46ee44e986da093402584e909e611fa9bac86b10de4d263e1855d0f913c164108f04a43721bc2cb85950a5f1f0c3e5852f0a2915662ac87ca8b3316642cb807c96d323c44798b69030e004a775c5c10b8e19d477551859162102c8c250f3817a058c2db4fa9a64a24e4336921a9caf130cb8993569bfb20bc3608c07291a466a677c085010e107a5b8cdfd0a562bcc84b4aeb9f524c1a21ec79f0c12226c5e2935517ba1e7c3048895127a301c199893918b623ec0148c29267e310c1b68b8f019633bc21e94ff210e124424480b5207a2dc41ed8e56887b310c0cd8c29019617841998b3115d630dc7b2936f1c2a28c44b0864913d225ac52490f3192a10f4af1533f92764752988cc1710fa303a210c3a5073e05fc210530d8ff63dea932ca9724ed49263598012a48320940094461924611826d8cbbf16ea2ee4aff8bb108c22eca278cc43180e523462d84618ae613c2175c3c7011236c449e82eb0fca118291ac605222e16dc697920d817601f26a6c3c71a993df663a8f7d00f928265048c52a40f22c41379596a3cb3ac496087c4a36b074c1cf81f32e390d469bc80832691078e2c9859100fa21bc24a8350805f078c01794b6a35f05dc0b251a3896a122427b42bf8026086499d8823057d3d1e38382191e8e1d1a8b5c705098245a62e8869d224b175495885d0a1c7438c6128b8b0bca305288bd2e326e941064119040a1f3004c10f954ea1735c4cb795075971e2e044af8b7ea0d71c0c0438821234541761fe839ea093208c009503187fa004a03fd3ad0e9e01fc0e84e8b98be30944af8c32810316742cd807c80ff061c745407d80fa020403f80129d9f317c5c58c3317b22fbc61286891d9e3cb279ac8af026618fa231c3c307fa118a40cc79d0c1a48c40258f3504a1205e40c88170025351e3448c3488e71c042398d4693431c0c4d0501d9262347280dcc4b0ed62ea280ac87f18b114e645790970c72411c35b91af0a72558a7f8c58f24462a9484b90489f5f244c45094d29f4f180c8044f8990d2276c4358e3f0ba6035c06d8d3127593d8643584c70456005c9dd4f5b8386087a77ec6072d3933fe8dd8cff2381258e344896323753bde603802b17f11aa620a84170d52004a778cb4d0f9537360238fc501ba37340bd9014807b348401e821512da33440c1832b09824f0a768d7070bb65aa447d836311a61e5c10a8eff12da348437d972d2dde126c3fc887305e60bdc17a90751da24eb4237847510922fdcb6c8ef117f23dec34489629de33bc4460865312993bc631c90470dbe5c3a774d3092b693b46436887120ea0bd43cb87210e3e07a423892d89d031e5c5d8972b10fe3012739c873091e4eea704c033006a0c4c5804df791ae0aa446d4dbb8bbe1b426c5c7972c5535f63cc8054926f24dc497911f1aa735ec009466b914e354c680866b079623326a5c7771a8a28646e28ef109ad33ce4a4889e993f24bc44a4b558dfa1f7c45188c90e3e14dc4e34b3f8bf65caa593c41700252aee4518a93919a19ac7744a8d910230b2544c93b09e929f63e28c9f10c611f42bc851494cf24ec2138e9711461f6446582870caa203c8a18a4f914647743e187c50cd236ea520cc1f17fa59445f44a2fa8d223cc2b188f4943f14e42d949f9810e10824c1c5150f8924662f08e1491bb2e1c6278c3b1b2e304242dc5b30b6e14e441a468b84ce3a6232bc5f509761e247118f5b2d7515be7cc84770e9513c60cd85eb0dad1196385933b0f850b8e03381ea85071f7c37e905c833f1e0437d874a833b0a3c17640398072354a01fc8a30fca57b2017c2830499009e48e8056803b228436340139dee003e0098011001e0b8c00d801d005e009c9c9402f803a0044007801305c6006c818814f007e2cfc0178a8d11ba29f4491891921f256a4544402f860e00fc768937d005e2a4c00e88fb0022003c00982e3003615bc44a8897033a40740cf836b240e5cc42328a4f1ec2183c48b90f888cb00ac00e88fb1f5d067e00e8011001e004c171801b14fa0dbc4918d4a833b007447d803f112a004c008800f05c6006c53f8a7d1246067201fc03f005e0074008800f00260b8c00d819f1ec2245c87c860510b5067e01f801d11f63dfa01fc0130022003c59f802f003a23ec171801b14fa248c48c90f9151200fc68d87a50c0a1a2a01fc013001e004400e82e3003629f449190f9167e23ec7f893c68073328cae6402f805e38249c9402f8022004c007801d05c6006c013c90b121a23fc55d401d967e009c87c801d1276554200ec01d272600fc53e802721f20044007801305c6006c818814f1306)) (q (ReplayFast.packedGroup 6 0x118460b47318b3221ac99d921a8dc7209441380128cd350bc2618d9e8adb4e6c37945698fbe1bf44518b43050643843e044f58ba217540c28f29246e1aea276c4e70efa1f7c451801d0bea163468d9727124a54443be86fd091e439405591f705ea073c07387c90f86020c78444e78fbe228c0148ed709da17d42c69727038e139c8b290872ac513b637e87df0883123c38f4433ab1e58545d8431d914e4c82165c8b129210b163818edb103e31f40c386b7145e35442af8d9e813f007430290cd1131007649c8f7f1f5224e400e809f1ff61b8c3cd878309da17d42c68899063a5442064cb790bd62f9a04fcfa909da54dcac884ed2eb21b8c3c184ed2a6213b4371879d0f061104ba88939003a3e2c3cd8751094a13d445092ad1a7a0ea42b48669103a14fc40d8cbd11e619cc1ed8a6700e628a45168a3113e6286465b899b12d6562ca92809f17762e845fe8c3900860d34242819b209e1364219856d058a0b2cb67409f894a1cc44408b91156e2ec45dc804306a6066c6bf80ff01fa027c0644a678bca5492334c8a12c6115a68a18b27237113d627686e30f3a1104ba88939003a3e2cac8879b281613d42b485dd0bca2e0a2b4d26f12c22a5c2b494a5277911e62528e5d00e51106371879b09da550a00ec6e30f3613b4aa1801d09da19a4220959108f2436c7bc8a67189911e600e84ed0cd2110433984792b225d44731955d0ff239f4a0586892eb13a5e5ce86891755398e276959114ba27a4bac801d0dc61e7427684410ce61e0c7d489390d1219d4a05914b1142333c33288471191007600e89391ee911e600e89391eea1b8c3c1866908f23a5c62a4669803a163473144798dc61e0cac8974d08810076ac886e30f361e0c276919d08f219a4ba68c55003a3a5a8ced19d2c5e1b8c8ce879d2eb61b8c3cd919d2ea61b8c3cd878309da11e4a978b752d735cc45da552f91024676371879b0f061e742768ba1181e31145e98b8508f25cc460f4f1f86520c9c78f801504413a5e8ce8440863b439418e88a31a7a21d4749924a819303247324e638c1a1b8c2768939113211043398cdd1c7e04142db85b90cda4322544c5d10baa398c0c292e90b7129f63218f728cd3110449c8f7e8883564437187830f3a13b449c96b908822a245dd8ba117a62ff46168c45189a07f41f4920513c6109c3ec88a3152e232c93b88e102c630e43fc8e970cd20a1c1468a7c95131b8c3c1952f2d72110454488810dc61e745e28b91175a2ec41f496a719552a26b5c84412b22278c54b8881178a2edc5d68bb124ee2a245dc56b98dc61e6c27695431f52564437187830f3a13b449c975517d2307c6168c452d72279c4c29307084e199461c5755aeaa1b8c3c184ed2a6258bc49c86e30f3a1e0c7d49757094a4b0cbadc88117215d665468bb6aeaf29744f48a5b130a4aec27a914aaeab22045da575391022ecaac8c9392b2158ce4408a40ac63203c7224fa99272229c7d48d3cac5f22045d646e391461b8a349cfc317c630745bf9633176a2fdc5e6962f131515a67b2888117222cf457e8ab7176e2ed45dc8baf176258c45ba8bb32a3242640218771152e2a5454d82c50596285c4b089f31c4a15a4349904f1f7e326aba8d34f17695d3e1f88cac8dc71f6437153bd9872307c5fe890f1ae902ce059807c89c7138c5ee4f6b976a2ee47b58bb12c9e2dd28dcd3bd0d4a46e2722c8f3030e391240ec0130d6e207466740df830e23ca01dc0df00755d366108689185d436e86d8c2cae972e44ba4c88117415d1e5d6886791022f4a371c9391192232c0b188950cda01a414688670dc61824b1a4db5978a2dd45d88bb7175e2ed45d686892c9d0ba66da82e90e4132162fe8789097632142b19124a1cf0b444178bb30eee439a94bc8ad12624a5a8c8d2f500ca05748c849598b2a25620dbc083036d5d1643d8b90ae87316c5f68c3118461a248364e7f9cfe107c3788085017d42be33290aea6f70f7c1f083ad26f54c564519314a1330f8c6ab8fa3213125a64b48460a123066c19e9090ae8319d470a49d1a2a627448cd573f92862342b9ed499195e15744a9573b92762aea7d6cfad20d93a3e7ca8fcb1d1e004a6afc7951abd5ce65da8f6b0cfe00ac5e2573781960d046de8dc91f3958a649d9628a0df07cc8375735924a3ffab99cdd51bb95c7e24d971eae4f228c14d55e38eee578a913d2270c451db63b68bf4a2c71cbc8b1571f8ff226a270ac9231c295c760c386b6ae3724345a4570f81963c749b756fd9312309ab79c70103d513b649c878f16a90ba6276828b05d1378e37d8de2adcf3a5c8ee4ccb85a2332ab65c8cb119a1fd474b46a58d461a92b60c61d08c15a2e0f98ca4a3371ddc8cd565f893625b2b28c0c112bd59162b186b6ac4724f453f55b3ab6623626c0c8ff0eee0d4c16883b107c6360426a42098dfa0822af6d32512ed578e8cd8e0b169157363c596b4ab87382c46b5091a1221182adac2550f891a963528012ab2f188cabad22711ad27c61f98dd51ef5268e1c18629134627c217dc2fb00f9344e262936b1a25554600c87071f31553eb60910690bb1c34aa7885d0dfa1c7c24b887f18c2228cab1865b210e3a0e741897690bb217437e95510e3e1c8424b848f03d20794034807d017616dc3379106aaa31c34aa754c18c12518242ec85d2982) (ReplayFast.packedGroup 6 0x27ac0094b718b7e1b0433a911d280d2cbe9d093dc88e721c419581cd234d090e3f984970cda14f200dcb2f177e408c00d8c3104860c5c2924243977e4054306801b1862163c902802b204611cc5979087114a196c64680b91a1a2dc206bc52b15e5006e5df824317ae57d4600833320462cbc30684730036035c61e8c9f18b635ec61186891e765a845d2962920293cee30688fb112935ee21888fb21d5035e00d8bbf04862f5cafa8c01066618342398c13165e313c06b930718465ad42188ba52586405206bc961152e49dc62d92db1129006e5df92d52c2a316c3a886192bea30048118bbf04862f5c306847318262cbc6278ba50f4a125c24787170e26006c61e88a91af6279c4c293071846163406b8f3b15de514c0e7943923c935ee62781fd0666304c18980c121ca308c2ee867508f1006e4979023091e125c30c860d08e6006c97188a91af6254ca7086a5002606a497a401b8c1a226430c902308e61a8c08781af0b6e01a42c9801b04ca4dd4435895329851a8e37986f90d4602fab0ad5f52046090c3068473165e234cb0a88fb155e44ecb5bcd1b0f4958566008bd711a62efc19990eb18461a24b508ba525ab1e5c29250eb91a62efc2c690e501824b5443f86730cf231642e88c3d0456154c49d90eaabeb2efc9a19014a40b02f432e85b6a047488462c93430c1a488462c94ff18622efc1218bd720462e9419a8b2f240a2264961c8fb1276249461e8c5b0cf25a82902d22118b2408c5d28bbf04862f5c306847318262cbc627920513ca32dc961849b2802308c2c6901f020a1752902cc0117ae2e9462781fd2bea481445392fb124a0c74b7053ad87524c528cec59110d619b474c87e7298609949ba8514a23b00ac618502386da2efc3068f130a49090e5df919d1f160d943068473165e4eb4611858d01ba3f1463b902319ce157c26382431ce24edc88e804d1bfd090e8ce860d275a308c2c68ce71f16408c7e28365113611ccb0a911d129a37fc121804cac2b18341b29614a75b18341b293ad2c2b350c80a53ada75a11cc597919d23ea18347c59615278e4052b0acc0118b6313c2df88fb182630f44a6940729fe30c4983898912c20f8c4518d0d152e2fb473b96630b2201f29d6cf8b25b7249480a519d977e4054597860d06ca226cb07831718621c4c38d8717189e11cc96d8c231f1623ec1838c13127a46744928c01260e258454b974305e64ca49a252db81ba439283dd07b152d408e2c693b51f893fe684b8ff881af035c87291f49ff32c8c89487c09dbb19c4296853b0f8213d4a72902288e711cc1b58bbf1dba11cc7fc8bbe9dbb3b742924473a4422efc62c92db184618549d688fb124a316cb0a8bed06f622046238795092a1b348fa8472ac2b31649d6893b187a249462d8b2f2c2a30c433c88fb25b6308cb5b8ba518020d1cb5080610a495a8662d8c4f17ae551ca9196319bae32aab0ac6152a1b53fcaf8849126494eb67ff960ea5b7316467ecbbf0b7e33f4292506f914e574c1e48ca31d32232267ecc010c2a2cbc62787951ffe5b4c03097352e5623ec5d28bd72a8e316ca0381fd2a1a236a597cb2f18464eb467e85db2442316449d8c3d0bba304c5df8881188e408424a88c11a0202f42de4cfd977e4eb467e8ff9927a405267ec881188e1bec3be8c01275a23ec7fc8c5b165e183475e8d6906620d945eb8cfd20de30f4b959014a0df35a4198877d184641bc0f98d6d13c62a5c93b8c310b1e52da837c6fb0efa392c3a587f909364b6a67ed3ad1ff2316c5978c2317da516449d8c3d280e263454b89e312c241bc67e55f18c1a196c84380bd26294eb69b8960e9ff327dc7fc8f8b165e3fe49d68c59243a56464508703103e3b6ca548c7d058a391420890f90d6e52d62ad8cd6a75b22d47fc94b526e318346844ff9924a5162668c7891ff2321406b9370965f2efc3008b2f1ad21492597cbbf0c022cbc68485248073229c01c4b2f977e223c43f888118b2139c62349d5898244922e7c019098244c203fc36501ba01fc43989d50b3101fe1b286011f8a31dc26185cf030e01fc43896cc8b9f2cbc2e7407f8c0231dc2618fc5030e5b3466882f505ee01fa2e7d3ad0b9e3a92aafc1872e01552601493bcaa7b1e741b491cf128e0b9c3048819010e34e2a97c1990da935d68df8d74aa4b194434a96b520c14ef62fa8431113628ee1b4894c85db0bb404382b114765c32432c78b06c62192219c43316ee2eb41a48bc8a7372ec41f48bc4a6432f44b508bcc9d7b18341b6918683b7165430080db03b53216642812a9a6b1e2c1b18eff1d7a0ecc0258865a1e234d414581ee847b1d1c11e8864a5ab316c5eb8f63177d4ab62e9911d022d49be1b19186a49b26d46035245ae1a093291bc15f2be1449e32d8009119a1834992924d224d48761b6956e86ff23d41bf92d50826004a90dc6d51c1e36f218ec31d1d321fd490e4a5592462952111c2b9044546e63c78e7aa33b007461e93c717ad45963fd96f8a2871ca45d88b91178a401c870c3e9135d43364928a0e9ee724f47b941ab810a06ac35092f49ff755246294fa9830638620dac1b51e5305e497a4f0990e621bca9e4e639cc62decaaf8b749cc7398c1a68349172d398e5d88353172106d697a9191036935fe8298fa116e5299e3589244927331646028b8d1882))) (q (q (ReplayFast.packedGroup 6 0x2abc02f95e923ee3fcc5ff8bb1172e2f2419a89aea3ef5af4b53887f22862ef28a5d71518c144ae9cd8bac9ebb3d742e84fa9915224c488f8d531f2a1acc0074d53915224c488f88f111ea2094204800e96673104602819b1719047e45491190dfa047c5998aef0b1a17d417a82f719ce123c8fb4b33823e354c05d87df0fae088c599860d09992cce3eb8d530fbe047c11180bb16661c5c44d836509992cce08f8ef1044601346a99119166602f41b2912a9667047c1118b329de324c468b4e919b0e36b45fa4b338fae354c05d87df099b4d2c26694cd10fe2efc5db8bbd17222dd4b438bb2899b31646298c351752310460b96871719088e03087950c12125402491132981047e6a988a9017644643f087d70dfa088c498811f0f2a2b44304849529820dbc7dd87230b1a164405e81c50b7a01740ab92071de213dc96084cd0ac21f2a08fc8a9017644643f086fd023e2bbc2c685f519ce439424780ab23ee514c0e792c128721f2a08fc7df26961bf43eb87df223202ec6a9822311f624c4599860d017a01343e68e9122f6047c06093ed111e3ea41e9914b02ca2a3ca4d8643282e484e57088ba9f534fb4a5b85930b2201f47d480eca29725844f19577229617748db8b9d185e2f945e78d6517f13a4637e87d70fbe446405d8d53044624c4599860d017a05740ad81510b7a16dc247859300fa481ca164b3391521f349a5955701d62ccc0dd815b02a205e40bd88f90f5e0e74abc40eba48603aa599d55716663a449098bf49d234c84aab945925f23a4433a8c3b173e5cc45c14e91973a30bc7488b80aaaf5b5c6024b33a892013497c8b3321d228b4721955724272ffc9098b7aaaaf21fc8738b90a5f330346058b7d17962fd432387198bc25d02111cd53115244643ef87d70f9a35bc2ce804d2d56088c47a88f30ce61fe4412964529d605ec38c917b28924d0402692f929eb21fc5d952f99666543c2528c8f146629a497c89171b0d45ee05e860d022d2cce2ed85dd0bca2e0c05e81168e33314c5ed8ba91882309c60b84a503fa17745194223a23216746b7804d1aa622a405d87df0fae1bf41ed82230e322ccc1ff911f0812004c41288f10ce6156ca2487cb04aa45ec62994ef97b647d65d491bd984e2e34b988c16a2f735bc8bd887f17722dd42f08bb4a2f74d048748a2912c227b452491bd22f62ee45db8b75122e191c7e7517baaae2fac5bc8b9522f62f1a8decbb32aae2f82874d4f529de171403980cb16f92cce6b7804d04461c6488c859d1aa602ec3ef87d71cc646042ed8a112af222a43ef87d70dfa5bb441288f10ab6157c66b87cb16a201f41ca8b328e33446437e80bd13ee183444a87190e2e339c8fa85bd10e6164403e805d02ae05740e99207022e09ac8744d53915244643f087d7125e24dca038417237a199c3028d6f06de06bc351441791523f2c20b8d52aa03199c91a4f199e322dec5cb83411791440e8818bcca9072f9c5e88bfb1706593c60e5103984e30845f18b9b22062fdaa2ec8a9125e501c20984111aa5516ea4b8be0a80f24bc45488f511e64b6e41386a49de316142aa8dc1a8d24dda553c689179a0fa45fb46bd8de2224437a459d8bea1634218871719cd0bf62f2964e826f1fec6ee413398c22fc45ed8c2717525cdc5c640bb8fbe510437e92db0b1e1f8c80a859d20b24c246e088af005644643be906310ea3bc4a4182fd026e02eca7885b7154e04cc35e5059915e4164822807c9477461c51d8d089de322bc28888211de25bba099d119026622bc79a863b0f5a510c4d4506b915e144483553a1a42a27aa97ad6ef06a14b6e3ef924f253b220ca20524f8fbe1f5ca2c87df1b821f8c88c924f0056163c98480bd240a4a7430685f7182a317462f8c51187e59b461252c38dde522a064c0c917c1493e3ef87d71b82405445787e322321f34984859d2586510492785f528ba4182927d22b00564cac2c790630056512c963924f25a94b1e3fd92c718814b0e3f190150b3a4c242c7802b0fbe1f5c6e09119010e510483184c725864b6c6308c4118a6581c963cc27182e4b1cb2652dbaa1e22bc2c787e3202a167488c930920c600ac3ef87d71b82512c3e692d5249e4faa96acbf317c22f9cb368be2a587163c45785f5154e5a4482294c6a49f1fec2c7906325862a64721887f299a493c5d952c38b1e235c64386730fde418409b9321278a01f26e0c59b204526e632988af28b520d609b807c84170794105427584d65c92008c8350fc6194c45791190dfa163c6e082751e6a4b0c00842758fc6194c2c78dc1106a006413a87b70f5a004410c92d50b6617c44dc52d58dfa16d438e948303a520d63f18653202a22bc88c86fd0b1e428c6e0859d00fa04dc05d863f22e242cc13a85b52e5d16762c788af0a26123c774459b8fc6194c2cd80150b3a48d22cdc7e30ca620d403e859b24694476b859724906b44743f187e1106a596288ec58f22394b0e99d9724a23b1f8c32988af223218fc31d87ad0ce61a549e2959f2cb244640ac87e30ca6370480a802b0fc21f7c3eb90632c021814b3580bf28ae1be44d488fb129221747e1900b2a023f0c54b887f13c6522a42ec85d178943ae70c938f19ad405688c8139115e1f8c80a50238fbe510280ac58f261218fc79dc5131af7393417dc2f905f534361d4959c93d7) (ReplayFast.packedGroup 6 0x1a54328950328c91ed643480bd1a021c7c24b848f13aa01a2286c78110d248543da850cad1b17cc965538bad3a199405e85931a02445c4eacb0f0171143643489d5271614324eac86b10d202144ea91ea8f6b21b443481e5041e1c843da81d2ad0300ec097c12f016559fe05f85530d3a38fab3ec6731c7d593e2fa86b6ac3f249445088f28e771cecb05c21b2b87051443a5539988215cc62c41ffa87e07faa8fc3532a3d318e2ee8c62aa03248cb3e445f860e117a6a4c9231a91531ea26960a8d27234c3494a11921a54e2487cf19142110ae487842aa58f4b1c63054538056514a33ec67d17e53d3e2198f4ea977248cb58549391a65a32874c5bf21d1486e2f0921aa2cb24348b24d7f924635fa84cc90f21313eb64878faca123248c8484e158bc238524e8c92313a1508649195c2a20300ac8805235826a52ea808c14524693ba62c78ee8894f4abc2534911860e4042235c01908d51f863f089109ebb165c7ae5219828a5402902c58f2c3d355e4878d56804f17a401342b18b2a524a04ac2b10129286e17a8a1aa337248c8cd519d8b32531a8c2c58f24090bde17b919ca2d7165c8b54dcf8cca4862697c66528411cde015873699130bcc8c24633903e373a2c9c5911a5d0bde3198080828f322409a41458b22051a09ac2f5028901f609a807c825f04bc03e413b827601f2071c0e300f902e605c807c8283050403e40af815e01f2053c0a700f902ae055807c828f164c03e40a5814a01f20a2c2f700f902b6056807c813b027403e4017802e051200ac015028d585600a814481cf005407340e9802a03a2076c01501d944e61a99138ab870d4cb4044d598b22ea460284d5182d522614387c4a87344649ba53eda7624dd25c4cb8916f62dcc7d08b788e63175c2ea86b30d621cc22b6c667216605642b653b18c62408a578c8a9010e020c35b8af0a5cb02f433384950b7944de41b8e9ea17b30c461a88ff186d3e9e61a8c410cea309a504d5d514111f8647d8a7f289918c608f8797017644643f087d70dfa13347d386312d6a17d4a889707091e439485e95490cce42cc50592e90d424d5a85ec8a915de44dca294631823e56f4318485d98c24b1c62946319f4e047c266879701761f8c88c87e10fbe1f5c85e94390cce1814a8085b710b65c1c64f815f240e2abc35f863110b942f608f84cd0f2e02ec3ef87d7217a5aa4b8388fb0bb64fb480e86bf27624b9461853b1a76252229f6c11f217a5c1c2ed96a911f63e9c37e9271099a02ec3ef87d70f9a5164921934b2a4619d49f694b52acb53d460b53ed9492291c4b084ad2966191c90950bd823e133405d87df0fae42f42ed93ed289a5164921934b25f2548e5db94c190fe30d297cc67521d2258452494b525f2305aa5ac6750ae6457436a864716654fb685e85db023e133405d87df0fae0da46c5944b27da30f4a44cc2b1876303460e816d18854fb63eb87df0176047c26683691b16512c35f90bd0bb64ec6972933b986230dc6178c0b2cda306a972c87f177e2f145de8bb302da2ed285ec11f099a02ec3ef87d7217a0da49648d8b289621fc35f50bd8fbe42f4921d67f177142f63eb87df01765164a268fa72232339c247811f099a35ec85e8ae124862f34a658c0916fe2fdc5f183dd2121490e97791a52d7a0b745f280c916f2191cba04fa7823e13343cb80bb0fbe1f5c37e858d0b261644ade807d03ca1c8c24085a12e0e3c4c1b48fa7193e51649218c5317b6305c6208b8d184e15cc252875d0bd6032c9725243a8b221fc5db8bad17662ee45da8bb116ea191c2f597409f4f047c3cb86fd0b26164403e81e50e46168444a88fb1e260da4b8395bd0b1a133405d87df0fae1c3435f8631178a39ce739885c8c634d043189523152e258487492ef0bca53d235fcc5918c2314c61a8c17171a309c2cec5e502d913363cb822383c6530208fd11924861334333811f044616347d3411f899a4fb43eb87df0fc2446408f92432b86567405d87cd0dfa5aac35f859d18a6581ca448e0b2ac9167637e87d70fc2446405d811f2486133435f93ed0fbe570cace87e327621634a80933b0b394ec69a094b50c631a24a51459d802a1814333858d216616743189357276205642a986bca677490c17a86fd0fae1f8488c80bb023e133435f866727da1f7cae1959d0ce652d42ce92230d421a7438e90e526760c840e954b5ad564d04a368a971ba621fc5de900707e62ecaa36c8d72a3a51b235fc6050cce22c41798e771e4216342c9807d2bea1afc37880bf0aa2155c66b46bf84de0bcc458961502aa04c41cf86bf271e52d2b0ace1921d6156c92a55f582b6054490344cda7da1f5c3ef9119023e490c05d894d1ade13329f6c7d70fbe1f8488c811f2486570cace80bb0f9a0d7c6c295772d5616749f68c53186a581c60b95e993e2309a9f6d6ab27d916762c685f519ce1c5c44d44cd9f16167426655c391f6512c5578d6f2871567e00d8b88ab3b1f7c08f932a9bb72e746ed8c2ea48747dc92195778f2a182424a94c12d2616340249112a4871f5c3f0911923ee50e408f80bb0fbe1f3492154399292199c30281b1217d490eb55944b287231646308c53186a581c60b9243188150e6a2596ab27d64fb643f8bbf176e401c5d98bb9248719e4ae18d86a3ef1f7c08f87d723ee452c43f912aa3ef)) (q (ReplayFast.packedGroup 6 0xb445e38fc32d4e10ea341c4cf105e2f9c16c868310023b7c7d5972929762fa45348a731a4e389496e8bc72026176c06483651ad1404e40086831a4e4b745e3890b05b248f48098be3033601fc5bc4fab972a200434184cf05b21da4a5d870f14d22de469392dd178e01fc5f185dd24793b7e5f386830ae6133c48588d3105e0b643c58ebd2a922de40648be3033648f493946858d0a59d26e6c7690ae64434a808845100625f493e4beb8f1216546424a35828e55824dbc35300861bec6a28d4b1f563db2232c4bb29a10a6e454829a85b354dc5f589b7172a119416c8d8506be405c5f38ad117da513c5f08b79019215cc76f8dcd0bea3bc468b8d4317e623ec5f887fb238e28d45f24dcd9b9a2f8276fd53708ca0b6480b8bed06be2b446c28be717d635dcb158ede8adb1e5402a42d985b215b496ac93b2a550ab6132829728620ab4177456d88ca0b642b68bf3082f105ca03456d85b254dc2328605112a59ac5f28d6f17c23e2c5bc889917d633a45f68bdf121a1bf42ce8be32a22125c247871b21ca15b403493330642099409a81d299d31e3c67442d997be4be423295371d7e4b542c685f505b254a45f8892511423e2c9e28e6baa222a26247933285b32f7c4db8b951d7e2fb41688baf068e2fac97c8be10eca2f9c54484652a6e2fcc3fd8e6b29762fc44a68a7515c23e2c4b582d8a5ab2fb497c8be117ce2a2423289b7172a54dc5f58be3294e2fcc96a8e6b17e1529e2ee84a500562f94b438ad916f225847c58a49124a45743238bf0a667038c87252f988ca26dca9b80610c1212543ca80490a0213f42a9967921c31254afb858500aa1c9c03396f29b9b2f8c76f9687294d11965f589b7172a3afc5f68bc72a6e2ebc2328bf313a22f7cabb90e117ce2fac4db8b95178e3afc5f68baf08ca2fcc4e88bdf1b9a2de419a875f03fa2f8476f80c90ae617d4a88848121ca457e7f280c122c2284a870cbeb136e2e545e38ebf17da2ebc2328bf313a22f7c6e68b792a6e18144a48d6f17c25cc45f19511035643949748b5d25893736a9b944f21a62f9a4e8c7fb121a4382232cbaf08ca24949624465936e2e545e38beb1d7e07f4a9b915f13ee11945f18bed17be0b446b78be100562f945d788a91a362fc49998ae115720f6ca0388f317ce1fe432389d088cb457c30695371ade234c4db858d115256747ca949d098e17442ea8dcd0d6656e44138464a2bf54dc6b78be1136e2e545e38beb16f25cc45f185f51f52460275fccdf175d26de5d789b717c600a496249b7abce26dc5d7836d16f20da45ef8beb178e54dc3cb8cdf17da3afc5f38605193e2fcc7e1890d0ff656ca75fca89255e066c5f9802b17ca19d448c921b0c8e15cc5f88be1124a35ba66fc01d258926deaf395370f2e2fac5688be11d7e23ec6bb8be3136e24b44a3894517e63f0c4c48be6936f54dc3cb8d7717c63afc47d8ad117c22facaf38bc717da26dc5f3892f1292337c5f98b790ff63aa48af8a96936f1b045f68ebf11f654dc5688be12bce2f1c2df85dd136e00ac6c5892517ca56f497c49b78b7e2fb45f58bf31dbe2f7c4db92af16f13afe75f9536abcf54dc3cb970726aa5aa4ade86050bea2f8447d8b7917c65be4af38871026a123cb92c6310e3d579e3028be70bea2f8c5f58be10bb654dc31886fd0e3e1684b93887517e222bc96a8be517da5c5480b95e6ae2b191c70956f997ce54dcb5488fb2e0e176c1b18beb0056362cb75892517ca2fb4a5a96ed9c1e4c1ab75c92d246142d685a9356adcf24bc450809eadc303f407f80c1016a43942dc4e138cea384c983521591424852544c91b12462a22b6bc4812a215ac61b18278ad23507c5bc56299276228c04f4a8995122fc2a27d44f0f1e542e306929ea89f2fb41b58beb13ee2b4476f842f2a55471e3d093f3115e18c437e862d229f5844b444edf97e6242c5f086c117c64b542ee8bf102da4b345f249b786da542c76f8925136d3b7e5ef8bf3238e337c5f396b117ca2fac00e9691152e25840148be3260e59a45f04cdf97be2facb758bed19be2fcc8e387fb289e2fc49e3893b2c523aa489e8edf0f2e2a5c6e9914e99bf0db466f56cd8eba27c2b58d6b12a565ad6306918506da2294af8865b29fe421c8bb8c8d246e0f44102828d1dae094c0239096ad634b34a85cbf1289f56f4a274e6b884a493cb588be7127619947518605113222546b7809f10d616ccb4e8717092e23440af8e6b017e02142aa950aad632f945f58bed172a1d7c16887fb238e1094b488a991c86210ca5d85670f2a01843048495213d493e44188a5249e196c2c78cc32d4304d4b9350e1868e4382b48c67928d9293e55d802b2dce0a1c8ad8a4eaa07057c64652d78dbe5a726aec65b0b1e45cca7f93b50c0e40f46ae4a3f8cb6506c4a788c88c9f25f451f864ea59f529c5f94dcd8d621acc96b45ff86c217fc6e652159252105c7e586a511e9471e21291c7259e2434544c01d17d909d676d88a928d2557c63e42498ed60b4469f814d1a9225f493e8e78820716345ae921510ea040c05585f10cca16cc34a869d0d42004c4a98274820716345ae921510ea19942f885b300325894a62848908de12348b5921f043a38fc544932512761a743508105017a040c46787a9002601a41498213051e092290ac7050e0e539a4eac5f101a6) (ReplayFast.packedGroup 6 0x181444c821d264a16f40878a62a0d71bec3be8815232a26a411c945719e9418669980bea02724bc20b4ff1a8aa2dd41a08bac9e8b11bc7dd4f1f83e6392a776c60f0f3e327a76fc5fb219d3b563c58d909d7f1c0c1799271116245240a28b6504de5c0c92a801327de3a92705cdad10a3382c7bd41b78f06251c1af81b7080a3dc475f886d064e3c7c11088f701d221448e14ebfa4d246842b194ea9c0356e49564a7187da29c2679c6a11df5339629b924a913b17d41b2951088cf22742334cdf8d62492264ac60d077d2da61b78f8c86ff24b4456837f0aaa2da263acd9f01c60c94382874e83a3205c0e8874897db21b48e24abd926a2af25f4cdd713992f9e3318aa497cb130426196c497c3130409a44018802100c0094bdf8d4a23da00bc01702fa585200bc0a902fa005a04bc6cf0da2148c04b4b9591461b1a5bccf45064d2c16ac195b8900b1e0431a442d900a10b2574c68f07da236a55fc93b23a529f61b28ae892ff1e247008f8292970d8c01e464f941e3b6c20282c48ad702ec36193830e410b661af8cf28293156cb8e40d78c265caa064cbaf19be0b64a9b877d01922f9cad4952a81932fb406b856b00922e5416c95370efa193c5ef8b7902921b043268be1019222ae23089b7149515ae16c95370df61df43278bdf01ae2de40a4952b003a00a4ad48bed17c62f9c2b58bc70e234d5410a8d2106c6012c97a46c38e064162341c93b013d193e9a1952a8c9b1df4304849509fa140425c90e08c97181438840d7975e4b1430682d91d7a1c0c45195370efa3b5c3ef95632c221c7c32d918501ad15ae9578719259d030e06189fe8a730994a184487830603a21dacff7065d05260a492d507690fd6298967e876b0b640a486051a1254da0a4c1491d7e2fb2166c60d251905265f3864305b20fd45f98149059a192c3228bf117ca163c45287030a721f9c1da8bc7208a4f348358c750a2645dc823964e876b2f9c1fa8bf302920b343228be50c962fc47428539118657c45bc80bb259a2f7c452882f0c86121c9578b9517c60ed47f8453985b22f9c1fa8bf312160524166864b17e219145f288a50b1e1c0c43a92cd17be20bc3218cc3119e04d41d48baf178e3f0c2438b9505a2220455c8be903e61df483184ff89ce3292243cbf317ce0b643c58ebd2a925a420a4c64305b20524326864917e22f949668703262a32345d783d105225a2487d44398eee39e21fac2d917ce00ac5f2864717e2249432188a11192233495a933705890c363048f82859b10e45ef82cd17e224f453e42cd88722f7c5f3864305b2191c5f2858f061a0b34306836b0b6e1a0c2d9430d916a190c831942a859b2de45f3864717ca163c2b58b9508722f7c417864305b22afc5a28b0517c25ca406480430c9e2f1c1a082cd17c6521c27f87f90e060c348b880b5224645f4289851103e622aa186c2d917ce191c5f2858f0e06032445a882f0c8614e43be8486859b0d0402185731216190c5529223016a12047f28a13143a2864693899b0342292c07f80fb0d860fd446b88db10020c344a582cd0469193e5f3864717ca163c32182d906be193c2fa8aa524461a0e6b494848c9f2f9c3238be50b1e190c16c8703115e41648228c750a26354482386b68ad710e45ef82d90f160da48d8952a89ff19fc5158aaa890f234c16c87f90e061d143a3849b03e63bb221cc8d3105e2f9c16c842508722f843c48609112a25342438b79076a2e549aa9549283e2f1a1dacbe716f2066c212882f05b21e244858abf160a089c16880490cae2f8c2f0867f255e2f1c5d783b509fe159c36a868314921fe44b087031daa170227fc2d90cae2f8c5f3867f11a618243c48895129a13fc8d1849b0e06228c9e681450b82086c4b08747152e379a1dac2d10336242c5398a751c4a25ac36a8ac5214a0ed48b3448785b22bb419884251216234c75e8365172a2ebc5e38fc305a2121c327856b100225fc54c8e430d07210c420876b0f9a40845f4464f85b23af45ca82d1116a242c55f8b45160a193c21d84350d860ed464c8c7f03f23762327c9ff13f6278c6938d6d24ee07e43274487884a0b6469f89ff13c635b4a718c9503e603046728be2887310945f3890b05b215cc3419013090e3af421c90610d0a177476f8be300fe2f1cb53845ea0c30b64267882f2e5252ec381890b0ae62e5473c87cd10061fe455f8b45160a373463f8be919321df4725872104e63eae0e181ea8873133c5f3882f05b2121c75e97292026242c2b98b951cf21f34168860d0d0610944698643157e2d145828a4514a2349c4b58fab06ca3e2c6b4894d17d2228c6e688cf07da064c1d48438890f404c3418be7099e1094469882f05b22de402580c9090e1e2caa48be3255e2f1c1b1854b8f720b7a243c573099e242c4178abf168a2c145ca9729297639e402188031172294450e868509b237342a5848691730d4c02182d10336266c0d0896b01fe3db4562928505fe22e41e050138d062f9c2b9890b0c862afc5a28b0514d229cc53a8d271c4a25ac76f8685221a404c5bc819b0daa19cc33c867f17ca41845f1501385b218347d583651ad254da7d5c2d91d7a2e54306842511a62f9c3218bc71f860cec93b8baf086a2f948c683a9230a4c545f84edf899e10945f3890b11a60b6406486cb0bba3af45f18b9500fe)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2efc5e18bb927a224245e24465975a2dd40618bc101a60c545da89e9150a2ec4b538b9110f22eeca20858d07ee504c72485db275d0fde3ba876f0fd22efa18ac9e9150a279c4c28bb11722179c78888770ce61a245e18bc51cbe2efc3ba891f2825034e0618bc116ea2eb45d896a717222edc0158bc51212034c2f392af17720c544f48a8510f238c45dd90a317650c565d68b7500562f1476c8bb081a72ed40618bc117222eb45d896a7176e00ac5e28be70ff244ac5ba80d30bb61c0c4ac83151766400c2fc8bbf1b662ee218ac7f912122cf455b8afd00861de47248a8114f22a146a28a19192225ac6b68ee507ee09f40f9874f0936130426c84d705f6151428f8baf18fe29dca8f40d3976e2ed40618bc117222eb45d896a700562f145f387f922562dd40698315204a2eca18acbb1176e2ed4069882f00562f1448487791c9229e46488d27176200ac5e289090e522cf457e8ee507ee2022069c02b178a24245df8db30eea2ee423280d3176603046498e4881870dbc5c883150f362ed43e780c317891f3e5ba8bb115da2ecc4e78bbf05a21ddc2fa89cf177e06d45dc802b176e35a444c8bbb124a2f0c3e7864712d11e6e5d68bb116ea2bb45d9879b005606d44e78bb717722efcaff8675033626ce2b9921a8f372dd45d68bb115da2ecc2f280cb178a44ac957879b177233fc3028bb710ab35a487f479b91f624347c68bbe862b2e445d68bbd06de2ec4b538c9f062a18245dd889b11321e6c5df927b178a24944d94315975a2e445d896a706de327c5de81fd16ea2eccb988bb50bea5444872889b113203043d28855128a24b41028bb9178a44ac5db831524ed327e5de81fd16ea2b445d9876500865cc45da85f52a2235dc872878f01822efc330cdc522c226f2061c36f01862ef429a801d28562b443c78d772025030e1b78b75175a2ec4b5388d322562e4455b8afd0e522bb45d9893717724abc2f58bb50cc217d46b490a1159e2efc40090a50ae6030a49bc6051ad224dc44c4be796ea234c8958bb1175a24244d78bbd11b22a5c4f18d9d25ee32b40608bb519ee4f045d9466186de2dd4469912b17622e4464f8be7177e243446c8a99153a390c4b590a5177217ec6b4889917763ab449d8660993f2eb45d896a711a644ac5c88bbd193e2f0c00e8534993f2eb40fe89031b5d14d65d888d3177e243429a4be786de17d4850402f83ce1c0402580e7010a08ac3be8d690e420dbc14788bf041e00ba535c1e904991b863708937927650aa370c58d07ea17ec49b91150baa1a8453586e125d22f9a535c58d126e4454350869d002617ec218889907ea3b7c1b187a51422198c3338a4f0b72492c8204a4fa51a4ae48ce4a1187ea17ec91190b3251e1be49f3967e926f10c449b858d0bf6432a49bc5fb113210c41fa893708de16c4864912900ca4f9c29890fd08a62344a1549378bf616342d9866528551b862c685fb222a17543508417a5d22b0c24c85b887eb17ec20b893b07ea226201cc93b00710fd649d85fb16ba199408786f907ea488a20bc1072855087643e8bbb10fe312a083c58d003617ec0da96d3082e257459f889b112a49ac5578331043a1bec8b4916b0986418408386430db64b8c2e980db2b72004c58781e704321f34aa68e4b01921fe43708bb317622e445e1877714d5041e59f81b50bf6226c37d916b0b1a45a4261833124d62574b698aa5020e02f405c86a1222e004c58781e704321f34aa68e4b01921fe43708bb317622e445e2877714211b867e180c910fe31846028ba917b6117c7d0444982be0e72083c5fb0ba6041c35e421d8bf6226c1988b3f12ba06d410e44178bf65b4c026858d082e23ec49d8949111e112406e86e0925f0a241ce46e18efa06d402f887f0a6b2ec45de8bad2d4e450a224c6e10ba5105e3be85fb2da6163444c8fd90662105c2e985d524be1a7411584c70032112429a810f203d14d6751877d036a1be4332821c889302fc29a8067194d105e7ec85fb2da61df47518899020a105a20cc87f17b5105e0da85fb11320cc45ae821d955e017c43f8bbd22862eb20dac21d125e06d4751860511320dac64f87951a1233a4a2e9407115218c437e8a2f251210620dac1b5115224da0dac21d0c0a327c3ca892f1a1233a4a2e9407082e22a431886fd28d24a2435281b4843b22a410e44198d4a1064009421d88924b6c10e84490c0a24bc47a82bd1066490420cc0851e51087622492db1aa61124a0382bd0c0a24bc44c8eed043a517420b841906de1994add421da8ba24bc3028c9f0ea23bb47c184490ff20874064841710fa30145ed8c53175213cc6b2469f857a45e217ecc1705fa2e32224ca4f125e181444c8c9f29521a7c1b487a50892501a809cbad14c72ecc5ba96b917211a7e8a48a931762293c5d99013175a52a449790fb01921814b718b7514c619cc34f82fd17694526440821c94c723dca3481b4949f24bc30288991dda404ca15961f114239148ad8013080e0dbc64f8abb149e323402e81af02be298a87dc8ad1b1223c420886a49ce322848ad8e452b82004a10ed407043a101c3528d528893101c20480130d4a18142bc84491ce1087610e8a93803a50aa10ec605125e4c4c6258c9f11425b9c54986652e2e08741e894a9035e02f4b718a638df213bc2de421d8cca22844978a932dce) (ReplayFast.packedGroup 6 0x301c0cd86c3132a29248e380579886316ca4680569ac317d486344f1941617d45d58c19171e010c8e18c430bd6126c6b0848109e2315487287650182135c50e899b0d86301c863cd17127a4caa361c19b06a603f2278ca0b1ac211bc240849b0b1a17d45d58b8f2386471c09a8c190086310c2f58c5b0eee1b0c65484d7114628646308f4d149621f42788c4d06be35a26b0ca0b0b1a17d48e1922319ce33ec26081350d8632a44518c610ce221f429d8a77189933ee2fa951099c735a4737836e9417282c276932a941716342fa8ce314164d5c2ea818525d238ba505cce3175633ec5c78bdd0682306402191c31ac2282c911866d2af93dce2fa8e6f2a21282e24d858d0bea310c60c8b8f0bd6120429b84d7154a287450c80b51416266c52580fb01fe03040cd85d3180e19cc737923b18b5358624d858d0bea310c60c8b8f0bd6190c9118aa50902425c505846f016a135c50e899b01fe066c60387030596448c7b98f4c99c7105c6718643218e488a20bc58d0bea4d5c2ea8185082d338e5d58cfb171e2f741a0858d0bea306402191c3188617ac24d91d318b615cc26c8a13143a2864671899b1496358427884c1093216e405a80fb0182174c339923b9f9e23ec8ebcf7f2895474e00e957ca38f007499551c58ff2392a739cbc5189a1df47398d68a387502462691a3265546b605c85b6a34724ec68d519f890258028cac17f2c29463643f953aa1fb1f0c3e4855d0a2913be307866526fa2344435969d0b66057c27790fd021e1be28bec2f3116249c4790814516ca09bc9ba85151e1645c28bcc7f92a8a1d12428c8511085410e1cf904308420ae43a35171873e10342058012a2d318c4a155167928a475a8b0c8d3060e2ec45de8bb5176e44ac5c889032c6246ea8adc94914fd45266b791432d2625328a1cd6f15a225341b4911580921f3a873c795092a35dc088901ea1a3358c53950cb9ac6280a757c48114ed1aa645680c8828f1aa41b181471d5d428684a92749cfb39f4aaf961ea12b18249e58495028a070c67a4439945a390c21c8ebd175126ce6208c1717b63e9c5c68b33136541062ee94b49ac70d4c0218777033617ac2b989991392389407f8fe508c202d46b14a0d8eee1d143a3849b03e6283281ac3650a9d40966148f652435400e39181c31f753e4e2af8e7c9f070dac2a74ce58b1a17d45528ce50b713ca61ee9090941b13645068dc49e230864adc4ef7924a2252776c67512313b96a998d569dbf22cc0644e6da1a247026dbd59f186230f46db8c229cbf567c6188c3d18462efc6dbcbd72c924dba69ac60d148602e408b4cf7976e2dd45d6936f1b9232b2658c5e519fd327e9b78bda992717aca104be78e2616e256ac8af05e6498c56a4ae9ac0e314a56ac58f115e49c48228f7d0282322431f91210026425473645978bf6165c88a85d50d422b0a2e7c77d0b9d29de3be8f9289e313c460c49b1929634d24b4c9692b2a18ec31f855b002525a609f8cb092b321cc2d9491590124baa488d03d1f6d24262fa877d0f2a5442482ce251b61239643d8bb0917319d433f8ef6901322d455781b527e91f3e24a87950c12140427e855321c108a645982288f47178c4828e268f3712942f28f508bf3032c24d923b235917b67dd87230e3e070c4248e4a8a8b0bec56a451f891e1c92232cb931796466c5e443e790f62e9c5ec8c0318ae2fbc16883dd0f45026e03387f301350f9645983a6862b22b4a4842ab99a20c543008d090df6174c3598cdf11ce239472593e30432029c15543158c0233ac083427d8d7605ec08b877d0fd645ecae580b883c307845e18b9101862f040698bbd0ec62ec45d6931704fa2f1445083151bba297465b89e9150235945d7831d11f624a4ad69412862b2f0c3fc88a12762346c37e89270f862b047ea8ed7092a1e9a13ec27d176e07845e180d301862f045ba8bad17625a9c5c88be70a3e401c4ad8bb884fb07845e180d301862f045d68bb12d4e2e440158635178a2f9c80387f90fb24c5c76b86fd27290786061944681a7030c069944082070f6c76640d3862a034c0618bc116ea2ec45d68103176a179c0658d73175e07845e2912b121233fa0f0c8a703c22ee449490fb105220ac35295a5002507865da80cb0bce2ec45c889212e7246dc48c89850c862a0c98e94130eea2efa081c8b501a6030c5e08b75175a2ec4b538b91167a2adc57e8465177e0b443ba891f020607845dc95ad033636cca0983e707ca0f745408a83150a390c6a28e2512d62b1413e85450bda065c3398e228bdb0f047a985271cf1151625d8775255207cc8d5427d96ea2ec45dc819b177e2cf455b8bb321ce36c42938649117107864948a0e82072ec40618bc108ca2efc48f8b910eea0c540698b75175a5a9c59e8afd178a44ac5f3931b0a3e1fe4401880117721c0c45181030a8a2a0453c8a851a8a349c4b588db15d219cc03a89b10bda2ecc0218f6d04fa37140f081f30e1a1ea43a345ed897636dc8cf874e82072f042f78bb31c46040c67b4465862a034c0618bc116ea2eb45d896a7172211945e28be70a3e2eb43fc8bb9262e24fc645866b03e624445d745459c6221e45d990351775147e5d88909172217b493b8a971b3a504c43c83f7177511964938a0e862b034c0618bc116ea2ec45d68315176a119448f89151242)) (q (ReplayFast.packedGroup 6 0x1c24289935f2932194a2cdc6fd01764b3c02a44a79276225a17fc71f0e42125c0f281e9243201a202bd1c300ad01c602b8071189a166c17f80570ca24fd421ec1e503d24042038c0572c021944302870d212e22bc8bb96df2af9015e17f8c4300e2471c62d80571d7a1e2c93791871ce622545c7954917ba0da438688fb180e25340cd843d183215cc81294ff212e481202bd1c718b601c462182ff18aa129c6148057189a1e5c31886fd099a1c8438f8c1903ca07a4240848f092e22543ae814500d22a4447d920d143216dc52592c51d323d3202bc4a718aa471c62d807105fe089c38687532bf210f49a188a31832015c96d858f29fe425c31c863f22ee3c9c09c8cd72492050202bcc29094a316c62185730bba301c5988b6f186e3d9402b93071c6e064c0cd8a2d0ffe1ff481744a7a38e0bfcaa480290f2e55f2038cc4305fe176c306860915a62e3c60c80710f1634446038bc5136a0074aa78c6117ba0b742538bf30cfa4b6c2c797111efa26849f4867303e625ca4dacbc5188618345c78d11180e066c5058609183217d417f8c5b0ae626d4448836317ba409488389e7a0de3a124dac07105fe1ee43048c191886316c2b9860d171e34446038bc50692066c505878b00962b4c2fa85db2ade0b7c9bc894d17ba07cc45180cb204a0c4c4da89e71d8a289471291369a232f1403882ff06d21e2c8d8910680e32f14688860d05fe2f14038954f249e31844a6887d2d523132927c2ff0c1a2e3c5e280712a9e176c2fa8ad30c12306462a8c43180e066c02b924f2df53c9633995c51e49015e6218c371eca4c1c7078056a26f19cc02b407198aa2e3c5ee85db188617d43048ad3183244dc52289fb1a22301c505819b10fe25c46308bf30cfa007402b867300e23d92a03c51305f53d366218c371e9a4572688c87f1a2144de25291369c3711d4424846f1c354ff64578638a7eb1bf4b444c8196522b8c64053eb91521bf440787c2a4671e4c91953d1a41a16ea9e0c4972c694ebeb89955ea67f308c48b8c1ca657123c2d087369ee323cc7b8882529d5394612a81c91ca20e025f3c86f17cd4c8e1b48f12a6373fc45c9833716e54be65fc9017179d38b619b8e2ca0b31bf482c52f5922e23fc975cb6f036a2d5a96dc02b258a313432d95f8a58b00ac962865b18c14b1637e92db261207a496252db805622d496d52e985f60e9296dc2ff297d4b5682386b70c714b3e3bf8634a58b02ecb4452858b6e16e4b6d84988cbf197c9924987916256c4464465f8a161f9432f89869e6b02040b1815f1e6a144c05947efa8824c5c30386650b251a6e4598651027e1a6c3f7527d817216e293dc0190e1643f2926c8a50cb6233a91ed4bd2a7548ee148815f00d147de91b88ce8d731bf445796892706163c39b86b92217163c0158875038e029c84385b9129a081444a4737826a21d235cc5f50e6e3a1437e856d115e5a24b08851127061314306850b005644fc35c88df137721fc0f048df83ca07a4034883529e11ae637e88af2d125844288802b0d722cdc758882d0efa499c3a5823906dd1cde37e856d0c1a012c39b88af2d12584428585112706163c015894d1122223432d95e510ea2bcc46786730d7204d40e38b3b00c63ac40f587f906a207cc46f89bb249a310a46fc4331f86237c54e8daf12d6138a7a0c8a50102050431f95a112d12a9e4098eb104c23d0252bc8d7154e2362403d53f100e0fac52b448b8dfa1c84245871e954f2a9c88549af972e2f245ff8ff3135d431e9fe87c089272cdc043895289172b04249848b21f93f7e37e8ed70fbe2b0438f95530f913c1e3ca933e825f47ac09742ffa3860bfca0591c71d5f1bf43ca91490fbe01526fec49520bd02c6451866f1d320f2417982671e4245c405883a526ea1c2c05285b89a234d0c63042eb87f20baa642c8b105f621d25d5c7890b1a321217fc2ff178913c637d968a85ff2eac6888b8f069a306402191c3188613c461485dd2df621fc630801d26861f7c62d8c07291a37f40cd8a1d133606844b580ff1eda0bfc7d84dfd9a222e3c8e18c43183213c461485dd17563abc62d87770ae63cac6fe8fe49d5f1bf45d58c191a222e3c02191c3188613c461485dd27d21e3c10496791582120424b84d70eca315440691e5151537f67578c549a23471c8e18fdf17ba2f145d58335247613c46218c191852177462d87770ae648f48638c551e0e07f425288b11102313437e91f71bfa1c94b4484811eca3442939c48f1af537f65d58c0705a21ddc0ea8ac104621f0c4e087f914da37f2934c5910b6e16cc05e9249991a4c8a920c7030c1a196c2c791852be208a4a7f8c8d130e11c417d523da6864caa91dc8fb2476475e8eb948ca4770074b5990829417282c84151d3a00632927efd1c723863f7c60390350ea23e2c47d8c43183213c461485dd1756316c4a6857305a2228c8638c550f4a4ec4252924f0dfa30dc9839593145a1fe450c87c309a62b042408fd4a18f18348e98bc49fbf18348634d6191f635847ec8a0b803a5232278c4f1178a18048e193eb18c222046268fdf09ce59c45054f07980e03241d58f06a3a722047395123820a43926b0c8fb1fb2420a505c4e70efa1bf43ef88a3003a15a42c684f489e32eac60c8b8f0086470c62185eb0bea163450584f10baa4d5c06086731ac2) (ReplayFast.packedGroup 6 0x1e2c40f920f0e063b543a2849b0e8e1ee4107806f005601b49908bc917a22f34323819b0bc21b4452489611dd501b6253878b0e06207c3dc920f0e8e083c03781f30e8a126c0da806d17f62fdc0498bb080db129c0da833d096201b43c587b9103e1c0c3a3820f00de06d460e84a701961d1424d81f31e3a171a258c4a70f16207c38187470f72083c03786471dda4d02253c78b103e1c0c0488467a5de2e32049c675011d02463a28f931cf9023e2f08972811b310461a8c0517b62e3438c8c2680df1c0c40f874519be4e041858ecc80db1e2c2ed8ef7248501ae66f93da80a70bccab0405197f63b0461e401f809e007c0188c9a809f2cf47628aa916ce12c459c809116a64b3432d89e7009e2cd4af8860d2d6a4c94461908724d24d6c05c404f894e2d3c5548b6701222d4c4f3893b16ae30649668b472d5e00745b1846700d601b4028806f009e014c0478e0709622ce42f092af1f022d04525808d26aa1d745a54091894e2d3c233806b00da0144037804f00a6023c7038aa916ce12c459c8093166a02445b781b5124a2d5c50a85e116965bb4621409181262cd45548b67003a2d8c2538b4f08ce01ac036805100de013c029808f1c0e12c459c859d0d1202445a587530c124d545ad8b412646032c5a38f631679024e5548b67003a2d8c2588b3906da18340498b6f20fe0242049caa916ce18342588b39124a44ea048c4a7169e119c035806d00a201bc0278053011e381c04880932589129e5548b6709622ce461b802916d5119e5548b6708ce2dac00e8b631e9a2d1c2538b6f121613ba253cb3d09622ce45548b6708ce2dac00e8b631e9a2d1c1b4806b00da0144037804f00a6362c924446795522d9c2588b391efa4bd45a38b6306d21e742338b57120258ac5b7446795522d9c25884671671023e5548b6709622ce404784a71d0a2dac233cf7d25ea2d1c5b1915b08cd3a1604788fb205e2aa45b384b1167200746768b63121a2d1a253c08f205e234c2588b3915522d9c3c58b57141624041b491b116d50c461998310811f3a142588b3915522d9c3c5801d011e129c8d88b4716ae40bc46984b116722aa45b3878b1d7a55245768b35169e012c957854b1681023e81784b116722aa45b38091011e0cc41b6836906c62cd45a38b4107d210ec4ff89e31db200a45a7502f89622ce45548b670f16023c0498b6f036a2d5c8178c3716d6249490e8897166a0d8c5a08431169e306490d502f95522d9c0da8b5709622ce4817920f168d40be5548b671e9a246c81751818fd234a485750dd8be612540f18ce68e0f1c1c93e50d98cc643622b7c86f0add42c6303938a9eab078c9e54eaf83c640226ffd32524b1315603e806898872d5c33a8f80983319d433f96ae811b390c50c808c96bf3a64466408da1621fe42588b39011a024c3fd8b5f042a1c0c3a78d9109361e3426c8b4a968b04d4244895889ff0bcc8cb44b189623062277c02d16ad12c661b8b6b09622d5c0168c3716d612c45ab893b09fe18140048b5300d601b4028806f009e014c703801d16c606d45b787fb0cca13bc3af809101262d1c7a6885118aa2d3c5ad83f5244628448c080e521c912c62778b4b186e2dac00e8b6300d601b4028806f009e014c27f8e0709622d4cb5792cd0b1e196c3fd890b18aa2d1caf18b5b168a25dc37e865e89632cf46218b35069a12c2621c6c1044e13bc0268b4b00d601b4028806f009e014c27f8e07186e2dac00e8b630ebe310c2ee8b4f085e2d1c6888b4113a222047aa8b6f16b626f4450892519220c746b28b449a2316343068fc71bfe05ec5214c4389de2d2c035806d00a201bc027805309fe381c61b8b6b003a2d8c3af8c43169e5724ac54c438c1a13bc5a5806b00da0144037804f00a613fc7038c3716d600745b1875f011a024c2c6842f168e3d3462190dd09b2120424d901f0baa37b40828b41113227444928b6e9887023c0498a1d143206845258f550daa2d0459fc6731f8d12c62778b4b00d601b4028806f009e014c27f8e07186e2dac00e8b630ebe02340478b350bd65a1c5a785f52a22493c8728a1d018212c2277cc3716d613bc5b7892500de01b40358053009e01446b78d1089df13bc61b8b6b003a234c62a8eaf16b513be3078c3716d624ec6218b4f11322cfc016973b256a13ba621c1b516de30dc5b5893b09fe00245a9806b00da0144037804f00a6381c00e8b630ff61d7c048809310a2243462152c58ff62142927d0dd2dae562a7aac06b00da0144037804f00a613fc7038091011a0cd47aa524991025b3a89bc9471f19442e24485b2a20f13042cb502f96d600745b150258efe0c34850884920413df648d890325d53d36486892325d53d16850881f1d5d3bbe77780169d8b21fc5b544ff89fe3a165b58c3790fe2cf2545c7d720be208e381880d1d621f1429592c1151513fe61b8c5516b62d5427f8b47127a306227fc425044e30dc62a8b5b1832137e3ef8ed711461c0c00e91a31fbe2b0426f8c972215137e3ef8ed711461c0c7ef8ac10f86325c41184df03863d6c040905889bf1c0c3ef871f0e96137c27f4c3780a2014c035806d00de013c61b8d11ad9e31564408b3c989b1c0c260874f0ba24e442ea4c43805a2d1a61bc77d18332aa45b34ad38e064e32554c87b167926d67a28aa88cfb30d45378c268ca7))) (q (q (ReplayFast.packedGroup 6 0x37141a38afc83bb03f458880fb0bca2bd427b8b210bba2c648698b090bb60774598803519222bf49558b0106ca4f1c6b48b0a81f703f458881dd16622cf426784f7164200cc01b80fb15ea3af457c8777067a2c6433f90791f090cf659e84f7164203ec57a8ebd15f21ddc3068035006200cc8698b09067a1df46b4926b06621984580433d96162cf40ee8b3101f62bd48698b09121a183407e8b1100664f1c49d803900123f0c67f8b1481f7077459884cf01fa2c4427b8b21006200cc01b80ef067a1a2433f8b1516325804b2c8605090202d41df84d7143a266c07d833110a90efe3a895a913910cf657e803701fa2c4401985c9145a351459e84f7164200d4018897316020cf458c8d850c0a2c24937834915f21ddc6e2433d806e03f458881dd166200cc2e48961152e28b450c8b3d099e13dc590890b1f0a1da43bb8b1d15f2379c69041dd967a133c07e8b1109ee2c840188033006e00ac0da8b1516321c642ee85c3145a28c450c899b1f0a1da43bb8b1d15f256f49078afd15ea2c241a48fc881fb0cf458481dd15ea259457c835309ee2c8407e8ff5161a2ca458e8771006a00c42fa858d077e2c943708dc51632358c4e2496589ee2c8407e878b08610cf627b8b2101fa33b457c80fd15fa0cf4580835f1af10cf659484f7164203f47fa8b0d163a1dc40ee8af5069a42dc4de8c91006a00cc18941dd89ee2c8407e8ff5161a2ca458e8035006200cc03f860116022bf419e8af9066a077219ec78b2c4d07763b881dd1b1d03f65948b1d09ee2c8401a803100662cb400e893d164a2c244b28b150e062fac586876901fa01fcae68b0115f20cec33040fd965a00745928b29163a13dc5908965162a1c0c5f58b0d0ed2165449e8b09168e2c64018803315ea17ac0cd8f85143a266c36180fd15f20cf44d88b0092cb2cb449e8b09124a2cc400e8b47163223ec27b8b21006619e44b28b0d0f12377c57e8f6316024d6432b4965965a24f45848925166200745928b4716322ca458e84f7164200d4018876912ca2bd403f95cd16022be419d9277198e37124b2cb2d124a2cc45a38b190cf224f4584801d164a2ca458e870f12c92c2e5858b1c968f24ec596cb2d165221f458e4b2989ee2c843be84e71391297645488f311e24a2466f473595821f1227bcaa90e6a13dc5888035006200cc2188d790ea20cc4a1f8a5d034227a41898b0106be0d8c5848afd15f2371485b878f16492aa65548b2894370d8450d473595fa1cd443d8b2892cb00a457c475b8abe4edc263473595fa1cd45988755924a166a39acafd0b362bf439a8af9006a00c401b801d127a2c9458487fb0ebe0d1c39987539992371239acafd09ee2c44014859b90fe2cb227bc73516621d5427b8925139113de3aa8735166213dc2cd8b1d0ea61d5c5a3459b8b362c5401980370eaa1c642e58a3113d21cd459884f712ca1d6c57c875f0eca2d1e592935116191d6e44b83312d5238223aacb29168e13dc3aa8b1d0ec62be43b08b0d0eb62c9439a8b3112ca249c45087e911922d0680681e91d311cd627b873516521d6c3b08755164a2c3458e86fd0fae390239ac59b162a00cc01b86890b9628b465b8735167b2c9400e89c996822cb227bc59b162a00d4019803709ee2ca438c8e5d0b951c66344867500ae06d458c45e7a0f64c3227bd6730bc6179c5868af50e32176c4b2870d092a13dc2ab92ca8b3727245948b3d1632177cb3989c9165221e458e87610b362c325a3c87716592cf64e48b29167a2cb45a38b4b161a178cb394b4b93922ca48518718968f1d6c3aa8b2529ee2c7259ec9c910ee2ca24e4c02b1662259401a8031006e163c59e86052c0219442408d23164a1fec5a38af516961ccc52d89c9169e2cb443e8b1d20122c342f284d6969f181449d800896971d4c3ae8b1d20122c325a3c965006a40d47cf8afd16022c241999164968321fc57e4b3d80562cc44b28b190cfe2cf45168961196e292454b8735164a00745968b4112022bd42f08b4716025c64584906d03360324368864315a92d1e01a803712e62bf25a0c60d206a2c0494f898d16111cd601a80370e692cf60158b3116322ce633f8033006e172a585c87d165925964b28b0b15f92cd648588d692cb2aa45948751006a00dc3c78795164a2ce458c896516692ce65548b290f1e2c943a88035006600dc0da91c30ff61ccc52d89852cd62c5434485ca966b2c342ee8f849617220458e4aa990f62bf238cc8791639155e38086ff24f913de43785bf0e52176c58e91130e3e1c8c0a28729163a079402484f7023e2ca227bc5db0bbe2c64972911882571dfc37d84bb02561d2c27b8cf50386155c2cc91248b8f5ce45dc44ef8ea21c7c63244b184de099c09d81310a1201a2253c083010a45c4210437f986200746194311a5822c2a081c0c902062a5c4f1887f258509d66a38c268207321c99088d680df2884282406d80de3af4036409181de567c6138c051f4e305ca9c84390b8101be3c58703103e024476a920f036a23eca2682751f1a0dfc11e406d8f161c0c40f80910f723b543a3820f00de07cc3a2849b036a00ac253806d184e310461a8bdb01262f0a036c4a7036a1e2c40f920f0e063b543a2849b0e8e07cc3dc820f00de00ac0368bf91856306c8ac8bcf176e066c04783110ce6040a036c4a7036a) (ReplayFast.packedGroup 6 0x19d498b887b0a062dac5b78d8d2a362f1445388d718871fe437e87c096df1fd428d88050c922dac4908a97262e21ec2818bbf16de2ecc8108bbd261a2f1461bc8a11833125437e8d7d050515262a485471c6d2dbe54b88050cea4c5c43d850316de152495b8e61178a18cc5de4b6f9492009c0c98773156e29b428189bd0ff21bf471e4b6b8fbe4c5a3fac9211492201433a931710f6140c36886cf033614642a087f516e91ffe24b87f30a791fd64908a490cea1b3c2b38a370c4a048443d87f50ffe1f7c74c8425152e29245b58bc52a32229c99284972d492dae74c8425114236345df911b1766125430596a50b7a2d9e0af83d08fff109454b829507920a1ca8c8bc511421bf43e447f590f6292449086d103162adc3678567033258f454b8b6704e61fd446889791bee2f146ca8bbf22362ecc24a90210c1655ac5de8c71028a1ffc93e8e3709362d425b3ce9916c6340403484970a792d8e05e8164939724746fd85e913952d6e46987f92c0a335c6228703028a39da5abc19313592d4e0cd835723163922497c70b0f91201643d8503253a24bc40293170b1e196c452863f024218e4339904711922d4c24b853d22e653fc9da8555207a17dc35b4b5380562f1432d88a5119223ec92683a928364c945d89519175e0f8c744492f90f62edc05d9316900b21ec5db469b8ca243d230bc6fb2d1116b63cc8b4100f7078c03d43fd87fa163c45996d50a261c24823930904ce526414a91448217042c08285b887fb0b6c09f83fd28f23a9a1fec2fb0b1e22cc0c381852ada185c82342db827e163c45983fd05b616b417d9105261253c482381850c2f22cc09f83a1220a142c70c8f3500d116b64599015192e559c66143fd8b1e22cc1fe93091e76411a1fec58f24e6163c4598099027e0ff488288712db21e5c2708725052a24ba1fec02b027e061c7538feb0efa1e3ca6f957285b722cc09f818729e216b45a98feb0c6a163c0c388b3027e53c42d68b531fd620142dc840d07fa3a9c0c181790d360b6c7468f4b0c2d2d4e459813f030e53c40c1858f0b6a123c80a82fb161e02ca30bc5ab1d1a185a16dc8b305b64f8c26082fa8b5b04fc20683fd030e3a9c45994f10b5a16c47f586350efe2d4c402804d06e257725a9c58f027e3a9c32e928d1af52c06195832903e62c021bcc26f2b350a7e1bc829f0dfa197e040865e853f2fbc992829f11864d6a5a7c8b30102050431f4b4b916600aca208b470b1e196c14f93f907964c941e49117092e1b7c3039514968f4934a20412f90da21ac0974b3d90da21acb408ff6967330fc61293fb0cea00ac619434386862e9c7818bd892d322cc2c789689663032c5fd8c0d07d232c2596cbfd255e30e24fac7fb13ea3f3a44fc8fb28961e3c44f406f88da151c02d806e965330bc0398c0a8e9b1d346044b25817a4eb2589d2bb17650ede1db8b1296030f6c5804b21976a2eccb988b7491ab089c8fa80572d56235457ec2272d5651243fd8afc963b48f40644b19988e00746254b1593c632aa588cc4517fa2e844e88bba8f372e6c74b8b9116e62e6477c8dc90f352c361d280c896170a1c87e4b098a6a21fc02f4af9982230846178b87019617944af48d580ae42f47fd8af903fa015cb2588ff0d12567c60994010bca3fbc46a8a32960352bc3974afd83fa4d3257ccba511fe2ea2027c04f1901025e0278f6e806300c4027809695eb00c40278dcc8493013c0188248955300c49bd41d9809e00c40ec49ab8062013c4d5480b809e00c440542078062013c10349c98062352239cc04f00621ce2101c04f040526f6018804f2a0107fe02781fe85a7013c16949b1809e4f3a41dc031107526b6018804f22190b5e01882d682df013c0b745758062013c2ba49818062013c7c343c1809e0f024bfc031135925f60188f52800f00c400349578062255a4bcc031009e31fa4b9c031009e26024b2c04f006225f2012c031009e009203ac031009e01d24aac04f12f1016e027805a91a3013c64c48b9809e255242ac04f1cc920660278cba8f1b013c6414771a55e2dd23aacbfb11722fda38cc719152d1d365fa92af16f91c666e989610f3655745c24661928e54f48e7836905ce204c30488188b931d941f945c390fe2e422cdcba917b6314c60b94750eca1d3227bc8b116ca14b493d44878656121c19344d7a5c642ca1dfc1812c890cf65e88bc91246246c5eb801d17b50c26a17832685cb1f2c2ad852e83bb1e3438193a08233069c06d811881fb158c3e540fb802e175201bd1c1061246ea01ad63511a20b9474c40338ee6361a018caa9006220dc07e8b11006600dc01a8b3100562c5438c85ca806b077458c8031106e03f459c8b10806313dc59080fb161a1e240188b090c9600c458484f7164203ec586803512620c3201acafd00622c2407e8b1116322cc433f84f7164203ec5868789006a00dc1868b2b0c123e0c49e897f15ea023c580403181f62c3407e8b1109ee2c8401a803300622c040ee8b1915fa0ccc18989e3152e0c343aa898d1661077627b8b2101f62c343c4860f2e562722018c99109ee2c8407d8b0d0f1203f4588803100664d5481a8af915ea2bf40ee8b190bc21b0a0eec0fb161a13dc5908abf0b3503ee07e8b1109ee2c8401a8031167a03ec2ee85e516322bd486983bf1d7a2c2457c81dd137a)) (q (ReplayFast.packedGroup 6 0xf40368c5c86a356f45c685db0c1218142fa8c270eb631643f0835117b6214c015920f1365214e61380cb066e1bec630940f1b7a28c44b089e9152e0c4c46b81f323890d4630295bd0c1217d43ad87e10e7e0514613804b0bb61bec1b18ed51dfe08544b690f10ff2158473b932b06a207a4200901d1dd2476c630965118691d6e02586fb1d8208f489f8da91daa214c918423d8df6273c496881520d645d42a9823c8e7f083caa844638df61d445d4875b0bb6182430285f50c1a305c65287772006316424b848f0b5e168444289a91b962054a0782e90436070c39f913f0266336c424884d034a118a174cdcb0df644c4a3381350076405cb40832901ee224417448859752182460b860d171a010c2fa8c270c0a31042ed849b098a021c442821f026a405c6028ffd11f622444968c61281e1704518896113362a5c6ba86c2910b070c104475b97861bec3a88d091ad223ec3ad8ce91cde39ec3f5902518823014630804d0bda123c3fa880d22ea1d1c0f98f910fda2214034821b17b60dbc955918513c6499461a488598c230146748c41178605142db81eb1e924c240ab815d2baa20645ed836f1ec603048bd4819826a0c8405947ed80c61fb41458cda8feb34242f6848f204a305c3f58e7b1cde33a447d8d6917522f0c37d85a90ede3f8c3f788170fea32941858805038e2c3ca02806917da02f41b74805a9ce02e4053832f19c51fd63fc80b518c231040e1874329ce02e42ea8b8d1666503c2f58adf1cea235a3f7cfe30df645d43a381c303d6539c053828b10ea1fb474d91d11b411dbe68486fb01ee212405e920d0e8e086c67145ed8df617b23adcba90df61d4462c8777182e12547468723158217242efc5bd2796163c61a90a10ff221cc43586fb1756309c02a8c591a1223ec5e1870d2232207c7398f4502be054c7bd864b074a2a74602949529e62fc22e4d2e31e8900f6441803d288115f660b8c410bd218646138fa729664f7c40a849b22e9105620a8b268007305c61394750b92000c825453d8e4a422c39343f78dfa22a49dd403d90f6140c98b803d07ee12545dc8d2d10d6078c14143f7807a4c5c43d8bb90cca25dc43d85df17660fdc98b87df114621ec01e8bb926722f145ba8665262e20144418503156247c44648bb1177e53541ab8773111629ec53c89ed1a4e14f49928baf0afa546229ec4970a7a1ba42f7c49700ce019488b85bd257205122bec6210af9177e43d803d1772199498b88830c0e1fbc2ef886b028a4cb455885ef0eb64ce48f894d5100a21ec01e8bb926722f14344850319322d94749475b9a021fcc3f488c3035e42fa2f7c66512ed177e43d803d1772199498b897710f600f45dc8665262e181c2d990b10e2e125c77e80bd00d21c4c28196c88afb0ea4694917f07050fde98b85db10f62ecc2f1932d0bde2dd45da8889110a5c9c43d803d17724c5c33285b71a5e2f142d990b10e2e125c2c9880510da0bec09a88cf156254845d683a9193244ac31090191aa900f698b887b0a061b0401e85df0bd22ecc079d32d0bb621ec24a90090b723a64ab595ad176a15f405c403da62e21ec28180f3176a0fdc01e908f118222f460c457d89662d4201ec87b01e6140c4029317176a4cb45b5803d0cf22f14115c8a10dfa53943e087c90c665c9c4128b3b039e25dc74c82851faa123c11585ab0156175201ec87b0a06201498b80f317662dac1fb88fb176a1bf445194e50f821f243fc857d177e249c4a0803d101a2f145de88d70ec229322bec87b11461bf45d988fb156e21e443b87730d32235c5e28c6515de2cec4bb86430afa272a34cc5730ee62a6454d8e431c4a20f413d8dfb1f7e1f54324805b14c100f643d8bb111060cc41ab83d71ed200f45ba80dd1bda1e4c2fb8fc724be157c115871e8afb3da45d8888306620d5c1eb803d16ea03746f6875b1f8d0fde68d9316870b48dc392416b93b6205c888801281e7140c98b88050cea0e144b085c109362d4423685470b8a36746e9887b156e2dac6408bc5120e0fdc5df8699084a1fd437d90210ede2ecc28d86490ee6222c2be85730ee6241c46b8a991536390c712827b004e05ac07980968feb21ec55b80c1177a31c4803888b0e5e0cc40f98819175a04d4195476f8cea1bec8108bb322ba291469388d70afb1fe471e43f7972a21ec98b88050cea0e144b08d9d16d632045e289070a06170424d8b510afa25dc74c876f177a4aec5d9879116822e441fb94128edf21ec7f187f503d21dbc5c8457d90f62f1448388050cea4c5c2818c831932125c29e87eb0afa2c4c5de4c99875221ec5d88bc5262e201430c9325175e546c1f18a9513da0e0412a86fd114643f2641c8c51a35320643d8c650d322efc6ca8d8d1d320a447f18bbd25762ecc63fc79120193196450892b1a2a232c5b7c66d1a511a6648e85c1093621ec34c90210fea27be3b98bb28d3321ec5d8891d105e170424d8bbd18e24aeca099305176612543cc869916e91fd64419413111625b41eb4385a62e1f7c2819317100a19d454b87f511ca29244f7887b16de0ea41e38d29175e125c336853d1a2a159c5e2890723be235c30f87f92b6a0e125b7d317100a2a5c3fa88e5149221ec5ca8bbf16de24745d99021177a4c348ab8bc496df21ec5df891d206645723fac8050fea190c4908425152e) (ReplayFast.packedGroup 6 0x2e843af8c4511362eecad48c3915ae01245c2920506de195c6168f792ea23b942f080c9114e2d6c7bd8a9b153a38944b5883a8db31d44ad48545187222d458c80292ea215d4607875d0ae6311475e873f170a012c4328bd32dfe30e45fe8b2d1246066c02b921b00563de22bad5a90c125ab4b348a151dee2f4c5c2893d165a015a2a2c7512b5200744408bbf17721da43b58bb317221824b56966900523bdc9648bad16ea5d4402b92af1761150661f86730cf22b1c6d38c3289a313443b58afa89a32e943ac8c4e81e303c4a15412b940e25e2078c0f10256511a211c1450b1a086c2b743bd89822d4216ac73f028904ae28180f102562104ade887f0ea22ec45ba84230a1a2ee448d819b00ea176c30485f517662ed4b9c83bb175a5bac8e382d50da21b54321864709a22edc2e08961152e2b54a8c43bb92364abc48c8bc50c8e00ac5db42d5949229144b08d2725762aac5de87f91a410a8643f9739176a56f45ba8bb1123622dc570891914d62eb49538bb680eb56f443f8b75176214345dc819b123620bc55b822711365c1c73d8331175a44ac8e392af176a01d44f192f701823374339898b15362a74712896b087610dc77183bb077a22dc0cd8f390da214642a085eb11a215d203ac91b13fe2a5c21d843714e223642a682a1077601d44e982d48a1b18146744423825656f4078887f16ea140c4208bb10ea224545df8423036a181402b9707175a44ac2308bb50b1a151433392e30db207a42e98e3f21ae2acc2dc8bb3005e123c3ae80ab177a14349f145458b1a18145df95bd0ea2402421e8aa500962ecc3ae8bbd0df6395c2a29217042649122a2c5d32182435a230c5031db2278c54b898b237619cc5db858f0ca24ff2211c9152b7a21fc5ba8bb10ea22ee45308bc500562edc3238423176a1784535442390fe1d445308bc5177e56f42fa8d772e0e108c5d98495211a43744448906884717d42c6887f177200ac5db864716ea2ec43a8875d08c22ef452886fb1cae25ac892842309821512535d5bd16ea066c5da97391dda1b445d68a4926aa25845d993070b82597c5de4a61977256f45ba8bb111a64ef44a68bb52d524abc5d64841ab7a21fc3a883691d82456c9918ad11aee362c3f085db00ae2ecc5df8b750eba2ef437d82e310332eb41adcbb9176a2efcb9c85731b7a25845248a97144e2aac5db87f901764bfa171c6fb06d235dc5da8d8b00ae56f4568804b2646176c6d48eff042a34841ad8fb905c24cac77491db0ff259445db412b81e221fc3a8812b0bb6182430285f50c1a0b8c4a282e9ae322e445dc8bb516ea2eb47f890132e72032c6de8bbd14621bec65289e91d950b8e095860501e221fc1718bb112362ee2171c12b0c1203c443f82e300ae25142fa860910fe1d444968b9117661d945de86fb194a20548019175091e3ff2171c12b01e221fc1718bb110fe176c30486050bea18345c8875117722ecc5da8b7503c25ce43b2819b28762ef406486fb194a0bcc114900304362edc24785af0b420ba4323849b0da2383c53747ed98121d9461042e38c121fb2095c0f110fe1d4444a889b11f60b8c0da864b19d2015c40c849521462e445df8bb1176e1d7c1688bbd204204ac8508e8d0f9a2ed43fc85c91ef616f454c8e431082159c280899b8222012240cc2e319d203c43f6c87f12890b8e078887f0a060b8c4a2850301e20b8c43f87511cf6471c44a89471336123c24b889b06622e445dc8bb317621d945de86fb136620348ba87471f2207cc3f68069103205142c7821b176e29345d6481983e60cc42db865d02ae2edc5268bad04362062526d2771bae35b24d9c6fb112a251c5d88bb317722e4473d91c7091e125c44d833111f61dbc2d48fe30fde1fe440b89b30386079c0e38ca500d2501418580bd17da338a4d9c0b50172539c5ba819b0bd6010c07f89911a4e235c33985d32e71266e3a88895128a2e445d985ed0eca2ef24a2cb9117661ddc5df42e38ea2226c43f849505c62ef4812864d8c9a3a3402485c9022216f2171c87f0ea22ee45c8849511360cc4394875f177e0b0c73d8bc5083a0b8c2c6911322c24d645d6441d90fe39ec5e282c317622e4424a858f20124b2c2dc8ce7261221a443886ff0e02029407b8641017240343398b7515820a44a1d8b0c81e31d4401e8c5d01e2314ca15841d128a2ea43b2875f182e37f462c42e3892a40249658ce70e0203dc33882e3201925163a88c53285656f4b83932301c231643ae84cd182d241e8a1802b0ce1222624a853b0a66091480640e1912a2514070441d807a31740788c532856182430285f50c1a305c6139475171a1d943ae8ba918b23b046028bc30692118c5ed913f083a24b41ed83dd1c1a0322231cec1184e31041b196eb18c2420c4c483db292a4a6417982cb828a3932078d42b007a31743a885031786118cade835124de4c8c0088ce901c339ec07040118a0600f462e8bc306a23d5460b932324de2f6c68488fb2b7a2e3437d888918c225348a582ff01e2309c06585e519fe004461a40f18df600f462e850317860d449918d092b7a23ec6b4833118b222244a6926f229631845ed8b8d044e1c3439495250b1a45ac6aa8c35144627b416580f08c430a3c53540f1980a2f0c01e8c5d17e2117c5b683ab070225c43108f631bb203c40df83049113)))) (q (q (q (ReplayFast.packedGroup 6 0x133c7cc4575803a006c02b814511022ec48958b9111b60b4454e896b05ee10d459285bc895f225449e8ef700ae16340a295a91d7a1cfcba8857511022ee41c3c7711761068e057858d028a21bc1f3850303460e1c2b781c90f910e1e2d288cf0752225449e88fb1dee015c2c6858f10de12448bc932514ae03247e18e3b1529068e2d28895127a3bdc2c8814510e621bc89488c3070e5a640d1438784de410a0d1c14510e63d1c44a893d11360dbc00e858d2ea233f446187cd066223ecad48ef714b2015c2c7859110de03247e18f2f152e2a5454c89e313da390c64689eb010a068c5b18121070e09540e9852f03e61fe41878ead134a2f221f3c503156612bc24a83e70b1a262e16a8fde87cf1bec2578495091e0dd424b80af10ea0f9c306898b29f22bca4c5c4952b7a013430688951f06123c37d95a90cde3a642d888c1161e02ac8998d35255a0214a2b43e78df612bc24a848f06ea02bc1f3866f1d3216ac680889511361c8449e81e906dd0f9e25784970df602bc57983e7127a32721f3c6fb095e12542478375015e0f9c014891586de35da1f3c5030df612bc24a848f1cce21d47cc81cb0fbe125c579806325b102be01e944128f61bec7cb803d28f61beca208495092e123c1ba80af0b623a0a1bac423279902be01e947b092e1beca20837515e6125460a80af18062f040398bd918de245443981450b1e16342d0856f05aa30cc61281f3043207240e18ba720ae1c8462b87cd2e420b4462f83e7264a46d46ff89e523c630fa1f3c3e711f60e3451786a52321245601e8bd906ea51ec24a8c15091e02bc60186fb1782510403988751cce16dc5f783dd122a072c0e387472dde1d2c7cc90570e421fe4a9685f718ae1f3461f838d1716361c72c9052922b00f4a3d8e6728823b5c01e947b092e1beca208af300c6140c38e92d886eb00f4a3d8495182a123c24b8481015e300c37d8bc1288201cc3378e990cca16942d58d01187e21d473393cd0e42271c5878bef17b207a447d80ab07ba2e9c1b89133009a046c24d8b8b1e36414c8a0904a815f00f4a3d86fb2882140c55880af0b1a5a349f183bd279a245424b8d2912ee196c3378e990b6216ac6808721161e31940f4828b015601342e993af06ea5c4c7da437586ea117248ac71f2db21c8c6808e99038e4f42057c03d28f61beca2080af1316123c48a93cc931700f4a20947b095f1bec7cb40afa8f61bec5e0944117b202bc2578495092e123c2d485b11f322bcca11920c895f2ac459c86c70e3e5b646808e99017a0f3c25788cc815f2f64a20947b15622ce436386fb178202bc0a289150e3e5b643918d011d3207940e183cf0b7a3294466860b095f23ec49584ae922b125c2d287279a5225da057cbd928f61bec5e0944110ea1c9c05781cb038e36e47cc4727891e589438f85bb11820c72057c6fb10ea0bec0578bef122a16ec24b8d29122a1c9c4678d01035a059248acab1187e1b1c62b86fb0c8619b43378d012042271c6328c1511f6317c2b988dd87e22672393cab11672309437d8b8b16360cdc0658dbd146227a4189974f03e6317c7cc892b092a3a345af44af984a317c5c580cb1c5a2fbc3ef93f881e32a5cb31407381e212bc3ef80728c3717dc035407381e212bc68d84af0dfa186c0788073117a12bc3a885030db35844390461b895e03c40398e99117a19bc28196e480e723ec01e8073178212bc07887510a061b6445388cf07524c941e3829f092e1ffc6018c330e3e1c9c2b3886f0dfe1c040ea85bb0b6602d405c85db0dd22e2c61f834903360c144ee8e250daa186c36b46d9895e03c43a885030dfa228cb088ed680e712bc07887510db201cc3048d6f03c640244608b4080e703c425787df01e2228c58680c901e21d44ad484af0db2588c48a8a0b00ae1ec4ade8029003a140c5598f6520da2a5c54a8a9b153a278c4b089ed1c4a25acb1c80730d2629842ee898a80e756f4b8385db00e6237437d932b14ed01ce3ae807318452c360788751095e140c57b425fa93e097a57dc71f10ea123c17d4af78dfa1f7c38f8b65091e2b1e0a28c849567163c32d90470c7e5c9c90089768ee32eb43b88bb494c32e0c60e8bd1019659da4e9d5471b6d262e7b28a0b00ae03247e186931b6a520c7a788b72c7251ac8ac861f22b9245607884af120f249468d46f78d6e004c37b88f491a33dac5d648b7977e53b46db47b1ac4656f401487512b5200745bd8bfb18022fdc3aa8bf50bd61d745ff86fb05aa1ec402b88a1124a4ecc44b96a9063a58941988bc91f322106065916d1b791ec6ade8b7b291e3b442198bc9019636f4518896113d22a5c1898ed311ad1b66078934301e21d44ad4801d095e1ec402487cf0db120ee06483e31b562e223d8c0f10ea256a400e84af0a9e1b64306801d092a1f3c08887598b7a16e474c956b02891b6626f96aa8a8b439c3e744af81e222d43a8803d0a0651ec00e95a90a8a2c6461c8bbb0db22b3c5d08d030c121d7c77b88951136311402b88fb127a0cc43d8943d0eb203bc57b81f5183e163466841f587d222d458c8ad70a0619fc4c68f631bb22a5c54a8a9d019e07d44b089f312d612bc838843b086a1704064818b07521b2caf88c2d0c4a0484ac68e9916c64c523acc01d0db21d445678609112a24f43d888fb1dee015c2a288b51632) (ReplayFast.packedGroup 6 0xb8c041882b0d76253466e8f8319690b8e0d1942b015e1bec72587f9086223ec28183e70b1a5a340998961054205eca2c861900e60bb402b867911ae558c54c87cd1c86361cab2417b8c321b04a1586fb204a013417184310b1a17d46bb93e3077a395c1f3892d128e449439b836f08362f9466e86bb010605ec952811722f620140e38cda85c750ac81286190d821bec6529003045a305c6138fa70bba170424d880d135108b6812804d0d8221fc323822d17662ec4b9c8bb50bba246c2e085c5093603044d487f9102a015c46b8a9b1c4a1b440c5819b16ea18344d98116854304cc4b086c1034650ac05785032b7a0a840648301204a3b041a8823d0eb6420c43f864705c62dd21a8d42b0bea252c03ac07501c10c06a1595bd0d821bec28180110fc2516443f864716ea0b8c2c685f512965a349918bad176645347948bb085c72ed42f0936f14d62eb41718bb08543068ca1580af2b7a04cc4b086fb0a060f9c11c801110fe2ed45ba936f175a3c2473b4239a85656f436086fb204a3b0411e875b05aa015c43f8e77070d04ce30c86c1034650ac37d80af0a0629245368a8f152e0c0484a813307ce0d44ade82d515f6399c3e687230472499c78988fb0bb61084760875b0542191c45d4421a8560044a2c887f0c8e2ecc8ae8bb486a3140c05781a328560f9c84a86c10df601cc801864d1cce051421185a1038608640e488950e4223ec3e6835128b210844988e910ff2335a210c0571eca598a1a8d42b091e0bec37d8e6f101a39ec66d89a90842515c0aa89f9074d04ce0d1942b015e0c0484a8a97149227fc36086fb01920d44801864d026621fc0e59459045a2ec46ab80571cf624b44c78893265651a4aaf422daa16251c73784310bb60ba20e5d09510fe2ecc32386fb2006123c30c86c1122e45745da84310b1a4f8c72b8737254a072c5d68083015637d466e8bb112621aea099c1a328561bec057830113fe0d4480184810c9a032454b8a6d0d822f0c0999459045a2e3481a8f8317b6513460283dd1f4108b60d186c1015e425460b953903e61bec0398503069a010c2f58fe5143a068411981d50e421f343f18b4d0f961fe440f944b045904cea1586fb2006123c06486190d822c6ca859017128e39bc21885db110a3e9c099881513512c6ea1586fb180a355c02b8e7b139e1834995836e86a350ac84a86fb0a0656f410a8b1b178600441a88ec101c12c6eade86c110fe41545ba8bb3175a4c8c53f89311d8217ac2fa835b00ad19362e18ba8860302bc0d18a9728561bec72587f90d82268440f8300895f329424a86090c9a2b421f3c6fb0b1a17d41de94908603015c33c828e85db10c42c685f51aee4f8c1de806b126204d41b7428f80ae512c46b41a3815e0f9c18081a326860a3a149cbbf11022c62147d5a92b7e2774ba88b13112e0c340258b1b06625d1c00e836f0e7e0a4c14788cd052a0bb40f989e7095d0bb6176824c851f5d1c32d8e99095e0a3c92b4b1b86625d1c46488cb0cda196c74c8d29095e0a44146925706dd2c4eba895bf2e8e249449e8057070e22045968b8493bb10c40148d77107324f41b741a3815e0f9c0d185030c1a3e0c2a78895107233444ee8b130cda3a643818e57224a130424c94c324f92c4e668860d244616dc46781050baa130405c8499280a0be474949dd99a2183446092230b6e44a408284c10ba920e6057860d112a068c41c89c5918253e4646483980e602bc1f3830103463e0c3068ef70a9e0cc4ad4801d291a015cadf97510cfe1c0c43a8ebd13ba140c4e297590d6a006c45a803d0f8253943e487f9254a004c59d8a570e96233c54b8a9515322a7424d86431d3225844f98e4312d6189413994990b962c3409080c91f86106c060822f0a3a413c0c489550316297c72d87d51072220421d8bb0961b3ab441f8881287927ae5b88c2293bb021c43a92a52ddd271632d92d4933b2dfc5fb8d9718110c060d180af0766347c81a83e72b52007445a85032b7e15bc02483010cae10c42fa8925240a015c432888116322ff45c28ba1287a303c6168d63213229cc0648b5b233521965dd8bbf17622dd45c88bb3176e19e43874301815e0f9c81a81a3076615bcad495bf1a3e0074281830117762efc5d8973916ea2e4438782d11766182477b920500ae2edc84c80c90ee31c0c73b456f90ca4d540254301ab5256fc45a88811632347c5fe8923206a2e1400e8ba1011618246078d63138a280c7b683010c6d022e68f88b5163250f45d0903500925d44ad495bf170a17845fe8923003a01cc2818ef7240a015c7b28c2d213203245ad885111ae159c2b98a97181e258404541a387ce02bcad4801d10de05142c681a3206a347c2118f090436366cba88609061a1d1cb77849b1dee23ec3fc805714b2235c54b8a9d12c225ac2e085cb01823a941ed92552b7e17845c48b74834702bc9a181a2895f12bc4408bb72e1e2dd2257cb852cae15d20d1c58d015e068c304856f03e60b54306858f07ce56a445a8f1906de030c44b8881124a2c647bc8bd317fa376402b41f597a62f245eb8b7717264c843878bca83470f9c05784af034607d22bacc2d2c2e2f4a0fac4af11360cc444a893d11f656a477b8a5900ae16342c7859110de0074394975106de006c2ba8c2d17a62ff45d08bbb287a30e452681f503e6)) (q (ReplayFast.packedGroup 6 0x374c39781f3182a27c4612858d28f651040848c031a52115422b849704a216cc2dd81130095042601e81a3186619e460a8bc128f651040578c5100e6140c4f888d7184a2a5c54d858d1ba63894396872f093607cc084868d092e1ffc2d985670bb617dc36a819b17151a362c6932500d22fbc0af8ee51ab617dc5c5410985220a34798824d0096042454f4169807a51eca2081a3186602bc628873d182a1d6c321866f1d32199468081e91196052c3c98ed6829701cc01e8c5f187e19e43468c57129e1fec2b989f5084a235c72d8a97152a2a646e989f31c861cbc312919902d2052c14e897e8eb700f4aad947a8e7b00f4a3d944112ee1c8e3cc866f1a022d021d7c3af024a40e421b47078ff6382a2d0c6b124a512b60fe8a4c88e723ec46b443b8b1a4222214c6ff01aa11ca210c0672c35068e0d19440863302ec9fa429f8dfa02ec8a741a3807a51ec281858f0cb618fc01e80af0c6a068c2dd84970fbe196c5a381550dfa2bca0d1c58f0cb618fca5c8153053e340492640af807a140c05781a3288251ec3c08319186616d414143198c3200f40d180af28f61dec62b8781174e1dfc60a86fb1782510428187df1a360a0c3e486330f82539447d8497091e317c3fc873d06320f9c4bb86430cde3a6433285a52dca30fc9e684f517de15cc46e8bd887cf34a49928c0317de0f8c5568fa0863316ac2d088cf167621d20d1c0af0efa1e2ca1583190346176c44686050bea1834adf975113ce5d6433a83e720de58cc0f043e7815e1df4989878305261e24aa181a30c0a56fc2b987290632187c49185f52ea21834446878b2e9650ac30c906f0c9e015c2148864834702bc3be87892a864c4c3c182930f165d2c39483190c3e0b44a1580730a060f9c49b88992b7e23ec49280570346108403f97510ae610ecbac88510ff21c0c3e088c10fca323405e92908877163c32d877122ed10a644082d100e6140c4288b5b019252947d08fa31aad1086ba59313052650ac90288652eb2220433c8c0f170a15cc2f58ee50336032436a8b5b1496390c8cd41a3a85622644928057126e56fc98982932e960b4402697472d4e068c21081e1240a2c4c44097590b1a303c5c292771ac62a6a210d42b1132249402b88fb126e56fc210927724825d62210c3e9152e2a744f1896b25ee41cc21d41a3a8562264492805707d223ec16880c903465d6493b9099152e2a744f1896b29c641c421d80c108522dd21f3c319015e1df4a15878b0f12140c44783e710e221cc21084ad06dd187e7e884af91022ec2256d5d320de43cc64691f307a11086439942b06ca04d417995d31d264a140af928c87cf02bc3be942b111e0c643c5878907ce1cec38195d320de32a4ae1969b1d26074c13282f716ce4a421f3c0af0efa50ac44783190f161e241b783e70b22108446488cd2252540c2de4421828a0bdca1543e790ea5014382870701720d46925866d0b6d0c66057877d04790b8e4658b6f11910a8695c80a6847b4d0ca1541f5903e3cf20e5c40f063233320d1c65b22ed05ee0fa8bd082072abc0da944c815f068c057807328561bec0819243036a192c02b817b0c0a33ac49b8aaf28b20cc40e5887f184e0044602864d047a32940f982a12b86501410d858f17b609d46ec423d8c0a33aca2c81b500ae50ac37d856d214642843e695230ff2382a0e5c1a3015e040c921860519d651640da864b155e05ec02b942b0df601cc5da8bb1039615b485190a11eaa1f34a9187f91c1619320e5c0af0346040c921860502f650ac37d81cb2e0e108c39b8ca5091e400a0e5c0af0346040c921864b176205ec5da8937066218146759459036a2abc02b942b0df62eb4895846116ea56f465281f305425c84ae194050b1e548a0bdc0af0346040c92181b500ae192ca1586fb0a0610c42c685f51aee5a341de83e711f60cc40e580c919d60fd44ea8fc306de548c17f8e8100221f341d8887f175a355425689ed2426187c7554103834650ac37d80af00e6140c08195230056163c0bd8beb00e210c42fa83bd1cae0f9c8bb912503964c2424d96d9090208f472587f9101a032447d86c128561beca2c8a3b129a19347c182e3182e2e345ed85eb209634ec64342e390fe4bbca7d8bb3153217ac4eb423da8561bec3a18ac882f7068ca1586fb0206548c2c7887500561b04057850302f6425403882a12b7a085411e8a3b0022176c43f8b7510322eca150d0950df6400c24782ed03964a9211ed42b212a1b04ade8ec1042a08f43ad8057047321fc1c3417b834650ac37d80af0a06392c0bd9025194a55447cc82392b863494b1288492d5105ee0d1942b0df61d2cb7781030d8202bc2818133002221fc5db802b0b1e4b548a4930928ae5b62099c6fb095d040e36081a328561bec057850302662584150817b05c612bc1718503015e068c0998961054205eca1586fb212a400c24782ed0396087c08181c9060320843e541cb88461cda081d42b212a1bec801848f098a26a43fc82ed28b2193430c86c122624a940e494050b42225444d88fb103e015c7b2894d11ae3e0c22a844b15362a741cf8e2512d6032408181cb17850bb604380832e5d0b8e28181a3054250ac37d858d27c60ef439b82e3223a4a92171c503034650ac1de86fb015e163439b8e5727c610c40998961054205ec30c86c11c96) (ReplayFast.packedGroup 6 0x2bc03988d31216068c83783ed07d60fa4ba382f31e423b9c74c8ad52eb219e40958c452c0a235c54b8dd30e5e1cb40f9849b064e223c44883630116163491a412b921601cc4408bbd200e235c54b8a991ba6390c3968fdd0a8e11b40958504870712bc5fe41a3819252941f184ae813f17ac4ce406f8bc243a202cc03d0d0603f40579531007a027c28c934301fa007445a80af00e6140cadf83af13ce41bcae9975901920ea474980590546015cb0f88f525fa209c4128cdf00261614a759751034606043e6806f119222043218e9917622dd4aff8919050e4894ba387c92a863e3c92e90a926b247b2151c90b11b101660398a97152a374c4f6872f0e5a0e041c1854708da0a8c0e08129024e25e4503895700b2141228cc7f90ff6587c02b43af81fa56fc01e88fb124a015c1d780292ea22c4c4c493552a850ebe01e892500ae1fec47d88d9153a25ac54c8e43268603f4039974b161a1a34440806e813f00f49a180fd00e60ebc04f88fb124a24ec02b95bf0ff6236454c8e43161a361c014954326aa2c4a04fc3af007a4d0c07e801d116a02bc03989e7013e146402b948d0ff623640d18a990052390c586451981fa00f404f95bf2ba641bc4f39343003a22d405780730a0614647228541256a32343f3805d0dee057c04394690e7a1f2c43787090b6e16ec30491288e7b0ea4064825516762d34138838101d227b46d189fd2e961a344408d7f17f91a36b298bb08a83522496945198ff223bc08481a2875f00f49a180fd003a02bc28187cd00de22045d88b75075e027c83795d3119256fca3986431d320a1c3e283b7104a23bc20a81092e8e5d44b9c8e14876f537c20f43af96ea007447d89251276015cadf87fb11b22a744b590a52e9600a45899355201501be28e803d268603f400e807315ae2eec5fe8b8506920ebc47d89251276015cb0295bf11b22a5c54e8dd312d61cb41db828100dd0ebe5dd934317fa2e141a48ad70f9a22d44f3809f20de2324bac95bf01923a64491819b075e09cc4d841a385265d64ba895bf0cea14644408c4517fa2e1449192250346303a28cd5bf2bfe2ec45ba8bbd244a550c0d1ca152e9649b458640fd807a02bc28181a301fa14642a04569892a2b448318795222616f40f1899a8a8337c449e88fb156608ac7b28057003a1bf43ef8c1912ee431c3e087c90a3619bc74c80850ff2158413282670f2e223444781b911ae2d440a280c9009a2a5c54e87371e66278c4b5853513a648e498d8a611afe26ba28cc503007a14642a087df0a350b8e49e82e28a83223468d42e3a77e0b8a28cc3a901fa068c281803d156608ac7b280570a3215043cb86fd1a364d0ca7282830f821f2447d888f092e1fe412a8b3b11ae4c94ae18a95019227b47288fc30701150601e85190a06146e37e94e50f923b5c57b8b368a334b9c461889484571994302893b2b525b2c973937c81fb00f400e80af04560a741f383f5007a140c01480fd050510fe8a286ba81fb068c01e80af0a0608ac1f3829d0bea16340148ab3091e439406d95b90e0232fc0e7843f0ad203f471f443f8d7657ea1f3c29d0bea1634a8889dd2a824394b048cb4853b00a400e8f070f9e1514024422b805200741158ad11e0e09469ac87ce845716349e285f51a3200a40268169113224ec6888e6a8347241c01e416982d2123c44e41698b1a22749e29332821342d466e403d815e00f42818c51034630cca20947b021205a452d898504561bf43ef94e5183225dc3e49339182a2cec61f930704a108ae01e9441021251ec3378d0118ca300c3328c3f1d32190c0b48a5b1c4a068c61985031a363064a618927182a051462b9153045630920b4c29d02d10b4ea5685bc853b00f4a3d94410a061bf43ef94991d320a720b4c109007a51eca2080af18a201cc2818169053a230437e83f718321f042d28c150ff208aca7e429d807a51040b4947b12ee5104461803d28f651040578c5100e6140c37e94e518321f043e48c150ff22cec1f9825195de30920b4c03d28f6346ca20414b826a0cba084c03d28f6510408488fb022634043f987e90cde535469488cc822723ec46482e30cca534a084c03d18be2f04a3d9441034630cc0578c5100e6140c0848ba7022630540b48c4313e230942c6814b04a232dc54c88d70a8219948f885f118ae16cc24b83e684a3163401e8ba728f602bc62880730a063774396872f17b2126c0f98b511bda4f1409a80e3234e0cbc21f8376829700f40578c510226305462f8073034630cc281947b02122e9c0b48c4313e230942c68bc12882232c46786430cca30fc0a586790d8e235c60190a7152e12b46e98bd90e5a1cbc24d81f3278a2d446f680e3026a4e8a0b4c03d204651ea089c03d021251eca208503092a0a0a084c03d28f6510428187df183200f460a816918be2f04a3d9441034630cc0578c5115c601cc2818c4313e230942c68109156247c45ae85f11806315c0af911704e60f245f783e32e3626940938129024a3a7454b8a990a8e11b46e98e4303fe147428c883c821300f4a3d81692882320c281803d015e3144a3d8c5f188601cc0d18c33187e19e446b8a971ba61cbc54c8e43182a05a4113944115c62324084879318ae253c0a585732332109428d864904f60a74169410980e600f40578c51034630cc33c88d7152e))) (q (q (ReplayFast.packedGroup 6 0x5c1c1118281891e5442111c13501c6469a061c05b00b2001c01e80af0a0618241118bdb26aa012406184950f2a13f40d684b30b1a0a02111c03d00b6001c0578503285621fc3048d6f159a12543ca8bad2e0e4d6428081ad0b1a488c67386e50a661f3c921841d0ce106b624a84fd0a02154c92e91132595016e003803d00b650ac3268797044606b20dcc1e328c106b6003942b00b200f405780730a0606e443f8bbd16ea2ecc1a38bb5094a06b21a3c059007a001ca15805b0c9a1e5c0578503068d06e601e80072856016c326879700b202bc28181b9068f16342fa9511091e0a02151d60921c90a0637e86311af61b620dcc007182e02bc6298059171a50ac01e80730a06309ca3a81ad9d3e28b465b83f30dfa18c46e8418d8a6e432420b40f9954a488c05a80f921c9048e43f8bb116ea2ed4b9c83ba80b70164003803d015e016c091818d10fe2ec45958173034f2c845de4173928e2cac0b9418d971a30146298b2b128e305cb988c2702e73dcc218942b092e123ca50412380b601641138049000e00f405780730a06048c5c68c0518a60d040fe8173184e032cb988313182e279465b8ddd15d206d43e7942a82e70c1c0b9412380b621fc5d8830700b2001c01e80af0a06048c0b9c58d0bea3ea4a1586fd0c621f0443a90c729be32d42b085d4824721fc0578bbd10fe01641138049060e001c01e80730246252449881730f9e404a0b9c87d2af65664b0297332d29048e8098d6f2855041e4968ccf0b0615549c340fda8560dbc0f0878f15a235dc43f955680b7089c01e80af0a06016c06186fd0c62416c10440c3800e50aa02dc007285600f40038059060e3c5c05780730a061bf431887c10ada1fe402d8b8d18a6316460b81fd1bba010c3a9405b884a089c183887f01850166003803d015e140c306942b2da601641b2836b01fa016c08391b9024621fca4d80990dfa18c46429499091e329a091c03d00b20d940038bdb015e314c1b58c05020e01cca15860d2da603f4921864d0a061bf431887c10ada1fe44078c1714aa006a083c0af007a001ca15860d2da601641b2836b01fa016c281808b0f1e1bf41048631296e584207ec1b50a1a022a02dc58d007a01641b280070c1a01cc057942b2da61934077924300b615a4083887f177a2bfc5d98bb52e7203f2083c58d0b1e305c7d38c53184e2f6c07ec5dd03fa11e202dc5a5000e00f4057942b028a01641b583650c1a5b4c281805b112a1e3c091808b9612015a02dc5a510de50ac447972480b300f430680af000e50acb69850315a22264026805b011601642d388c7023605740bb86e7037101662a7878f0c1a226456896d300b206d4373810700ae231c58493c5085202e4066d5c31cee2d4426580870ac23cf2045c05b015e00f4003942b0a9e1e3c30696d30b26022c05c8701019a06d402b80fd0e6e2c2207ec0af007a001ca15860d0b26022c05c87010a0616a407e4151abd2314a066c0af007a001ca15860d0b26022c05c805b0a9e1e3c44c96d30a06253406685a9024718c45b283f6819b1c0439b80992859022e057803d000e50ac306859300b6153c3c788992da62b440268503118e2f9c08d8aa50b6e16f40bb84c910e605142c784970e2e1c6c076808b298601a40d78151129a161c66680cd064e2d3493d40cd882a23a44758564811705dc1e9815b07b25854aa583252ae1016e01e860d1132001ca15850300b60334463845901150336057803d000e50ac306850300b6164c05e80b90e020334034849701fb18c44978b6529ca573a066c03d000e50ac306850300b6164c05c854f03ce03342d98717298503362d48fe681171834b698ad1009a22642a788c702362a942db85bd034e06b4228845b10e6051424b87170e3603b40348b07052d016e306889912925b4c568804d00b221bc43981450b1e16342d385a50842231c08d815d034e114402d80ed0a760c9c7d5872480b301640b085b100b6019c29d8e4701721bfc653405b8ce201a4b72829e80b3153c30688c70b7205742da9696800f00f4057801d01fa4d0c02c801b075e001c0da893b1d4600961ef8056800f03f4057803d00b20ebcba593430706007400d95bf1246001c492906f2ba63e2c06483a92e8e47f47bb812a800f00f400e8059003603f49a180af0706248c1d7974b05a201cc02b808b07be001c56b8bbb188a58141a382a3152e2a6454e8dd31c8625ac39788431b5a07ec14089c8800f248c0398881156e2ef4803880705462a5c54c8a9d1ba6390c39681f71fba36b424d854708da14143e98ded14425d44b9c800700b60094066818d024605ca1efd7470a6a220458843af815e00f407e8059003a006c30680292c2644ecba8954311f6249449d80572b7e022c8058989025722046224059807a03f400e88b5052600f4341934301fa02bc039805907b656fc1c1808b1246015c492961f11ea41bcae987f9104e19cc06483a919be0f7c1f09751025622045ba8bbd0336178491285491c6e550c4bc846d142a281cba58e630a0a0b443e89004825702bc01e80fd0d060164adf808b00ae0f6c49288f52c3e209c66f975126860e0c83780c907c20f7cae983a90ce61fe44918073177631145c292250692066c2f095430a9238dc50a897908da50f450390050a3a1412045c0fd007a4d0c1c183db003a) (ReplayFast.packedGroup 6 0x119c01e800700e6140c43f8bb5177a49444f892252486548c33986050a1a22cc32885ef0d35030ea1595650116119c00888d3007a001c28180cd10fe401c28688af284e030ca9140cd8ff250ac4698ae90fae08241a3873481871fe4a15887f176a401c2f2850d0fae082480b87c524860334560408b8022234c01e800700e63e2c81a88fb05ea5594a15878f0efa22bca91808b200e21fc574408b82a221fc9a089f1177901d649e8f7480df3b646eb971a8023004417a96be80230bd4008405b80de43a42ee8b7c8023234c01e800710d250ac02d877d00ea119c00888fb1a12499c2ed86050662490ca258a0b12023b04613940f10823292008c07508ce50ac02d877d2aca234c01e808b1786309c2f288530a1a24dc325801106dd022e03a84672856016c3be9565007a001c434850310fe2ed42f2808b24860d6c0918ec105d1022e469864b225611845d84075a856016c3be88d3007a001c43485030c1a5b4c7c1854f26e2329419888fb03e6400c247808b10fe2ed48958bb11b5e0c3c3fc89e313522a5c9b59457131a46ecb89924300ea548a045d42b00b61df400388690c1a5b4c01e8ca52006123c0f98f8326e223ec2a7833111a6140c8a58c27180a36bc18787f913c626a454b936b28ae26349879713188201d6459942480b75594a1588d3007a001c03a850d0f1e490c02d860d2da63e0c2a7864d14160cc4045887f22965bf4629408b81fa2ec202dd42b0a1a490cab2803d000e119c02d85eb0c9a22bc3309523227e282c0664075aaca50ac469803d000e516403a95bd08ce22c406483f101162f0c47f900a811721fc19b8c531c42309a03ac8d3007a001c039864d0116016c869944b04f9016e0d3887f237a314a01ec0730bea00f403a80c3022e0bd432694592aca3fc4b5f805b2a22439406083eb01920fb41fb80571ff63e7447f960709e50fde454800687db001c039821707c10fae458800680b75afc326846700863fc4a1594590bea001c435886900e61df46b58d091cae0dbc47d912512ba24c424d924300ae17ac2b9805a87c322a402b43bd9c8632dc8b142f19ae2439202dc4d91426349c648805b05733cb47e68f9c822f00a4003942b0572045a109ce57041e084c85d801323d6337215cc79710d20bfc88c86310fc61eac90c820f27ad045e03a8029000e50ac3cb88a92779030e06180292b7a50aa061c007018600f403a83f5000e01cc08b842f13ee0dac02b944b1ad609f645882178c9a03248c68bad200e4b845de4117807a013403a83f5000e228c0038117011603a445693f0822f17d4003886b10d2140c1de8d09129a238c03582ab1e22392a074cbc300be22b4a0b4075807a17d4003801d00ea5b1c026942b0c9a14343c791b9248658dc7c180570662085c5ed8c05022e03a46294117803a50ac3c78f830a1a5b1c2fa886b10d23e244ed87f525622a9408b815d2559085e03a801d007a5b1ca15878f2c6e0cc42fa91b900ae10c40038f830a1a490c326804d10d621a4281887f175a2ec407e83bd0bda3e244ed89b3256209f48c292ac81fb2ef4074c4ad115e548a03ac01d007a17d40b980e90f3a01d4a1540e9803a50ac01e801d02e617d467180fc807b17d4003886d01d25c1c02682f5042e0ae401e90170f1e46e45058d770c9a398c921956508ce010c2f582f109020f8487280c107d61b0c8aa43eb808617d48dc80570f1e001c4348073132e26446a28a191a4e412c26d849b0ace38fc33988d70ff218c443087210582075411b43e18f1e35dc178848f092e17d4b83886d10d621a40b589db01ca0c2c5f691251b423a943a1818101661dbc3f742f18f1e10c42fa97070bda227215ccd111fb20d947d9403d842e0bd42fa80e92e0e01cc01e8ef106be015c44f8d6b1aee490c326956508ce544424083172a4609ac2b9945884d717ac7f28a131432349c5258a27141100f610b82f52486085c17a80e90bea001c45488b1115e015c4a68d092a4619e417a9523042e490c2fa80e92e0e1934081946d007a2a6c43f86471209085e17a85f501d25c1c003886b10d2140c0da850d07ea433c679805702060f8455292230b264a3c24b967f0de219cc34e801307d6032410b82b9056a0af472586310f89085ea2c864d0026001c436886900e60ed4031920d05e2085c13582bf03a651b40ea8a9713820fb443f92ef176236045d943ed89aa2e321f5c5f504d3004c205903d076a48340af826907390ed64368a4f21ae0ed426343e1800e03a417a83bb0a1a17d486783f525c6199c36d8cdd0bea5c1c3f188b110d6435c1e985b9091e038c0f382ac877721ac2fa8cf3219e14341fa8d09086235e4508951125c6123c38d90e526660c8429c42f59146001a074c0070187228ca1540afae9656fcaa183832bc60a4a02dc8b1019100f62fa800710d62e3460b8c41180a2ccc02185eb06a65b8400389911a4e22c445780c91aae30d2003c007007a50aa02cd6ed22b900f602d80072d7e0164003803d015e140c0618701278a0bd42c6863116ca530c3e094e50f9258440e482090e4a125c2d485a500d20ebc1af83d3076e0cbc4ef91af01d10ede1db882508290ebe17a8486868f5c1c3028c5308c6305a066c87f0c8e29ac5d840c3815e00f402c80c3068e051428183af0dfe03321d7c1450dfa1cda1a3c5f502d2)) (q (ReplayFast.packedGroup 6 0x345c68e85f50f2a4cea13ec88314fe20bc61581a7186a2edc5ce8b81069a0964617875f03fa35bc99d8c0b0862242487285730bd612048af41a79146069a12cc77d16aa548a116c3f11bb508ae12c90bc838b12f486341a798660b8c6f841178ae603d2089cfcb11e20edc47a40f591fa4aea01fc47f05f500d604380830d6d005600a825901e9005601a8d1b11f61f7c81088a301ea24f400a887b007e2f145db8bb90cf2069c439814508461cec74a82f712ed005662f8c3f186619e400a40358fbe408432d8b6101ea00d4a0d8589092e4e2207ac7df2042228c37d811301ea1df453b801d0a365bc426f84e712a61cfc926865f0d71044e3ef88a30df619944bb811300ce018c1e48291050e57cc30b848f21f9044e332897712b6228c1158d1b0fbe1bec08b8781038a3b5c38f887b03ca125c2478113028a48ec96b88de822f19944bb895b114608ac68d88fb0fbe408437d822d0ea20a0c29e8617092e045c992811310f623945e28bb3176e2ed45d786890bc609f483642838ea219944bb895b114608ac68d88fb0fbe1c6c5608d5d0f86045c3fc828310f6044e6198c570226317a141cbc1178a2ecc5db8bb5247e3dec13ecd2b282508b63ef88a30df63b5c7ef8ac10b1e3ac45b089b92091071633289770fbe408468d88a30df61e0476b871f03ca125c2478145264a48ec1ba90b12d3a135c2ed86df11be36d207ad4410fbe408468d88a30df6253c3bd9057101a001c3e081c515820a148e581451d32077c07a8b36807f21ec44194410fbe40845d98bad0df600d40168bbf17721dcc2f4803f152e3674a1987811dae1c7c0f484971d321c9a01fc87b110651040168bb9177e2f143ef803f175e4fe45a58e99176e32bc33c87f9245d00fe0168bb907e2321c6ac87f9176e196c01f941a806b1becad1803482a31becad38720822725dc1d486191146234c3ef81130dfa096408b8c250d120054628930d152e27640a88c15092a180c6be8fd50b7a2e9c0ea80b51782429c18241518ff65b3208bc6fd0b1a42cc2f8815f0b66164c88b8497161503d637d88cf264a0f241e584970fd616cc38f87250b764fe43c081eb0c0e4ae200ac6fb0c32234c0018117002a03d45f794410fbe044c0d38bd907e23cb454b8a9513b227b44f986230c8625dc1d4838104aa1f0c3e4855d12a61c7c39285bb17821e040ea80b506860c1207ac01501ea2e2c08b94410df6234c00187df022605443218e990c4632bc4f987f91f3505464bb822d07920f2c3039116802b03d45c581170c32234c0a2801504de51045e087df05ee044c93d932912ee08b4b31849703aa07941d483c70c0e2a5c5d390a70b7a276407ec0b506090056a20858d0fbe40844c5814505ee25dc5e087df2042234c0898d1b17de163437d877b0f02315c5d390ab18062ac41e78d2908b2111422b8c6b0d6a005424b8725050607142838eb5057e1fe40c480c11d1503d608b861911a603bca238c5d0fbe346c089902101ea21cc0a2858d05ee438c4bb80fd1d9e086c21183af1d2a1e041bb40fd828a0bdc4bb87df2042305499495352cc60f1c0ea81e50ef62a5c6018ba718ae27047b640f591a6186408b944718ba1f7c08986fb000603d40a88c3f045a190c3378e990c465b94b9e89f32dba291c07e422d8fbe4fe44bb87eb264905463ef86fb0cca25dc9f1838f264a482417d40f5822e511c62e88d30fbe044c07781a717b22f048108bef02a238b47968f1b01ea2a7412c896b12e2300a0d3c7df0df6000c9e293cd091e1c7c392878103d62b0403182910f864c543fc86432b2d05465f788d30c32045c077944718ba2f043ef81130df6000c5ec8ecf066e0fc479693e3152e2a54a4e89e313da27cc03c862303e6190c782897707520e0412a87c921fa254c03282a10b75001e3bd8a8a8007001c00181179146510207ec77b0efe315c7e78c14819b27cc51440c3a09e269c0cb408b9a525cfa01ac7e912821fac3bd8d29230200d2001c0071146001c001942b0c1221ac43487952595000e003800307c101de3c782e880e70da46c5403d90fa3c545fe8c2d1236066c709401190da4a3c0bc81770651000e00388a30116004401e800710da21a4039850308ce5594a1580030efa5cb43268ca503e6400c24080770ff226a424d9457010a5c4c066887f176a17948258a13106e1704537867f2a46030c92140cd91a6001c0398503184e17948258a13106e170433e940f018722cc328860528c901de240800710da21a4a15877d2e5a193423380730186309c5e185e500ee1814867850d180a316408189b714022a6483888d7019222cc13a4077984e1794469940f019a405ca9c8077051d03361a6804311a62ccc50588d7152e26544e08adf060608ca061c481000e21b4434942b0efa5cb4326846700e621fc5da85e50186490c5558a97153a285c4b0896b1fca15cca2c9017045a2ec4a918e351dbd030e23385e510da21a4a15877d2e5a19340218605219e14345d88e6302062efc6a58a992e363dec06488b32a45000ea1595650116119c00888d3007a01cc06180cd11f65aa4326800310fe240ca138d851761000e4698c2718a61794912800304ea467ca0740cd81865594045846711a600f40398503019a309c6298151244a548c339940f2cb2194481e863c819b030ca1595650116) (ReplayFast.packedGroup 6 0x224c43484070812004c3c187c70f0a44dc81f84471a250b866068f231875046e451858f0cb64c5409c9109280e25a208cc35105c23dfc47d9343023200b45ca88b506ce0edc2018bbf10f2046a201cb9526863dfc016811905c20d441b3887b076f23ec45a8ae3187e315c60a8bc118a22e2c61986790ae61fec4fa88d70c92191454c8e431b0e09ec4aa8a5f11021f521b3d343172a18d4222947c86a34cdc9a193e485c34cdc9a18b9506a20b849f24351ab6e315a170cb95020200b49a182e117822ee45d98bbd176a5ce43d142e1972a0404170934311020d441b3887b18290d9e7bf88fb26862e5443d8c25189205b4222863518650d469a1887b18a10b860169343172a3c6c0808c6a823721ec55b8bb917662edc80385e90cf21a6446b4119a6862e543a884450ecd0436960902d098d04062c68f7f266e00b42fb89c5021a046c08c8e990cda196c462835102020b821a8c8a304ce526487e92c10a1e10fc71f410d8bee0432170d337268651f400a87a7088904667bf858d138a4d0c45188cf0b6634a424b947c8203163408d88a30202233c2d985b71a52123429580b90f92073c43a410186ce163408d8451266e00b47bf88a31d3219b41f688c505c204642d880b9038a0d4400986bb25125394aec92c10202175a1a8ca87080652720e2c4bd1d7104661b3858d203e04640e2846f18ee52720e2d5b921fa09840098d510ba5046e37e87090e1602e41a8927c821b00b40868367008e0edc646845707da071438480b92b72046a22bd31521da34a20e2c8a30cda0fb4ad781c5203e046c24495b8838b02e425991ec821b4d0c99b858d1efe00b4451947d211e1bf43ef8c19092a4f2c3378e9907da231439290290eb249f40e2828b1582143c27c92f102220434416928908b90ede05e83b688a3228c32d918522ee4c542858d28888b4cdc016934311461bf43ef8ed70e3e125c2478d29147e43f44bb82851d3110be8038f7a885319bc00242638cda3a6432d88a7264a4c64131441d892a39041fbc86f0aad0fb63368e990cb6228c132927a87d742b436343e191f6244c7d78d3c879f21bc2db43b786ce3bca1bfc88306fd0ece1fe81dc86ff21ec58b435b86be04b41fc8eef27310d1e17988a70e063afcae187e7043609bc941431d94e23e8c69f4303a4462a948728ff9164653a2022c5730bba129436a8c6309b2064c022896f12e50bd63fc91b2813302645db42f1a4460bc455242e98f160d8c7848eff076615ba04cc09915190b8e1b6854e85bb16342fa922319ce19c20e2c4750389061637e858d0efa35ec4588593091e3b740b0901f121102660c2809917f224f4a9142cf8dfa22c4a5b8ec910e6570a04cc099176d0a8637e879700da18c4390871f03ca123c17d95c2851f01843009707009a344204cc1850132015c49294c084fb1c0437d842884471e543048495035a14043729222800f3f8c5608006834f2b0486f411f8dfa047c8be4099976e53040c2893b1856220c1bf8bb7034e00a45ce827d053a302c2c6919b14ea25ac83880c9114e02641478c2f13a22f3c73b86ff0446038c448925e851f1bec0d3802904fa2e745db8185127630ac441837f181616348cd887514ea25ac83880c924fe173c17d427d91060dfc3fd88a3185e1df47ef41a7834e30bc60d827d1d7a1df437d8185127630ac00e842517024abc3888bce84fb069c617877d084a137a0d3c1851276306c5db8c2b003a220c1bf88fb0ff6069c5ce82d113a21d7cb418bcf1816018488a41a791060dfc3fd8c1b11a6061449d8f651856069c5e7970704fa2a5c59a427d9d0e09666e9964c834f220c1bf87fb0e52234c0c2893b1eca306c61592af25ba2e0454b96d32c3225842ed8b28830b220c0d38bf9030a015c13e830707d20a8412c8c2f2a460dfc147890d0ff600a446c91591dea2eda150c2a126e230ba150d641034e061402b827d2a460a3e3948bf9173a0c1c441837f003a274429a427d979e5aa4a518c35034e09f461782838efa137a13ec18500ae2f3cb548b9d1106528c61a837f1ade302c0d38bf9121a1fec13e80c92bc6468c615427da94630d4116c8a7063906160da8c2b034e2fe44548d1b0dfa30d448d827d185e18c411696a91d1e3f2c5ce8c1b02260524b2288ef0ff2203c0c28181186240043af82d12ac65a0c3ca8c0a822722a49768833022508b613e86310dfa22a45e7822d14ba209c66f810884fb1bf4454877d045708ac63e422d983606d461581a717f2346c61a891b115230bc116883311e223d461888250dee104c06483b105ba3ddc5c09641173908b63188c2f183606d461581a717f2346c61a891b0dfa19cc0a487f9101e30c46b78c0b0bba1d7425285732d06323c16882cf148a284c7de9076829322a447981490f81069e53f8b9d034e06d46158d6f181609646178765045a22a437e811f1f52306c2ee84a504fa2f3c0fe828326c61f042ad86b6850719cc3fc8a3284fb3ea4454911f036a10147b8422d9aa6069a115d3af1db5069e6b781a718621e3c44b836b1702109497c8259185e29fc5ce8c0b2e6210c460d41a79eea069c5db8a7f105e35bc7ba825900ae2e746c28bcf066a09f4064822b045909f653f8b9d170209646178d85179e302cb988605183654442c69272834f20bc12c88831856069c61a827d179e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a743508aa50b26404400980a7233a4834263970d2b864ebc1da836f03d2084c12640f98dfa35dc66e80f906c64a8407140f9a6ae337406081030dfa35dc1988c050bea02346308bdb229603e48b591eb29ce4e04859970b0cc6199c0a38a9713c65a8c5e1414791b21fe488c91e481f302346308ae91c562362048c0910bfa1e542c69460812302443ca808d0c12409424a8f5522923a3467a8ba925c62b042ef4091812203e41af8ad081f302443ca80f92cba183c9ac8223112903e6304808d01221e54951935903590246629808d18c22f6c04886152cd25a4c8428ba900be301419881fd22ce31045268c35230a03dc20e4091811a024430480e98f2a03a4161914881d325248ea409197b6309c5c680cb011a3184602913f0c1e33a408190a3178609d47b1408d805606d4620809105ea0234a15814717b609447d38c2705fa03a4b0c8073171a246460240e9805606d4048808d2856051c07c81a1125a24c407493b109150bf632182dd8c1215a2128c147285603e404881b50056357c6ef85fd1262163424a92cb20120b742ab888906dd051ea1580f9012206d40a382fd1bbe0d8c12842fd812250ac030808d01f218249aa80490359051e9a88090811b024404680f914fa59a40158703103e22a43a38745097212d42978093856643ba046c2fd0122023425d892d036a4d5c9e9865711ce1abc024408d971a309c04686430e06207c0488609178603e40da8c41005602643a3874503e6126c0498bdb168a086c0a28ec2811b06d46208b8d184e17840158fa705fa24c45998c05125a316417a80f901221b440468a49028e27045d480490f9e312c80d94810e06207c4e1913885fb0c3404842f591f6068607c837d0121041e0e1822081f302443ca9410812322a40da8c41182e068461385dd00563e9c048892d01f2041c17e8c4b05ea314ca5994750eae225cb758a311c6e0db44f487f91bde522a17ac06d020f03e40d08091125a041c17a8351131e273caed84471e010bd60d08091125a314c44b971906d653ba083c0f9036a068404882f50606555cb21880f020d0c0e048892d0c1a225217ac1b5102a224c01a810681f303e4048421980861b0a0d0c091101e22a4048892d036a333c53388f319be0abc69c80f98f1e5042048c2191f520864498809101f2312c0d08c59182e1da40da8c41171a17ac015809915ce3e9c6139225260e11e43fc87fd05ea28a45169297080a27cc50c80c917b62a4424180030c52049c094878c843306840da8c41182e02445c685eb2a7200ac0818b330432024407c81a10e5217d41818825104e004c1519510860722a40da802b06060d342fa85372a210d3616e924b1ff108666208fa701ea309a0d0cc53182e024407c81a10432190c629809101f2312c62c81b500561c0c036881f11525c8c7fc92231f4d06865c681b5188200ac04c8931103e22a40d08a2d0699086610c8c52869b484447988f1080a337c5ed936f184d086604880f9171a305c0da8c410056026440f88a9034228b4525893912623ea494b8c270c9e327a0d0c06d1752010c62c8c4b0ed206d462085eb2a72351450c84d9093646ac0f98ba9178652041a68232812302444fb8c04812302440d08219062b0c5467287090e1602e218ac8a9062a3fe415186e2862b22a40da802b05ba488c033852d2c061f04a72882519be004c06d8cdc84330684454860d012210940da802b05fa0a3c37e863117862bbca0b82fb05f2123c2c98421194d0686454860d182e31640488c530eba06d46208923005602646139307145a25847218a1914922a448ae84810c8616cc437942b05fa4ec43928ba9158239a48cd4091812250aa07cc2fd175206d45c681a1180a2ccc0488353036a310460b85eb18b21ddca9c802b0132314ca1096870c86309c07c9223132e1204a8341a1836a310460b8b8d05fa2ea462c802b0132024462996871f52309a048c2fd1752305c62c8777036a54e45e1877d0df6310401580990432309c65285dd03e6400c2408091171a010c1a68fe51426287441b81a126de37145ed901d180902463be86fb04320bf46529003091e0bb40f981b51882305c61385dd005602647d38ba918b21ddca9c8bc315ce27dc2a79035180a040c1988bdb1eb60b4439087cd1b06024421c8a6d14e612748db89c11c4a033c11890511f7e076210ccbc30efa1bec17e804d036a10c42fa858d1cae24c48928c050936130418a80c907561174155806b2b7208644158e4a88bb2ea460b8c590eee31045c685eb298d0bf6036802b09fa309c0da8fa71882305c3cb82e3171a17ac0398c05296628c44b089e9149213ccb548bdb29160bf41ed845d17e2362447682a089fb06d43cb82e300e635dc2188363125a13f449c864300da0bc227ec1b50f2e10c46bb8bc306c62f6c47d807305c62ccc6028a5112d625c45f888ad054113ce0da8c410056026447d892d2082316226ac6ff08e21c7a25ed7110df61df4a3b44af8dfa22a43be881f1d9a1ab44d48e4b1dc24b043e08ac90f964d1c96892bf043d121e4f58c3c88db1254304906888c7055400b44618dfa18c4390445d87b60f7435488f488b722b49764123916a048c921445798760edc6104451973e0edc5cd443f915231f2201c0bb0d710ede33f867500ae00ac04c4367a99a21fcb9c4351a70a) (ReplayFast.packedGroup 6 0x163c7278011011a023c04e8b8d2106503c6028c61019252548368a9d12d61e1a03fc08f013a2ccc0088c270122305c62085dd011a420ca078c61013201fc70986d101f2314a03fc643011a0264047809d1666004489f8b8d184e024460b8c410bba420c03f8c0518c22f0c1a48ee517e20bcc0a381770df6108c07c972d194a41045d4821b2006316402185af091e39b400380c101ee01f40594177811a02646308011011e3014620809d171a2f0c7728bf1227e1bf49d8917c828f023404c8c610022023c6028c41013a2e345e18ee517e244fc048807f112a5c1c4a6811f0b265c1c37d8423194a001c2db821b241a03da04ec07f013a40d45ed40e18df65cb46c8896d1e12386c09a409d80fe02741718ba8813b023c602833b044e0c1c03f8c41002202440468c61013a314c37d9371194a25342f681f308d629341768c351eb618348c28cda813b023c602833b044e023463083e9060e310400880910e520274256859b186a1fe437e93b1272a0822047c011012202340708c53011e01fc04e90171d82251c5ed8ba9112e0dac8de408f81c2314c0468c610022023c13a809122b62ea40a3878f1b0a434c46a8bda828f456c5d4894901c2314c00880911f3e34748de8bda81c31df43258147175203845ed86fb0efa023c04c8011184e024462081772a1632947f88b8d03e65c3a0bbc011184e024460b8c410bba051c5d480e117b61df4046808f0132318462c944b0eee3e0c5c6936f019628b44af8a190ff236fc9e4414781c22f6c37d877d011a023c04c8c610022309c760932322b6512c2ed8c411f062e345e1936f066e032c518895f13d21fe478f831281f3292452289611a4e29bcb8f8f7a81c31bec3be808d011e02640088c2718c20d7c68e9017113623ec4a485db01c23ee46c882150ff2594419640e18efa226c04c860d18b2024460b8ba90eee31043be889b0bb654e437d808d18c200446138b8d00860384240932b09b621b45098d27106e46ec8df91b681c31bec3be91d2811f163c017807f01c2314c37d808f24e215aa047cbdb011e0384629802f00fe3e0c5c6808d289600446138091182e31042ee88531785023e0708c530df600bc03f8f83171a0044613809118820234a078c61202e3b0489b8bdb1786329419880cb03e6023c189849b13c626a46e58a970ff20b6c37788e081c300bc03f8f8300220244046809d202e3b04a77409da58e316203fc011012202343c7877d10ba3162017d66b0c950046008802f00fe17d4737407f802200bc03f858d0f1e1bec4ed809d0bea0384892816b0982039418593c30e6e001c752832f01ee483459e407f802200bc048809d0f1e113c620808d18c2180403f96371cde2f6c1988c0501ce026452681f3101a322a073c07f0b9e1804737878f0df6276c026844f0b2a076c8928d3117ca34d2017c09d175200443c7844f188202346308c53005e1804b1b929f06620d946028bdb095a30d437e87d718f246140ed8aa7002500be008878f005e251c218402f971a00443c78091180a00bc0738d77115e05a2073c0110f1e113c620809d011a318404c858d17863b94a5b8bf0813b00443c796c71d8200bc1b18d76805f17d4070401198b2024460b808d18c22b9c2fa801126462ea43bb802f0c9636141fa8949178624243be966b17b63fc45c681ab091e1c4c8728c5315d202640fe8043018232d40738d8f0626570c04e81d713ca278c6a28cb7152e08d439982c7116226ac377868f11c100be62c8091182e17d4008932317521ddc026808d18c23104a259539005e21b40a380f9116205dc5c6951109021c5c102826b013105de046944b18c23f641b58fb32a7503e601788690122305c2fa8011264635dc07c8430828f00bc4348091182e17d400893230efa35ac68480f99f060d7c22a844b059e03e2017c091182e17d400893230b1a00bc6bb8f8306be1bf443a80f9097a0a0417d40f998822e342f58bdb1aee0cc4046944b18b22ea43bb858d0bea31840648b1d1cae449424d93c900bf284c6938c91057100be2fa8091005e1bfc380925f29ce2f9a017c77d011a16342fa80910c6200bc2478497040a043427a402f8efa0044046944b005e18c42fa93230b1a31849118ce70e4a3b749c190592a7500be046858d10ea0bec247877d0bea061405d9100802316342fa8c590122305c0468c61180a040c0088c41129a2254684879715d22ea4af1919b17e229a46938a090dfa22c46bd80bb040a4402008c08d005e1df43cb805f005e1df404883f500222a24484401181f216349e287010bea33cc01787971752023404883f50206301462c8c611786242424b871b2cfe051c55280110de219cc34e90ab26a62fc20a3c02f01220fd4484871b0e2e16349e287972cd61df4971811f07a60ab207cc58d278a00bc048888f077500be04883f5020630142c685f518b202346308d7708621bf407c8019005e33cc1b193c517522f0c0a386730db61a745528269215603220a3c58d278a35dc2fa8cf307ea33749ab8321274e22747b084970aa6051c971806924c2135a0a3c1e7161e0a24a18402f81f202441fa86fd1aee17d40a38cdd26ae039c042817720c21af4971802f2db1051e2188d7700961b6c34e86a105e2004cb85970d06de22fc10540f981220fd437e84311aee012c2fa80f90db6)) (q (ReplayFast.packedGroup 6 0x2f4a08bc2dd022d05ee4929590822f0de441796bd02f60e3408b417bad7a2f6c1bc882f01e2035c120838d02f5090657688390619046e49e96be822f1df4078811709be2f6a08bcbd101e2035c78c8bc917ae01245c98b77299e1df437d846d1796010c2f585731156283432387f9013211942c790d081e30de406b8b7705ba2f441f58bcd0bc24c8419e81170f1620bcb5e8bdb2dfe046c5e5808f142a18244928bad17ba0f8445383b3179e1c0c0ee80850482126c25a8a6f05f6258407895c284835aec120874a87c32f745e48bc71f86588208dc2dd07d64c8406b8b7717a22f342f0833d0ae6045cb5e8bdb2dfe2f240cd86d514a225ac3c584cf0e7e5d1c37d83e1124a2f7427180f90132197c08d43e1822e5af45ed97470f162d521dac65b0236230c9af433d85ba045c47d8ced06790de65eb801d2d7d045e08b8bd105bb5af4004411797aa0ed408b83691d820de40478bd7179a2f2c16e838da6862f6a16ec6472cda0f8404c4117876a0fac08b8bad0c860b74433411781ae2ddc1f58bcd0bc21b049908bc903360e345ea8bcb2d7e007408b8bd687d700a4b5f43b5876a5afa1f0c02b17b90de61b485f506f235da1dad343175a035c5bb8029179a1784360932117920e340cd86d11492258487484cd10cd0de63cb83691a86598206bc3b5175a0de45e480d7111e18346a196be86f30ed406b888f0c1a0f843cb879d011e461c5e98bd717962f5418d8bd106f22f6c492802917ba3b1c5e643e1884a0ed406b888f0c1a219c568878f1ad22f5c5ea831b17a210644928bdd0ff611945348d272502026418b94fe81af183406b889a876b0ed45e58fff2e8d0ed630693a5112a5af45ed83b507771df4ba343b5803a133cb5b438d97920cf400481b512062f7206bd6bf0c1a225406b83b5071a5d1a1dac65b07750e363ef860d1dee2f743a0838d07c216340a2859102a20ed21f0c60d112a0db41e988bd1fbd0f4e2c985b70b6602e405e87b5092e1c0457943bb8c1a163c2db836b003a22944e2935f01725b0c2019746876b2f345ea801d17ae22d40048bd1112a226c77b88fb127a0db45ee8bc9175a2e4c3fd90ab05a21d7cb4180c917960ed4a868098876b2f345ea8bd717261d7c1688bdd0ff65a0c5e58e0b0f9a219c1c6c055092a0fda1bec79d05c50de638694ce86b7182c20e435391f6244c1c694d31f5e0f84213834d9b263a64143828d085219bc1a6802b06a651a4407854125e211f46834353882a0d468978cbc869b4c7c98e434988261044009881b081e1f6465e855b0f8a0e2c8f343218812379218dc87f00110c0e4138cde85fb2ef4483968485eb19d46dd41b1880e102417a8013036211342bc87db15790bd62038409002615e440d86a512661bd497186670fb6435216dcd01017a1d62167c0bd22310b1e2ff8a1b0b3106ce0d986650c0e43643f8935d07d50b0e48885b70b7214dc338815719650ab62c686fd2d19027617983fd1166163cb61881115aa3c8432e809d2611043624b848f092a1634015863111521bf443a810d28a5088e5688d6f26b2088a144c8b104de3b24785927a850331cc6bd42758f2e18c437e82fe84d722c4b724253ade24a1a0cec19d04a509a6764826f232a0e9206fc92d145e037c40e4251866a2e5a114c575183d082e496898e84134eac66f4205905220ac9b3841500263a949b2859927522f842ec41f9882a079e33484c30b3231d42ec41db80c22fd20ebc9471fd904b694b893106be116c27f812d0ac63fa20d5c4ed0021068600888a70192228402b8009003a30f4772959e830b05640de4025914e449c1e3835a80130044012800882ef1df43254009ac5224ec309889906d6468c0bb8009070505de49d861311320dac00e8655114a5b7c6cc937d1d2632340d786f30df21a5c05f4009803a006c8d180091276184c44c836b06624f1c1fa913b007206d404c8057121a24ec7e1888117222ed41688abb23760ea491640099276184c44c836b036a00741fa913b0036015c5d08bfd1776243401c80c92156002486d4025802224ec00e8abf0c1e5cac44c87950f3e05dc1b593c7003600740da802482ef58a40084147841a0de208fc80303f236ba04ec7db04ce05043e28c890a22004a048cbe91f39023e3048eba811b3f1463b8673093656ac46b407f92fe1b52008d42b011a31840488011184e023c602807f013a1df437d850d0c0a31640818d690662047c93595bd178632948018bdb22962ea40f9848f05a25c8455c82ed186a0eac952822917e1047e04e807f0c0a35a4047850d18b21bec3be8c050022309c0488c17011a31845c685e5023e2ea44db8a01028e108c5e18ca520e20c6c7268bf0828f027403f808f023e18141b78d68823f00446138091182e2e342f2809d00fe18146b4808f0a1a040c37d877d011a318417f836317b6452c0658cff017630d204ec08d011e02748a580910022314ca3a807f182e047c630409d81220044629947500fe023c0468c61182e0274a4a811f8a1a31640818e9c813b01fc0478147013a176cb83811e813b0044046807f028e318413a808f013a143455741478ca22b5204ec2f301220044629947500fe02346138c171c9a17045168cb7013a49ac3a8878f15d20fca04ec07f00220244046850d0b1e1afa03fc08f0022023404e913f00fe) (ReplayFast.packedGroup 6 0x3af4174402584d2004401288a7003a002404c805705e602242fa8f6520de00ec32188c51d32099c77383a507b60484a068a9513e6189201dc2690022229c179811103923c8412f95c3028a00ec98a88cf241a1c542dd403b811217d41348011001204440e4825f114e0bcc79084c920de2234448860d00961ad47b285db028a0094175801d00ae4c9405891a70182277c01d94e70896322400985bb0ff2141c298856481630bac00e9027087102260f68363113209a400880090222072412f88a705e6570c0a280250132015c7908089016216dc05c81f0816319b4460924b016107c645382f31e420d8c44d8751204e00a412f814505d600742db85b3241a539c98a966525160ea41ed838b03e650346338a9715361fe46e98e2505c21cbc6d88bff18423e945c341ed84d2004400481110392097c0a2802505d6229c00e809900ae0bcc0f687a5206a398c79081f1083a3a642db85b3011202d481e920d29ce322498a966507520f6c1c5940d18ce2a5c54d8a9d0ff227646e98e2512d60b846d886371b8e2e5c5cd8fa516e5097e17982eb003a4d5430481ed07f607c61e488a70fce099c14b825f05dd072617982cb022309a400888a7003a0bcc00c81c90e0232fc0f8826f27da044475a41f180aa1df41ba41c983920bcc1348011004a229c004809900ae07c4014935506c63d94193966324aa2a544f9904504de02246fc844683e3072417982690022098c0e6c06f2d3607c4031931480df1c2c03741c984d2004401288a7003a002404c805705e6086c0e681c9041a4d1452c845508ca598c1bc8a95194627cc7649207064a0c7c09086290a061f2c3fc8b012a611196008801d09a22c64622875f17411156134801104360074232426984d211541af84ff2626075c232c2f3116218c437e95c304de0de2231c58d05e622c479096c301c511764f9864708b7000c3114455a62609a445a86310dfa45f2227cbb117222dd45d982198bd60862134c2f304d201543be84231c9909a6134835f09fe086c0a2844e84d30bcc134878311622684381960a889f0bcc7014269916a09a4a2c444b813241d44af8c1d17ee307c5cd8c090e1e308a134c8b104d10446088882c84d320bc45a82f31d7e32a4b6881451c3e09a2205c9031ef62a64721887f1d5904462058110888f229c9ba8ca3074910e61e491ff24f110a66f0871e883b229c2c6927f2d861c2407195132469009645a800911f6009450540238bba1d7471c40218042008c18243478b660b342dd40898c86229c441841d080a007445a80090112523430c8053068e3d9421484392a8654c446b8a9704b25d4221cc7fb0256401a214c01d2c1d0d1e1798f210b1a488cb61933280a7014c1a343e9a91a0fa456e92fa883b190c20cc925130d10260648bee880f0f744b8903728d5101602b8c5e87f73a6415e42bb85765c22018c6cf0b82150c01843f78fae1bf43e18e410f82472c9f043eb8e164a6a1f3c5f3210108de3ba823687c31bfc28f43b5a0de23041da43bb919e0ed6345823e8693203c493834911e50ece40791cc871b14b43e042638cde098a0c0cec91c3206040aa9614867b158ca6f86ba85b3207c454870b1d864dcc0e785591c390b3e37d8e770f02108a15ec14522160cf215dd2690171026604c8bb6856f0af40c385630025090613682670962004c283850f18a9078e1fd903083731e640dc411185e60adc15d8c89073e118c1974099813221ec619406f85f2496a02ac77f0df601543ef806f02224b2a087c15b031104163bf86fb092a3a3467a8fab1f76071c3bf86fb00de01543a387ab10e901be24a8e8d0efe01bc08781050eb216f42e49440820b1dfc37d810500a904463049440821f078c24a8e8d0efe33d47d5880d24e90416304902280df1dfc37d8055059e21cc3bf86fb00aa078c24a8e8d19ea3eac93a85a3020a01bc1c685a71c2e16342c7814510d6012495c850102be159c870810f0d0645441bb410f8ff21f3440f944105b2015c00881030132488443f85c3176a2ec47bd82d120fa2a62082c49501ee212c05e909e80df168c0f184951d1a1dfc67a8fab24ea1fe4560858d10e621ac37d8055020a0b6c3f98241009240f483383b3074e2ac469780d310f62f6462f8c2518ae2e2c5f7806f180504162d181e30efe125437d8055020a0ed483441058b461dfc0f186fb00aa51040da80e915a20dbc088810f020a45ec88c43b38b46169c0f184951d1a1dfc67a8fab24ea385c43586fb00aa4ebcb8083b30a020ed61678048876705e40bf869f158234cc425858524761bcc1d2947108364544a20438d8efe1bec5bc84951d1a1dfc67a82151f550de63e487c329be157479f433d828a16cc2db8491241a01a216ec8b107fa330c17d814107ca44841368012845741bc32d83b505f63d0208dd3310d49045e4548aef11f21f0c1ca858d0f861f04ae881cf1686123c05585d881e31c0c454822a81af5d1c5d68419022e2f5406b80f100922e4c5bb88b5003a00245eb8bd105ba2f2c08d802b11422f3cb4383e717990b7645a8009003a1f3a08dc8b500122f4406b8b77179617ac00e8bd717ba242c08b8bd502360bc45e693211c4d046e45a800917a200745eb8bdd1216045c5ea80d716ee190c32d874113e9045e1dd80f101ae046c48a81168237046c08b962f1a16))) (q (q (ReplayFast.packedGroup 6 0x9479095c31c9a1c0c3df806f0742055c04481230b6616dc15e924b0a62539c17884c903963c2c94b817903921ad44a493e6839722c401e8eb72b861c0c01281571e42022400b826702460af417884c9028a16dca73920d1c9a16cc925853100de1efc028826d0072587c9a186b5037a07262b28189001d048e01e8eb711623c840ab8089004a051472685f50c0a048c589906e824700f475b812283773934054417f81964bba0bcc45308b222620abc03d1d6e005c1338e99024700440a28e4d043901be00b803d1d6e0514726826700de027674c942a80df22c401e8eb72b86051400b8e4d07261ecc467942a80a309b413388b107fa289498480130ab644845a7839b24c5005e01e8eb71162005c02888712cce0bea028c8b11e4205041f24017807a3adc4588051002e014e79080a5074d005e00b8051007a3adc0a288b110e20bec3e584710b661834946903d0891005e028803d1162009406b864323f201bc0348053052a32343ed9119073e0e74008867110e2005c81e81b50f960c448698a9f00ae2abc43f939b03e1014e75b88b1047e1f0c99283c310e21c240528fb680a3014c028806f8a7614b43e24051807a22c402991f900a1014e01e8eb7028a22c42db85bb0c1249cc6334051807a3adc0a288b100d2014464292f10fba2c8c2dd85b90c0a19c2028c03d00d221c437e8ee7015100f64588025007a0e5c1cc817f1e4201440a28141014a570c03e8e4d00de014c091809d0222323433689f91305048e1e785bb0c12319a04ec03d072e01440a28e4d285501be01e839700a20514726823c80a322c401e83971e420e64b61870b0b1e465403290fd00de4d0c0f180511972208431896d080a322c4b61858d004a01bc1ff858f2686015c008803d232a0e5c0f1842502ae57d404c870b1e420e6409083db01ae335c17285030aa202747b28629146e27cc4f18a952cc623ec47f8901284e3dd40288b83183a4c6c656406f807a0e6445896c30b1e0e5c790870b232a019487e817f004a014c29782e513f220cc08881ca807b0f6c458802501ae00f409196c30e1609bc903858d030606ec93d8b6507d64a249ba80670a5614a43fc938f0026078ca1b81791e16015c04e801d1eca397c8d4882d11c229dc54b8a9913c6390c0e4806f039a07cc3a192f304424aac128830e84432ec45d9919b172101be45896c30b1a006466a820f0f161314b7b806f0c1209120e4c8b12d8616340128a612e0a3af40f981cc8377048c903826f11625b0c65181bb03c60f14a1c942a8377048c9038ca311625b0c2c6826f0e16006401e80991c3e06ec0e49437104a0b9441981cbada218c415084ae839300441b380572106598c54a845d248506ee09192071946387c0af95f51e1600f40c1826f0e1600644588025036a18144fc85bd0a2a14bc875805319720274a6f96d1017e137466a8104830709bc02e84f6824700f44588025028a072c0c18f210e120e5409185f50616014c3e5847108ea143c9118ce70b724d5c2ea8a4f03921aec36d933c824722c40c18f21072a0e2438481cb028a00f404c83db0246007401c906f022252347b2805711b62a544f981bb0442190c46087c90457140c311422180720094837931512ee2d8c58941bb82f2290c30681ba824722c40c18f21072a1c240e5803d0132009400882210f961f243fc80531972104c08180570246295c54a89f30456190ca62942a8457000c43f86230d122ed2110c0111162060c79081cb007a0f6c238850f0392015c09189590c8607c448191a483e3140c04c887f176a1a2491391ba8247009400880d70c0a183409141c9882610440074183828a22c417d8c8503061efc1d281f1039205146bd8025007241bc4628089162507c645882fb028a32140c187bf074a07248379325118a14ac9114183830604440e441ed976a2bac5d9418383da051464282fb039600944fc81c92b1a3a640f88013030642a49068c8d262a0e2c3e241f191620ad4aca8ca30f8907b60a28c850e0635ec0e5802500a6104c54994de8397072c9a1801103c622c479087090a1e0e543e483010c624c4a0e5d343039305146bd80a8825b17d471740a9a626004204ec6050de1014e3719192807b22c42c796c3007a163c45881e328a2144432c93090c820f0c13382b7074a21c4af0403d9162163cb61822b00220ff40158025232600f431f85131af6087201ec8b10b1e5b0c1158011261255fc6bd9312804b0bcc012802b1166163c1fe80571e422b548228e4d0cb6194432c9309013a0504008958904ce4ffc4a6965b2af6441464483a51f160f6c00983a92dd229949238fa52b3100960e48011004a22b4096840f05e6014c1b183292d1e0514b7a9355036a3c84150846301520354a738ccd039600f42db41cb82c619c429b85b9007b176cabd96e92b3257f401e9310839304440124053804a014c088c92520dd014e088814500a6009409681b50842072420788ad05e62d646668157002e0cbc1598ca9044104460298025115a103c0da82f304c604420e4c16307b10446764870b04de3382029c025081e04b420c805301633b2470c81551c3e0a22029c025115a0bcc7908419081e04b40da81452b8602247618e4d12220b0c55285bb0c122bc492582211e16072a012c2690022072402980248113051430691ac8077) (ReplayFast.packedGroup 6 0xf44588f210e120e6c01f87c908e201448fc903a80a3003c4588f2107361c2401f87c908e2142428196c300a2048403283470132014c00b87f90c8619c4837811111f6015c7b295750c4d019600788b11e420e6c384803f0f9211c430285b902164a3201fc00f11623c841cd803d007e47e46469119285500fe007803f0b7616cc0a982cc807f22c4790848d0912123c01f8c8d285500fe00b87ad0f9a003c1cd80530ff200f4458802501ae018c884806f0262181430686e31022015c7b287f720de4d0c47d88d7152e2a644f189611c8629841f482290e9a2ad472f400f91625b0c00b803d004a019c790800f0f5e1eb41ce829500ba328c01f848d091e01a4a0e87f703de057c66988131092213442385b7044a225c2748d4e807f16ec2d9815f0599003e458803d002e019c79096c300ca058401f85b90b7603ec302860d001d03ee0ac906e807f123407d8068801f18242ed8051013200440298367004a1c2445880eb1e42005c3fc803d0c8616ac3388421194e1424a72803f09361584265881f101a015c00793ff0316235c54b8a9b12c2389453786d11839058645896c3007a005c033805100ca1c24946860d021605840b2826700d21234653942a82cb1c24458839d0f92338423885b280a3014464b4161a0de49a40acc8c51d32099c1ce412390fe0042085c8b100a6005c3fc80390ca64d2c01c860d004a035c08581232d4e0ccc0ac4123821602640da805721a600e4004860d004a035c43f812322c20566b699246824706d402b90d30012482c75e9221097a2c7c205410ba1a602768d2800880cb22c401e801700ce1c24b618053004a01940af8161017a05641ce82dd119e03ac13687bd03920272007c01106ce1fe406b80570d6a0624408800f27fe208446b8af92b321c64988409d916200f400b80671e42014c01f8ce70ac2181430484cb0026207c10e4065807a005c03388b100ca11c43de91f90b75019601e801700ce014c0328609013a0444319882509962d44a15409d80a6009401e801700ce1c2445880650c1a03ac30285db2d861f2402880991e420e3ca7287f901ae015c35a8f65013a233c0b285bb0022062c247810b034a524c5058a9703e22a6a085c01100ae183430285db0ff220449ff959902fe257a04ec5ab02ba00fc0c48561001d019603185b705020272029c017007a22c4012858d2d86048c029806500fa019a032c58d0bea339c03180650e121224247847108de105ca7285d50ba2461405e93691eba036c2b186ba80cf22c40dd4053824622c42c696c3002e00f40298069025a019c08581bb85f637ac642410b91621634b61812300a601a40968067002e1fe47908709091a1424911803f038a329ca7292df251a3a64971849b0966130400980db19ba19cc18180571ac20cf446b96c7152e2b2c6e9872d2bf9019e45880a51e421c24284956880a7048c458858d2d8617d401e826700ce16cc552805301f721c417d84712931019e01e858d0bea048c07d83c904ce019c45880250376441443882fb2932325cb6d84750ce217542e8859702161b6c44c41bb807a16342fa812301f60f241c881ba81f7099c458839f073a21c417d9499192e11d407d4123916216342fa8017007a1ebc95a839d00de323488c80a880df018c8fc885a802f00f445880251d6e051400b826700de21c417d81230bea06140e5806919ce1224247846f082e02f404e843a839714ec50f41858f8231ec2848ce700d1048e00b806f05f621c401e8eb704ce22c40918c7b194e07320abc8b10775048e00b806f07360e3c17d8871007a3adc028826d028a22c40128157001e08f423781230072587c1da8c8d0d6a16ec0e5815901d60622091c06f05f608f4237801704da055c0078123073621c401e8eb700a2099c0a288b1004a09142dd85b30c0a182430684cb01d64a340c2818900ca1ad41058d8900da08fc3fb424580de0bec11e846f002e09b40ab800f073621c401e8eb700a2099c0a288b1004a4b8c29d817900d21824306815d099603ac0c486b5041636240369603047f22344da423d802e1edc03782fb16a2073210ec6b5031107c64f18e2504b629820e6c01700de0e3c17d803d004a50ac01c906f076a2c4c0e5c60d24d1055e00b87b700de0bec01e8eb700a2099c0a28157039a2d4423f9313091212340e541cd88de12fc2dd86310139072e0088009003a587c35a946e82af00940ab803920de1f7c64680bd1625055e00b87b700de0bec4588157164607320abc7d72855048e00b806f07360e3c17d8871007a3adc028826d04ce0514458802526864a5c09186b502ae183407581cb0b5e4a340ac81890026143c3e081cd839a00fa0e5c02500de21c4458803d1d6e051400b826700a20bec1c7812302ae183407592970d6a0e6c13681cb0b7607c43e085090a1e01a4b0e800e83e300f475b8145039616ec012806f10e222c400b826700a20bec1c7812302ae183407592970d6a4d0c1cd826d0f6e14ec01f806902ba062400981cd897e45a20e5c06f05f64d0c0e4c48f2855055e9a18179091a2c8c63d815700d2251c2db815d112a2164ac341798b66341429d838c82af4d0c2468b2318f601a44a391e910b22252091d3430c0a4b8c325894921a616cc2db928d164631ec42c91e880df00f475b801700a209b413381451162)) (q (ReplayFast.packedGroup 6 0x2d2483680990ff2267c3398747096a083ca6c8081031218ec0ae81bc8303228c3dc8703003a021460e805714161e2c0b480ef17f6003c064804b0e7e060c06b94d71662278c04c8a9705622d240c0887483071e2c1b182de83031c0c00787f9133e094c79e4169810a2e0c0b48ebd010a06040b08b8302d259a400e8bfb001e03240a8805714160f8c7eb940d152e374cade82e0830305a40bfc02902c105a60428b9f02c20074acf8bfb001e03244418bb902d230ec0ba8151080905d683887fb1f465c6a0b4c08502c20a0cadf4165941e0b120b0c011010a53320a8c925010a346cadf413b810a04c45dc8881187221fc4838010826302140988457174630445de8b8702760564627413b8e1e0bf46224131801e03240988b9b176a30245bf87ed07560564611892326960b446498fb1114224943218a0112ce2322098c13102760544acf8b7502b300740914151805602640cd8151002200744928bbf1102346c58c41518bba246cb8a413b98260074ab241318056026433a8923026200443238aeb2ac904c641796ab0056026445089250262346caa14131924620bc33a85dd260e15cc5758a2d01ea190c721819b11921f3479b412f805602640428bfb172e2ffc5fa8bb117ee21fc9838011145a00744928a1918023e2c7958b7a821716fc06f803d01ae04bc2df80df007a035c0448131005602645df887f00220684492810a826300ac04c80df009a02146888131124a00440918b9117722ecc5ba8647192504c604488a9021504be5d8887f0022044645089251d1d042e6bc843102d21e9206fc0df010a2ef4a98887f051e06aa06fc88301be101407dc2fd2a61037e5d18bff01ae0cec00780c90112313c042960d015241c45de40a9801e117a044c01d0022543c00e80850152022492140a9803a02768d2801081132a4c2fa91b90f1e021404e90350111027600e80110b8600740088a9319f6439406085f52372015c233800f019238d44ff899510fe113a044c08901ad0216004809d010a469204ec0df0c0a003c0648009036a015c04e80fb01525c1c3cb95bd01ae10cc085845f10fe2ec47ab82c10372012c08886fb220e0bfc1098621049a4b8c21e4111813a09d4054410ba682002207dc0a9013a18140da80570012003cb8395bd01ae3f0c21980fb013246ec54b89e310fe32b45ba40fb8ca210f418c409d8c0a002445a810b0152027407d887f28b2170c37e81110b1e431432888af0632164c43a81c7014d044616881b500ae16fc00780c900120ec41f1809923762a744b58435066235a480540fb8012042c43f8bb507ea398c07d410d915e0262085c0a9001206d402b805510fe088c29a40fb81be1b841fa86fd001e03240da8057001221fc5708b9117662ec49778bbf128a010c16883e3086a27fc4fd89c11a4e3714b8d81f30ff2392c80340df8a1a02a698980088113007404483312aaa35da044c01d0022015c43f808928562e445d88bb90fae59e425690e50546123c582809881130074008887f060e078201ec089060e00f45cd80a9268601ccacc40a981120c1c01e8b9b115200ac00780a90dfa18c43cb84610e3e58444a9855b1b8102a61839751007b3ea42fa80a50152037c17880fb007a16c4a8840fb8bea043467d40df805256f418a40c78bea35e4218913d01621e5c0c69510816317d42c685b72446448c1784089811219cc11381b5060e003c06488a91aa620cc0548487183a2fdc1b389231eee02c40084089844e06d4183800f019222a404480a5015230745fb8c2312463ddc88180b187522494ae940a99152003c2c685f501521bf4318810d15de16e439281c7293a029a054c5f5014a1e9477b8d77062a0dba052c8a9036a003c419892d101e037c7ca83f711e616342fa8cdf056a0abc633902b19ce1f6a044c8a903fa089c00780c9005602640da8307084a4d0c49889f71f5200445bf8c09299630743f6834100860224052882f101e4d8c479964707b614fc8fd89e51a8a32dc11a823304ee0b5c84e872e814b307499f8c231f9e117452340898322031c1f781270626278c4bd4085836a0024481805680fb18243ca81ac80df395c185970080cf1bec0a88ca505da087a032c04d2259014e64a8b6880a319e422e8f9a807f4834097403d8bea163409685b9093211bc20b40398d9e1b442b9876c804b4dc41b79266802f1df43818e4b1dc2024c96087ca801f009401e80170ff2014c007858f013205147648e1902aa048401c803f20de4d0c0888c8d11f6015c52c8b6514ae140c8268a94807f00e401e800f028a38642c78ec902aa585404281210306060404c8053002e1fe400883670162354c02b805116ca140c01f8629257227cc7ba8a9508e5014688c9312807f015c1b387f90a06254c31485bd146e27cc3048dd3152a235c9ff8901101a59e41704039807a003c0a28e190b1e3b240aa961502ea060c0c0860500721bcc4a480b0801f005c01e88b12d86003c01f82fb1af6321403e81410f760e7c0288065007202a2032c0650cda50aa032d3250ce1014645896c3007e022400780a5190a0f3c304804b00a6050400b813b0dc618147b285bb0902015c01e82fb0f760e7c0128703102235ec3fc80d7260650ac837934311f622444468a5715f2093c54b8afd2c5a350450b8b9f17362a445cc403f801e) (ReplayFast.packedGroup 6 0x390c67880e1260e550a070c7fb17ee302460f89a5085a3f74093812515e90186005809f274a02bc0158099124a018204fc0af00164d540758089013e00ecb5480e12ea2550c2b980f5110205fa070c00b018619cc089409f815e002c0619355000e03ac042800f00ae04c40708099114a196c2c7840301ce3c9404f40e7801e03240758b7d17ea3024a8b962081c3003c0648057000e03ac33c809f16fa3b945fa40af8016030c0038085189e2ef4b0680ae81874d5475e804b018502be0059355110600fc02580c3015e101417e812a81870d8c003878b0a9502be00780c901d62ffc6108b872a12588201fc00701d6021400780c9274a3af4ade8bff15b6115c6108c11188a15cc2ee803b00ae25341f1951d1f5a5ad454c8a9b0132390c71289630c8a192434284a115e900ee4928122801700fc0058f8b11f600ec0158099124a004403082fd2a4d018607580110c8e02141b38007003650ac43f806103d900ee01f800b1f1600ec47d8007003640d430680eb010a003c0648057129a0f8ca068a9d12d602bc030900b1f422e8c5cc8b9b08a21fec01140af801e0324003808507c6503454c8e43152a27cc54b8dd300061d4407597512e9654c41db82d121561fec41f8ab717763f74b3d81f70f9a1f4c0579671013102be4c086288077001c00d80eb010a2ffc5d88bf70eaa21fc008892500ae1fec01181db0705002e01f8049015e002c01d812f00fa0e0a01dc00718022ffc07583b70092015c05287fb00fa008c5fa400b809200fc0038085001e032401d95ff0016015c05283e300fa402a005c0af01d600ec5ba85e10336001c5df8b91007e2ef43af80852bfe2adc1db8e630092003c064802b013204ec061807d177603844ff8a03138225846e98e250d0e003456c85c50a4212a406281ff10aa002a070c2d101d6003c0648ac507520ec400889251142574a01dc0eb015e0edc024803f01c204ec01d807d2e95038600380eb010a003c0648057141654747d1883a807702bc7318049007e001c0158099027601f47ac852501d6248c00780c907560edc0cd85e1007612144c980c313fe280c4e0896110fe3894a98868715b2119429084a90b8a03140ec8855227102be024803f000e003c064888318422ed45fb8b9b184605d4202813b00fa4d3a01fc00701d60214007803f00ae282c07080af0efa1bec81a8423194a400c24080e7176a2dfc6048bf71736308c865883a81cf03ac044877d00ae021450580e7176221fc26f801081cf03ac1db8007010a003c064906d152e2a7450b896b107658e45c8894516ea41945df40af81c2003c064803f00ae02145058729000e03aca158acf116a029481a801b2ea20edcba581a3015e187caa190ab05a2236c40085730bba2adc5dd8a991536390c712884520a21a143e88af4814b0294a1540e1807e001c0428a7d061a04144a680a5916a5d4400780c900ae0214505800701d60edcba581a305260e0c85588db28062dd201fc03f061a0414a55403f807e1df405294ab1f15029601f8085001e02944358873028a1cec1d7888f02c9029601f877d00560214007870311522bc440f8ec305b2193c0fa8925111a425c0bc408980a6062c5bf403f810a108c01f40538bba060201fc02b001e1c0c578881f1d860b643a2825303e900ee4918fb0803b2e445d98b75177e4344110400781121e0c003892d01e1001e0448783003a004400780c901d6021402b8a0b007650ac001887f0c9a01545d883e3000e035c0698053067618342f6848f136600fc2c680e71aaa10ec04c89f300cf190c33c8622807f015437d8ca500ce07cc07b8a4d230a0262003c01d0022021400780c9007621fc5d8864d2856015c044878301d6001c81a83672876119a003c7830862163437d85ed02d601bc24780e50e6e3a9401f87db000d00ee0448783014a00ec0709230814b022475e80851416015c007801d002205640754089801e007400880eb010a029402b8a0b01120df4098815981ae10cc0ac845f10fe41520acc23901d504c60428a0b00ae003c00880c901d65ac49aa85f510fe2ec45de8bb3176a0f8c4c44089826202140528057003a0044075942b10fe19345de81590ce619e41b38a5919ba02642fa808920c65a341f384950cba155c86b415997620214505805701d6003c064951b28762a5c5ba89e30a9e359457f4131803a5552052c01d0022021400780c900564d4449680a50bb617d43068131246205644684131826226ea052c92d26a239ec3ce8089014a04c6075812f1f1604c20c5c5eb1811060e0158098830317845be417f95422ff204fc7fb28da2a5c54d82591c4a027c5bf416181d6191c57597151802066cacf415183322d5a075c08502c230f40758b9f17f6003c0648bb902a2015c0ba924318760054adf4169810a00a42fa827881d705fc0758161803a0582075c085030203aca668011124a5aa4adf40eb81d6003c0648057010a2fec1f18a0b281a2a5c6e98fd7030205a404c840326aa0b820b4c0eb00ae02145058181187a30ec60e81690b3a4d54606418181d6021460e816901de003c63694d713c62a5c0a88057141650320a8c085299a054400840eb80da0214075815da99a0042075c085183a015c00780c917f60f8c505878b02d203bc38188a3030228d40ee841b29ae03ac4f18a972376)))) (q (q (q (ReplayFast.packedGroup 6 0x176c02980678e463aba012c961004900a600e800b01ae019cac780292b7a2eea033c00b01ae005c00780c907ba00740758067177601bc02b95bd070d01be00b8bb5003a002c075802b2b7a33da014c00b01ae005c5da8007177e0074075958f2cd22ecc037802900ad01be00e96691766005c0374067802e2ed400580d7001e03241ee801d01d6220c0338405005633dcb348bb300df3af40708bbc80cf002c00b8bb5000e2efc00e80eb070e59a45d980299d8e3af45de401d802e003c00580d7000e03ac04280c9003a015c5058fc300520294ba8974b0706006c1db89cd06760b4408f90ab15322a7418e8ab71776390c4b5876b226a05341d6897d252a0922014c00f0192007402b800b002e3f0c0428a0b01ae001c075802917622fdc5cb89cd066a2a5c4d789e30efa01e40f981328053007402b80170016035c00380852d4e00a45df85c70a6a376402a877d09e100a600b800b000e021400780c900c2026401488b680c3001c042800f080500a600780c90756002c06b96a7003a000c02b80171f86021450580eb110619e46ab8a4d1ec642ac4d18a97152a2a7411780a11736049c4b089ed13e625ac1c0862312e20a940e086cb004b080c103401d802e002c00380eb010a003c064802b013222dc00e802900aa009447d892500222b841b3864708ba27f4523945b22ba4d02014c01d002e002c0308bbb10fa00a2030c01d002e002c43f802982f6004200ec0fb000e003c00580850e520074abc8010803b007400580d7001e03240158007002e021445b89251142241cae983a907063ddcba5401d8016003c064802b000e005c04288b701d6040c49189070705005e003808500c200745ff80170f1601b4aa4401780c200745ff8bb1001600a4015888117fa3f4438184af1152207c3598017217100a600580d700c22ec45cb8335003a2ffc007858d0bea03ac042805714163f0c43f8d550022000c1c1861f13e6342404189dd07a6019c04c401d803a01845fa800718022ec42df800b01ae03ac042800f01921ca43ae803d10fe015c50580111fe63f4c0148a99172e07f41de4061803a16fc00580d7000e02140308729007a01bc014894d018d01be00780c90016035c030801d0b7e1ca401e8057010a282c1ee858d0bea001c07596a70a6a02a46aa83ab1076288c4f6801b00423f4c8b29497152e3a744f184a3093e05ba030c5f5003a018403780df2da60232037c06f00c216342fa801d00160214684877d0df6395c89284c110fe004401489dd0d9a0f4c02685b11d3219bc4608b0f1c01020e00380850056139c4a6406f80c22ef43be84e70efa021c00580d3003a01342fa858d0df6395c89284c100de34240038085129a01ac15580832e1a0afcadc4087803a2ecc0038bbf0016035c00780c907ba03ac04280292b9a55240088b75005602645708647212101860578bbd01462eec0038bbf010a57fc00580d7001e03242c696a701a62e4443e801100c244d41d48703114621d4a4e8087017a323498a83ed014d018600580d7001e032444189ff13f6278c6938060810f16342fa801d0016021400785b719ca04b42dc8499003258942608e112b864d5c06d862f21f2021c45486ba815f02bc0519748815f0074003822701be149400580d70666003c06483dd01d6220c4918fa113fe27ec4f1887f1a4e0044030c2b9219a101200ec01d00521e7c156942a803b00742fe800b000e02140308d771dee0dbc2a2942a80c300742d0802b0016003c3ca942b124a22840848cdf104e5274ae9961f1a0e4ad4a39401d8016001c02b801d00c21e243ca931307be0a4a030c0850016015c00e858d000e10c46bb894d06de0a7400d8cd107bd007600380850f3e5522005c00b00c20074104820526ae33740fc88f911ee130c26080e501c621b49bf8ff70612223c9b6401d80c2007407d4061803a002c003808500c2023481a828f06ca02bc0b487a4811b2ef4003808510fe0044014804901be1f3ca984061810a002c2fa800700c200444a68d0926250186005858d0bea1c0c4518ca90e6e130462683230ba9007600e800b0bea00a4b83942a803b002c03084cf0b1a1ca400380eb010a003c064804d011a015c50585f51a22544487280c101861fec00e8bb110fe06ac1c1401d87c600745a48fa31afd030e00380eb001e0324600959f177e2e946d591830431023603084cf0e52042c005406180c20234a1540af8016021481a8d1109d637b2046c007001617d40429707051e01243e7956480c31ca40058007001e03240148061053a042c5d98bf518262e640ba805680c3002c01488b50b1a17d4030800b000e03ac042800f0192015c505829307065d2c0d187fb02ea23645dd8a9d011a5952030c1110017001c075808500164d5406180af00c22ec45da8bbf0b8e2ecc2ee875d0ae6038402b900704b210aa070c0eb000e2efc2b98bb50bba02142e395ff176200ac04c816101ea00440cd8925274a2dd2030c00b000e03ac03088fb10125aa4070892307050386003829280c302bc0059355000e03ac042800f0192220c030801b1802567caf58c131846121c044809f080a00ac04c945902c22494b548292813f0f8c7d24061801e0324057800b01864d5400380eb010a027c9d282e32b7a1d440308057129a5ad404c8f672a3a2a5c54c89611ba6) (ReplayFast.packedGroup 6 0x251c498801100ae006c6b585f50b1a552472b833106be516489280d7093621fc92192ef172225142b985eb0086017c26c401b800e005c49e800902ee490c0038017127a00449a08009000e1df437d801d02ee3e0c00b88fb127a004449880570036035c1af8d690bb6251ca2c85730052026407c8a2680370d9c004801d001e03247968a9713c6258443f8bb517722dd42ee85f91ea1005e00e84cf0012001c0bb877d1f0610c468485db24ce0cc468e80d714fe1bec65281f3002e2ed42e38b752cae36f2004c01d099e001c00492cd0022006c4a38ec11eea008401c850d0f1e22542ed887f00ed008600389471eea007426785f51ee635e4218945f062e0634058401b8012003c457802f004a008400d87a100720a7c31693f28073002400392cd285500be004801d099e001c01790d30c0a43fa012c0090056001c966801100ae00740128039176a2ef4b368bbe8073001c96681228053163c007831901764e0c82c40258012001c966815c803700240158057000e4b3400889010d82003c7c18d772a920d7c58e4009800e4d0c008950f003600243608883004a101400389f7002200a401d803901ae3b0400e84cf10fe298a01dc009122e4882014c09900120044323801b0d820d9c00e80071106009420289f7005200e4a87922115d64d0201cc007203a5bac0db402991060094202801b003a133c06b803d0036035c04c80090022191c3608367000e220c012840513ee0074267805b12c221fc524922b22ba2c849108ec11721009600d8009003a003c064802501ae0fc401c801110fe24045da8989177900960039343000e0d7c00d8011004a075ca15402580120074a8792212cda4d0200dc0070bea009468c80112a1e026400480070bea009468c80110c8e345c47d945f0052015c33c801d0036119c4fa94588037015c00385f51a2e23ec68c801128be026400d87fb00a1009600486c10052015c2fa8007001e009403a8f831eea35840088751128e21fc9648216804b003c004802900ae17d400e84cf000e0324a8882f121ca0a8c29b8ac309324c8c01c8011120205cca5e4009804a00240104017802e001a004c009116a06d402b85fb000e252400e84cf001e03246bc8f750862361405883692a22198c0c6848f294248f447f9220804b026400e84cf000e003c0648021036a015c18d8bb5177a434c3448d850c0a2dd406b92c90bca0fc4b9b879a8043001c00b8bb8803b0084012801d0c1200e400380e9285500e69a18006803b001c4988d6f0052007460f40299f52001a010c02100523034a7a80088053001c0148055061a24f4a1540298c12001c2df802906d20dac024807d007206d4adf4039800e2cac304802906be003c1b583690192015c01c8009297a23fca6d4039800e4d0cabd4029800e2b3444c8d43129255ea010c021004a001c3048d1906be2b34a154025800e4d0ca7a80108043001c0108075002221fc5d9800700ea0044b4993128043035c0038021004a4d0c02485bf005201f4a154029820a50aa012c0d70042003c06483b7000e220c5cc805316fa032c1a08025013246dcb9b8a31080a27a44988cad06260f6c0fe8edb18210096003800f019200ac9668071002224040484021801e03241db86c1000e3b041b4808f00a62df40658021013200ac966807128960fc451588da8043001c7608369011e304c00780c9236e258454b802100ae242c4e64021800e0da40478073181e007643e800a802f21fc005d3430021001e00780c91106021400580d7002e00740108bb117ee1d540148b7b0196001c5fa8a1511f638b401d8404800f005c0108bf701d600a45bd85e10016035c06580850eaa001c007802511f6282c08189e7013222848db8a2f145a1bdc65b8e450ff201b45ff89072aba2902012c0070042300407584cf002e2fdc0148b7b0bc2002c06b80cb010a1d545d8801d001e03244418e2d080a00ac04c803b004a46dc4508a2d12c228bc7218a490dee00e472286430ff223243e68d870ed21ec45fe4029802e00845fb800718022ec400e80eb010a003c0148057141621fc008966917ea1774b5a803f02da0262014c01d00de009604e8021803a005c00580d711060094202802100520db475e808f007b00f46104029804203ac0038017001e0324005808511060094202802b116e248c04c80290756035c1ee801d16fe3c340cd8a03080e21fc7128011124a28540448c092d822672010c00b01ae00a4199800f01920eac04389d9004225844f180eb1106009420283dd003a0edc77c830f011a020c5c3805b04021e7c10185db1dee119a046c883004a1014036c06d0039021e4418025080a003c0758029019200ac00380170016021445b892310fe004406b83dd13fe414c4838f590107220c0128405005221fc008801d00df24949d2402580522204012800b01ae03ac003948f00520ccc00780c907560f7400e8227002e021460f8c4727ee2b5c59689cd012237645c28a97152a2a7406880cf12c227b44b58381054a0704b348c0f0bba081c030c7fb04b10096012801711a602140308f64804b002c0078025003a005c04295bd0d25009600580d701d6001ca4780290666003c06483ab07ba00741138883076e027c4e680912b3e2a5c54a8a9d045e03440678dd913da21fc4b582a5070200440e095bd004a)) (q (ReplayFast.packedGroup 6 0x247c0228e791be61f343fc88a90dfa1f0c52e8ac11faa016a01dc183008a01440b48bb1177e247c24a816f17221b045da837f0b8e504c5408a791506390c41b8e2527be126c27c8567205239e436787cd186e00ea0b7c6c10f32419c28085331d5d033e5dc805101aa17a4067416b80422efa0b4d3370141059619f806f067602120b1c83f0a46210a0b0caa31baa4c320aec1330299048e3848122823f1d7c08f41158ab6045207bc4e501ed0566031826a829f186428a40998c7e02620a6c6390131052e31d80988283050404c4149906a026209cc139013104fe09f8098828f196c04c413d8d56026209dc695013104ce288809882631a9c04c412f8a260262096c50b0131020604080988257163c04c4125914a0262091c5910309047e4868706823b21cca2941158c2215da089c33b0959044648690aa821724845a94109914e5a92082c79318d100ce48e803282071dcc4e540fb826a5a0207cd05d094d03de6908b2e81eb0be40a340f18e120712076c58d05a903ae30592e481d316441d140e791625b0a072c8b107d5038e2c683e681c319b487640df85f2098a06dc9291ce1035e17b814481ab56b402840d3aab2015a066d46308090116638805080575d14042401190f63da45d8835716ea00440688bb2802303345da80d30b8e0dfc5d8835716ea2ee44908f69044e032498b80a1110e00445e2802b013233641a584791c724aec1538a2912c227cc524845b0c8648a45df87fd008900465d8835716ea24847b480c9066203543fc8d210696401c4c4879307b6417c76b832d091e004206ace6111ae2ef454b896d12c2167a066cbb106ae2dd45dc8f6901920cc406e8a1b0b320b1c5d980d506961d8406681f301be1fe406b80e1196e1ccc24d80da81bf03247b48bb106ae2dd419880dd1436166406a80cd01be4c04179821101b62d0c79e40e1a60204d41798bb112422a649dc8fc70ce6546a06fcf69019208445d8835716ea036c7e381870abe053a06dcded0191033619880c91ed22ec41ab8b7501ba033419680d71bda0324179886d10e20cc47b48bb106ae2dd406e8a1b0b3203545a191471e79035e0648bb106ae2dd415b8fc681ab08549b0832d10e204d4260939d056e1762069c5bf0b8e0dfc7b480c903e608541a580d317661d8423c40d39ed22ec41ab8b7501a34c5c033c0a10c16019a067c35b1765033606e83610655001e00383528193001c1eb40c7800e0d0a061c00728f902ee0038b38809f001c02740b1800e13ba057c00721c502a600395c6814b001c8b740a3800e50d2050c0072881027e0038c6a813b001c9ec4095800e4fe2048c007265d023e00390a6811b001c78d4089800e2b92043c00706ed02160038ba68107001c61f407d800e2b8a03bc007180501d6003894e80e7001c1b94071800e0dc2037c00717b101b60038c5680bf001c62e405b800e254202bc0071829014e0038c2480a3001c5e0404d800e2e2a021c0070f4d00fe0038c50807b001c6244025800e1ea2010c00700420094221403b9786191c5dc403984a61d1201ac4b7096610540a54025901e22a41a489270fb2109c6ca8035079a00946944035924e109c3ec88a90692203c015816307a20a34143835125e21c24683930a805f29740a4402591e614b49694021901e22a401586fd0fae00943e08021126600bc91980351bca156c4a98b02806b00840d8802f804224cc45486fd101e1f5c3e0802500564f842bc8953005e58fc00984132bad00be0108933101e1f5c01293e10af222a437e87c1005615fc23d851511ee2f7c36e82610309008601088a9004a09b440787d707d61bf43e0802f0826004c2878ac6805f0084012880f0fae22a41f586fd0f820904017905f0e4a1e4c270402f9152203c3eb86fd0f8200ac4a9855b26ed008601a88a9101e008449a88f0804322a437e880f0fae1f040158025007a2cdc392895300761e448e587930ea200e401a8021005e0dfc04c93e1197a23ec3158a79106e21dc2be403d91521bf440787d70f8200ac012803b0f22472c01c802f0f2600841bf82b515e251fc1d98877121d00ee3eb86fd007500e645486fd101e1f5c3e08025005600e43c8803b8e42124c82f403991521bf440787d70f8200948e5813d11521bf440787d70f82472c01a802f004a1e4c02680391bca24d48d0947f06424354a0a8863166e09c4226872501da04742d781148073001c40786fd11521f5c3e091cb004a4f844939440806b00bc45486fd101e1f5c3e080250056156c01a89532b9d00be40786fd1152009401788f900720e5457740399152203c01788f92c7e1f5c37e8025166e1c847f08791022d00be3eb880f0dfa297445487c1004a00ac66f86b1012a254c75991cb10c21e4c581402990ee2f0a010c0070dfa203c3eb802900422972014c8a90dfa203c3eb87c1005600a42948551239614543c884d4805322a437e880f0fae1f0401c8e41000e305461f8503184a2ce40148c51257603340174039804a1f5c4078927172a4f82017c0070056026459c8c5d1ebe188a014d1750ef6094a012c7d727d500864939444803b08ec12392bc80374e049ee4017800e2394601401183ca0352007c60b0359002e43d95ef1761002647d91d6800f001c0059313001200742678007001e03243be86fb02ee3e0c00b88fb127a) (ReplayFast.packedGroup 6 0x132079c13b0242052a06ec5bd0b6602d4437886b0e4a233c02880c91a19036e24a806d007e35f439280b1010a075466540c58b1a1c9493f81e91d3202b646780aba46e16ea04ece410f260b9c9e0871e813722844939229069a38ca00fc027003d01ee0cd90532122101c501861d273d001e04288d300de02940fe806f00ee001c0b28dae80e71c04660405f8dfe110202ec6fb0f025a7a02dc58d1f81012e1d483b92312017a024c145265200640e181e5010e0082022c6fb045a229c03a877b084639da020c13d0262004a01dc14d29620262019c60b1b4900be67c8ba50ef2304a013c415105208240f34021875e02b4195401f841243dc47c929323b2004a006c0a1006600c4006801f0e0a00640108bb9114224a406d90fb005e009a019c81f001900c6006881f001a00c407b80c2806300845dc803112520282018c00d00621e04061403180422ee400690fb00a2007c23b87051b22589443b887511422f0a017d62527aa21d423b874e803f05ac00f80a0804f046c47a401f82d200340108bb9105e00c45dd801f11421e0449486fb0cd65b2c74989c700ba34040af87810df6015407690b121660dd42dd807300960bb438e819c803f00845dc80270f9a007a013c16917622e4416880510eea3da40188bbb00422ee401384cf123e20bc050933924b21994494802f1a021fcc0ad888b0bb61a8a017ca8512d62a0472188a112525b2c1d483d4804f009c0064021801a0084013cbb300aa030a010c0510bd2133c0b486c100222ec4490800d0e52060c4698021177e1dcc4458a831c4a00bc02d80270ce619ec33b97391d9a00cc3e6800d0e0622a4944881f004205a42c68aef0076190c30d8db0806717a4490877311162a047218a0500660b24405403b8f86233c9448b3a804f05a43608021005e016c02885e9176224840088bbf0ee6222c5418e25001a207c38188a90e522adc08180270c86066c5ba803b176a4cb421d8aef0bee27144ac87c318f6073c05c403b8bd224843b9888b1506389401381930206190c2b9952f03063efc542896b14f220dc5408e4311a64f7c2508739137a202c1548830805f01442f4816917622484360801100422efc3b9888b1506389453c88371502390c006881f0e062adc0c18a0f087e2ed42e3802f20a24f7c7df87cd0e7100d601088a90306168407085f3082a0fec04e87e719be5384130814f0e121f0a018c87900a100360618021014200345dc89291a3500a638f87250f322b0200fd33901410036028816917622efc48f8045177a2adc0c186c1002200345d985e90ae6222c5408a791506390c50c88371c4a4c1c5da8029003e1fe49d880310ce61b540cd85f716e900c637e8116803f15cc2f4891f1be620f442182c9003e128c01a867b12e625bc0188151033615c4ac040318dae149c32489ac803f15cc48f8843059209ec6f985e909b2134c2b88975003d00a6022805102d22ec45df891f0d8200440068bb30bd2222c5418e25150228647218573030600c4113803b09b2134c014827b108615c44ba82c9003f009c36b867b0cee192400f4029801a4ec437e88a90ff259bc014403b830600345d98bbd008a01440b48bb1177e247c36080110bd2222c53c8837260e2ed45418e251502390c24d84a300764ec4014403b8ae601442f4891f156e210cb3e80358ae61b547df8150805300c40c1800d17662ef4022805102d22ec45df891f0d8200442f4888b14f220dc9838bb50ff222a437e873114ba016c01487252bbe07942cc8875024602aa014c8a90f8231ec29580288063060c0068bb3177a0114028816917622efc48f86c1002217a44458a79106e4c1c5da8a811432390c2b98b9102e608841aa84810ff21f3426988a90dfa126c63d87c114ba14ac02d8029a65a04749d9400d82d20144360801117622efc48f8045177a2adc0c180290082003401d8b9105a200d45da837f0b8e222c5408a7915062a147218d45106e38944b58235046e4f7c8db81fb0e5637cc6d6827f00622724324817112f900d6014804500a205a45d88bbf123e003401d8049172201040c184950d8200445de80351b8a26fc6a289c113e62a04536888b02e6000c36486c50c4500d60f981fd175a037401a85d50bae16640a18cde807701040c1849502d2014436080111762011c3cc8b7501aa066c4458a79150620dc4cc8e2501fe02d407186c100a22ed42e393df0dd61b52006c0290082060c022805102d22ec45df891f0d8200442ed800d1116011c5418b75133238940cd80ff016a17cc5da82f50c8601ea014c183008a01440b48bb1177e247c24a86c1002200a42ed888b001a1e642f98a831c4a29e441b85db0d8201445da85c727be126c27d860b0ace34dc5ba400d808a01440b48bb1177e247c36080110bb6222c542896b1506389453c8837150235145de8ab703062e4416885f3176a171c9ef91b70d0e12a43058b75033636cc562800d1c0a065c06286d50a422aa442a864725520f02014c183008a01440b48bb1177e247c24a86c1002205bc01d85bf0052222c05080f30b42038481492b3029d00a60228bbd1502390c6a281730ace13e425b84b3276205a45d88bbf17220b44028801100521bf44548b9103063f549cb81d51582053c11887c3013607cc0fe86e3038e4ea45d64173972201440b48bb1177e))) (q (q (ReplayFast.packedGroup 6 0x36007803300175324057800b14f2349c0618665006e228c3ef89770dfa1fe43e087c321860a1c5a691e110f60032005c00b02a100ce092800101861bf4332800f1a3600cc09793cc801f030c332800f00ff181c03f400f8002030c33287df12ee0f2499283cb092e445c00785ba80b71bec73b403b8cca031c4bb40379ef623645fb83e317c500ce01d814d0dbe16da007d06f0cca1bb437486df1146233c1e59325207a16bc86b8c890212141c009840d031100365e2842f17690006000866523ba1f7c061400590f60032000c6650002181c02d800f127e487c6e785810df206bc0d48005215e00dc07f91f107a2215c143829109123bf4897886301723cfca18400f80b6000400786650876423424480b9017a0384034858d0c0e228c0198c8d0e1609943e487c32692053c09d8e230296537ca14400f80b6000405a807700de1014036805101860154007803f13a2021205ad4c900b6000405a80c2806741bc4518033138a4c9a05ac055001e21ec29a405b92b6000433280bf00ee029420280511146032c20480b500a60dec21d805b017a4c5464683d11d260a1c08680e90dfa1f0c9a487c90ff2053c07989a4816b02fc028807700020294202802300de032c20483ab00da015c06186fd016a21cc095814523765c843448a9503e604444f680850702079499a40b58cca25dc74987df0dfa03a438683ab1146181c0118efd07a6027405a80b90ea209943e187f91d5236bc54b8a95153a27646e989ed12d60c141c0907107e606fa065c6070cca49a406580530b1a10ec07380b88197181c33280c312ee1f7c03f93250256125c8dd8a5301b902fe00086070cca03dc2df858d0876016c05e88a3262a32340658e9307a20a1c08680e90dfa1f249a4814f017e04ec37895850295043684b924b0f9103dea6486650002181c06180f71f86008c086812b265a46ec54b8d9d02a204c62f18ea0821b19944bb8e930fbe1bf407488a30c0e008c77e809d0172099443d87c317662ed43fc85e31d5234ac0a840f78fbe1bf44bb807f264a0514994849703ca1c7c00a804281971994303932d01ce0aea03fc8a70b660f4c24b8717264d0006000866500fe01dc03780a5080a032c029908f0185032e0268ed913c62a5c8dd812b019334b4061407f8002180c06181b910f60782000c95b0cca0004052840500fe16342f881410b66030c2c98497114625dc37e87df0192027203fc05100de013403b8665015e014c77c80cb13c2278c67f89ed152e049406189770dfa1f7c1d480c708120e048078b488003199403f88a3000216345ae85f10b66030c4bb86fd0fbe164c24b815f00d2032614387c9012f4d240a7400180fe1994061897729920ea43ef86fd004602bc0a88a791a4e29ec4f688a300023f0c75491bb0ff2480c5f140018752008c0578151150626640008a8512d629e469393250a2e21ec8958131237604342a680c917ed01fe0118665024a04ac0a080af02a229e46938c9100fe25dc37e87df018e03dc7978ea90ce61fe40a587c302aa0a1c1e8407f80460504057815114f23244693812b024a199404b80c701ee3cbc339814b029a40f403f409780460504057815114f23244693812b024a1994466931502a603dc79786730296025c0a641538256048c09c9097276a052a0a8c87b111627bc5df40c7825604943329325018e331488790930131050609581250cca2d7409d903d0295032621a80c9086d04c65bf91bb171d03260c780c8821b316c8dd8c2281ef301c5c78bdd17e635cc61440ef9ef6235c33c8c1c81a727cc11540d1870a16ea01cc633103e00e2066c2cf028a021c10d83ae819306544d640c78256031c81e8099029614ac9da40c7825616dc2dd86df0a560532045c08b00ba125c74c9418813b01a474c85b702be233a04bc14702564c544bb815300ff425c2dd407d821a04b43e440678272019c7a18140804703240118b950141019e086812f0e121f02011c0c3018e03dc0338022806f182c6b340238046028401b8083005a032201bc09d0142054407b80c90d8200dc03e81250256233c69481010e0604b43e08099077e053203ec15b019a008c36080a102a200dc04a8409026203dc064806d121619e47968a9b1c4a2a544f68a9712c20fc402b85730d8201f40778425114604044678053013e0ea482886810d221b547df838100fe095c04b40378142008c03680570ae6056c066890b0d8203dc09880c90c86051c0808053013e477c5248a4512c2349c01b409d81420464064408b8df637a2018c8ad04da209c3e140238186008c0638131067200c45e2808b0f261e04803408b8192022c22280a08117054406380230ff20324173885f12820282011c0a1018e054407b80c9004606cc4a086c710d20274061402381ee032408080d101a6031c0988339006238a40a880f701922ed4061808b1772171c01180151779022e4a186650c0e359c24b808a82a3054406140f782620d1407b8050816f01f44b2804f016e22e20adc169019101fe3608053013e1a0403f41518fbe0282068c34501a2031a0a1c689094a179a09ec10d12ee05340968d28826301bc43d8bac824704e404c4047869e00aa007c79900aa011c007411b90f6116c33c8bb8822f1bec9e693c51fb60f82081c6fb12da1e04a2b871e81ff21ac8f740f7866e) (ReplayFast.packedGroup 6 0x342fb88a1293a1bf4577858d00261f7c4bb843b1d2602e404e811d1686530a00cc0050002030c03b8007013601b40088013007e1bf43ef80570306020c02980bb257601645168643143225dc65084810e3e1c94068804303ca0512009c18308121bf43ef88a100a2207c01087c30b1a00649f181cf00de527400680a70bee10ec03582611d31004637e87df1142004400d858d190a123c02f80f100861624009810912ee1424992401b807e015c03681830106014402980bb257601645148a2d0c86288c50c804b1942120438f8725008607540f2801d028a008c07e85ba80231bf4018881f0042162c072858d0032006a006c3dd0756020c02b8573009a023403d40078186000400387df1a361bf47208074800f001420280010106014403b80c311461f7c68d86fd00ea003420483ab07c6001c6ab8a9513da0e0412a87c90f864d24427805f0e3e125c0a74007800a014403b800d08120eac00080c31a3601d437e87df114610140a3812b004e25dc01f8e9301a2123c00880250e6e021401f807707c602a400389e10ff227b490140258dfa1f7c4518793020a3b5c03981492c22052c8e581df00810046202840907c6015c041898900a5003600080c31a3601d437e87df000a10140418077004a00fc00680110b1a49fc0378113010a1e4c76b871f03d2125c74c95ec802300040028083080a003433c80c31a3601d4012803f0dfa1f7c451805700a6027c252930712c625841ed80a5152e0bcc077800f2cc63b9c3fc932507963d240f587931dc100160028010805f04d4247805f018a010a010c6fd103e1f0c319803921861e048d58ac101260f8409a873a802f0bcc9f7832e80271bf43ef88a103063a64336826702b2577c9a4848f029d004600b887b018600843f48013000200445e28bb9177a033c0178baf0066355c54b8a951b3a27cc445811b0ec21d8c3218bb31722390463f85ad10d247da019c02f0002030c01087e9019e004c09281470256233c1d48033092a02ac63f403382562f145d783e3177a2ee40088bb30ec2222c0858a7916ea349ca8d86730b8e052c0a685f7087650a40be8b430bad00be00080c300421fa40678bb900260044453802f0066426c5d94033978a2ef43b0888b14f2349c41b9277260e2eb499686fd1ced00be000800d82560032009c87b00250096061877b0fd2017c82b87eb00aa00044538045264a0bec4678e9901be017414582852726069c07c8e9b13f20742009c0c300aa00843bd87e900be378c3f586fb000200445e28bb31772033c0128baf07c6009c33c8d59152e2a544f18d9d13e638c4001811b172218a43218073020a03b4090920d0026472407d881680271dec02a80ed0fd201cc02f86fb0fd6041490685b7175e2f1420d8bad1f3a01e406081f3016621b47cc96ef1a1e067c46780130b9a043a013c77b0fd2017c6f190570fd61bec02a8125028e04ac4678af30522055404e8823101a052ca218b4d0e91009606180550002229c0229325119e3a6433785ab0b6201740f0807100c9008600080c300ea346a00fc8a10b1a41142f9803506063bec3714019803e0824013813511f213049b385d8801f236c46b83db0ff2055a006c147114e41bc03a87d923124c94096809900ce04fc408400ba07a4a349744001800248544ad800b0cca17c42c680010186164cb50400b800219940058603168a0034437886b028a030c24a85bd2ad6003c07582db2be601a4994857b0386090ca56811524a9003e00586030cca030c24a85bd001a0514a8292b8801b0324005c001001601dc202806d00a2014c007886f10e604ac0a28689001a10241d583e320da044454a808513da08341c0825503a60794061400d828a04ac439886f00a60144036805700ee00043328021152e2a746e9896b003200343038033010a023c3bb82d1004a00fc02187fb094a050c08f873301821f340f98429065d00960a288730846086c024804b265210d438d83db05a50036435805300ae0004066800d007d0066095805300da015c01e8019004a00fc2528160804b04ac0a28021152e258434488730846086c01283611e1e4d8420680c10b96126c56940218d12598a00cc1450032014c095887300da015c057816d007e108c10d80250042091c07a400f8016101403b80010cca003c061802f0c0e03a477e83d30b6604d405c80bd0e26024438d94dd222d00be20483e300a601440368057015e013401786890b3a258c088803f093625b4042402f88120f8c02883ab00a601b402b8125005e2a5c54a8a9d13da25ac05190710242021404c90c312da018401f402f824a0f8c036971b11b61fec33987df12ee00fc0ae8103022d003e029806d080a015c33288a70186016c01f807f001b02bc0b6803a80170004061800d10de21ac439812b028a4cb4005800f299200dc54b8d9d005e0d8410681e506560c9c0e980d919de0ad40094037806e1a243fc946d0fbe1f048618d9e801f002c303800d265a030c0008033005e29e4693800f2991012638b82da80670514439886f06c208340f283272652552c8d482db0e2e092a017c02f0262504a007c12b0d12598c0a2400b801a04ac0618001001621cc3ef8048801b030c0008665001e003430380e91dfa0f4c2d98135017202f438d8713092e024488b81d304ba52b420f81a91cfd)) (q (ReplayFast.packedGroup 5 0x1c20280090186005c042806d0002228c3ef86fd0016014c05d800d002610240018015088a006c01f875115821fec98687c326922a5c54a882d1ba627cc14c81f72cf61b4c3148129024e013a009c0c30fbe00041e383f905e63b9c74c918880232e54000400b802e030c00588a300021634080801b278a5c9c0f5813500c64a3407180188017001c03780230186005c0428009080a020c0068679001610241f88f2d002a2a5c58a803e8017001c20280830186003433c8001020201343ef88a3001201b41e38095001e190c74c866f1536099c712800b1f9e038c02b4007800e4cdc0004007a992001c061800d828e000400989771a52125c0969396800f030c000800d003a0d7400b827d000e002445187df0202111400d837f0ea22b0438d87c90f864d2481487f90802004454b8a9512c236744f9888b0236011c00a864317722ed408c8e5515b2182c6e1401d802e003406180070012000445187df0dfa0404222837f0ea250cc53c8d2701de1fe43e18ac11faa125400cc0150231004646b8b3f01dd003600c80c300021f7c37e801300362b04006807d028e1c9a006c8a301861f7c37e80130032006c56087c30ff200042228751001a001c00480110cf2235c43d8a9701aa394a00dc7df00023f541f08497092a04d46948119231e035c4bb4019802e030c00380090002228c3ef86fd088a1d4400d837f286629e469380190232125401487c30ff23c9c077812b028e04f200dc0c30dfa1f7c451800100320464847849501c6038460c81470cde00a494680968033005406140178186004e37e87df114600046be808b02310046003887b177100160a38001078e004498a80050101004600083c71146233c98a8123025e04cc3db82fb03c63532006c3590055001e0168000800b04e49034001800223ec68d80c28003030c0028077000e228404d800d092a01543ef8d1b0dfa3f540148d7d0f861fe4371882711d2041c008806f000221cc193832f01b2021a000c007030600144508001018601dc028809b001a1f7c37e849500521f0c3718d1b1afa01547ea8827020e23a40ea87f9010a023c0b3801100de005c20483ab003e014c05d806d05a2306428180b1007e0a6c9e280ad026a07ac321846904e6188c51b8a39147a27646e98e4312d60c1439681f72c76058c25580b68023015406d400d800a00040618007013601b445080770fbe1bf4008801300322bbc01780c30dfa001c450801915de1634000800500ee026c03680110026060c20487df00a201bca4e800d0bee006c33683ed023a56e4a89401b80320004002807700a2001c0c180c3013601b4008840900de) (ReplayFast.packedGroup 2 0x508001005a0004003800312560222001c0070106005c042800300de000420280c3172a1f7c37e8445001a01b400487510cf200142048f2d002a2a5c01f8dd3026d00160028001078e228c467800f0c863a6454a80d32931001e0088006800700045ca8001266e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223158 : (runProg 6 (evenMask 217) (s2223158,get4 s2223158 0) p2223158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h58 h90 h106 h117 h123
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223158 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2814,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z913,Z3617,Z913,Z913⟩,⟨Z1565,Z4098,Z1565,Z1565⟩,Z2259⟩,⟨⟨(R u71 Z310 71),(R u58 (R u57 Z2955 57) 58),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1077 6),Z3862,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1693,Z2389⟩,⟨⟨Z554,Z3267,Z554,Z554⟩,⟨(R u58 Z1287 58),Z3949,(R u58 Z1287 58),(R u58 Z1287 58)⟩,Z1851,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z727 71),Z3385,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4023,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2054,Z2677⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u117 Z2844 117),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z947,Z3670,Z947,Z947⟩,⟨Z1585,Z4126,Z1585,Z1585⟩,Z2291⟩,⟨⟨(R u1 Z379 1),(R u121 Z3132 121),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1120 7),Z3896,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1751,Z2415⟩,⟨⟨Z580,Z3283,Z580,Z580⟩,⟨Z1356,Z3967,Z1356,Z1356⟩,(R u6 Z1920 6),(R Z2589 u122 122)⟩,⟨⟨Z763,Z3446,Z763,Z763⟩,⟨Z1477,Z4041,Z1477,Z1477⟩,(R u106 Z2145 106),Z2694⟩⟩,⟨⟨⟨Z141,Z2883,Z141,Z141⟩,⟨Z985,Z3746,Z985,Z985⟩,⟨Z1615,Z4145,Z1615,Z1615⟩,Z2328⟩,⟨⟨Z474,Z3198,Z474,Z474⟩,⟨Z1163,Z3912,Z1163,Z1163⟩,Z1786,Z2435⟩,⟨⟨Z625,Z3305,Z625,Z625⟩,⟨Z1383,Z3985,Z1383,Z1383⟩,(R u7 Z1962 7),Z2636⟩,⟨⟨(R u1 Z804 1),Z3510,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1506,(R Z4060 u90 90),Z1506,Z1506⟩,(R (R Z2191 u41 41) u59 59),(R u117 Z2747 117)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2908,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u117 Z1034 117),Z3817,(R u117 Z1034 117),(R u117 Z1034 117)⟩,⟨Z1636,Z4167,Z1636,Z1636⟩,Z2365⟩,⟨⟨Z513,(R (R Z3237 u59 59) u61 61),Z513,Z513⟩,⟨Z1200,Z3932,Z1200,Z1200⟩,Z1828,Z2471⟩,⟨⟨(R u70 Z677 70),Z3328,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1409,Z4004,Z1409,Z1409⟩,(R u71 Z2003 71),Z2655⟩,⟨⟨Z870,Z3574,Z870,Z870⟩,⟨Z1537,Z4078,Z1537,Z1537⟩,Z2230,(R u117 Z2785 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2829 u53 53),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,Z3632,Z924,Z924⟩,⟨Z1570,Z4103,Z1570,Z1570⟩,(R u106 Z2263 106)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u58 Z3068 58),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1093 70),Z3868,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u106 Z1721 106),Z2394⟩,⟨⟨Z561,Z3271,Z561,Z561⟩,⟨Z1328,Z3953,Z1328,Z1328⟩,(R u117 Z1884 117),(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨Z735,Z3422,Z735,Z735⟩,⟨Z1455,Z4028,Z1455,Z1455⟩,Z2062,Z2681⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2849,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z957,Z3718,Z957,Z957⟩,⟨Z1590,Z4131,Z1590,Z1590⟩,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨(R u65 Z405 65),(R u121 (R u117 Z3142 117) 121),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1130 7),Z3900,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1760,Z2420⟩,⟨⟨Z599,Z3293,Z599,Z599⟩,⟨(R Z1371 u123 123),Z3973,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u70 Z1935 70),Z2594⟩,⟨⟨Z772,Z3469,Z772,Z772⟩,⟨Z1481,Z4046,Z1481,Z1481⟩,(R u106 Z2152 106),Z2699⟩⟩,⟨⟨⟨Z188,Z2887,Z188,Z188⟩,⟨Z998,Z3760,Z998,Z998⟩,⟨Z1619,Z4150,Z1619,Z1619⟩,Z2333⟩,⟨⟨Z481,(R Z3205 u122 122),Z481,Z481⟩,⟨Z1172,Z3916,Z1172,Z1172⟩,Z1796,Z2446⟩,⟨⟨Z633,Z3309,Z633,Z633⟩,⟨Z1387,Z3990,Z1387,Z1387⟩,(R u7 Z1974 7),Z2643⟩,⟨⟨(R u65 Z830 65),Z3517,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1516,Z4064,Z1516,Z1516⟩,(R Z2195 u59 59),(R u117 Z2751 117)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u121 Z2939 121),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1041,Z3826,Z1041,Z1041⟩,Z1640,Z2369⟩,⟨⟨Z522,Z3246,Z522,Z522⟩,⟨Z1210,Z3936,Z1210,Z1210⟩,Z1834,Z2478⟩,⟨⟨(R u7 Z688 7),Z3337,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1419,Z4010,Z1419,Z1419⟩,Z2016,Z2659⟩,⟨⟨Z884,Z3579,Z884,Z884⟩,⟨Z1541,Z4083,Z1541,Z1541⟩,Z2240,Z2790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u117 Z2835 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z929,Z3651,Z929,Z929⟩,⟨Z1575,Z4107,Z1575,Z1575⟩,Z2267⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3097,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1100 70),Z3880,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u106 Z1730 106),Z2399⟩,⟨⟨Z567,Z3275,Z567,Z567⟩,⟨(R (R Z1345 u25 25) u59 59),Z3959,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u117 Z1892 117),(R Z2564 u49 49)⟩,⟨⟨Z746,Z3432,Z746,Z746⟩,⟨Z1460,(R Z4032 u90 90),Z1460,Z1460⟩,(R u121 (R u106 Z2098 106) 121),Z2685⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2861,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,Z3724,Z973,Z973⟩,⟨Z1607,Z4136,Z1607,Z1607⟩,Z2306⟩,⟨⟨(R u65 Z412 65),(R u121 (R u117 Z3149 117) 121),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1146 71),Z3904,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1772,Z2425⟩,⟨⟨Z609,Z3297,Z609,Z609⟩,⟨Z1375,Z3977,Z1375,Z1375⟩,(R u70 Z1944 70),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z781,Z3495,Z781,Z781⟩,⟨Z1485,(R Z4050 u90 90),Z1485,Z1485⟩,(R u106 Z2161 106),(R u117 Z2732 117)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2892,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1002,Z3764,Z1002,Z1002⟩,⟨Z1623,Z4155,Z1623,Z1623⟩,(R u106 Z2356 106)⟩,⟨⟨Z493,(R Z3210 u122 122),Z493,Z493⟩,⟨Z1181,Z3922,Z1181,Z1181⟩,Z1805,Z2458⟩,⟨⟨(R u70 Z661 70),Z3316,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1391,Z3996,Z1391,Z1391⟩,(R u71 Z1988 71),Z2647⟩,⟨⟨(R u65 Z837 65),Z3546,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R Z1528 u90 90),Z4069,(R Z1528 u90 90),(R Z1528 u90 90)⟩,(R Z2217 u123 123),Z2765⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u121 Z2943 121),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1051 u69 69),Z3830,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1673 65),Z2379⟩,⟨⟨Z528,(R Z3258 u123 123),Z528,Z528⟩,⟨Z1215,Z3941,Z1215,Z1215⟩,Z1839,Z2483⟩,⟨⟨(R u7 Z703 7),Z3372,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1423 u90 90),Z4014,(R Z1423 u90 90),(R Z1423 u90 90)⟩,Z2025,Z2663⟩,⟨⟨(R Z897 u90 90),Z3595,(R Z897 u90 90),(R Z897 u90 90)⟩,⟨Z1547,Z4088,Z1547,Z1547⟩,(R u106 Z2250 106),Z2794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2839,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z937,Z3656,Z937,Z937⟩,⟨Z1581,Z4112,Z1581,Z1581⟩,Z2276⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3101 u122 122) u123 123),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1110,Z3884,Z1110,Z1110⟩,Z1742,Z2411⟩,⟨⟨Z576,Z3279,Z576,Z576⟩,⟨Z1349,Z3963,Z1349,Z1349⟩,(R u6 Z1909 6),Z2580⟩,⟨⟨Z755,Z3437,Z755,Z755⟩,⟨Z1468,Z4036,Z1468,Z1468⟩,(R u121 Z2106 121),Z2689⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2875,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z979,Z3738,Z979,Z979⟩,⟨Z1611,Z4140,Z1611,Z1611⟩,Z2323⟩,⟨⟨(R u106 Z451 106),Z3178,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u71 Z1153 71),(R Z3908 u90 90),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1778,Z2431⟩,⟨⟨Z616,Z3301,Z616,Z616⟩,⟨Z1379,Z3981,Z1379,Z1379⟩,(R u70 Z1950 70),Z2623⟩,⟨⟨Z789,Z3503,Z789,Z789⟩,⟨Z1494,(R Z4055 u90 90),Z1494,Z1494⟩,(R (R u106 Z2167 106) u122 122),(R u117 Z2738 117)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2898,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z1025 u5 5),Z3789,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1629,Z4163,Z1629,Z1629⟩,(R u106 Z2360 106)⟩,⟨⟨Z506,(R (R Z3233 u59 59) u61 61),Z506,Z506⟩,⟨Z1190,Z3926,Z1190,Z1190⟩,Z1824,Z2462⟩,⟨⟨(R u70 Z670 70),Z3320,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1395,Z4000,Z1395,Z1395⟩,(R u71 Z1997 71),Z2651⟩,⟨⟨Z856,Z3566,Z856,Z856⟩,⟨(R Z1533 u90 90),Z4074,(R Z1533 u90 90),(R Z1533 u90 90)⟩,(R Z2222 u123 123),(R u117 Z2781 117)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u58 (R u57 Z2948 57) 58),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1071 6),Z3858,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1682 65),Z2385⟩,⟨⟨Z550,(R Z3263 u123 123),Z550,Z550⟩,⟨(R u121 Z1260 121),Z3945,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1847,Z2487⟩,⟨⟨(R u71 Z720 71),Z3378,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1428,Z4018,Z1428,Z1428⟩,Z2045,Z2667⟩,⟨⟨Z903,Z3613,Z903,Z903⟩,⟨Z1561,Z4093,Z1561,Z1561⟩,Z2254,Z2806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2815,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z916,Z3618,Z916,Z916⟩,⟨Z1566,Z4099,Z1566,Z1566⟩,(R u106 Z2260 106)⟩,⟨⟨(R u71 Z311 71),Z3052,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1086 70),Z3863,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1696,Z2390⟩,⟨⟨Z555,Z3268,Z555,Z555⟩,⟨(R u58 Z1289 58),Z3950,(R u58 Z1289 58),(R u58 Z1289 58)⟩,Z1852,(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨(R u71 Z729 71),Z3386,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4024,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2059,Z2678⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u117 Z2845 117),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z949,Z3684,Z949,Z949⟩,⟨Z1586,Z4128,Z1586,Z1586⟩,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨(R u65 Z396 65),(R u121 (R u117 Z3136 117) 121),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1122 7),Z3897,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1752,Z2416⟩,⟨⟨Z581,Z3284,Z581,Z581⟩,⟨Z1362,Z3968,Z1362,Z1362⟩,(R u6 Z1921 6),(R Z2591 u122 122)⟩,⟨⟨Z766,Z3462,Z766,Z766⟩,⟨Z1478,Z4042,Z1478,Z1478⟩,(R u106 Z2147 106),Z2695⟩⟩,⟨⟨⟨Z161,Z2884,Z161,Z161⟩,⟨Z987,Z3756,Z987,Z987⟩,⟨Z1616,Z4146,Z1616,Z1616⟩,Z2329⟩,⟨⟨Z477,Z3199,Z477,Z477⟩,⟨Z1167,Z3913,Z1167,Z1167⟩,Z1789,Z2439⟩,⟨⟨(R Z627 u69 69),Z3306,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1384,Z3986,Z1384,Z1384⟩,(R u7 Z1965 7),Z2639⟩,⟨⟨(R u65 Z821 65),Z3512,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1509,(R Z4061 u90 90),Z1509,Z1509⟩,(R Z2192 u41 41),(R u117 Z2748 117)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2909,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1035,Z3823,Z1035,Z1035⟩,Z1637,(R u106 Z2366 106)⟩,⟨⟨Z516,Z3239,Z516,Z516⟩,⟨Z1202,Z3933,Z1202,Z1202⟩,Z1829,Z2472⟩,⟨⟨(R u70 Z679 70),Z3331,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1410,Z4007,Z1410,Z1410⟩,(R u71 Z2004 71),Z2656⟩,⟨⟨Z872,Z3575,Z872,Z872⟩,⟨Z1538,Z4080,Z1538,Z1538⟩,Z2231,(R u117 Z2786 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2832 u53 53),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z925,Z3641,Z925,Z925⟩,⟨Z1571,Z4104,Z1571,Z1571⟩,(R u106 Z2264 106)⟩,⟨⟨Z315,(R Z3077 u59 59),Z315,Z315⟩,⟨(R u70 Z1095 70),Z3874,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1722,Z2395⟩,⟨⟨Z563,Z3272,Z563,Z563⟩,⟨Z1330,Z3954,Z1330,Z1330⟩,(R u117 Z1886 117),(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨Z739,Z3424,Z739,Z739⟩,⟨Z1456,Z4029,Z1456,Z1456⟩,Z2063,Z2682⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2850,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z958,Z3719,Z958,Z958⟩,⟨Z1595,Z4132,Z1595,Z1595⟩,Z2303⟩,⟨⟨(R u65 Z408 65),(R u121 Z3143 121),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1139 71),Z3901,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1763,Z2421⟩,⟨⟨(R Z601 u5 5),Z3294,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1372 u123 123),Z3974,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u70 Z1938 70),Z2613⟩,⟨⟨Z775,Z3470,Z775,Z775⟩,⟨Z1482,Z4047,Z1482,Z1482⟩,(R u106 Z2154 106),(R u117 Z2728 117)⟩⟩,⟨⟨⟨Z189,Z2888,Z189,Z189⟩,⟨Z999,Z3761,Z999,Z999⟩,⟨Z1620,Z4151,Z1620,Z1620⟩,Z2343⟩,⟨⟨Z484,(R Z3206 u122 122),Z484,Z484⟩,⟨Z1174,Z3919,Z1174,Z1174⟩,Z1797,Z2448⟩,⟨⟨(R u6 Z635 6),Z3310,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1388,Z3991,Z1388,Z1388⟩,(R u7 Z1977 7),(R Z2644 u123 123)⟩,⟨⟨(R u65 Z832 65),Z3519,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1517,Z4065,Z1517,Z1517⟩,(R (R Z2196 u41 41) u59 59),(R u117 Z2752 117)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u121 Z2940 121),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u117 Z1043 117),Z3827,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u1 Z1644 1),Z2371⟩,⟨⟨Z524,Z3247,Z524,Z524⟩,⟨Z1212,Z3937,Z1212,Z1212⟩,Z1835,Z2479⟩,⟨⟨(R u7 Z691 7),Z3339,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1420,Z4011,Z1420,Z1420⟩,Z2019,Z2660⟩,⟨⟨(R Z892 u90 90),Z3589,(R Z892 u90 90),(R Z892 u90 90)⟩,⟨Z1543,Z4084,Z1543,Z1543⟩,Z2241,Z2791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u117 Z2836 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z931,Z3652,Z931,Z931⟩,⟨Z1576,Z4109,Z1576,Z1576⟩,Z2268⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3098,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1102 70),Z3881,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1731,Z2401⟩,⟨⟨Z568,Z3276,Z568,Z568⟩,⟨(R (R Z1346 u25 25) u59 59),Z3960,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u117 Z1895 117),Z2570⟩,⟨⟨Z749,Z3433,Z749,Z749⟩,⟨Z1462,Z4033,Z1462,Z1462⟩,(R u121 (R u106 Z2100 106) 121),Z2686⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2862,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z975,Z3733,Z975,Z975⟩,⟨Z1608,Z4137,Z1608,Z1608⟩,Z2307⟩,⟨⟨Z417,(R u121 Z3150 121),Z417,Z417⟩,⟨(R u71 Z1148 71),Z3905,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1774,Z2427⟩,⟨⟨Z610,Z3298,Z610,Z610⟩,⟨Z1376,Z3978,Z1376,Z1376⟩,(R u70 Z1946 70),(R Z2619 u59 59)⟩,⟨⟨Z784,Z3498,Z784,Z784⟩,⟨Z1488,(R Z4051 u90 90),Z1488,Z1488⟩,(R (R u106 Z2164 106) u122 122),(R u117 Z2733 117)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2894,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1003,Z3775,Z1003,Z1003⟩,⟨Z1625,Z4156,Z1625,Z1625⟩,Z2357⟩,⟨⟨Z500,Z3211,Z500,Z500⟩,⟨Z1184,Z3923,Z1184,Z1184⟩,Z1820,Z2459⟩,⟨⟨(R u70 Z664 70),Z3317,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1392,Z3997,Z1392,Z1392⟩,(R u71 Z1991 71),Z2648⟩,⟨⟨Z840,Z3550,Z840,Z840⟩,⟨(R Z1529 u90 90),Z4070,(R Z1529 u90 90),(R Z1529 u90 90)⟩,(R Z2219 u123 123),Z2766⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u121 Z2944 121),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1057,Z3831,Z1057,Z1057⟩,(R u65 Z1676 65),Z2382⟩,⟨⟨Z533,(R Z3259 u123 123),Z533,Z533⟩,⟨(R u121 Z1255 121),Z3942,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1840,Z2484⟩,⟨⟨Z709,Z3373,Z709,Z709⟩,⟨(R Z1424 u90 90),Z4015,(R Z1424 u90 90),(R Z1424 u90 90)⟩,Z2028,Z2664⟩,⟨⟨Z898,Z3596,Z898,Z898⟩,⟨Z1549,Z4089,Z1549,Z1549⟩,(R u106 Z2251 106),Z2796⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2840,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z939,Z3658,Z939,Z939⟩,⟨Z1582,Z4123,Z1582,Z1582⟩,Z2278⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3102 u122 122) u123 123),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1113 7),Z3885,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1746,Z2412⟩,⟨⟨Z577,Z3280,Z577,Z577⟩,⟨Z1350,Z3964,Z1350,Z1350⟩,(R u6 Z1914 6),Z2583⟩,⟨⟨Z758,Z3439,Z758,Z758⟩,⟨Z1471,Z4038,Z1471,Z1471⟩,(R u121 Z2107 121),Z2690⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2878,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z981,Z3739,Z981,Z981⟩,⟨Z1612,Z4141,Z1612,Z1612⟩,Z2325⟩,⟨⟨(R u106 Z454 106),(R Z3182 u61 61),(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u71 Z1155 71),Z3909,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1780,Z2432⟩,⟨⟨Z618,Z3302,Z618,Z618⟩,⟨Z1380,Z3982,Z1380,Z1380⟩,(R u70 Z1951 70),Z2624⟩,⟨⟨Z790,Z3505,Z790,Z790⟩,⟨Z1496,(R Z4056 u90 90),Z1496,Z1496⟩,(R (R u106 Z2168 106) u122 122),(R u117 Z2739 117)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2900,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3791,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,⟨Z1633,Z4164,Z1633,Z1633⟩,(R u106 Z2361 106)⟩,⟨⟨Z507,(R (R Z3234 u59 59) u61 61),Z507,Z507⟩,⟨Z1194,Z3927,Z1194,Z1194⟩,Z1825,Z2464⟩,⟨⟨(R u70 Z673 70),Z3322,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1406,Z4001,Z1406,Z1406⟩,(R u71 Z1999 71),Z2652⟩,⟨⟨Z858,Z3568,Z858,Z858⟩,⟨Z1534,Z4075,Z1534,Z1534⟩,Z2223,(R u117 Z2782 117)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u58 (R u57 Z2950 57) 58),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1073 6),Z3859,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1684 65),Z2386⟩,⟨⟨Z551,Z3264,Z551,Z551⟩,⟨(R u121 Z1261 121),Z3946,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1848,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z721 71),Z3380,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1431,Z4019,Z1431,Z1431⟩,Z2048,Z2674⟩,⟨⟨Z905,Z3614,Z905,Z905⟩,⟨Z1562,Z4094,Z1562,Z1562⟩,Z2255,Z2811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2823,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z919,Z3619,Z919,Z919⟩,⟨Z1567,Z4100,Z1567,Z1567⟩,(R u106 Z2261 106)⟩,⟨⟨(R u71 Z312 71),(R u58 Z3064 58),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1089 70),Z3864,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1705,Z2392⟩,⟨⟨Z556,Z3269,Z556,Z556⟩,⟨(R Z1290 u25 25),Z3951,(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R (R Z1875 u5 5) u53 53),(R u121 Z2528 121)⟩,⟨⟨(R u71 Z730 71),Z3388,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4025,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2060,Z2679⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u117 Z2846 117),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z950,Z3690,Z950,Z950⟩,⟨Z1587,Z4129,Z1587,Z1587⟩,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨(R u65 Z399 65),(R u121 Z3137 121),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1127 7),Z3898,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1754,Z2418⟩,⟨⟨Z590,Z3291,Z590,Z590⟩,⟨Z1365,Z3971,Z1365,Z1365⟩,(R u6 Z1924 6),(R Z2592 u122 122)⟩,⟨⟨Z768,Z3463,Z768,Z768⟩,⟨Z1479,Z4044,Z1479,Z1479⟩,(R u106 Z2148 106),Z2696⟩⟩,⟨⟨⟨Z162,Z2885,Z162,Z162⟩,⟨Z991,Z3758,Z991,Z991⟩,⟨Z1617,Z4147,Z1617,Z1617⟩,Z2331⟩,⟨⟨Z478,Z3200,Z478,Z478⟩,⟨Z1168,Z3914,Z1168,Z1168⟩,Z1794,Z2440⟩,⟨⟨(R Z628 u69 69),Z3307,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1385,Z3987,Z1385,Z1385⟩,(R u7 Z1968 7),(R Z2641 u123 123)⟩,⟨⟨(R u65 Z824 65),Z3514,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1510,(R Z4062 u90 90),Z1510,Z1510⟩,(R (R Z2193 u41 41) u59 59),(R u117 Z2749 117)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2910,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u117 Z1037 117),Z3824,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1638,(R u106 Z2367 106)⟩,⟨⟨Z519,Z3240,Z519,Z519⟩,⟨Z1204,Z3934,Z1204,Z1204⟩,Z1831,Z2475⟩,⟨⟨Z682,Z3333,Z682,Z682⟩,⟨Z1411,Z4008,Z1411,Z1411⟩,Z2005,Z2657⟩,⟨⟨Z875,Z3577,Z875,Z875⟩,⟨Z1539,Z4081,Z1539,Z1539⟩,Z2232,(R u117 Z2787 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u117 Z2833 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,Z3645,Z926,Z926⟩,⟨Z1572,Z4105,Z1572,Z1572⟩,(R u106 Z2265 106)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3095,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1097 70),Z3875,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u106 Z1724 106),Z2396⟩,⟨⟨Z564,Z3273,Z564,Z564⟩,⟨Z1339,Z3955,Z1339,Z1339⟩,Z1889,Z2541⟩,⟨⟨Z743,Z3425,Z743,Z743⟩,⟨Z1457,Z4030,Z1457,Z1457⟩,(R u121 (R u106 Z2093 106) 121),Z2683⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2857,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z964,Z3721,Z964,Z964⟩,⟨Z1601,Z4133,Z1601,Z1601⟩,Z2304⟩,⟨⟨(R u65 Z409 65),(R u121 Z3144 121),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1142 71),Z3902,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1768,Z2422⟩,⟨⟨(R Z602 u5 5),Z3295,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1373 u123 123),Z3975,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1940 70),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z777,Z3472,Z777,Z777⟩,⟨Z1483,(R Z4048 u90 90),Z1483,Z1483⟩,(R u106 Z2156 106),(R u117 Z2729 117)⟩⟩,⟨⟨⟨Z190,Z2889,Z190,Z190⟩,⟨Z1000,Z3762,Z1000,Z1000⟩,⟨Z1621,Z4152,Z1621,Z1621⟩,Z2345⟩,⟨⟨Z487,(R Z3207 u122 122),Z487,Z487⟩,⟨Z1176,Z3920,Z1176,Z1176⟩,Z1798,Z2453⟩,⟨⟨(R u6 Z647 6),Z3314,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1389,Z3992,Z1389,Z1389⟩,(R u7 Z1978 7),(R Z2645 u123 123)⟩,⟨⟨(R u65 Z834 65),Z3522,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1522,Z4067,Z1522,Z1522⟩,Z2201,Z2753⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u121 Z2941 121),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u117 Z1045 117),Z3828,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u1 Z1653 1),(R u106 Z2372 106)⟩,⟨⟨Z526,Z3251,Z526,Z526⟩,⟨Z1213,Z3938,Z1213,Z1213⟩,Z1836,Z2480⟩,⟨⟨(R u7 Z694 7),Z3341,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1421,Z4012,Z1421,Z1421⟩,Z2022,Z2661⟩,⟨⟨(R Z895 u90 90),Z3591,(R Z895 u90 90),(R Z895 u90 90)⟩,⟨Z1544,Z4086,Z1544,Z1544⟩,Z2242,Z2792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2837,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,Z3653,Z933,Z933⟩,⟨Z1578,Z4110,Z1578,Z1578⟩,Z2269⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3099 u122 122) u123 123),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1103 70),Z3882,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u106 Z1733 106),Z2409⟩,⟨⟨Z574,Z3277,Z574,Z574⟩,⟨(R Z1347 u59 59),Z3961,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R Z1900 u69 69),Z2573⟩,⟨⟨Z751,Z3434,Z751,Z751⟩,⟨Z1465,Z4034,Z1465,Z1465⟩,(R u121 Z2102 121),Z2687⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2863,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,Z3735,Z976,Z976⟩,⟨Z1609,Z4138,Z1609,Z1609⟩,Z2311⟩,⟨⟨Z421,Z3158,Z421,Z421⟩,⟨(R u71 Z1150 71),Z3906,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1775,Z2429⟩,⟨⟨Z612,Z3299,Z612,Z612⟩,⟨Z1377,Z3979,Z1377,Z1377⟩,(R u70 Z1947 70),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z786,Z3500,Z786,Z786⟩,⟨Z1492,(R Z4053 u90 90),Z1492,Z1492⟩,(R u106 Z2165 106),(R u117 Z2735 117)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2896,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1004,Z3784,Z1004,Z1004⟩,⟨Z1626,Z4157,Z1626,Z1626⟩,Z2358⟩,⟨⟨Z503,Z3220,Z503,Z503⟩,⟨Z1186,Z3924,Z1186,Z1186⟩,Z1821,Z2460⟩,⟨⟨(R u70 Z667 70),Z3318,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1393,Z3998,Z1393,Z1393⟩,(R u71 Z1993 71),Z2649⟩,⟨⟨Z845,Z3563,Z845,Z845⟩,⟨(R Z1530 u90 90),Z4071,(R Z1530 u90 90),(R Z1530 u90 90)⟩,(R Z2220 u123 123),(R Z2778 u53 53)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1063 6),Z3832,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1679 65),Z2383⟩,⟨⟨Z534,(R Z3260 u123 123),Z534,Z534⟩,⟨(R u121 Z1257 121),Z3943,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1842,Z2485⟩,⟨⟨(R u71 Z714 71),Z3375,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1425 u90 90),(R Z4016 u90 90),(R Z1425 u90 90),(R Z1425 u90 90)⟩,Z2034,Z2665⟩,⟨⟨Z900,Z3598,Z900,Z900⟩,⟨Z1552,Z4090,Z1552,Z1552⟩,(R u106 Z2252 106),Z2797⟩⟩⟩,⟨⟨⟨⟨Z35,Z2841,Z35,Z35⟩,⟨Z942,Z3660,Z942,Z942⟩,⟨Z1583,Z4124,Z1583,Z1583⟩,Z2280⟩,⟨⟨Z368,(R Z3103 u123 123),Z368,Z368⟩,⟨(R u7 Z1116 7),Z3886,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1748,Z2413⟩,⟨⟨Z578,Z3281,Z578,Z578⟩,⟨Z1351,Z3965,Z1351,Z1351⟩,(R u6 Z1915 6),Z2586⟩,⟨⟨Z760,Z3441,Z760,Z760⟩,⟨Z1475,Z4039,Z1475,Z1475⟩,(R u121 Z2109 121),Z2691⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2880,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,Z3741,Z982,Z982⟩,⟨Z1613,Z4143,Z1613,Z1613⟩,Z2326⟩,⟨⟨(R u106 Z460 106),Z3187,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u71 Z1156 71),Z3910,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1783,Z2433⟩,⟨⟨Z619,Z3303,Z619,Z619⟩,⟨Z1381,(R Z3983 u90 90),Z1381,Z1381⟩,Z1952,Z2626⟩,⟨⟨Z791,Z3508,Z791,Z791⟩,⟨Z1497,(R Z4057 u90 90),Z1497,Z1497⟩,(R (R u106 Z2169 106) u122 122),(R u117 Z2742 117)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2906,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1031,Z3792,Z1031,Z1031⟩,⟨Z1634,Z4165,Z1634,Z1634⟩,(R u106 Z2362 106)⟩,⟨⟨Z510,(R Z3235 u61 61),Z510,Z510⟩,⟨Z1196,Z3928,Z1196,Z1196⟩,Z1826,Z2466⟩,⟨⟨(R u70 Z674 70),Z3324,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1407,Z4002,Z1407,Z1407⟩,(R u71 Z2000 71),Z2653⟩,⟨⟨Z860,Z3569,Z860,Z860⟩,⟨Z1535,Z4076,Z1535,Z1535⟩,Z2228,(R u117 Z2783 117)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u58 (R u57 Z2951 57) 58),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1074 6),Z3860,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1685 65),Z2387⟩,⟨⟨Z552,Z3265,Z552,Z552⟩,⟨(R Z1263 u90 90),(R Z3947 u90 90),(R Z1263 u90 90),(R Z1263 u90 90)⟩,Z1849,(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨(R u71 Z723 71),Z3382,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1436,Z4020,Z1436,Z1436⟩,Z2049,Z2675⟩,⟨⟨Z907,Z3615,Z907,Z907⟩,⟨Z1563,Z4095,Z1563,Z1563⟩,Z2257,Z2812⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2824,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z921,Z3620,Z921,Z921⟩,⟨Z1569,Z4101,Z1569,Z1569⟩,(R u106 Z2262 106)⟩,⟨⟨(R u71 Z313 71),(R u58 Z3067 58),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1091 70),Z3866,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1718 u42 42),Z2393⟩,⟨⟨Z559,Z3270,Z559,Z559⟩,⟨Z1322,Z3952,Z1322,Z1322⟩,(R u117 Z1881 117),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z732 71),Z3390,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4026,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2061,Z2680⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u117 Z2847 117),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z951,Z3716,Z951,Z951⟩,⟨Z1589,Z4130,Z1589,Z1589⟩,(R Z2300 u61 61)⟩,⟨⟨(R u65 Z402 65),(R u121 Z3138 121),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1129 7),Z3899,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1757,Z2419⟩,⟨⟨Z596,Z3292,Z596,Z596⟩,⟨(R Z1370 u123 123),Z3972,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u6 Z1925 6),(R Z2593 u122 122)⟩,⟨⟨Z771,Z3467,Z771,Z771⟩,⟨Z1480,Z4045,Z1480,Z1480⟩,(R u106 Z2150 106),Z2698⟩⟩,⟨⟨⟨Z187,Z2886,Z187,Z187⟩,⟨Z992,Z3759,Z992,Z992⟩,⟨Z1618,Z4149,Z1618,Z1618⟩,Z2332⟩,⟨⟨Z480,Z3204,Z480,Z480⟩,⟨Z1170,Z3915,Z1170,Z1170⟩,Z1795,Z2445⟩,⟨⟨(R Z631 u69 69),Z3308,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1386,Z3989,Z1386,Z1386⟩,(R u7 Z1971 7),(R Z2642 u123 123)⟩,⟨⟨(R u65 Z826 65),Z3515,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1511,Z4063,Z1511,Z1511⟩,(R (R Z2194 u41 41) u59 59),(R u117 Z2750 117)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2911,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u117 Z1039 117),Z3825,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1639,(R u106 Z2368 106)⟩,⟨⟨Z521,Z3245,Z521,Z521⟩,⟨Z1207,Z3935,Z1207,Z1207⟩,Z1833,Z2477⟩,⟨⟨Z686,Z3335,Z686,Z686⟩,⟨Z1418,Z4009,Z1418,Z1418⟩,Z2011,Z2658⟩,⟨⟨Z878,Z3578,Z878,Z878⟩,⟨Z1540,Z4082,Z1540,Z1540⟩,Z2233,(R u117 Z2788 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u117 Z2834 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,Z3647,Z928,Z928⟩,⟨Z1573,Z4106,Z1573,Z1573⟩,Z2266⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3096,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1099 70),Z3876,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u106 Z1727 106),Z2398⟩,⟨⟨Z565,Z3274,Z565,Z565⟩,⟨(R (R Z1344 u25 25) u59 59),Z3956,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u117 Z1890 117),Z2560⟩,⟨⟨Z745,Z3427,Z745,Z745⟩,⟨Z1459,Z4031,Z1459,Z1459⟩,(R u121 (R u106 Z2096 106) 121),Z2684⟩⟩,⟨⟨⟨Z88,Z2859,Z88,Z88⟩,⟨Z972,Z3722,Z972,Z972⟩,⟨Z1603,Z4134,Z1603,Z1603⟩,Z2305⟩,⟨⟨(R u65 Z411 65),(R u121 (R u117 Z3148 117) 121),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1144 71),Z3903,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1769,Z2424⟩,⟨⟨Z607,Z3296,Z607,Z607⟩,⟨(R Z1374 u123 123),Z3976,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u70 Z1941 70),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z778,Z3488,Z778,Z778⟩,⟨Z1484,(R Z4049 u90 90),Z1484,Z1484⟩,(R u106 Z2158 106),(R u117 Z2730 117)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2890,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1001,Z3763,Z1001,Z1001⟩,⟨Z1622,Z4154,Z1622,Z1622⟩,(R Z2354 u42 42)⟩,⟨⟨Z490,(R Z3209 u122 122),Z490,Z490⟩,⟨Z1178,Z3921,Z1178,Z1178⟩,Z1799,Z2456⟩,⟨⟨(R u6 Z648 6),Z3315,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1390,Z3995,Z1390,Z1390⟩,Z1979,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z835 65),Z3545,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1523,Z4068,Z1523,Z1523⟩,Z2214,Z2764⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u121 Z2942 121),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u117 Z1048 117),Z3829,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u65 Z1670 65),(R u106 Z2374 106)⟩,⟨⟨Z527,Z3257,Z527,Z527⟩,⟨Z1214,Z3940,Z1214,Z1214⟩,Z1837,Z2482⟩,⟨⟨(R u7 Z697 7),Z3353,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1422 u90 90),Z4013,(R Z1422 u90 90),(R Z1422 u90 90)⟩,Z2023,Z2662⟩,⟨⟨(R Z896 u90 90),Z3593,(R Z896 u90 90),(R Z896 u90 90)⟩,⟨Z1546,Z4087,Z1546,Z1546⟩,Z2243,Z2793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2838,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,Z3654,Z935,Z935⟩,⟨Z1579,Z4111,Z1579,Z1579⟩,Z2274⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3100 u122 122) u123 123),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1105,Z3883,Z1105,Z1105⟩,(R u106 Z1736 106),Z2410⟩,⟨⟨Z575,Z3278,Z575,Z575⟩,⟨(R (R Z1348 u25 25) u59 59),Z3962,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,Z1905,Z2579⟩,⟨⟨Z752,Z3436,Z752,Z752⟩,⟨Z1466,Z4035,Z1466,Z1466⟩,(R u121 Z2104 121),Z2688⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2866,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z977,Z3737,Z977,Z977⟩,⟨Z1610,Z4139,Z1610,Z1610⟩,Z2317⟩,⟨⟨Z427,(R u58 Z3177 58),Z427,Z427⟩,⟨(R u71 Z1152 71),(R Z3907 u90 90),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1777,Z2430⟩,⟨⟨Z613,Z3300,Z613,Z613⟩,⟨Z1378,Z3980,Z1378,Z1378⟩,(R u70 Z1949 70),Z2621⟩,⟨⟨Z787,Z3501,Z787,Z787⟩,⟨Z1493,(R Z4054 u90 90),Z1493,Z1493⟩,(R (R u106 Z2166 106) u122 122),(R u117 Z2736 117)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2897,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1006,Z3787,Z1006,Z1006⟩,⟨Z1628,Z4162,Z1628,Z1628⟩,Z2359⟩,⟨⟨Z504,(R (R Z3232 u59 59) u61 61),Z504,Z504⟩,⟨Z1187,Z3925,Z1187,Z1187⟩,Z1823,Z2461⟩,⟨⟨(R u70 Z668 70),Z3319,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1394,Z3999,Z1394,Z1394⟩,(R u71 Z1994 71),Z2650⟩,⟨⟨Z847,Z3564,Z847,Z847⟩,⟨(R Z1532 u90 90),Z4073,(R Z1532 u90 90),(R Z1532 u90 90)⟩,(R Z2221 u123 123),(R u117 Z2780 117)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u58 (R u57 Z2947 57) 58),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1069 6),Z3854,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1681 65),Z2384⟩,⟨⟨Z537,(R Z3262 u123 123),Z537,Z537⟩,⟨(R u121 Z1258 121),Z3944,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1846,Z2486⟩,⟨⟨(R u71 Z717 71),Z3376,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1427 u90 90),Z4017,(R Z1427 u90 90),(R Z1427 u90 90)⟩,Z2042,Z2666⟩,⟨⟨Z902,Z3602,Z902,Z902⟩,⟨Z1553,Z4092,Z1553,Z1553⟩,(R u106 Z2253 106),Z2805⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u117 Z2843 117),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z945,Z3663,Z945,Z945⟩,⟨Z1584,Z4125,Z1584,Z1584⟩,Z2285⟩,⟨⟨(R u1 Z370 1),(R Z3104 u122 122),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1118 7),Z3895,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1749,Z2414⟩,⟨⟨Z579,Z3282,Z579,Z579⟩,⟨Z1353,Z3966,Z1353,Z1353⟩,(R u6 Z1918 6),(R Z2588 u122 122)⟩,⟨⟨Z761,Z3443,Z761,Z761⟩,⟨Z1476,Z4040,Z1476,Z1476⟩,(R u106 Z2144 106),Z2693⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2881,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z984,Z3742,Z984,Z984⟩,⟨Z1614,Z4144,Z1614,Z1614⟩,Z2327⟩,⟨⟨(R Z468 u90 90),Z3192,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨Z1158,Z3911,Z1158,Z1158⟩,Z1784,Z2434⟩,⟨⟨Z622,Z3304,Z622,Z622⟩,⟨Z1382,(R Z3984 u90 90),Z1382,Z1382⟩,Z1958,Z2627⟩,⟨⟨(R u1 Z795 1),Z3509,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1505,(R Z4059 u90 90),Z1505,Z1505⟩,Z2170,(R u117 Z2745 117)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2907,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1032,Z3816,Z1032,Z1032⟩,⟨Z1635,Z4166,Z1635,Z1635⟩,Z2363⟩,⟨⟨Z512,(R Z3236 u59 59),Z512,Z512⟩,⟨Z1198,Z3931,Z1198,Z1198⟩,Z1827,Z2467⟩,⟨⟨(R u70 Z676 70),Z3327,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1408,Z4003,Z1408,Z1408⟩,(R u71 Z2002 71),Z2654⟩,⟨⟨Z868,Z3572,Z868,Z868⟩,⟨Z1536,Z4077,Z1536,Z1536⟩,Z2229,(R u117 Z2784 117)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u58 (R u57 Z2953 57) 58),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1076 6),Z3861,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1687,Z2388⟩,⟨⟨Z553,Z3266,Z553,Z553⟩,⟨Z1286,(R Z3948 u90 90),Z1286,Z1286⟩,Z1850,(R u121 Z2522 121)⟩,⟨⟨(R u71 Z726 71),Z3384,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1442,Z4022,Z1442,Z1442⟩,Z2051,Z2676⟩,⟨⟨Z911,Z3616,Z911,Z911⟩,⟨Z1564,Z4096,Z1564,Z1564⟩,Z2258,Z2813⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223158 ok2223158)
