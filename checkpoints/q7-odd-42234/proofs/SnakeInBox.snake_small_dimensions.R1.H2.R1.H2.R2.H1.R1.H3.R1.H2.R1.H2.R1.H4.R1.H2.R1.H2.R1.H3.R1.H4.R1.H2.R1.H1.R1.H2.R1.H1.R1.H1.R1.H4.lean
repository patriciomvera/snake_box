import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2314781 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359083) (lf 155653) (lf 155653)) (lf 66524279021593) (lf 66526963769369) (lf 140203773452463)) (node (node (lf 14228357269) (lf 14362001415) (lf 14228357269) (lf 14228357269)) (lf 1441185969646010400) (lf 68725987057693) (lf 16980598971)) (node (node (lf 10805813403) (lf 15435874344) (lf 10805813403) (lf 10805813403)) (lf 119860593524939) (lf 1843297) (lf 3227907)) (node (node (lf 1342104577880981547) (lf 128657222615126) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 8855446076609772716176) (lf 61030211084363) (lf 3424565))) (node (node (node (lf 237585) (lf 3408249) (lf 237585) (lf 237585)) (lf 1548349) (lf 123709622493337) (lf 141303419363565)) (node (node (lf 48930482233367) (lf 12215001142) (lf 48930482233367) (lf 48930482233367)) (lf 14295867589) (lf 139103322218701) (lf 141304224768237)) (node (node (lf 2080595991) (lf 16643981364) (lf 2080595991) (lf 2080595991)) (lf 14832738507) (lf 141302345490641) (lf 3293453)) (node (node (lf 12819243183) (lf 138553498501216) (lf 12819243183) (lf 12819243183)) (lf 117112149942421) (lf 62129722712109) (lf 3506497))) (node (node (node (lf 1433745) (lf 3383707) (lf 1433745) (lf 1433745)) (lf 139100906021021) (lf 1558297154291458122) (lf 16980582645)) (node (node (lf 101715094446217) (lf 15704662122) (lf 101715094446217) (lf 101715094446217)) (lf 48933166964805) (lf 69825498701911) (lf 141304358985967)) (node (node (lf 14966841503) (lf 116560715481146) (lf 14966841503) (lf 14966841503)) (lf 7449862223) (lf 1892455) (lf 3408153)) (node (node (lf 169328817668149) (lf 139654889193596) (lf 169328817668149) (lf 169328817668149)) (lf 119311441748119) (lf 16980484301) (lf 3342667))) (node (node (node (lf 1812111379) (lf 14630469637) (lf 1812111379) (lf 1812111379)) (lf 96114251522628260181950494) (lf 9224362949183415074970) (lf 2039929)) (node (node (lf 120407194837147) (lf 119856968712216) (lf 120407194837147) (lf 120407194837147)) (lf 128107668906183) (lf 123710025162911) (lf 141304359002337)) (node (node (lf 1008894837821505680) (lf 131954818023496) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 53331750395977) (lf 66528037642313) (lf 3211559)) (node (lf 31339772813337) (lf 66526426882133) (lf 110621361574202983892762670) (lf 3359067)))) (node (node (node (node (lf 172037) (lf 3506539) (lf 172037) (lf 172037)) (lf 1531963) (lf 123709622509781) (lf 9372026984762365821102)) (node (node (lf 84023517546404981246148614) (lf 15704342535) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 5033730115) (lf 123709890978005) (lf 16846250203)) (node (node (lf 10805813397) (lf 16912449576) (lf 10805813397) (lf 10805813397)) (lf 1679437) (lf 53332555800609) (lf 3416479)) (node (node (lf 7315365933) (lf 139652339056726) (lf 7315365933) (lf 7315365933)) (lf 119861130461395) (lf 1630363545496281130) (lf 3359035))) (node (node (node (lf 368645) (lf 3506553) (lf 368645) (lf 368645)) (lf 33539064504349) (lf 136904298930377) (lf 141303419347177)) (node (node (lf 48930482233353) (lf 13422960712) (lf 48930482233353) (lf 48930482233353)) (lf 56630151028807) (lf 9298167940976811344076) (lf 141304224522429)) (node (node (lf 6375596055) (lf 109963377180726) (lf 6375596055) (lf 6375596055)) (lf 15906513101) (lf 9445746397716005191888) (lf 3244303)) (node (node (lf 1450033) (lf 136354877866086) (lf 1450033) (lf 1450033)) (lf 121510330671253) (lf 68727060930605) (lf 3178821))) (node (node (node (lf 1695919) (lf 3539327) (lf 1695919) (lf 1695919)) (lf 1564735) (lf 122610379350227) (lf 16980549845)) (node (node (lf 7969822186296669536392) (lf 16644186232) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 48933703852041) (lf 52232909938767) (lf 141304358756543)) (node (node (lf 53328528793625) (lf 126456320278586) (lf 53328528793625) (lf 53328528793625)) (lf 16040730831) (lf 15973810407) (lf 3522841)) (node (lf 1387141674337476628) (lf 122609976631495) (lf 69826572574827) (lf 3342673))) (node (node (node (lf 29139004465171) (lf 16107044869) (lf 29139004465171) (lf 29139004465171)) (lf 140200551866543) (lf 53332555817037) (lf 141303956185305)) (node (node (lf 119857371906203) (lf 131951596797976) (lf 119857371906203) (lf 119857371906203)) (lf 8560262142083443769540) (lf 140202699612375) (lf 141304224751857)) (node (node (lf 56628540153895) (lf 117661971955796) (lf 56628540153895) (lf 56628540153895)) (lf 101553310987325458780586000) (lf 16175145191) (lf 3424553)) (node (lf 31339772715033) (lf 53332287348761) (lf 132507192090799) (lf 3539291)))) (node (node (node (node (lf 319495) (lf 3342703) (lf 319495) (lf 319495)) (lf 1414164371881811994) (lf 123709622509769) (lf 62129856946257)) (node (node (lf 118209782161559) (lf 17046683655) (lf 118209782161559) (lf 118209782161559)) (lf 46734143692867) (lf 121510733455565) (lf 2072701)) (node (node (lf 14832345237) (lf 13422362676) (lf 14832345237) (lf 14832345237)) (lf 6241787981) (lf 106389051217826615441096736) (lf 3547567)) (node (node (lf 3288719399) (lf 131956025983066) (lf 3288719399) (lf 3288719399)) (lf 1531274456747122708) (lf 1126030764565946570) (lf 3522875))) (node (node (node (lf 1679517) (lf 3375485) (lf 1679517) (lf 1679517)) (lf 4094074925) (lf 9150593986187843240088) (lf 8892402629997261095088)) (node (node (lf 84628054252200188107210760) (lf 14362484822) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 127007486189767) (lf 9298154428528259072156) (lf 9445872513900345000124)) (node (node (lf 10805829783) (lf 123157516910646) (lf 10805829783) (lf 10805829783)) (lf 8707854109071898132676) (lf 9445746397715736690848) (lf 3227925)) (node (node (lf 7583703087) (lf 136355146301546) (lf 7583703087) (lf 7583703087)) (lf 9003002018649834406036) (lf 16175177963) (lf 3211591))) (node (node (node (lf 270353) (lf 10200743941) (lf 270353) (lf 270353)) (lf 8523341883) (lf 121510733373595) (lf 991319)) (node (node (lf 50029859676187) (lf 17046839422) (lf 50029859676187) (lf 50029859676187)) (lf 99135754527523827993837576) (lf 105785658228184424395685918) (lf 140203773386943)) (node (node (lf 6509830173) (lf 138550948364346) (lf 6509830173) (lf 6509830173)) (lf 14966972615) (lf 15973802182) (lf 3277083)) (node (lf 105015777091735) (lf 999917878962176198) (lf 62129856897103) (lf 3473749))) (node (node (node (lf 46731190542357) (lf 1187847) (lf 46731190542357) (lf 46731190542357)) (lf 860289795624386718) (lf 68725718605909) (lf 1153058410180968664)) (node (node (lf 1946378261) (lf 426024) (lf 1946378261) (lf 1946378261)) (lf 8560262142083443753096) (lf 140202699579599) (lf 1157564759124410592)) (node (node (lf 10920724719606218145800) (lf 128657088397396) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 123709085556937) (lf 132506789404873) (lf 3195179)) (node (lf 3825639449) (lf 53332287332425) (lf 140203907735759) (lf 3342687)))) (node (node (node (node (lf 79790579942186610048679940) (lf 3482023) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 137451705696443) (lf 119311441666201) (lf 13577312605488510992432)) (node (node (lf 117659959279767) (lf 1187880) (lf 117659959279767) (lf 117659959279767)) (lf 11953868503918561476612) (lf 139103053766813) (lf 208915598639164)) (node (node (lf 2214846491) (lf 15033172020) (lf 2214846491) (lf 2214846491)) (lf 7315628109) (lf 12986944727638820388896) (lf 3178765)) (node (node (lf 7449468971) (lf 126458870415456) (lf 7449468971) (lf 7449468971)) (lf 119311307530437) (lf 137454927306954) (lf 3375425))) (node (node (node (lf 647185) (lf 3473789) (lf 647185) (lf 647185)) (lf 8389107741) (lf 52233044189259) (lf 2056437)) (node (node (lf 101715094462601) (lf 15033573472) (lf 101715094462601) (lf 101715094462601)) (lf 126457663258823) (lf 53332690034767) (lf 2089087)) (node (node (lf 12819095707) (lf 136351656640566) (lf 12819095707) (lf 12819095707)) (lf 6376005711) (lf 2007273) (lf 3227927)) (node (node (lf 7583703081) (lf 138554572243056) (lf 7583703081) (lf 7583703081)) (lf 1761367) (lf 139104127639757) (lf 3457353))) (node (node (node (lf 1319057) (lf 12482723845) (lf 1319057) (lf 1319057)) (lf 8523341871) (lf 9224371956933029675210) (lf 1040439)) (node (node (lf 50031738707987) (lf 102264782405656) (lf 50031738707987) (lf 50031738707987)) (lf 119310502125765) (lf 140202833862875) (lf 1153061708313116862)) (node (node (lf 123705863954589) (lf 119860189937736) (lf 123705863954589) (lf 123705863954589)) (lf 1712209) (lf 62129454243881) (lf 3408159)) (node (lf 12752183446) (lf 999917328870719638) (lf 61030076833871) (lf 3424599))) (node (node (node (lf 117108525703317) (lf 12214255623) (lf 117108525703317) (lf 117108525703317)) (lf 4228259873) (lf 53332555767885) (lf 1153058409375531192)) (node (node (lf 4093911069) (lf 14227767336) (lf 4093911069) (lf 4093911069)) (lf 58829979607107) (lf 9371954918371161194654) (lf 3162371)) (node (node (lf 10920940896786848227336) (lf 139652204838996) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 8265082710607389065360) (lf 16712016073) (lf 3440941)) (node (lf 66524279119897) (lf 48933972287513) (lf 131407411994799) (lf 3473761))))) (node (node (node (node (node (lf 548883) (lf 3391851) (lf 548883) (lf 548883)) (lf 136901614297241) (lf 66526426767385) (lf 9372026984762366017742)) (node (node (lf 1237015) (lf 14630469639) (lf 1237015) (lf 1237015)) (lf 1441185969645944864) (lf 68725718556749) (lf 17114816747)) (node (node (lf 10537361557) (lf 15704342568) (lf 10537361557) (lf 10537361557)) (lf 128656686547147) (lf 53332690051153) (lf 3252619)) (node (node (lf 1342130966160048171) (lf 131955757547606) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 14430150867) (lf 61030211084331) (lf 3473717))) (node (node (node (lf 368657) (lf 3424633) (lf 368657) (lf 368657)) (lf 4094124085) (lf 136903762026697) (lf 132507192107217)) (node (node (lf 48932092846103) (lf 12482723857) (lf 48932092846103) (lf 48932092846103)) (lf 116561924391109) (lf 139103322218653) (lf 141304224768221)) (node (node (lf 4228112411) (lf 16912449588) (lf 4228112411) (lf 4228112411)) (lf 15906480331) (lf 141302345490593) (lf 3326221)) (node (node (lf 16040468655) (lf 139653010145376) (lf 16040468655) (lf 16040468655)) (lf 121510599237829) (lf 68726792478797) (lf 3522881))) (node (node (node (lf 1695889) (lf 3408255) (lf 1695889) (lf 1695889)) (lf 12685099164) (lf 1558297154291458074) (lf 2040053)) (node (node (lf 119309428072601) (lf 16107044881) (lf 119309428072601) (lf 119309428072601)) (lf 57729259987013) (lf 53332690001951) (lf 141304358985919)) (node (node (lf 8191210140627843104918) (lf 117660227125306) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 14027448523) (lf 61029808136231) (lf 3424537)) (node (lf 1387141674337476628) (lf 122610110881991) (lf 1135039063399416012) (lf 3440973))) (node (node (node (lf 1220629) (lf 15033171973) (lf 1220629) (lf 1220629)) (lf 105015911309487) (lf 9224371956382669815962) (lf 1693419987324829752)) (node (node (lf 120409073885339) (lf 123155503644696) (lf 120409073885339) (lf 120409073885339)) (lf 119311039013061) (lf 140202833862863) (lf 141304358969585)) (node (node (lf 1008894837821472912) (lf 136352864600136) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 62127843418185) (lf 66528037642281) (lf 3227943)) (node (lf 3825655849) (lf 48934106603545) (lf 132507192090855) (lf 3391835)))) (node (node (node (node (lf 565253) (lf 3309933) (lf 565253) (lf 565253)) (lf 33539064422427) (lf 119311441764553) (lf 9372026984762097385646)) (node (node (lf 84023517546408279781031942) (lf 16107044871) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 5033746499) (lf 123709890977997) (lf 16846250171)) (node (node (lf 12684894365) (lf 17046683688) (lf 12684894365) (lf 12684894365)) (lf 5167996997) (lf 53332555735073) (lf 3449251)) (node (node (lf 11068532865974057410602) (lf 123159932829786) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 1744981) (lf 1630362445917274154) (lf 3391803))) (node (node (node (lf 9887797121271134814212) (lf 3539321) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 68723570860085) (lf 136904298930329) (lf 141303419347153)) (node (node (lf 84628054144109948558278664) (lf 14227767313) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 56630687899719) (lf 8265136760400524181660) (lf 139104127525053)) (node (node (lf 6375858207) (lf 116560447045686) (lf 6375858207) (lf 6375858207)) (lf 14832738501) (lf 8302034753247350751392) (lf 3260687)) (node (node (lf 62125695688749) (lf 138553901154406) (lf 62125695688749) (lf 62125695688749)) (lf 134704470204565) (lf 13429734148749316948012) (lf 3195205))) (node (node (node (lf 113261375897744) (lf 57349) (lf 113261375897744) (lf 113261375897744)) (lf 4228341815) (lf 138003676373211) (lf 2007253)) (node (node (lf 7969822190145161576584) (lf 16912449553) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 99135754527527676485877828) (lf 69825364451415) (lf 140204578824415)) (node (node (lf 6509830175) (lf 128655343566906) (lf 6509830175) (lf 6509830175)) (lf 13893198023) (lf 130857454854342) (lf 3162395)) (node (lf 1499191) (lf 122609976631447) (lf 62129856929871) (lf 3375445))) (node (node (node (lf 46731190509587) (lf 16643981317) (lf 46731190509587) (lf 46731190509587)) (lf 140200551866527) (lf 68725987057755) (lf 141303956185273)) (node (node (lf 119859250970779) (lf 136349643374616) (lf 119859250970779) (lf 119859250970779)) (lf 7969930299079227113608) (lf 122610245099679) (lf 141304224751841)) (node (node (lf 56628540203047) (lf 119860995244116) (lf 56628540203047) (lf 56628540203047)) (lf 101553901283135817486237712) (lf 16712016103) (lf 3457321)) (node (lf 66524279136297) (lf 66526426882121) (lf 140203907735783) (lf 3277149)))) (node (node (node (node (lf 581639) (lf 3408241) (lf 581639) (lf 581639)) (lf 1414163272302936090) (lf 136904298930391) (lf 62129856946225)) (node (node (lf 118209782210711) (lf 10200743953) (lf 118209782210711) (lf 118209782210711)) (lf 46734412128323) (lf 139103053766869) (lf 68726792364093)) (node (node (lf 14832607389) (lf 14227767348) (lf 14832607389) (lf 14832607389)) (lf 7315529805) (lf 12986944728738600517664) (lf 3383707)) (node (node (lf 7449485359) (lf 136354072559706) (lf 7449485359) (lf 7449485359)) (lf 1531272257522401300) (lf 137454927315179) (lf 3277117))) (node (node (node (lf 13691486352) (lf 3391869) (lf 13691486352) (lf 13691486352)) (lf 4094074909) (lf 9150593986187843141784) (lf 9445818464107209818288)) (node (node (lf 84628054252200188107194376) (lf 14630469649) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 127008023060679) (lf 9298167940976408625308) (lf 9445872513899808129212)) (node (node (lf 12819112095) (lf 126456051843126) (lf 12819112095) (lf 12819112095)) (lf 1695823) (lf 9445746396616225063072) (lf 3277077)) (node (node (lf 3288703017) (lf 138554169589866) (lf 3288703017) (lf 3288703017)) (lf 9002984002601856041108) (lf 139104396091627) (lf 3342663))) (node (node (node (lf 401425) (lf 327685) (lf 401425) (lf 401425)) (lf 4228309039) (lf 122610245066955) (lf 991287)) (node (node (lf 50029725442067) (lf 10200875032) (lf 50029725442067) (lf 50029725442067)) (lf 99135754527527676485877768) (lf 105785658223678075989245982) (lf 1153061709118554334)) (node (node (lf 6509830169) (lf 139650460008506) (lf 6509830169) (lf 6509830169)) (lf 16040714439) (lf 1908841) (lf 3391773)) (node (lf 12752191671) (lf 999917878962176150) (lf 62129856897071) (lf 3490133))) (node (node (node (lf 46732801155093) (lf 10200743943) (lf 46732801155093) (lf 46732801155093)) (lf 1144019321196232862) (lf 51133398294557) (lf 1153058410180968632)) (node (node (lf 4093878299) (lf 12214255656) (lf 4093878299) (lf 4093878299)) (lf 1663051) (lf 140202699579551) (lf 1157564759124345056)) (node (node (lf 10920940896786848227366) (lf 131955623329876) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 132505178579145) (lf 136904835915977) (lf 3260715)) (node (lf 8120639541) (lf 66526963769429) (lf 140203907735727) (lf 3375457)))) (node (node (node (node (lf 79791760533807327459983364) (lf 3506545) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1126004373065261210) (lf 136903762043033) (lf 13577312605488510795824)) (node (node (lf 1253401) (lf 426001) (lf 1253401) (lf 1253401)) (lf 117111747322053) (lf 123709890928845) (lf 1711436585126035516)) (node (node (lf 2214846487) (lf 15435874356) (lf 2214846487) (lf 2214846487)) (lf 100344827939109294114947140) (lf 123710025212121) (lf 3195149)) (node (node (lf 4228243495) (lf 128657893703776) (lf 4228243495) (lf 4228243495)) (lf 119311307530389) (lf 1941613) (lf 3408193))) (node (node (node (lf 647215) (lf 3506557) (lf 647215) (lf 647215)) (lf 68723570810925) (lf 52233044189211) (lf 2007251)) (node (node (lf 119309428007063) (lf 15435874321) (lf 119309428007063) (lf 119309428007063)) (lf 126458200178887) (lf 69825498701915) (lf 8523735135)) (node (node (lf 14966579355) (lf 138550679928886) (lf 14966579355) (lf 14966579355)) (lf 7449747535) (lf 1908933) (lf 3277079)) (node (node (lf 11879694480) (lf 139654083887216) (lf 11879694480) (lf 11879694480)) (lf 12617996333166656798742) (lf 16980517101) (lf 3490121))) (node (node (node (lf 1450129) (lf 13422362629) (lf 1450129) (lf 1450129)) (lf 8523341855) (lf 8191345281055680184474) (lf 843863)) (node (node (lf 10404224882845128286226) (lf 109961363914776) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 128106595147973) (lf 123710025195679) (lf 1148555359906676926)) (node (node (lf 123705863954585) (lf 123158724870216) (lf 123705863954585) (lf 123705863954585)) (lf 53331750412361) (lf 66527500755017) (lf 3211553)) (node (lf 1515577) (lf 1777753) (lf 61030076833839) (lf 3473751))) (node (node (node (lf 10470228117) (lf 12482723847) (lf 10470228117) (lf 10470228117)) (lf 4094042145) (lf 68725987057749) (lf 17114833147)) (node (node (lf 6241394717) (lf 14362001448) (lf 6241394717) (lf 6241394717)) (lf 12175328513094859710530) (lf 9371954918371161129118) (lf 3187075)) (node (node (lf 58827026571307) (lf 119861129461846) (lf 58827026571307) (lf 58827026571307)) (lf 8855378520966094717072) (lf 136905372803273) (lf 3457325)) (node (lf 3825541145) (lf 66526426865689) (lf 140203773485263) (lf 3490145))))) (node (node (node (node (node (lf 1161964988953313284) (lf 3441003) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 12416630936) (lf 103972048137830297584173080) (lf 9372026984762366017710)) (node (node (lf 47830836387863) (lf 15033171975) (lf 47830836387863) (lf 47830836387863)) (lf 1441185969377509408) (lf 68725718556701) (lf 17114816731)) (node (node (lf 12684861595) (lf 16107044904) (lf 12684861595) (lf 12684861595)) (lf 128657491853515) (lf 53332690018337) (lf 3285391)) (node (node (lf 7315234859) (lf 136353804124246) (lf 7315234859) (lf 7315234859)) (lf 14698586323) (lf 59930564976683) (lf 3506485))) (node (node (node (lf 630801) (lf 3449251) (lf 630801) (lf 630801)) (lf 8389107771) (lf 119311307448473) (lf 141303419363561)) (node (node (lf 48930482233365) (lf 12483436602) (lf 48930482233365) (lf 48930482233365)) (lf 1630279) (lf 139103053717709) (lf 141304224653533)) (node (node (lf 6375596059) (lf 17046683700) (lf 6375596059) (lf 6375596059)) (lf 14027432133) (lf 141302345474265) (lf 3162383)) (node (node (lf 16040583343) (lf 128658296356966) (lf 16040583343) (lf 16040583343)) (lf 134705007239381) (lf 68726792478765) (lf 3547567))) (node (node (node (lf 1433759) (lf 3441023) (lf 1433759) (lf 1433759)) (lf 16912982202) (lf 1558296054712582170) (lf 16712114389)) (node (node (lf 6789122479188201341064) (lf 16107315312) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 40136939708425) (lf 69825498701903) (lf 141304358887647)) (node (node (lf 1318945) (lf 119859250413626) (lf 1318945) (lf 1318945)) (lf 14027448519) (lf 131407277777095) (lf 3473689)) (node (lf 169328549208084) (lf 122610110881943) (lf 1957999) (lf 3178833))) (node (node (node (lf 29138736029715) (lf 15435874309) (lf 29138736029715) (lf 29138736029715)) (lf 105015911309471) (lf 1810525) (lf 141303956283609)) (node (node (lf 120409073901723) (lf 126454038577176) (lf 120409073901723) (lf 120409073901723)) (lf 128107132035269) (lf 140202833862815) (lf 141304358969569)) (node (node (lf 30239724216359) (lf 138551887888456) (lf 30239724216359) (lf 30239724216359)) (lf 62128917192781) (lf 62129453998121) (lf 3260711)) (node (lf 3825655833) (lf 53332287348809) (lf 140203907735787) (lf 3440987)))) (node (node (node (node (lf 73735) (lf 3342701) (lf 73735) (lf 73735)) (lf 34638576050203) (lf 136903762043093) (lf 9372022478413690945710)) (node (node (lf 100615985504407) (lf 16643981319) (lf 100615985504407) (lf 100615985504407)) (lf 1450199766641705027) (lf 139103322218715) (lf 16846119099)) (node (node (lf 14832378013) (lf 12214255668) (lf 14832378013) (lf 14832378013)) (lf 7315497035) (lf 53332287299617) (lf 3482023)) (node (node (lf 1433647) (lf 126458467762266) (lf 1433647) (lf 1433647)) (lf 51133264076821) (lf 1630363545428901930) (lf 3440955))) (node (node (node (lf 1286289) (lf 3187075) (lf 1286289) (lf 1286289)) (lf 68723570860077) (lf 136903761928345) (lf 9445818464107210014928)) (node (node (lf 84628054252200188107210772) (lf 14228267092) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 98531217821735768159698950) (lf 9298167940976811344028) (lf 9445872513900345131228)) (node (node (lf 86441664369572614550798358) (lf 117659958689846) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 15906480325) (lf 9445746397716005191840) (lf 3293455)) (node (node (lf 3288719401) (lf 139653412798566) (lf 3288719401) (lf 3288719401)) (lf 9003002018649834406084) (lf 13429788191944845393964) (lf 3227973))) (node (node (node (lf 1187857) (lf 139269) (lf 1187857) (lf 1187857)) (lf 4228341807) (lf 122610379350171) (lf 1040505)) (node (node (lf 7969822190145161560200) (lf 16912621692) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 99135164195684672269221896) (lf 52232909938719) (lf 140204578824383)) (node (node (lf 2214830105) (lf 131953878499386) (lf 2214830105) (lf 2214830105)) (lf 14966972619) (lf 15571148998) (lf 3195163)) (node (lf 34638307581975) (lf 118211661586583) (lf 62129856929839) (lf 3391829))) (node (node (node (lf 46732801122323) (lf 16912449541) (lf 46732801122323) (lf 46732801122323)) (lf 140200551833775) (lf 53332555816989) (lf 141303956054201)) (node (node (lf 1286173) (lf 138548666662936) (lf 1286173) (lf 1286173)) (lf 8560262138234951729288) (lf 140202699612367) (lf 141304224686305)) (node (node (lf 10847144912193109417990) (lf 123159530176596) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 123709085573321) (lf 15638257865) (lf 3506473)) (node (lf 66524279136281) (lf 48934106505241) (lf 132507192058063) (lf 3277151)))) (node (node (node (node (lf 1122313) (lf 3441009) (lf 1122313) (lf 1122313)) (lf 105016045559963) (lf 123709622509721) (lf 62129856913489)) (node (node (lf 100066162573463) (lf 10201735192) (lf 100066162573463) (lf 100066162573463)) (lf 46734412161093) (lf 121510733455517) (lf 208915598770268)) (node (node (lf 8117414157133615939732) (lf 14362001460) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 6241755205) (lf 12986944728738600452128) (lf 3178761)) (node (node (lf 3154468903) (lf 138553095848026) (lf 3154468903) (lf 3154468903)) (lf 1531274456545656852) (lf 130857723322570) (lf 3309887))) (node (node (node (lf 253969) (lf 3416479) (lf 253969) (lf 253969)) (lf 8389107765) (lf 9150593986187708924056) (lf 9445818464106941382832)) (node (node (lf 101715094462613) (lf 14630920282) (lf 101715094462613) (lf 101715094462613)) (lf 127008023109831) (lf 1826911) (lf 9335178535360133824700)) (node (node (lf 14966595743) (lf 128655075131446) (lf 14966595743) (lf 14966595743)) (lf 5436465227) (lf 15906709701) (lf 3162391)) (node (node (lf 62125695672361) (lf 139653681234026) (lf 62125695672361) (lf 62125695672361)) (lf 9003002017000365523092) (lf 16980484331) (lf 3408201))) (node (node (node (lf 663569) (lf 425989) (lf 663569) (lf 663569)) (lf 4228309023) (lf 122610245066907) (lf 1040487)) (node (node (lf 50031738724379) (lf 10200973336) (lf 50031738724379) (lf 50031738724379)) (lf 99135754527527676485861384) (lf 123710025195735) (lf 1153061709118554302)) (node (node (lf 87046200935750735069642768) (lf 116561655005256) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 16040845519) (lf 66528037642343) (lf 3440925)) (node (lf 104465954168982) (lf 972895731106496662) (lf 69826572574767) (lf 3539285))) (node (node (node (lf 46732801187861) (lf 327687) (lf 46732801187861) (lf 46732801187861)) (lf 1144019320927797406) (lf 68725718605901) (lf 1153058410180837560)) (node (node (lf 6241361947) (lf 12482723880) (lf 6241361947) (lf 6241361947)) (lf 58829979623499) (lf 9371954918371161194702) (lf 1157564758855909600)) (node (node (lf 10920940896786378440712) (lf 136353669906516) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 132506252353741) (lf 16712081641) (lf 3309867)) (node (lf 31339638497305) (lf 53332287332377) (lf 140203773485287) (lf 3408225)))) (node (node (node (node (lf 10201727113) (lf 3539313) (lf 10201727113) (lf 10201727113)) (lf 137451571470490) (lf 123709622493385) (lf 13577312605488242360368)) (node (node (lf 18143619768341) (lf 1187892) (lf 18143619768341) (lf 18143619768341)) (lf 13758963909) (lf 139103322218709) (lf 1711436585126035516)) (node (node (lf 4228128799) (lf 15704342580) (lf 4228128799) (lf 4228128799)) (lf 14027432139) (lf 141302345490653) (lf 3244301)) (node (node (lf 7449468967) (lf 131956428636256) (lf 7449468967) (lf 7449468967)) (lf 121510330785989) (lf 68727060930667) (lf 3440961))) (node (node (node (lf 9961593105864873607174) (lf 3539325) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 68723570810909) (lf 51133398212635) (lf 2056403)) (node (node (lf 88520954912905) (lf 15436226662) (lf 88520954912905) (lf 88520954912905)) (lf 1646665) (lf 53332690034719) (lf 8523604031)) (node (node (lf 12819095703) (lf 139650191573046) (lf 12819095703) (lf 12819095703)) (lf 5302214727) (lf 1941701) (lf 3326231)) (node (node (lf 16107577488) (lf 138555109113976) (lf 16107577488) (lf 16107577488)) (lf 122610110882003) (lf 16175177933) (lf 3539273))) (node (node (node (lf 1712273) (lf 14227767301) (lf 1712273) (lf 1712273)) (lf 69823216705583) (lf 9224371956933029675162) (lf 843831)) (node (node (lf 10404368998033204142098) (lf 116558433779736) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 110514274869385) (lf 123710025162959) (lf 141304359002361)) (node (node (lf 123705863938201) (lf 126457259802696) (lf 123705863938201) (lf 123705863938201)) (lf 62127843434569) (lf 66527500754985) (lf 3277089)) (node (lf 3825655861) (lf 53332287348821) (lf 69826438324303) (lf 3539287))) (node (node (node (lf 116558702772373) (lf 13422362631) (lf 116558702772373) (lf 116558702772373)) (lf 3825606689) (lf 53332555767837) (lf 16980599019)) (node (node (lf 6241361941) (lf 14630469672) (lf 6241361941) (lf 6241361941)) (lf 129207314784459) (lf 9371954918370892693662) (lf 3195139)) (node (node (lf 58827831877675) (lf 123159664394326) (lf 58827831877675) (lf 58827831877675)) (lf 8855446076609906966672) (lf 1117024664621465800) (lf 3375413)) (node (lf 8120639529) (lf 66526963769417) (lf 140203773485231) (lf 3514795))))) (node (node (node (node (node (lf 73733) (lf 3457387) (lf 73733) (lf 73733)) (lf 16644513944) (lf 103972048106303450790821912) (lf 8855513644349823500462)) (node (node (lf 47832447000599) (lf 15435874311) (lf 47832447000599) (lf 47832447000599)) (lf 1441184869865881632) (lf 105180088500219139439820828) (lf 17114816699)) (node (node (lf 14832345243) (lf 16643981352) (lf 14832345243) (lf 14832345243)) (lf 128657491869899) (lf 53332689952801) (lf 3350935)) (node (node (lf 7315267629) (lf 138552827412566) (lf 7315267629) (lf 7315267629)) (lf 14698602707) (lf 1630363545496281162) (lf 3522869))) (node (node (node (lf 237573) (lf 3473785) (lf 237573) (lf 237573)) (lf 33539064504365) (lf 136903762026649) (lf 141303419363537)) (node (node (lf 31338296188937) (lf 13422362641) (lf 31338296188937) (lf 31338296188937)) (lf 56629748359235) (lf 139103053717661) (lf 141304224653501)) (node (node (lf 4228112407) (lf 102266795671606) (lf 4228112407) (lf 4228112407)) (lf 14832771277) (lf 141302345474257) (lf 3211535)) (node (node (lf 130854635831471) (lf 131956831289446) (lf 130854635831471) (lf 130854635831471)) (lf 119311307415701) (lf 68727060930637) (lf 3457347))) (node (node (node (lf 1695903) (lf 3506559) (lf 1695903) (lf 1695903)) (lf 16912982172) (lf 1558297154224209946) (lf 2072821)) (node (node (lf 7969714099905612644488) (lf 16643981329) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 57729796874309) (lf 69825498701855) (lf 141304358887615)) (node (node (lf 2214846489) (lf 123157785346106) (lf 2214846489) (lf 2214846489)) (lf 14966989007) (lf 130857454854342) (lf 3490073)) (node (lf 169328817643540) (lf 119311441649815) (lf 62129856929895) (lf 3211601))) (node (node (node (lf 46730922074131) (lf 15704342533) (lf 46730922074131) (lf 46730922074131)) (lf 140200551866551) (lf 53332555817045) (lf 136905641238745)) (node (node (lf 102265185861787) (lf 128653061865496) (lf 102265185861787) (lf 102265185861787)) (lf 128107668906181) (lf 122610245099727) (lf 141304358904033)) (node (node (lf 56628003282983) (lf 139651399532616) (lf 56628003282983) (lf 56628003282983)) (lf 62128917192777) (lf 66527500509225) (lf 3408169)) (node (lf 8120639543) (lf 66526963769431) (lf 132507192090831) (lf 3490139)))) (node (node (node (node (lf 188423) (lf 3285391) (lf 188423) (lf 188423)) (lf 1414164371881812010) (lf 119311441764505) (lf 1974385)) (node (node (lf 118208171548823) (lf 16912449543) (lf 118208171548823) (lf 118208171548823)) (lf 1613893) (lf 123709890977949) (lf 9372081034554964132026)) (node (node (lf 12684861589) (lf 12482723892) (lf 12684861589) (lf 12684861589)) (lf 5436448837) (lf 12986944728738600517712) (lf 3514795)) (node (node (lf 3288719403) (lf 128657491050586) (lf 3288719403) (lf 3288719403)) (lf 1531274456747122756) (lf 131407546245323) (lf 3506491))) (node (node (node (lf 1679505) (lf 3219847) (lf 1679505) (lf 1679505)) (lf 68723570860061) (lf 8265118743802991411352) (lf 9445818464107210014896)) (node (node (lf 84628054252196339615170568) (lf 14362001425) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 118211393167559) (lf 9298167940976811278492) (lf 9445872513900345131196)) (node (node (lf 10805829787) (lf 119858981978166) (lf 10805829787) (lf 10805829787)) (lf 15906611405) (lf 9445746397716005126304) (lf 3326223)) (node (node (lf 62125695688745) (lf 131957099724906) (lf 62125695688745) (lf 62125695688745)) (lf 8117540287063797563540) (lf 13429788193594314162220) (lf 3342661))) (node (node (node (lf 139273) (lf 1187845) (lf 139273) (lf 139273)) (lf 4228341791) (lf 121510733439179) (lf 991335)) (node (node (lf 1269787) (lf 17046683665) (lf 1269787) (lf 1269787)) (lf 99135754491495030974873608) (lf 69825364451407) (lf 140204578693311)) (node (node (lf 53328528777241) (lf 136351925076026) (lf 53328528777241) (lf 53328528777241)) (lf 16040714443) (lf 130857454854342) (lf 3244315)) (node (lf 3691307031) (lf 122609976533143) (lf 69826572574823) (lf 3424597))) (node (node (node (lf 29139004497941) (lf 17046683653) (lf 29139004497941) (lf 29139004497941)) (lf 140200551833759) (lf 51133398294605) (lf 136904835801273)) (node (node (lf 2214830107) (lf 139648178307096) (lf 2214830107) (lf 2214830107)) (lf 8560262142083443769480) (lf 140202699612319) (lf 141303956250849)) (node (node (lf 57727649128487) (lf 126458065109076) (lf 57727649128487) (lf 57727649128487)) (lf 132506252353743) (lf 136905372803303) (lf 3522857)) (node (lf 3825639465) (lf 66526426882073) (lf 132507192058031) (lf 3318163)))) (node (node (node (node (lf 40134926082057) (lf 3457393) (lf 40134926082057) (lf 40134926082057)) (lf 104466222637210) (lf 136903762043081) (lf 13577312605488510992464)) (node (node (lf 117658348617879) (lf 327697) (lf 117658348617879) (lf 117658348617879)) (lf 11953832472922519257092) (lf 139103053766861) (lf 208915598770236)) (node (node (lf 1302559) (lf 14630469684) (lf 1302559) (lf 1302559)) (lf 7315497029) (lf 12986944728738332016672) (lf 3227913)) (node (node (lf 4228243499) (lf 139652607492186) (lf 4228243499) (lf 4228243499)) (lf 12544200349672429617172) (lf 137454793089226) (lf 3350935))) (node (node (node (lf 385041) (lf 3441021) (lf 385041) (lf 385041)) (lf 8389107757) (lf 1794139) (lf 9445818463007429755056)) (node (node (lf 101715631349911) (lf 15033171985) (lf 101715631349911) (lf 101715631349911)) (lf 117661570236615) (lf 53332690034775) (lf 9445872510601273245884)) (node (node (lf 10671579287) (lf 131953610063926) (lf 10671579287) (lf 10671579287)) (lf 5436465223) (lf 1941737) (lf 3211543)) (node (node (lf 7583703085) (lf 136355548954736) (lf 7583703085) (lf 7583703085)) (lf 9003002018649834291348) (lf 15906726093) (lf 3424585))) (node (node (node (lf 1187977) (lf 12214255621) (lf 1187977) (lf 1187977)) (lf 8523341879) (lf 120410684874907) (lf 1040471)) (node (node (lf 50031738740763) (lf 100065759117336) (lf 50031738740763) (lf 50031738740763)) (lf 114912455614661) (lf 123710025195727) (lf 1153061709118423230)) (node (node (lf 88521357631641) (lf 117661166649416) (lf 88521357631641) (lf 88521357631641)) (lf 8781650092566125297862) (lf 62129454243913) (lf 3522845)) (node (lf 12349530262) (lf 999917878962077846) (lf 69826438324327) (lf 3359063))) (node (node (node (lf 83418980732527781374738436) (lf 425991) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228325409) (lf 68725718605853) (lf 1121530463204868280)) (node (node (lf 2214830101) (lf 13422362664) (lf 2214830101) (lf 2214830101)) (lf 58829979639883) (lf 8265145767599913156766) (lf 1157563659344281824)) (node (node (lf 89464347826477860678582280) (lf 138552693194836) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 132506252353737) (lf 16175145161) (lf 3391789)) (node (lf 66524279119913) (lf 66526426865737) (lf 131407411994831) (lf 3440993)))) (node (node (node (node (lf 13422952585) (lf 3252619) (lf 13422952585) (lf 13422952585)) (lf 137451705688218) (lf 136904298930389) (lf 13577312604388730732592)) (node (node (lf 31338296188951) (lf 12214255633) (lf 31338296188951) (lf 31338296188951)) (lf 14295834821) (lf 123709890928797) (lf 1711436585126035516)) (node (node (lf 6375612447) (lf 16107044916) (lf 6375612447) (lf 6375612447)) (lf 13758980293) (lf 123710025179345) (lf 3260685)) (node (node (lf 7449600047) (lf 136354475212896) (lf 7449600047) (lf 7449600047)) (lf 121510330785941) (lf 62129722712141) (lf 3473729))) (node (node (node (lf 1302673) (lf 3359103) (lf 1302673) (lf 1302673)) (lf 95509714816837451367415836) (lf 52232909840411) (lf 16779215058)) (node (node (lf 101715631349909) (lf 15704342545) (lf 101715631349909) (lf 101715631349909)) (lf 44535120453701) (lf 53332690001999) (lf 1720444884026638398)) (node (node (lf 14966579351) (lf 109963645616186) (lf 14966579351) (lf 14966579351)) (lf 7449731147) (lf 134156258181316) (lf 3375385)) (node (node (lf 1387141674337476628) (lf 139654620758136) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 119311441748167) (lf 139104396091597) (lf 3162443))) (node (node (node (lf 1543675923) (lf 14362001413) (lf 1543675923) (lf 1543675923)) (lf 69823216705567) (lf 9224371956933029609626) (lf 712759)) (node (node (lf 102815008792731) (lf 117657945423896) (lf 102815008792731) (lf 102815008792731)) (lf 128107132035271) (lf 140202833862871) (lf 141304359002353)) (node (node (lf 725166411895472272) (lf 128656283091016) (lf 725166411895472272) (lf 725166411895472272)) (lf 62128917192783) (lf 57731273269289) (lf 3162407)) (node (lf 31339772813353) (lf 48934106603593) (lf 69826438324271) (lf 3178841))) (node (node (node (lf 14228324501) (lf 14227767303) (lf 14228324501) (lf 14228324501)) (lf 1441185969646010416) (lf 68725987057741) (lf 16980599003)) (node (node (lf 85837127663781805736280084) (lf 15033172008) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 129207314800843) (lf 9371950412022486253726) (lf 3219847)) (node (node (lf 58827831894059) (lf 126458199326806) (lf 58827831894059) (lf 58827831894059)) (lf 8855446076609906933904) (lf 1925227) (lf 3391797)) (node (lf 8120639513) (lf 53332287234073) (lf 140203773452495) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p2314781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29ac1248a59049621bc42c8a938d0e087a548c3831517191431f4a6b87b6215c0f2885f1516197432c886510de29ac547c85d07ea0fe4431885b09be2a22535ca7f10d60f6c0038645149e19c4431855307fe216c2bd886910a605d40dc876b14d60a12546c57b0ce12a2e42b885f0cba194c32c886510d621bc372886314570ffc1fa8a2a95130acc1eb429b89360a6c1d641cf839e215a543c3ff10b52a1638588228e9720b43a54a83904a1e72540c3f910b528ce3248a3294cb0a7c1d64a1394f621b4532828114261e6a53fc3fb080229f642e8a4f10c529ee37086dd10c610044354a7990ae07940148a778012001c53ac0b31447288c3a04a718cfe1ac2534c6870435299e32c886e94cb08d442a4801905e1d3204fc553000e05a40bc8865037215bc434402994ca054c4318801010e215c01480a1013e0024533886b14d221b4537885514e229ce11a81c894e3001c3bf87850e121c3c3b387d314aa2174322841f0ce2154c0ba885294df218c372827894db1dac13f8a6b8e1a1e7a534c2790dd6213c136826f0cf6012c27186d30bfe196c4324a678ca22002532c8010106021c531c1d910ad2986112869894bf1c343b544a7894a129c0194a5d88f60e5a52cc121004e0004425825104ae036c045874d105e1cda516c8351065284e384877f142528460038a11145a05c2525c77f0ee1200642f8a4b10d600a4050809f010620044328a5910a5296e322840d0ced20062a08655100221ba52cc009000e21540e2877f0f0a1c2438787670fa605c452a8a110c8a217252bc40d0ce920060a2880105bf104c37284df0a620f4c1eb863b068a19c416f82b894ab002c004839294a70e0c1ea4a518cfe1172525c85f0052028404f808314962194004885310aa07140058009000e1dfc3c287090e1e1d9c3e981750726159c5154a4f87061024526c4df07a5292e00388530aba05d43b5870d007529262e28548805300a44294a47870a122422e47878e221e1a522c4e90dad290e2dd8636948320d43bf81c4947f1c3c3e94a3d838a28ee3e987fd0f0928e63da8a37906a1f3251ac3d509ba0ae2519c29f093a0eb241fc841107d2886411882510291dce27483d88ec311ac34c403b904e198a014c09f010600a401d808710ae1dcc3b047898d0208723b9c85514421df43898789044609ec107476384fe09ee12481d883232134425803d02da1ca440f876280770644014809f0242009c42680011096217c0e7808b0e6e1ce439d88550dfe1c0c382874d0e521d9406d87710efa1c4c3c4803b007a066c111820e807709ec4358553109600ec0b685590abe21a442d81530c86105c506886284f715743b98864832300a404f8121000e09ec043819102f228b651187668ec321640ec826704f3195c43741bf844606fa0c8c2790322215401380090002212c32d81c502da1df43b087130dfe1e243a68a2d01b528c63898788945f0764427826504c6012a2a7c5eb0a9d09ee014809f0242009c00380011096073c04587370dfe1d3406d88550ee21dfc384876704f605e23b8c009038909ee13d87710e2609e43c48a2d84f6083a515c85d10b6286e1598a1a94530a7c1784a2794321db2512c2d10f6a1c243bf8a1e94471c243bf8a218012287e0e28854943b15ac3384a198e1e1eea105c5b50cfa1aba0cac2b3142d06062118670805300a409081950302082c106809f001221540df877f0e121e6c13f480182a6218a3b9c5530ace216c0b7c2b30a9900a609081950302082c050809f004e00040b7877301ba073c50c885f0cb600a23b8c0090efa284a014c19500522134004884b10ca05b43b087630dfe1c0c3b88729030600f417b865110d621540df877d0efe1e1438987090e1e20043da87d3143a002c004857307262174321829f0a9214fc2e2859b0b0d28660ca808300522134004800110960ee404587370e721cec37f87030e0a1dc43948765030600f40b682f70c9e21ac42a81bf0efa1dfc3c287130e121c3c3f087b50fa6286450ec33710b528660058009082e0e4c42e8643053e0e0c50c83ad08ca110250dc38308160f5250cc383096a12e41e9840910c5285e2b6854c942b17ac31a4a13837e215219bc00b000e0cda3b9c1950e9a1bfc39b87610ee528460a981b910c621a42098a0f8ade283637786708ee7073c3b9433785a20cdc16a4a0b856615cc2a647738002212c045865b02d9060601480270002036c0c08751101e1dca504c22b0381281e08984af06420cbc2cb4a058dca10ac33a49f3864227ca501c383081a0f4a500c7bf105a1ea24fdc35313f527fe3008353009527f6420880093f7069402549f98dc61b4a4fbc6470d6927d62e3899893e70c8c35649f1892e126401949ef8c8e18fa4f6c5f10dbe1b4a4f5c8e300e624624e8c9d1000927a612085b893bb164c4ee859893cf16d42c949e58e121dfc0e047278e4e1c6e01586ff0e351be637c800493c7001401586f9105a1c624f0c5c10065277e134821893bb0c8c01949db81c600ca2dcc5b90065276617f84ed08b1275e32486b493ab08d434b49d385660f424e8c03d0dfa20bc39349cf8e4e00f24e6c70b106d272e04883d4939327244be83fd12ad27261f383eb12b5271e0f389c583e624324e1c9c3138a25a41f3896c938b0fcc1f0897c938725d44c283dd133d) (ReplayFast.packedGroup 6 0x1bec32c873501110b3e42f808310d62174501802710a2106c38788550c8619dc3a6885f010621ac42e802710a2106c1c183d5054a154c00580070002212c04487350df61f7c20387710efe1c243da82cf0f1315d454b474d801207143c0870b106e1d323b6c00915711c3e01388510836215404180090406215c42981c50efe1e043c287090e161c3c3cd88370fa61db443186eb0dde1b94436886910de08d40dc825704fd1db600580090e9a280c1e9885d070e0e5423388608e9b196443786dd09d221b443082350ec11cbe41287d88e0f21043eb409f813e05d2050c1b902f1009e013886b0ca2028237fc3850c7d028642f802710d60284041885503f21934437800b0012001c0e2877f0f0a1c2438787410fa602cc1c9815314f90cde11a886c84f3002c0048a5c832300f4383872e804f1bfc013411b84560842043c3670a2d009e08d8087010a028401382790322002419b815310c6107c42e885514aa1f4c38787850392088411a822310da21643208681109e1e2435786b1020e0e5e1978032866f002c004800701661cfc3a087130e121f843e688550e9a2894110822310da216432086810d6211941cb885d083e124c4318861096e110a0c8c19110aa00240a98863066e1914320885d0ed721b450f8a54866f051442a800b0012001c3388a9b0aa6216c429833702f21d9c3b687090e1e1dfc3e687bb03920b5411a835910da14cc232849d072e217219bc1b90aea21a20c8c007001202cc3a2870d0f721dac42a800b144a21b432086711536154c42d8853066e0b440ba8179035a0aac0c8427984f229ba512c2350e9909e60a988550e9a08d443686dd04f1288e430876f870e2a3a3b2c1530165046e041811b03b6075c52c88568e6f1cdc1cb42cd8f9a20d43fa411b90be028408d841310c60024003815314e9046e166885f0142009c041800b0012001c3b7885d0eca092408d886f05be218c0a980b30e821c243e6839708f6119c43688610cf629123b2c76f10ba1d9443782df144a218a16fc84f09be0f4c1eb863b0c7a19c436b86d313f6151409982de8ecb1dbc42e80090eca216c5128863144619c42a98a550016002400387cb0f9a1c4c38487e10e821ed405982d105aa0514152835907ae14cc25a84d508ca2ada512c00b0012001c0a980b30e821d0c384870b0f9a1e741cb828108ca11ec233822110da21843208a708ecb1dbc42e80090eca288e3208a5510aa21b450fc7d3046a2846387878503911dbe004800707060f54508870d0e8a02cc0a98863149e1dbc4374a118c8a19c42a9838307aa0a9400580070f720b4454d885a8edf0a9432286710aa6002c00480070eca289442d47658ce215cc051473b8d1a18fa166c85f0142020c0058009000e0b3443786e50dba218c436815301661d043a187090e161f343fb873b1406297442e473b896a13a4289846b10c10b363b782cc8e0b1a2431f42cd90be0284041800b0012001c3828413081a105c431885d10b6054c05987410e861d14384870b0e1a1f343fb87b9072e11ec233886d10c21ba41c3886906ce145c16684b5054a0f62382c0a10012001c08d886f0dca1b8c431886902a602cc3a1870b0f3a0a140dc885287db216c1b382d48237028408d885d001229543e9870f0f0a287a08dc85f0142020c4278009000e00044258383140619141ea835107da288c059811b02a6218c270804b031a0ae42a0865901161cec42987050eca05b450843ed8566028e32a8864814302841f680a294570e1c31f484d8b7a00ca051c0a310d6020c42f8a7f0c9a21ba3b7c0830492095c53147038e221dba051c85f014602840418a8710ae1c0c13d8853109a0f6c51586710c7619141ea885d05662a02515c0070aa615bc43481b9050a284e54181788ed320943b4484d8c86213443183db1536216c1fc885d070628d4501484d87b60ffc1fa885b10ba191454d4703950e215c42f80a30142020c00480011096284c093808b10aa1ce43818729109a21bc3728a7b10c621b41fa823510ba0724501878109d21c2c43088370ec12136426884b04b2094401e8859066628ba509c0091456284c4374a2b8012215432a81c510ca1dfc515870910a6218c3cd86ef050a06e44344a8790be020c32c886f150e19744324ab98392273434c4a8395061da255bc44310c12ad614f853e956716ec3574ab18b7e00ca534c5eb0a9127364e68780805327343e740278052009c043885707da1bfc5344aaf94aa2172556c64508462a7e2bc867694d321543a6865710de033c11083ef153e21621f7c26714d10fb600483db07de0fa41f683e3014621ac431885b10ba191454d86eb0dde21b44348855046a07243bf88530e1206e43cd8286955713c4554c5ff0da52a9e1598546953f088c42a4a7783b607523a6c009000e02cc0e7c1c915321d02013c083039e09ec0e780290106009c53b81db03ad1cde3e785190e161fda37fc1f110a9009e01381210002212c0e781cb01161cdc37f874d01b600a40518a9e954b1c243cd8280954715d43384aa18ade19c254fc8550ee2088c3c08a8305012a7654c879a953715e43384a99906a1dfa54bc36710d12a3e26a83d2950f0f6c54783db0706293c1ea886305662a1a54ac49b093e00ca53cc82914d71ff43a34a5983d2214a0e7c8570052033c0418a79039e)) (q (ReplayFast.packedGroup 6 0x22a444a842316a52d5602c805707b60fa444a8b5384060334031889903de070a5a8c235169f2cd434c4b4d8e161e040e04b4b84561a625a4c65311412d1659b8b450dc623245a3cb0514dd2d1659b8b0511621944464857500ba016c31a8b438bd62d0632d88bc967f07fc44a4b3d83fa226259dcb050cbe22c259ccb050132010c01f8493093a13da59bcb050132010c01f84fd091213fa52bc64514ad2cd641e878703812cce11a889c964b1a2c31f4b05960a2c944688099096a119432686590caa232445088bd0c8a103458a88a9164e2254599851d14392cce46688b907fe2cc644e8b2f82a62cb611a8b2b8a261a64594ca2d0fe92c9e02c80570122032e10180ca964b0264021803f0926127427d49e593ca1e6a591c36707fa143a386c70d0b36205c56641e780b2015c0ed81e703fe228444a8091081e032a58cc0910f112c16016802f09be13a4257867b0132290e3248449870618fa04cc02f005a026422484df09d212aa225c05d00b6193432a88c9117a1ba42b78a42889300bc0168b050956112c04c838711a22c642244b218c9a232258fcb15160d2c663268b18963b16d42cb4b1b8cb2234258cc8c90c8218fa58bc2b311792c5602e805716270acc2b9841705dd2c4620b8676961f0fd45764b0d80e60712585c3f116130d9c2874b0591a2112428d851d14ea23245828b078caa22f2582c64114392c0e02c805703b607e444a80910195112604c802f005a12cc26a84b08133010c01f8449013213f2224c02f005a112425984d9096111263238b03089218fa04cc51b01312c0e021803f005e00b422584b10cf613fa04cc099160329bc4644aff83f2227257ecae90721026645880990a3a190c3388afb8cb62bea57ccaf915f715ac45e4af9855615e44544af7837205da04cc099116212d423288b9113a22b402c8057005a2bd444a8081018d2bd61ee8af380e62bc61c887cd0e122bbe3fa8aed82a6144a575c153015902664588a7f007e025c02c8057005a02641018ae58102033204cc03f01311126021803f08922b9427f4ae980e62272573c03f005a03a2572c449005e00b425584df07112b8e341859295c306e430c4adf89b214ba56ec49308b12b6e33f848d0d612b660a9808695af19ec36f86ae95ab19ec36f86ac8f4719ec35647118e221e8a569c47b072200a434e4ad18d0e1b52567c3670c2d2b361b3861e959719fc27f4ac988ca0a3c1da4ac7829a01bc05646fd905e1bf2562c153050d1c9e393803c9587052c12a8284958301cc1c94abf84460a0255ec1f31577088c0e04a1580ba016c36f8a148ccb191c33247198e3200aa547c8d10b922312332c6fb0cca22e4466847b0c86232444e8a8f115208d40f98ab900e6225420c8a6e956f20dc559c70b0f02070a547c89d07b62a3c557c821152f1c244198a62951f227432188c914ce2a1e3318a8383ee2262540c3db085a2254538c0730721199646683db14e219944648a811162104420a840911522254456889d03f201cc54186630c9a158446886e711892a0e44e877f90421c243bf8a72950329c43328a7f8ca22322538ca710c86232253eca6711511bee32588ac8df31bec37c4a7194e2017402c852f0ca222c453dc4df14eb19344684a71919a00bc0168465074a22b4259852514b929be32888b094cf159c44c4a5d94ba0f6c32188c9113a1a5441b870b0f9e19441c888b100e6105444a4a5d9182017402d859b0b3a231452e863694c708d434c4a5d8cce2966464856914a7193c45e4a4b80e6070a522c17d0886110406a80d905f20bd44f14a4184a21afa3dfc82d0f7d28d61c2845c945f0ca4192853e944b17bc2a44a23894600ca387c2b50e1d287e19582a290a717bc31a484b80b2017445888b9082614c23dac7b5120a23dc02585570bfe24023dac84b0aca157c3da89a69097258402585590bfe25723efc1f5002e02ca3ecc989081a25e23ddc67b0cfe26fc25d89928f730ac42a347b58bfe012a3c4c40f14a51db63248ab28ed715c42a4474d90321ee2387c5ed0a8d0b3e2cd853e82e3032c06481090101009e29180ca800300040138854813f190c33b402783de214a000c86b0002009c4288855013e217c0b8800b000e0b3c2a986430cea0f6c216842b0e1e216c43187cd0e121ed43c482d4859f19cc33c82cf0856218a387c3db084e2aba16fc5e513f1027e01388510836027c3218674813f009c428841b10aa020c004820310ae214c0e2877f0e121d9c04f8671059e218c16f8a66813f001c2a9809e859f191432082cf10b9101e29f86a5075902262cd861a800321ac0448000866f1c243bf8a088113022442b83370106075a202c38507db1a1431f408990aa00240e2877f0e121d9c3cd865910de02244294337804e21440b8c2030cbe215a044c0070dc621a40dc8171039a1b7419b827e800321ac42a802710a2020c004885f08361c3c000808910ba0fb443186eb0ed50fb6044885d07da0b3e167886c87db292c38487b50016001c32086e90cee21a42a9857907d90b3e11a847b0ed902260058009000e0e0c32283d50cee0a942a9857910b60b4452087b4800321ac42f870f004e214420d88550106190c33b80010af2216c1f888630dd621b411a876d08e2288a000c86b004e214442f870f0c86000442582cf10c6101450287df10de) (q (ReplayFast.packedGroup 6 0x208e1c3864110452cde151853e954b2a940fc88c9116200b4017840d082612ca552c0a703f2232455288a111620e1c59b86450c7e196434288d0966f02640fc88c9154a228402e8059005a00bc25985310dca2c6a552c8cd116207e446480a708ca2a942448413115a2c9c44a889d046a01cc0f88ab8954b22c40fc88c9014e0e1c016802f08ca12cc3228aa507da2342552c8cd081a2c9c44a88b902a6191435c8387008200fc31f868d114a09cc530822504a2074c41981db15491ede41287b683f322c40fc8a748faf102c3eb4a5d8c9618fa411c67f0c7d155633f8a2a83f307e446280990aaa2db45294555919a1554053868503f223141c3809900ba016423284890dce22b429886d30bca297431f4555805a00bc259864b014e0e963428a2a83f3029c232855507b607e4249840f0816233444a88a90ac20e94460870b106e20944118b36874b029c0fc8555074a2c0e1c387048f9b0e1c4f741f9814e0e1c0fc867f13dd07e6456855507b600b401784650966104420a88a9112a22742b081f90f991d1e2fa86d28aab294c5a48099014e0e1c1e98091112a020c1e88b55119a155423282b31152100c5818663104220a441a87fd10661d1c38588c10d1218fc325889d115a01cc5a980ae96072c0c44e445188a2086a5aac555014e0e1c04c8465091a124c45c88ad07e62dbc41188250fee194c32783d307a2228445e82b3012222a45aa889496df0fcc331865307a622840488b3e8aab15842aa88a896db1b7c2f58b6496bb0aec1774b098c1a1e7a0f3c1db167609fa0dfc3e51611029e0df802d005e029c25784b103ce2d725b5c3010b212da612481d296cf18242a4455b8ad615220f3c3830132017402c85310c962334020804308ca079c468864d0caa196446488bd11421bbc593856b112a22640fd889d0a9218fc5318609106e1a2c41288a50f0228220f3c09907060f4c1e8805d00b214c432588cd08ca1b94373809d11922314452865303ce193c2ad8a61114222f441b80910566209444a88a910462d86201866296bb026402e81bf00b200b401780a7095e14c45adc8b1162f194432b88c90dca2342514c5791451156e2a98561145222a22aac05d00ae154c2aa8b1705dd029e05386a30ab6232432381bf0132017402c802d005e193432888d111622d7422484aa814f156c46480a701322d6a514c05d00ae28a25adc64d16ca23422adc0a70132156c2b588bd16c22d6c5b2c67b0da52d8e0dc861c96c31b745adc65511a1183640c88168ab7029c32381bf0ce21b744688549160d0ea633e89e6814f06fc30680a711920ea42ad867d16b1156e32380410086182430386dd14390ea6323804100861a942da8a1d0c0d029e30688c50b8a06fc45a809900ba016402b8041005a010c017846516b6166c35285b50a62182430388b90956029c1d488a90ada0bc21d4c55b07fa0d9c30b8815102e209440c88230ff2198c59181e7096e22c2053c05900ae1194147829f075222a42ad83fd06ce185c40a8817104a20643db88230ff20b543318519014e076c066889496b72d6c53a4b5f8ada2ad25adc1bf0c8e00bc016805900ba02645ae84ab16b622f45af853f0a8a1fec5374b5f837e191c33d802f005a016402e809916ba12ac1ce863e96bb1b842984b5b8086183402085410c16181c33d8b59808600bc18085968c1b18342f285e315ff2c1c4684af98b76017402d86e9142315d431b460d8b76017402d860d0ad217ac31b88d10dd22c82306c5bb00ba016c0208043117a183436f86370aea212e32788c88ff70e0c1e841bf813200b401787fb0a0214940df88b11096102446484b108ca0f6c20488ad082222a420a889515fe29d42ad889d0f9b01cc1c887cd106a208433147d394221f4a574c28f071d06fe5a387fb0a4a00bc01686511192107c258867b01321b5c2158895115a06fc452826715f106fe1ed846515d20e443e987fd0f0a22740f881be8e531ca401e4b578ad214fa59dc1b911312c062b188988ff722d4016802f095612bc3fd840f084e2c023fdc8b9074a026423288951676232420688b1096e1fec5a3c65711a12d0e33e863e8ff71034458867b0dba1b4c36b8b43118a1fec5a38b4096a7005c44c4b478dba2afe2b586728ff7076c21188a906ce092420688b107b6054c288865f0ff622843fe82670f42229455f889c95af16ec56b4b3b8c9a234444a88b908ca2d4c4628b471676102c5374b4787b6208c5a3882511621fdc20588a916ab0d9c0a9851896a71934468867b01321b7c36985eb14a52d1e41188250fee2d1625b8aec967719841ed88a90866156c0f386629673159c3314b3795fe198a50acb2111a1156e2a9855b0ac222f450a88c4960b07ec44c4af98cbe2282389c40f01291c263fe87fa813b027413388a1005e00b43848713095d1f5e1c189d28e13027413388a10e121c4e372865311911c2e2ce86948e131a1c017802d0dfe12ca04ec09d089b1a1c10c409d8d5200b412340999676228459b8b39007e00b444e8247013222941f7844d01d1026659c88cd046a2cec4508b47119202643228b45118a2c1445884b508ca29844188833106e1c4c384870b0fae1e6c3fa878116a622e420f851d0ce219d40ed82030386225444c81b915f20a1c052809d07752d4e02c805716aa143c289836702a6) (ReplayFast.packedGroup 6 0xd345c14c3b821e090a61cc5e30a8d30de14783928417191c105447988fa11e438d4c3583ee3052619c073147a30aa618c67d16392d8e1b38b62983711e460d4c2f961623a2616c36707fe143a615c3f514e130a63228c24984f0d9c2e48616984b103433842c19176221c39342bf85820afc2874c238706103c610c09107a5307e0b389d0983b103c1d64c1b86c2143a60cca2f06f1305e0dc827e982b089c0e04c1383721e42608c9af06ce257a607c56b0aea300c1b389a6981b044c2554c0b981625b41ef895a98170f741f2895498131c444244c078c9619f42da84a70d5930160dc81ef04fd300e2b5857912b930065a6884497ff0d4c15b4bfd8ad6151a5fdc82117f32a6455e4bf783722b320d7c1af0c39097e12f825d0e4d2fd62b7867297e7109c5f8c2030ce92fbe06c89e297db0d9c1694beb8ae619c245ac8b500952fa63ac89fd148a16225f3c97917cb195c4b44be3840619ca3d4c2970df21ea25f0c917096e24525efc96d12d612dc4b44bdd930217d44bf4b6b9002273a569c1f311e127d64fa8ad31316132c4be4ad3897613044bd49f59346262425b89968f771eec4cf4841933e11ac4c94835868e0d4417741ed86ca0d7c39341eb83d623cc10088d683d707b40f588d2905b04ec074481f934611ac4cb4819933611ac4c7480f8b8e161a3fec367002e0b4a27ac4f506aa13ec022813f0c1615141ea44f9808a13f227ac4f9008e13d23f7c13f012d1f9e3f387ef07fa100c47147ef92b6100446d47e7933e23ac1ff89628fc727d44cd401f80ae007a3f0c7e111e6079446947e183f6078c46b47c3876604441d644918922125401947a78c8a108c3d2c5730ced1e5e12581e304fd1e460a981fb050d1e2e1508b6a8a2b145440b861e8ef70f74569401b809e006a00cc04f0031006e006801a8033003400c402b8f2e00aa39ec7970e7900f63f7803c8e3f203c38f4701901e1c02002c81f00091ce640f87388e63207c3984717903e1c5a3afc82d0ebd1cd641687348ea720d43a940ff906a03fa3bcc8350fc51dde41a878a8eb321043f0472b8f4a1caa3abc7a50f211d263d287488eab1ff43f3428d90320a320c5c81903150c6e3e1831a851b1e9c146418b8ef6062a3a9c77703151cb63bc818a825b1d6409640ff8ea603fa395c75701fd1c8e3aa80fe807b1cb401e471f8e5600f2015c72300551c7638e802a8e031c7c01540058e0200125edc68b0b312eae3458baa880f191c2034bd98d160862563c1f1158d2e5e2b68b9697af1a0c3a3415580a2055203bc00900ed022e007808a82db00440b642ad80260ab214bc00b052d0a66005829886d301541b449ed8cf627b24ecc68913b1006e003801a8033001c00c436b80aa0daa5dcc57917712dfe02e8b7e964f106c59342df8d060b7a5b8c64516e10dfe02e837e870301741c0437980ba0de21bec05d06f90dee02e837a8377016c0dd41bd80b606f20afc05902bd058e02c816282c301640b04b83863e0c0a5c0cb8317012f560a981f105012f4e089824697a30ad42a84bcf85fe16425e6c62f069218da412c5eb15a1201e40c88068f0320943c04803906a200a392c72500792f2e26f86d6979303f40e1472180561fbc3904bc78b3a1a5a5e2c46b12d52f0e28b8817902e20643fc46fd8dfa00123d6c81f0f5920be03181c28f571f1c41787aa9783040c0404bbf88d61a525dec3710a552eee31e83d29773105c04f4bb78b3a25c25dac4e90db52ece07281429763186434b8baf945a204a5d6c29d0a7d2eae10f8219020a27725d4c6890b252e9e5d386590cbe26225d3c92d0cae24f25d2c65f12852e8e3288ba18ca624b25cfc9ad173b195c4bf4b9b870a124c3588a351733116408289f300652e5e158854c972b04f40a08a02890320dc3fb84810d3203e42894b938432087413280e8972309944fd4a238942288a5c7c03104852e36101809103ad2e2e0a0827297131b8c3384b8786ce171c2ab859d0c2d2e161ee838e97071a1434689529703265c343894496ff0ca41bc4b7d840a19ca5bdc5f304d21b52546c41715192de6279804a96ef16ec56a4b7584de1b5a5b9c26d00952dc61c1840d07612dbe13784f30dad2d2615c83d896830c0c22f4725905a1c9259bc99308462562598c10f15612a0637b86d29453099c12148338dba2d923e7c1b90c3d02760fc8b41013a15ac0fc85490bea2d1a332c423145112ce34a8029071d0e8e41287ce83cf0adc2a3409d8ad60e8c0fc866503ce02743718b4683cf026402e8059005a00bc29886710c8a12ca04ec8c10746199446688c50b3a07e40538465150222b42448645117219dc0ed8b47013a2294112869b106620d43cd81e7049622841018899112a06e45624a81874619940178041005a010c1c584b30dca2d9a332c1f90c822d2433843a38ad62a0446683db03f200b40178465166e149445c84b3084e22541d186e311a2130459843a3805a00bc5408b370a4a12cc1d1866516a7170c29f4b37950219940178b530b8600b40178b6f096610a459b4b6f874614fa5aac429056d2d4e02e805b0c6a17ac468865703f12a060fc8a8116931b745a34a8188ca07e4053848d092622b42b586650ce6076c1dc889d169222542178073147a2a025a4c043085a2a9615b854c8e8720943a141f9814e22c40fc88c9154a)))) (q (q (ReplayFast.packedGroup 6 0x22c426f8d0e9bc716744604de1846a35f2541ca83191136ce3418db29bbf1c4413f479784961e5c64ecc9d041d37763458596902306444084a7187c629c2416c21f020a20b26edc3830c8a10341d64d51865e3542511ca231bb31a0435886ad04822ac26ebc17f0b193756450804a9ba712246884d5f870a357c51a4dd187ba01d46e782cd0721373e0a8847d0a2537360e981d7027a025a6aac2f11aaa0bb26e5c65b122937262e3891c9b8f246c32e890c9b8b19744bf4a29805a28a26e1c6e115bd37060db872695bf017402c8ade9b7f0c7c1804dbd893a1bb43564dbb820e03a2697c3391a5d1e8e37087a28d3f08d434f4db98af636de21486709b6b10a45f54db38bea1b526d8c6df0da936be09b80969b5b04dc0744dab8c9218fa6d4c0931b4f13ac1e94da582961c9a6d1c67b0dbe1b5a6d0c47b071d367e2fd84ed0db5367636d86250dad366e04884150edd36660dc82351761365e516879a9b2b0a444f14d9388e21a626c8c4710721363e1b3861c9b1b08c40e0471788f62d2a00cc71700312a5e54b879a9b17069413a4d89846a09fa621c2331885361e34086b49b0b05140634d83846a01cc23d83f518b9360625f8c828fa701cc1f187d314e135fe10286749afb2adc34b45dd8bba1c9267fc06101b508ee11d8cfe9af70e141da47938e021e4a6bcc4830d2935de31e86d29aeb039410f4d7389de11626b8c0731a6d31161278c4481f30a1407c827e9adf1b845b24311861e0c441c74d6d88320f4a6b5c4d90dad35a625b81be9acf138c4f64d6594321e826b1c1b90f2d358609881609abf0d342304d5d827209c26adccf1050134462048d109ab316dc0194d578af60bc26aac3450575354e35786ad1aa3044c0194d4f88ce30aa6a6c3e31581352e11a81c09a9316c42c94d478fa60e4a6a2c21f1a8704141234d41820e087269fc645076d34f60dc85630c3908e611c814d050d0b9624e86450d5a1ac41728033065234ee2948533026a057a172c10b021e0b9269cc68704ce086269bc22b08e2317269ac4f11a6717fc36d4d31826e0252697c12b139d34b603281c29a570ec4694c10f00f5349e2f185489a4b0f54691c351057134861508b5685ab015402782d5114d342e24680a7144531fe31e86ed0d6121460f78d0b000f31b43ce40018012001c000877118fe21423abc7571079347e06c80d500ed34760d8827e85cb1904375849d076e14cc2968347064a19c4172837a9a3714b4084807a9a330e1424483b09a2f0d2c15b4a3b94760e4a68ac05500a61872687c05900ba07e429740999a1e016402e80990a65344e324849d1a230e0c1d84d0f80b201742984d0d8c760f42237c4470882036406a846f13c5342e1288d069a1302440ec4d078446305a4e9c41113a534162b685489a070d2c15c429985321eb438e4d01836a187a67fc5a90d2d15c62b8816e99fb15dc55a4cfb83f6054c1424c8b84a2322a67cc1530fbd33de5948518990b32145a54cf5826e039a38bc7170e3933ce1438cf18e221ffa08fc50f023e1462677c29f19db0e0c20583ac99d7103c1d84ce98c920e1424983b08ebb1d740aa4ce786ce23da672c1f51495338e2168a9e99c320f43888c8c99bf0a7c1d94cdd8aa619da66dc46b19b32d2c594850e99af11ac5a54cb5996a26420f6c05503d933562068cd38ad6027a624c1f1189133460ee81c0953f190c54f4ccf86ce173c30b42ad802e0ab2553c573154d1e9621687a48197024420d80ca999b1e7465842ad987e0b4c14882ac999715cc2a44cc98eb21fca663c251180b088c6024cc5884e080c54f4cc38c8a108c2bc829f05e214fc176832919830d141be4cbf870a2a2a65ec01f019932ee2118a6499730e145b88c9b00f628d422d80310d1232de1a58302996b11ac6384cb398ee3192654c367195132ae2368caa99630944657c22317a932b61b1859f0c2d32ae06a84429953159461f475d8e3e1d72653c5170622144a652c083015d328e61088e49943081c0e94c9f8cfa27ba5e4c67d179132763bb879a97db004c0068bed10f9326e081807a993315b45534bc98c8e16d435a422984522f2264bc223042132561c38c20830b08b434b8185041d324e1288c8c9923024c0ec4ab58c962ad2647c38718b132361128c8b82a60a02644c89d0095321e3218704978b11ec5e24bf3966a2d2a3f5c64517e5049e093811d0161121e24387010fd5321641d87090a25320e1ad85169903103421388de8b571c8440585aa98ff1e1453580ae98fb166c5d44a658c96299263dc1ef169931e61c3841b184131de036839098eb15e42174c7380e6071a638cb4b18df20dc636c781141131963928c65139d31ae48f85cf1235314633f8c5098d3054c46a4c678ae22a9a632c71918aa1bf2631c99d0b92266a23cc725139e1ca4002871908f23152624c223189131862168a9a98bf092c49e4c5d8fa60e4262dc41b17e131660488c5788320acc1ea419d809e014c0bc4193832606740b94c5585260e3a593c8a1112a2c9c4584c53882e2faa628c9f10d61313e2168bea989b105c1784c4b8aea19ca624c07317aa311e54e81c2988b088c0a5828095771e0455d4c4380ea070a620c5690a9130fe00b82d4973319fc3588b9908b92e6e320867f09261ac43568385173616d42e08033020a043c23083b5187b) (ReplayFast.packedGroup 6 0xbc02b8041008615ac1cc86f30cfa2d9a1ccca670c9615ac15e8c2516090136533864b005e2a1c15e8057009a37bc29c86f5073215ac31f838316090e660178afe809b23144668a291182015c01786f3009a299c3258a870082010c59e878b0c162b9c59d88c90732287259eca67070a2cee52e8a6695cf29d4017c04d057a00bc1518a8715ce23043418b3b167a23243218ae711821a0c31f4b598d06112259eca8715ce230452c8a5296770e145ac4ae7918a2a1c51488cd16762b9c4644b3b8cf6027436e853895cf013415e802f0546231451488cd0cf6290c5374a878a7a0132533c04d057a00bc1514a298b3a2a3a508c05d00b6284245ac4bb08d6143a425c65103f1204651086628b671a2c2c9404d809a190c4648a67009a191c46680571172192c456847b0c8623241fe8043008200fc6448aaf150d013642588bd009a14fc54188c5116a23242b0805711720d9c2cd85b3104e183440845b38ac2015c45c83fd0b65212e42588b580ae22e4026853f1506231401788b50b8623042cd8ae703f222c402080431bb62cec3038899167a23445998a2910292cf633d86dd106619c41de863e96772b9c458804d005e14fc54188b50b860104021854d0a92182433d86dd0c7e0efc3384afb802e07ec0bc4ae7857a01341dc865b160a22f2571c5eb0c61013657188c9009a2bec4584ae3809a29ba52cc5f515c522d62cd85b51169013602688c50aea2962541c59b0b7622d2026c55300ae22e41b3804d119215ac44c88bd150620540dc87cf0c3a166c2e285c70b9e230457188d095070ee40fc804d1192376c2b58a298e8622b445e83b90cba22640218041007e322402b88b907e22c9c0398cf8809b154c02b88b9008200fc02183fd009a2a145418662916b2a3c46645b3967a198a026c04d14e914e632386ac809b2cec6f1859b077207e4016804d0c8e1ad44f7838715ce090c329821f14522282026c05711720d9c1fe8b3b1bc620543fb86610c1e0ee40fc88cd0dee169c0268b230a2e11ec2d98153115a22543258c1c809b154c020803f008612d436985c50c3a013445a83870a7218fa026c057117211ac25c84bd0a3205440264de38c9a234433d86831bc6233259dc81500ae22e41b385531676187a53ec0571172190c46483f30086010401f8c890c7611ec1d18a85150e194432988b10c9e228461588bd112a316453e4c2781ee1c9a599c565184d2a3e020803f008632245478043008200fc6448b33106e1e046a54d0f84ce074a641c3890c7d2d6e1158d7c962f08946b14b1584561a5a582c043154929261c28b249023292430b47938c821ab211fc793047d1dce1c387728b67015c45c8041007e010c23d846b0b6622b22f0c8110bc12b9632f865311622c54464476b8bd61daa53fc47b0d29284e0c38189050d0c4e18c83130a31213e2628c828df707c46c145b3870a22d2053c6810c7d0266233851280b316cc356405780ae22b402c88a914fe1994464405980b229fc464405981321b944688059109e1bec45280990dca234412886ef118a029c466822503962c9c44c8b05002e15940dc8a1304fd1bee04c86fb11a22c5c5724b218d0e18fa547c1ef11311bee04c8b5b00ae22b432688c90706026437788c50c8a029c46686fb0c7e1a2c44c88c10aca16746cc889c8df7026437d86870d16234446085c9118a1bbc59046fb81321bec4608a7f11921b943778a8e94ff29fc4278d0f14e92bf61c18a5c94ff015c456840914dd1bee02b88ad0b8a29fc37d863e95cb015c45688b10812343a53fc043005e0e141808bda8df7015c37d484f962e02623bfc09703b1026602b88ad01321024458841f14fd120e2418295071d015e42788d116421dfc215838b109e234402b820300b31964450405780b2015c0168ae490e3080c33b484f8efe2bf458b8dec809b21c4026884f1b8306c46e04dfd8b5206dc30c4ded91621054687c05d00b222c40fc84df0a552bf63bf80991a1e10ac53f4adf80c603123bfc77f112a029c466805d00b2010401f80431bfa37fc46886510cbe2324450809d0a5e2b7c25a8ded116a2bf43e583a30eb220dc2218d9314c2033c11083ef11492bf61f18afc9bff195c3bf4b3396661a5a6fecb170efd379610381d49b871594050c01703f602823bfc895014e233402e8059008200fc02188b103f21dfc46484131bca14ac37284d511a222d46e183f9163e22a26e1cdc3113937ee4228843074628b41c78695059f0a3c1674dc388e201cc59fca6314f700a46c8477f83f222c402e80590efe104453d852a8eff22a444a8b3f1b860fec05388cd008200fc021864d11a21b9c46285611912198c039877e9b87343c53a4a15844a1a5a35bc23704fd029e05386eb0dc22852053c0a711921adc53a4acb83720a1a35bcd0f14fe029e05380990826107c35b8dc30cf60e244f746b78132104c35b88b10082010c57c85b50c122bec32d854911791ade02e8059014e14bc04c803f00861adc464864108261ab43d18aca8d6f29d405386470f451ace35b86390d6537e615b8550814f12340534df78292144a6fac18704fd37ce37086b09be3166c30986b5044209fa6f7c493014d37b6020803f008611ec23888b909b222d2259c59d096537ae6cb82809bd311ec3854de7970e11ec4098a2d0e15379620980989a1f)) (q (ReplayFast.packedGroup 6 0x27fc715c26f1c5307640e9808d040d389e2a88e258a9215b415b4e238c7a388630086d49c3f13940204e1d8ada010a70dc2410065386635886ad0482278270bc63d13cd38565fb89569c2719344c44e1185ea1c9a707cc1f0aa1288e3768a229c1b086410f81051b5915761c1855d11f5382e1c183850c7a19343278ba3131225fc13381d9105b20b470380411c1304dc10f4e078c7a17fc36d8e0586a21542416c267183a20b469c4d338c7a138c6994df5870607f447d4d51831237d2016c02d1aa1288e0168a229bb300b46ec49e1805a27826acc02d1ab1354e0168d5285cb00b41724b99805a2e62628c02d18a12e6e0168b9a980f00b460344a7805a129a426c02d10992e460168b90966300b45984ab1805a2ac23dac02d0f6927fe01689fe93f700b44fd4033805a00ca4eec02d13b916e601685b893d300b44f44e038c8e190c4de4e018c8624820ccc1b10332186a6ffc51d0951124601684909bdf0e0c20783b29bdb0e0c3438a4f09be102404986db07a20d4c0208c25043e378e08280e89a5b07c46964dc98dce2f2a6cfc6890b21360e25a86d6809700b427984f10095360601684a70b8534be2968531064e0dea689c02d09be1a1c5e586d304d627ec04a83d699ff324c6cb8a1496e700b436a86d3155605045b949f187a20f6420c8094842b00b43408241042a00cc4f882fd08bd22e601681d70a9a22e42a44b058c9e2c14328897e960b193c30786610d2219344d68d2f1a261bdc67f8b049a5f0f6c208841512ba23942b081ff0cc52c16327865312662c1445886d69a4309b40204d13960a193c329893309e60f140208d0d84da076267fc64f0d0a1a0c34389a51292167450a8839107618343848d0d082a10642078cff133229d44ae896f096a2c2a686c3db0c9e3432582c3db0c9e13c458286850d061a1c4d289490b3a285441c883b0c1a1c2467f8d0d91ca07fc3318563120133fe1ed864f0ca624cc61184150832266453a895d06ce1584566851904fa198a582c4f10c9e194c499860f0cc21a445828c23082a10644b789990dee257423d83670da623442b085c5134a33e62ce870b19df2ebc30b4b0589e20f6c32786531266183c330869111ca07fc331856112ba104415786f70dae1b4c1338b0519130d3c1c384630ee61164630c10719e92c1612483db0ca6198c327856111ca24cc4ae8267081610444a48a7513322c146464c258d0e277a54ac2a906b60b4a526c413149929960168a94872f00b414f8a650a7e1f0c1cb4c1f86960c0260ec6010db5306e296852f08220dea5d5c10902bd2e4e2ce891c96f705045bd4b8588e21a525bdc13914a12de631c80e304392d9e01689f096bf04242954b47855e0f424e3c9c712412cf61128d92967716742c34b27846e06dc13f4b1f888a11040928cfe9637138c583c5f10da50076016801c960b365c5304b0186f614a257fc41307a1276e01682fd13b52be6190830295e70f7425b850e95d707740f788f295cf04f41384ae588c6116408380e695c701cc5ad4a8f805a1b5c45c86d2950f07941258c8c9507246c4cc86fb11c929f648f8dc9123529d65e2896d08e2262a18ec343063a0df2537c08f07a5299e1fa8af294a701cc0f88aea945300b45d54a11821e091a464c26d1191234627888cd8bf61b4a464c5fd0da923160d28606917b1b9431c8bcb005a18ec31c841309be0f4c3698d0d117304f44fd48b1805a09bc5b948ad81260f4a454c02d16f122565e286948c0b192c44a4603805a040c01944ad8c06012430244a9895200c425642ad87f20ab2452c011183d0b0643282c091430f946c0489983de363244ac5bd1a41212e1f88c1a8f731a246cf466580aa34ba225c64318c107e63438b7a813b17d42a8405d8c962d7a02dc6431439015e2048d1280871ee4020c02d009500fe09f81d8805f24ec3208938805b010c01f804100ae22e4644802d0c8e192c46688ad08f629f441b8a62805b00bc454802d0af223242b68a52805b010c020803f1912112c01681f303e223245088894805b00bc454802d1192016c468805d163e22c202ecb4700b700b4464884b119a1b7433d80571172212c466802d11922be44628043008200fc644802f11521994456844b14222254039809d0d62088444c81c903722a64450402d805a22b40fc8a6e805b212c466805d00b600b44628a830c6e1b7c53a402d80ae22e41f98043008200fc644802d03822a644108b010cc500b62258043008200fc6448223114a212c4668681044200b43288b930aaa22c2450c79b0f2122763a487d49097212c225c44b1141212e547859b113a22b445e88951422212c4644a11805e22a4460c20319c522f60218041007e322402b86fb1171212e328864f1162212c45e489d805e2ad445441f9877207e40178cef1151212e017816f1151112e01788a90cba2b9445e439988f62e12017c89d08962324425802f1506284437188d1073207c432b8b2687330e6446682351096112c464802f1506284437188d1013a015c45c865711622c9c1ff81530382360c3c288ad14d62dc444c80630fbd212e22588c9005e2a0c50886e316351e2e11a8cd0889700bc541805d00b629d432788bd0ad22b8a1ccc02f1506191c57c88c9073223444258ad48733112c017404d87060a8a017c02f11a22b9c4648b07009a) (q (ReplayFast.packedGroup 6 0x70c3c28a3f14d60e4452980ad08ca26640a28e351ade1b84136852f06920102738c64f078a0fec328897f04ce38d473889989ccf16746f04e658126392272fc3fb07ee236a5fdc26f19210f1632683c5121511be148846e878b193449286511312193c4d683c51cca07647338e7312a60acc0eb81db0706397c4bc896707ee2fec3314e678c9a193c4d6865113120f1473281d703b607641c38997070625e444888cf124a21bc2a685510aa6398c1eb83db1cce23bc20c841512ce242c4d184670cc6208451b8a99071e31dc44c8c43052a3652733c6610136399c732c64d0c9e26b43288989078a0f342a68e650ada259a732c64d0c9e26b43288989078a0f342a68553124a0e0c4bc809111de01cc1fd80830402242a1e2ce770c9a193c4d68651131202441e286611cca259c15983d10aa2081c73181d29ccb39dc32686511312024447784030c9a19444c4864f135a24941e28e771cca193432889891cee02443308ca09ccb024c0f981d11172154c3318821153239d473283d09ceb0ad473a4e77878a193449281f30c9e26b4328898907aa0f4c15a81d9049205047318e7715321e6c48580410a92098c4a98d070ad226ea73bc6510c9a26241e283d30c9e26b41ea81d902820ad44928e758082098c73a43c58c9a193c4d6865113120f141ed892503e60acc4b3890b0ace198c4108a99078e07647398e75957a254a739c2b51097098c1328040878b193449286511312212c0418091078a23bc48583db03e6194432689891ce6259c2b380170cc60804414807314d625e4058840902a6268a739c3db03e6193432789ad0ca226243eb841112f2268c738ca531cd739ac3a0484b8ca219344c483d9096a0f6c49281f31122233c32789ad10de242c7388c590f1210544b389791346159c3318821104e20a454c860d0e122264621884b0e321c844058e731cde26ea739c84b0ace06e41b38b23159a34f428b847b0b5a172c2e6814b0e4939c63308e669cdf15a42a64e6d8e12145a735ca991619329665281d89cd32f746204e67840e075a0d0c1a10c6539962a88e6386aa0504730c1a50081397e2a985670a9a0acc4b34e5d8bf217dc0204bdd8bda17bc020444d837618d20ffc6510c9e25fc2e285eb17ba260c2b1859d03722ec41108225089a250a054c1ff178e06e441b883d0ed22a143888663050e02a40bc4e5b9bbe20f272cc2250b3a395e0dc8bb09cab01042ff8bd09ca7042c0af4e5180be022a5dac68517692ffe1128c8d17fe1e6a03ecbab0a6214bc204811100f92b562f98ad49c9f1a0c2fd86da9c9b00cc15083ac94f300c4084837b0a55080610080170cc629e40574e4b868a0ada724c5ff0c020102723c2af07ad391649884091745390e13386870db5177e32583968bbb177c2ee4e4183f22b5436a4e3f88e21112196cb711bb6043c196803293b7276c22e4e3d870a28d44edc9db08b10f9e1f983e7050225ba71dc9e504fd38e6101801c9c6f10343fd4df3893a192433d8df29c6b19ec3708bca9c63193c32989329c5f19244f08535021e0eda711c4230af62e22709c22104460fbc4a44e0b8c82029a6fac26d03a52a8e3778aa29a67164c4c04d178ad614fa5ffca2d0ec12e860dc8cfa960b15245ff854c85030e0c1408e1295ab17c402042818c9e0a022aec01d05d50a061c18b050aba1b9c4c18ba115aa20dc542828097430e0c2b188fa95ab0e0c4bf8b050aba1b9c4c18ad5130e382c4a182250c7a1a5c5e3859b13022f742c8855100ba345a140c38315aa261c6fa866307b625fc5d18b050aba1b9c4c185011c16250c112838512f622bc4408831107a28c43888e2f0aa22e844ab82b716c20ccc6998249050209fc1088119036203543ae4ba187062c142ae86e713062b544c38e0b128608945d08e2303b138be11285c517ba16745d881b911f5388e0e983830c7a18ec2a485510db60b6c28e87ef016a0eda5d0c6c704de15441588e308abb2c141c18df515aa261c7058943044a19841c2897b12fa1bdc3b0855d106e2a14331864f13921dac4bf4b0587062b544c38e0b070a18f45828e3312f6250c112897d0ec220c43ac8a3108d62e8436b86d3034a17fc020826f17452e864a1897b174213dc2ff8e04974312d42a088af1102217c09f81410daa07645ee892d148a092c1074b0587062b544c38e0b1286089431e8ba10b361a5c41b883d150a1c445328e23160a260a711c3830c9e388c4bf455d8706154c2ae8a6912fd388e2f585511aee1dac27182b697430e0c56a89871c16250c112838512f622bc440885f1c5e26045d084650d3220c43ac8e23096a138c27284430882010406b80d905ee0be40c689d09c470e0c5d1863d0dae1b4c0d2826f008217fc7194ba19c5e260431e8e23130638d436b86d3034a17c45d080409c6b138c27280410be61b541368ba29c47089431e8bc7106e20f45428711160b2c1427184e5008238c47118e338c9e25fa718c04104da24b46b188fa960b1b5c36981a5174201042ff8349160a14a2717c63d1c5e17f42fd804109ca1b5c5d0c26f174138be31e85929c5b12743d14ad5870618ec2538e2d1c5e260c56a8e129c5f0e0c48a88fb03ee18f4253863b1c5a1ad411081c1153220842b1864f0c9a198c4bf898900ba1e8c4e44e2d8cc214dc327897f0a9215343268ba31312) (ReplayFast.packedGroup 6 0x8ac286883d0e22301419f450d978e0cfe2b48982833701f41e28227067e14340aa819b0db1143636786cb0a150cfe1e2807d044e1984361850d067e37d40ec8091040d159e47689b90ffa2682286cbfb07890cfe1e28e5500f9089e113833f0d921b14285c1d9079e154219fcb73044e13c430088a8844f055436d819b9cca07620aac26d04de395203ec3c50c9e19444bf833f00fa066c4d58155134e089c23286390d0a26342358471133225bc3738c230812346c68842278c9e05544d3819b135601f419f865112fe0f1433082271b921b6c4cc85f30be211ec020896f0126308c6f24227867e01f4232864f078a19444bf819b135605544d3850d131a0e1c22e80cf1236089c4d2850b0d2624040fb824904ce25241088b4d0f19143623589990dce3724369826f15a9142e1c3845908ba0bcc067850b0db617142c3880710722752285c24904ce25241c6c22b162a0b1e3ab8210844f11942f286db0da609b413786e700822664235898d070e27620aac64f078a246c48081f7033626ac113860f00fa0cfc45d88650ca225fc330823503720b1c3ce883704fe0a1c5e389d50476047407d89a506321a0c727871b0db61b5c3ad85fd0dee0104280809302aa075404d8206858f193c48d819b135608d4480856300fa119419f81f70ca225fc3c08a850386198c031838d058e25bc4cc864b1a21089e124826704da09bc4a48041045630143cd8a2d178e27544d2859b0d0617ec2c9419b80fa0cfc327891b120207dc328897f078a066c4d38563044e09241338949044630143ce8781150a070c3318063071a0b1c4b780571331089e327833f078a24040cd89a70372158c33d807d08ca246c0fb865112fe38d436d89990b8a0b1c3318827105618343888d3d0c32142c2cd8287044227da03ec33f078a193c28689ab00fa269c0cdcda304da27b203ec5670c9e0cfc2868227133219444bf82c700fa26341c3891b120207dc2b181b90cc620a441587090e221e4413f828711ca0474610819b08322c8c4ae45678c9e0cfc1e2850d135619444bf807d131a0e1c342891b120207dc1108e13044625247218c2501ca01041a9834f07b21164738849312dd089e1e2864f00fa263419f891b120207dc328897f1b36239411389ab046a298c41b878103863394031896f0c96374a113c3870d0a38d42468d6f16f609b422c834f008101f6327822713320cfc48d890103ee19444bf83c50ace26ac71a86e11ade0924133826d04de2bbc4a489ed0082239411189a70692341c03e879d00ae1e222b3c64f12362abc3278227133210dc19f891b120207dc328897f078a159c4d3856319462394048823514c606e441e87110ec5328e48d890103ee198c1ed83fb16c225bc4ae8a4f0ff60abc049804104da37b463889488acf0cfc327891b120207dc328897f078a1b9c11a8a63106e1e0457788e519ca25bc140864b08120ecc14f895d0ace2d82577c091082a2eec1eb8bcb0da609bc4fd47898f0233944b74227844e12f40cd850d8c9e246c48081f716a1066e32783c5067e19444bf82c7123624040fb888710ca26ac33d819b031a09b46d186db134e17142b181b90cc62084413882b1532183438888991a7a07b42838233050d066e327833f078a26ac33d865112fe0b1c48d890103ee27b44d385630cc620ac388819b0db6390c1248c051291066e0fb864f134e158c3318821153222644158711104e297c30681b9110e21942e28d3d0a0e0a1c142823303da066c0b942278c9e19444bf833f058e246c48081f7078a089c3c488e51946198c2b189a713da26ac2868aee93db368c4f68cab84de0102651c8290e122bb23c4c2270c9e19444bf833f058e246c48081f7078a1e24331882115321de422180cf1c2607023c4c0911202159c4ae841907ae0abc1f3cbfb00810b1e1ed840107ce328a113c33f0c9e246c48081f70ca225fc1e2826d044e1f943bc83a3150a1fd43c488e50122308c4b783f3071e198c28782c70ac625744d384190be62eec36d422784da063445d888710ca110c22080cf1cf6252465580d71cfa1b6c2fe85f3134a269c17b8a4505ea0b041138c15036a16843c0872c9cfb19ec63889aa9cf709b4549433f8c9e246c48081f70ca225fc1e284df09d226644c6833f135632862358b508f131004576450d945a1de434c8b4b088608844a480cf07dd0cfe32783c50ca225fc27884e9131a137c4cc8ca111ca024419f846508ce25bc1408649081e1e241d6829f05710cfe327891b078a19444bf84f109e60104136867b194223940488e83120236c44d381b909be26642b1818d09d2263425a81f71176221c432864d1cf625bc3248789057239f4740879b102609fc1438e7f023a14343be8d3d0f9e1d642208581067e1782741c221044608644a44e8189d2263425a8a990ef2110c0678e131cff070c031829f1bdd39f62b181f70cc620844148a990ef21c2444c84430a26143c077811903d939ee0fb864f07e639ec3314db18cf617cc6d84e7b904220a451b8a990ef21c241c788991886110c22085130a1e0c2c08c833505813286327865112fe0f1427884f3008209b4330809b19412d1e2058b4687670ecc3e1807a9cf3138c6b74e778cf636aa73aca65076229e403d4e718c9e19444bf809111ca01cc1fd809301060f1473889490446))))) (q (q (q (ReplayFast.packedGroup 6 0xfdc2b083d3082a07ac331882115322af448646c3814a24dc38a893b040238c45d182c9056624a42b0864d127a064c49886c3082a2eec36d85c50bea24d42ce88f31b322432361c0a5126e1c5449d8e3117460b24159892907ee158400d82b51baa193449e81eb0cc620843618803146e0e446c88465125e0e1c5da86851ae617142fa82f3167624d238ac64d127a2e8c71a81931261080600d8ba31c620b2415a8dd5011e235c04182b312520fdc05289370ac21b0c10088f28d871b0c46b42c98c9a24f40528937174638c400d819312620b2420884151252235c0f5856116c2208454c88f3121a33942a88223046a17fc493893b1baa09ac71a42c997460f5c1648a171c610b2604180a5126e2e8c494856107ee23cc164808f11ae0804361c07312190b26326893d1c6239242a841938ca601f47188ba30326065449441938a02194c03e80a5126e21e444f88570c9a24f45d186610ac20d9c1fe82c907060e1c495892f08ce23cc0fe86c30cc620844138829105628dc3068a5f0e121c441c88d3d0a322c8c07b85c5029612d41a0809d0492064c4868d5119650b2603e8653014a24dc280801b0c9a24f45d18e310cc20b2415a8dd509e61c5449d86f717ae24d42ce88f30d8715840fe81b90d851c5633d89ee86c718343a68617059e0b2a164c3fd126e0d9c2b0850110f2227c42b86610592375408b84f307b2020c0478137027a235c0f5809d02a6198c2e285f5104e20a449a860d14d61c24656861d0c2e02b428c8517036e06c42ce80fd08ca1c6c49d8a51139e12e449742c98bfe1542130c3d107a60ad407cc08f008100660a881530031027636c86db0cf61bda00dc65300fa029449b801b126223cc2b180f90c9a24f47188601174607f40dc809d0daa36cc33d8935127616743618c9912510276329807d014a24dc47981b903fa006c49885630c9a24f45d18e310cc21bdc13089350592166c361892905660272164c67b0c02164a130c64d0ca601f449e8e310c0203e433d86db096a029449b88f3037207f400d89310ac62e8c5da892f031a21e444f8857193224a41b383fd0d86198c2cf85a1104e20a430687091a7a2c8c28b85cb08da3692054c79504c1006e1b1865300fa029449b88f30ac603e4326893d1c6218040c68879113e2e8c26f8e350db624ec3438683124e24d40fe81b9044a093c2ce8bb10d2e02a42e5883710721c943b48a850c1a1c5433187cf02f20b2400d43c58d061b6a1b1c65300fa23cc1b1865300fa029449b80f90c9a24f471886010daa2b446d9867b124e24d449d82250eb62f1a1b1c65300fa2e8c326893d1c62180464c8929014a24dc0dc81fd0ac603e41b183c50dc224c4361c3fd10222b321e2c65300fa029449b80f90c9a24f471886011746198437b893b09be1b6c3438927044a1d6c50a4363926e19841b186f71276137c2ce86db0d0624d21b1c1fd0ac619ec37086470db624c425a836707fa198c41388291056183438487111a7a2c8c2328df081f31934329807d127a38c4300818d014a24dc43c889f10ae2e8c1248269124e0d8c36486c311e607f42b181b9193224a42a882a5078a24ec6b7864712620d9c1fe8663104e20a4415860d0e9a1c2438887cf1a7a0b2c14280f91aa20c5c6f8814b0e321194392834116450f16329807d014a24dc11283c50f3628b450a8bc70b36164c49a475b9b2e0f12366c0d517dd0d8e329807d014a24dc326893d04d2249c1248e310c022e8c2a4855106c624c426f8b6517ae24ec49a8225178e1a4e41e871111e60f160fe8c1686c7194c03e89c50ca601f47188ba3056624a41fe80a5126e154c331882b0e2223cc602890c814b194c03e8e310c9a07fc49e407d878a01f405281ff8bd631020cdc5690a8d029632883c5033607fc47d891503ee260c1b180a50db6390c1248943067f088c07dc1b91c750296349859b0ca2066c1b18983078a01f40ff80a5130e16744c08591069a1b32052c07d06c6191c68286910d26166c25a8651033602944be88fb1306158c0ff891503ee2204457885f12ae27241b38663104220a44158a990e121c44591851708ca03ec18c86b5044206e419f8899029609fc38c802b033e203439285cb0b591a4e328819b014a25f41b188fb1306158c03e8693102a15242b68e148d270294328819b11f6260c2b1807d122a07dc3308a850cc60f6c4e489c305020e5a052c3630ca2066c47d89830ac60f1403e81ff122a07dc44088af0a02139434984e30082063413686d50dc2261c11a81b90d9a27546cc8d7d106e20e441e8a850c1a1c4433187cf04fe0a1c19d80f7014a1b3e08e875c8d9b16744c08e2501391a4e36d8e431ade09244a18987180a08ac3cd8a2d13aa2f1c2cd8d3289cb09bc27286da8a1b16746cc43978c9615b41cb4363878a01f430085ff008209bc3308e28867f25f42b1895713920d9c3318a211a7907fe0cd8651078a19ec4c388fb0d2607fc328819b122a0f1434389430cf6261c1158683130223ec0fb8881115e217c03e86cd0aa6143441b8839107a1e043068711186a070c2b6856912ae260c2ce8d99067e06e43e785cd0b96093c1438363184d1b362a4807c8d2719440cd8915078a1a1c4a1867b130e08ac341898111f601f4124826d04de1b343618041067e151c1a2844d13062f1c6cb8c04867f) (ReplayFast.packedGroup 6 0x126433f89e916f21ac21fdc40107f625b2598c31d06fa0d242c8476d80f2346222fca9919a1039e073845e80b3124c324876d00b21ab45588b31020a01f46bd4f2b870a3caa797c223192e0a0c0a880dc9e5b015402885189e5719241d64f2980aa013c45782ab05a517a62f385e89c7b29844a444918d1212422f4c5e9008133b63248cec8923124471e4f2780a2014c1424f25810602b235bc1b30d6d3c8e0a885189e4304bc72fc10102bd100e72f88dd080625526cdcd9b11fd3c7e3888921180a241a173c2e713913c7602384db1681395e1128e56992b0f6417083d285cf0f6c1c382e7192a0f4c68187e708b2118c2478cf49e173c2c77c4f1b8456083a78cc96512aa11ec4ad4f1789da2c1a78ac5f10db13c4e23286949e23050410f4f0f9aea01022f4c5e917513c3652782189b3f340c1ec45e785fe179c6cf4f0b993612441da4ef9892228d277acef907e63bd2718c48b1c613c2611a89209e0f094462f4f0580363a7a781c96d06ce2552780cbcb0a4a3a0a77fc7810f15374e6e9899b19662f1c7664efd86aa182277dc93108f624aa773cee713353be64aa83fd12d93bde48e89711336294c4734ef587ee256a779c6e303f13bc632086b493b71a344ed4eef86a20d542a84eed8cb62622766cecd12e53bae11a8bc69dd326bc56589029dcf11ec4b84ee588aa087a771c0e509b6116a74cc9a712de269474c84b29dc327044d689bb12163b7e4da8ca30b8e395a76eceb1012d13e602484f89db7011c0814ed991ea25244a9894d121e252c2e7850c9daf24d432e89a49dab197449e4ed396ce1ab2605c5fd00810b2e5b9893f12a2251c4a48941129a0b2c4a14b739816255c5b989689da33a644b74ecf9d3a261a766c9b908f6267274cce99135535ae34286e51ad53b2e15c83d69d931a641128a63121d00ee3a6803a9d8f089411a890e9d8b02340204ec3870e135422c4ec183a602d40ec4ebf84a224fa75ec59d0c313aee5d5852c97272e4c48f4eb99432206a415c82b129e08944de4c5f98be254a75bc951128e11ec4a04eb584a22522758c13f1d613ace3a68c3e8d871b0c4df4eb1826e116a757c22b1d5b19644864eab8d120bfc26b84589d53197c4bf4ea791ba304c47c4ac192da246456088e29d4b2b2c4804183842608440cb8182947323ec565898285970d9c1558da114720b2a751c9131b422462750c65b12d13a7e4d4865d12713a764be847b12d13a6e12589369d3311ec4cc4e97808a182a74ac94d1696247a749c257124d3a4611582129d1f11642308e8d8276040a745c99f11d60fd44ba4e8984a22542743c9511342248c65788ec8baf175c2e785c91349175e4d385d7135d3a162748e8313f61b4a741c4e905cd3a0609e80409cff24d42ce89369cfb167473dc5c71b311d5e1128757169539c64a78b4b1241393e485892519ca23ba722c9a312f2249453388ee9c63123c0194e2992ae25f44c0897f1bce260a659ce2919661a52714cb4b1c2b247c385891c9c27261c704c65b135537c60d286d28eaf1d5c10741a1834a06826f2c93b0cba26aa6eac68d14552abe4a789b1137a26dc55789209ba71a6423d8971178e25ca6e2c9b5138225e44b389bb135a379c4d14da592a627044928ca3162932e64ba89b1197226f26b9c01b150a26fa69ec31f05450e364a789b1136e24842ce838c9a67006c4de4d1b9b8a24b2683c211129d32e64b1899f1352379c4db4cb3929616744a64ca3936a16744dd4c3592d2309e32d896e984b247c48d8911123224746f3891297df270432a89aa974701241384b7387e225f20f9c1f303ba24e25b0c01b167626fa5a6c01b135219544df4b3b8cae2612591ca2115ab24f432e89ac957b24dc32f8982955f167458a4a858036196449c4a5184d209ac0204a4f834a164a510c6550cb224ca4fbc1410272116e22d863d08bd040e08180e6939327244b1898507ca267a4f6ccb91c6d27666e5891a938b24044a48c05123520ae4d48907136226f40dc85c70b3a2ec2414c9991292246c65788e49023006c40889849043253448f899d189223a2173c38707a10b6e17382db07a1204600d865b13511ff634284ed08bd1c4e389871513111e564cc84c112fd1e264dd8983098226723b1c9890eb7196c4d647158caa2e7a389c65b173d12b625683568d872614260899e8d271bd435643e38d260f8c46e83e912d90f8e1ee83e311c51a4e4be896907ea237a331c6530cbe3712329c92d0cb624ca2b0c01b1272197c4c2454f85c60e5e19282a2859304f47044201935611c44c641498ade153a094c1490a2604a405841eb864a0cac299407d870a357c5c18460803701f4329801a832710741cb401b8326006c5d1864d127a0b24100892b014a24dc361893b0d2638c43eb89290ac2194414089311c8a293c130813d11ae100c0f58663104228b4389859d126a0f162fa83c48e27275448646c38d26006c5d1864d127a0b24100892b0e2a064c09e8a4f12611a4e5d1801b0c9a24f41648e31040224ac32882811baa0ad43fd871307b10b2627884f31ba90806326893d014a24dc5d18e3100360b2415982b51baa1b0c124826b0266249c0c9893104020e1c1df892f1a5e1b8449d82250d26364a100c01b174638c416482b51baa193449e86c3032624c4052893704d6249c10082b31252)) (q (ReplayFast.packedGroup 6 0x271449940198e26039c321805f0cc6374c7508b731ec6216445189471d6e250c487893f129a0aac1b3855705960a3c14a853f0b361a7c41b883910761edc306870905a62b3400c85189ec73d8c7b9c65b12f93d8e750847b0cb6245463881ef11f500663e780189ba72e243718da197c610ba00cc1b700312f3e29f8b5d9a7a165a02fc71300be2cc632d894280bf3d4c342864301ce198c1128ea11182017c6e68e391eaa19b46aa829d0a7a2cc45e78b5c80bf1a140738dd3106e0e8c6d0828f0a7e170c191832f00be27dc7b14da187c636845604f7197461b6a7b3c44b04093d4e32180e7171210b434286e30dae27e42f888b10dc6190c0738b7c9e9b0e1c20983d315fe1a143728a8e9e8b38c42944ed9937226844a88acb11da080c6f24acb8446076c0a9807303862a643cd8acb12112a1e41e8711150d367e541896e99c31a141c38417008204e409e8d9f08c503ee0ed8ed11db203ea5ccc1f511dd03ee4a489ab135a266475a88e519c238f2073c0fb01ce2e642ba8f4d0ffb19fc36e8c610c82314436b88330f2616d44f08f45118a04143fe4f4d96ce03ea770c94312d225f462488de9d8b24144a6891f1b3a07bc7b34821904225ca6e2c5fb11612e6607d867f01ce15e43208713070e3cfc3348b67173132563888ea697e7246c4cc88e51d6a31225cfc42d17e1040e375899c81f7039c07d81030d0a32fa081c0e701f619141c281030a763b845cf40fb820626ac4a48f53134e039c64a891b045624040f78bf31ad6092407d4bf3935608ac7688bf2992b040c4d5896f12923d4c4d380e7135a246c1158dc51d8a1a244d28bc7106e1e0432c89331202339464a8b9e9d8b040c07385791e9a2e7a6e2c103129226ac48d822b12de039c7688b4b106e1e04480871319ca2c8c64acc7911c9101640a861c8207039c3218103080a3712081cf5301ce15e46e28c950206198c6b286850dca1b4c2e285531cc23b147ab865b1eb323ec2868980976f2edc7ac4f57921e23c472c891c9d8b1a143728f5482073d4c07385791b8a32543318f5301ce15e46e28c950206359632d89868acf26e40dc89a111da159c6b2879082073d4c0738dc50d0a15e464a85530cb624544b4897d1eae1bec7aa88df01ce080c08185fd0d8e17ec76281d482071a1436d810311613d5636b86d3119209bc7aa4dc581ce190c29d8713070e3714770c40d07663b6663c8b229b8b2fbc389838701ce190c2bc8f530aa637147a686891db2089432a8ee09b8b19543828dc49edf19544dd4f6d8caa249275cceb905a532561c38685192a039a74bc0471d2d3dae4d088ed12463da67448c489ecf260c4b987d311d13d9636b86d3174623127b1cd490db53d862eb85c713693d7e32e89309eaf39847ab8f5d8cb626027abc5c70b3a3d5c49f8e5711ed3d5e2ce8ea11bce3d5c4a34e618cb6260a64acf3f0cd21b5c41586d3192a23447304f5b99de1a527acce5711f13d5e47f87e31cad3d562fd80409ea715d40734f51871e00a471e4f4f88562fc279fc3871e7e0f4a7a6c413070e1dbc79fc3d11a0610c2415c6850da620ac36b4c618b82125c29c482b8aba2312218c45918c2118a15dc22515c22ebc34d40e78036016407382bb0aa620ac4db42bb9e7e0e1c40840e78a76006c02c89a9169a1a1407386470b6a2f3c2be865d1752165c49c85fd05fa28ac02082bb04de1b5c31f86e1070a2cc421884e5811a0762073c01b169a039c2fd85fd008238ac74f40e7803601645a686850afa3a7c54080e709c93d2e1258c489a43092404e42c7844a285412582c689cb2a042728d210db53d264a68ae111e9271612589c49e8f23e447f88f114a6234a7a2c34f06053d0e32389e104861ad27a0c99b02a6239a79fcb4d1e7b1a144f74f39933a25cc48f8a5311d12e8e0238ba29e6b04140194e83926224ac4868c2b11ad3676111891e9a93011c02286069913105404a47f19ab2163c24787f081cf17ec17f8e3101cd2f3e34285fb179d1fc6070845a8abb1a141a98c88886310c42ae44d38d0a0d5e32586fe85cf0bcc40742e1855e3a0a081c68505fe1662080c6d7034a32aa073c36d008e1a141ab87fd01ce0b84080852a80bf00c419780e680b32d3400d89a900b213a432d898480b32d3402c86851e723c1202ccb4d00b213a44084059969a016436f805e80b32d3402c805f9e6a204202ccb4d0d0a3c14081801b0c52179c4d8833300b22d344de894f12ea1b9c4cf857712c60fc448388c7111a21ac3428d9d0492248423d8a61107a1c444188a31106e1e041d18f1b18ee07bc6218c451b1a05fc6324059969a1a1402f86df00b1017e5a6868500be3c14081c10319563672081c26d1b39017e5a686851e2e2d342f883330092011c00d89bd0a76192c2bb89070dce20444cf894f12c61a1435c843707722ed4124810304e211940e582e7184623ac0a981fb191a005c3ce87a10e861c2405980b10a2604a402f84d301161cf43f84af9826609c251ac45d15f2118a2f2c5e51a91040e51a8d7b0272040a63eca2d18fa285279dc5f300813ca645d8f29114d39061338e409e73099c6ce4f379dce26ca79ac685070e13a45bc8f171b3a17cc64a80409e6709b436a4c9589d21a1409e813908c632546cf4f3184d228a25bcc68509d21b4a08fc5d30c22047c4e744018b72) (q (ReplayFast.packedGroup 6 0x3d0605d86431ba930464cd8f411822145a273c4e709d601027ccc1dd03c623c27c9c6b50662386a7c8cd3108c510062008ed29f1f190c5924ed18c1a2b82714c0411b1f1a347cc4c279e823ba25d9cf311f292eb62de8bac950700c42e140bb9b9602ec4b489150e26346c7c8898704ce3e4c7c7897d1c52230437d88de9177155c6c740c396e623041f140bb9b96309c32d899912361c4c7c889ab1da208d434c883710761e043848a830176269c45d85c51d322304721895d096a06fa05dc6430aea2e2477986e30ce63c5c05d80c3008213bc1358bb29177196c6e58c2712361c4c7c889ab1da208d434c88370f0222ec74cccd1126522ee307891b1f2226ac11a89991da20f7445d888710ca099c7c989a51d323bac2ce883910761dec306870900ea2a0c460895d09862c2c1b38295097e370430d4fb7918223927dac26714513ece02f88369f630bfc5ed4f939e621ee63dc8f929f5f088469c4dd39ba627027d6c23518253ea61b38fa89f5724ec46089649f53370430e4fa792ce230449e4fa59b3223fa7d1c28f05a13e861018d0e9f3f23dc46088f29f3b07c47cdc23504e13e662778f9784d61b5a67bccf70d3d140e11a82870f361e7c516860d0d3e140c30d4f9594a23e4e7c680409f231b743f78c611c353e3e3468ef30dc63c5c528804109de1b5a791cf230e35185e3e786170b8e240a769c68d1da53e360728e229f1709242e28a289f131a34072845d17a608726e5ca39123628e46e54f5996522c2a51cc8111eb228e426c87129f0f1a2424686eb0b6a1e4a7c2c64308522a6a7c1c5b513693e0663988ee8c6b18d45bfcb7f0c5d28e67ac8a390e261a1427684ef0082198c1368f7b134e3dfc4a4822312de266447281f102a631cc54c879b1d4928e67ac87130cc6196c34284ed09de250c020822304da3dec51c8f7f8406074a7bec8c112ad28e64be8a3912d13dee37185f30da928e646f815303e231cc54c879b14713de62e389709eef16c45274f758af610b45c44f6b86520df27b2c1db14110ce61a083390c353d8e1278c9688fb01d423e83909ec301d41c84f5980322042172c6eb05c9142e136850a9ea318042a44e0f8c1e3d42196c02d0659232634188c896f317d45bc86831b662aac36984f30082166452783231c1d3d5e2fa86830dca1b4c26c84e30daa05045fe80410b32293c1918c1e9eab1a2c10e4ac187c62b02349c6810d253d4e3438a809e5f190c6bf42e5883e0b92786c3dd1e5d142e300850a94f3044453c4cbd99c632f26e8c47d1ba1354e3238d528fe3136c3f84e418d0e3902780c6851e013a163458f0c9c5f1a1474246ab8d5638ba529c3f514a52bce2338af29bdb099c6f6476d88421db2798c5fd1e613d462a08f609e2f1a1478b4b4787062d1a577c4df15dd36061978d8091a31a0c4684f0784123c1a795c4931e55318633f8c609c471a2c10f4c518c8a388a3f7c64718a11c5635c871487970f2c3f74f4d80a2014c1434f2f80ea11f462e44c389863b860a585129db317444e74ebf83de241a2f3c5b10bcd060e030818299c33afc4ad89111892236a5e7c5b5179d1ff6670894c8033006432085550ffa1c4a754c25115653a865d088f09ccf3aa44994e138caa2522670c2511041328e20d867698f318dc5e6837881f7190437480fa938b01cc46f47fd80321b7433f8641138a314463087fd0d56354a559cee11229271600c86410dba03ee33f8c610b76354a00cc0190c86039c07d84130cee076c33886ef070e3d345598c790c7e1a245f789c50caa25bc48d89a711ca2694649c0731ccd2ace00c80fb1e9a2c8a4e2c979124a254c4778ca315c50fb65308d97192503ee559801907da03ec67089c50cda1bcc3428f3e99c325dc76c8922938b271400c864301ce19c420d8d9e81f703ec0738643003219c420d8ce11c26367c4a88f6b12ed367e6cf8e1299c31a1436986d71e2e17cc67043ed80320e1c32180e7082e19c475083ed0de53a8600c84170c86039c33880fb8dc62acc00c80fb164631e432a8e139c2625e272fce5f0abe155c4824e5f92c2156447b4e3d8c862c0a559c01901ce027c20d8ab3138a384c71e8f6b12a138f67098d9f8caa367a709c9251382268c6e9c6fb11dd2dae321863e96970ae43b94ab392de271432a8978938b006432183a48f6b0c8c29f42cb865614fa13bcb4b005229c200cce1300321c4a138c07315650666215887080bf1e04668401980321b9432180e70ce6017c0cc8671085235ac34286d3034a09bc3da842b03b6171413b82711306245402085fb1eb109de36985c5121e25347aa894b0a1a23d2138c26f0d0a1b4c6e282250b8a23141a4834f04e209dc13e84651d8a1f4c7ab427d8a5e397c22d427791aa23a4473850d11a509c65db89728333190c07386e50ce210a46b586850da606947b282710fe22f3a02fc0190e261bbc32180e70d0a35ac5c486731e2e10ac45882048033384c0738437003225bc768899912fe38f441d870900be257416589a716160d9c25f84c3133225fc1ee8e3d10761c2428c8837074620f43888831146220e43068f51051e252445d88870c86246c63b853f18e2166c13b827d0eae3cbc0cc8b6a8597006476887131292190c07386e30ce6246c155c1db18e1017e00c8ed11c7a20f438887131ea6269c4a48d9f1182) (ReplayFast.packedGroup 6 0x17fc6908e1d180a258c3cd879f06ce15943bb860d041e1f3c2c18b62993b088c126817f193a30120d7c5cd035d2a0627484310d0a158472182670bfe3c3a3e6c36702a6236a218c4e909a61f3400c84310ad64022218c7cd09d22a041c384d300321a14022860118c63074369804908620f4c3348fd49503012426987cd0032180471347cd8036134c3e68975133e26f423d868509d238947718269129e29844188a31044a06945408985049208440678f770d0a0e1c0248a349dc71b5c77186da8f9b006c71286850f9a26127d4c947049624c279ec3871e793b8e2f986f69c4b0ee47128810995b32b47d44e25877213b6300855100923892274c4ed09de13a40204a258ad61532274c4d31dc617cc27480190ade1522274c4e910223b8c2b48a249dc73b8c2698019201b18042ad4eef99e20a12772c9b70ab2241a771c4e910223b9427784ed0ada3b8a772c4d309d23b947778dca9e073c0c4b94eef89da13a47774ee589d23b9430088109dcb09a456886851dca3cf437b500b9ee62662804c0451faa0f12738c99f1242253c4de88eb1ce2365c65749df93be118a803c13903b140164268cfc958b251c56288d8a007011c17f8ae4938f07cc4e349df869628d218ac68513bd0c3e18a830f0a1d400648e891f178e248a3b2c9310eca235a6bdc38508ba326c6bd4ce999d22f247ffc10f00653ff66a481390db5031600f80c49ff709a436b4ff994a20862314c62917513d9e27486851ecd3fde6ea8b830a7e2a0c4ed4ff59612358a7f9c9291ac623da777c4ef1ddd3fc648c891f159a24427f7c385092619241da443188620c0c51a803119e93dc62ff8f7097eb1b8c5fa49f98bd627e255bc235156d3fb61368e209ecf3d9c5724feb84da1b6a7f4c1ef11a53c2e1c28f0a9fcf0d9c7f14867846a219a7f2c5790bbd3f8e4d38fb90f9e240255bcab70d3d05860b08109021a0ec27f0c6450ce219cc21382049fbf15d45c44b7d8aea2df27eec68509da2aa20c0c6450af206027ecc6410dd619c2286c94d11ea252c4a8850d121d3d1649f894d0aca23d2788c5f90b31318e346845518c635d61358d7498c700642b58c629ddf010415b86010aa1318e22a8c6309da0064771cf51008137e61348e2098c7115434680191bb215ac6314dd984d23072631c01908a201022b3c9090ace25925aacaa914a102e605c801c9683289402048bf86a20d542a34455917e03ec34680191e8a0e1c22a8f110082087c7ea81a50ae637e2552c1a30a91148628f85210ce122fe07d8eef003103ee00c856b0032114407d440198c625ca10ac2b515fd03ee10a868d003203ec2b786ef0802289402080e5146a18ec1c38a2888031bbc2b78c39117e18ec1c3840094531534200cb550ce103ee00c856b08021a3400c80fb0a9216e410c40fb9e8a18ec00c83870802153415b8215085203ec771853f048e0b5c718810b0a55100600c856b003208542008549003228a47ea8133070e18ec55287f10852377429f844f0a560b5c2a64401917e085207dc64101f5085600c82150ade114420082151bb200642b78fd501ca3f64346821d17a62d047edc031048d3f6610a80191f1315bc693421580323e3410a4f67869e0d2c2a84215803215ac200821500323f547b38f889faf305c4854f6790961bcc00c863b070e19cc7b38aa49fab15344fd8548842b00642b584010c82006410a85490b73069430442158d1a08545b386b5043a038c2dc4401880200642b78451003215bc3468a251e1d37663208dd89fa7195c4ab4f8d8ad61142514cf8d14513d163468b6a945328a42fc804098c717244b8477f98c6268a200c68d0c8628ac00c856b08a2190c00c856b08021bcc33987b5089608142b5877f0a9201147c68608880300642b58451080137561a7834b0a8d11462a483530a99100600c856b0c861ed4200856b0c862d9c346827d01c6278429f8dd50d69100634684010b6a3d1435484510b2d3d162da8bc90a7e375614e8e1a8f6b00642b58aa484fb116c5a0831f0f69006605d8dd509b200646b5826b0d0a1b943698f45085629441a7834904f93d1626c8d6b0d0a1b943698a5106923d126eac6431ba93f461a285309f9f104c5514dd581761c4c26a8dd500313f362ac8ae09f97298c70a4fc98ab23662771ca83048d3b4e6d7821e9b3f0f2c0ec427d9c6209f256dc84b03b1276e29f8323006522fe71889da90cf077455c40fb8d1a1bac2468adb1da6090470d832913e614bc2948ee30856057a05dc64301760e9407d482390ce222445f8726865f0cbc2e140fb9646208c07d8bef1f9223046cf4fc997de02ec00f8d9f08363efa7e3c6370c5a068c0dd4dd98dd23b4c6ec849915613f1604980409f773eec4aa83f511b53eee1f883ff11b93d06531890c9047208c591437d85de0bb4192837c9c7b251c4b688e31232088c6394ce199162352643cce1127d208e05d88230de6321c54dc4170c862a6a643cf410176321c20d8fbb1c7a02ea643c01f1e8202ec1c38fbf190e3eea750cea111a93eee7dc8fbb135a25e44d189bb121623bc4b389251c1e005c0a983f500e62d8c40e874903de02ca7ddcfbd1f763f0e32a896e9f7719547dd4fc1927e2d8c47a4fbf8122080c0b84fbd8caa2662411c82301753eee75a88e5123631244a44fb99cbe269c480856512b9)))) (q (q (ReplayFast.packedGroup 6 0x4647ee843082330bcc00d89b100b21a1437386e1136e26f42ce811909de0c544a78f67142a26a417088390a4a201c1738ec289df046402c82f3008e13647af84ef1e09046600d89b100b21b844de86e7136e167408c89a90b8e1d7449c89070ab206e472b8bb11f5e253a3aec01b023210c632e89a88233006c4d880590dc226f437389b70b3a0bcc26c86850bfe1b6c124856104ce253c50a8f1f107903be08c80ef0eb90bce179805909b21a1402089df0862372c5e5443180360bcc02089df1b1e134c274801b05e601044ef84311b1e253c3dc89bd1362016426c86850da617ac4db82250b3a2a1c34b49df8036016437089bd13621b9c4db859d13be253c50a8837044a241c63d8ac180362482543c8370f0238ac4904a8195c2241a53bc773082a3e4251cc2670dad0b8602c84d90d0a0b8479f431580b21364342831489df1a1415a8d3504ce13ba4fcc5a71af1277e1798d748fdf08d448947b980b2136434286d7091a2dec09c89f70c7627cc78e431584ce390c1a783531e023b0a179c68500b2136417984ed0f6a134c18a801b09d11ed66f88bca89db1804369431585e6016426c86851ff50bce022805909b21a1437386e109da0e1c00d89b1137a26dc2ce87b5019e0c544a78a15058e20e449c880704da30744d4880f05e62b9218ac4ed00b21b8400d89bd0dce26dc4d8859d09b21a141348dd9062a2ed44d488390b8a18347e689068f6b0e1c02c84d90d0a11744ef852507a11946112890e89df0e1c02c84d90ee632241e844ed89da2042274ca3912410c565e38221062910c634284ef16e9030e2f98f3280b3134c02c801901860e962fa855a81871a1402c86431456134c02c8019074a190c2b5868509d227e47fb8c6308621ed432880c311821ee413781d91d62074c232832f1d8a14fc14787ef1d9220dc41e83a30e220e3c5608ea3046a3a9a3f7c977134225444768acb124519462698059003215ac3218c63074a1a1427489f90ca21fbc2328f3704fa033c7668eb714ee3bec2ce82c68fdf134c02c8019074a1a1427489f918c61fbc53b8e7f1d922e4c51aceff106d1fbe269805900320e9434284e913f21ed421886510f721fbc2e2811718c628d453b8695106e20e441e87810c1a1c445408a87126e2d2e3c5891e950f0894543892d126221e442b893511e624340f781b9182a327478681ed0c352a1e7cc8b171a9623c2540c9270f16243a53bc951137224ec484824b03c606e449182231c7528d64bb8941125625cc47c89f1844a2c5c6cb869a8fdf01642698e2700311ee62b5804313fe28923dac0590f6a134c7c680188f6b134c3da80588ca3134c63180190d0a3dc2314cbb712ed0e962698059003213a434286dd10661b5c55485f5074a04e4320856b0fde318413e802d1aa50f9e32f8928874b134c02c801909d21a1436e8aa91c510166274865100b20e941f3838720050f9e1f3801b133e134c4ba8f3d137a11ec02c894f0ca210c427480410c52024c137892104562d2c475807314ee2ae2314c01b1272006c02c894f086201041f3899f09a625d479e89bd08f619442748b4b11d6248411585e783c215760398ab887cf18a41d2c01b133e134c4ba8f3d137a11ec02c865109d20e942ae8bb504920f9c3b98f5f012239c21f3c65100b240441d2c01b0ca210c402083a517f624e21d2c6510862006c020899f09a625d479e89bd08f601644a783a50ee6023c4758a8714c10e9600d8059129e1944274899f09a625d479e89bd08f60e1c3428a61044a092c4188a310422033c4ef41f38aca241a0cdc777192d0166328843109d21a1402c82671c861b5c0cd900f086201643dc8a8083371a14721838707ce0d3c5b3845880b310c42748f3d00b2179c7ca40598036267c26989751e7a26f423d8651086213a434289f1150217c45da8249074a380478481f314c620f4388827f035201640cd8f0480b30e1c51a834b068a0164231863101c621324f8cf3d003619441c384e909a63d4c54080470bfe0d4c4f88cb8946b0e1c15a8a34a02313a41c380470d0a0d2c57245e78bf6179c7a9500f8be21bda804c1bb0c613d9e02383871ecd3d7e2ae8ba3176935b64ae8b6312012d2e1c3808f1ada2d2a1fdc3fb11ba0fcc471462989d218a279ecf3d0ca135b60478d6c9dc73d7c4cc4dcb870e1a1409e813913be1dca51ac04101ca28d2540c4e90862194402080e50d0a0e1c51a46518ca22a0427484d31b9618a634285f50da63b8c37b86290a913b8e2fa8ee2a0071a1480142ff85fe17ec34285988c5317d43144fb192da244c65788dc9eef193c4b74f0f99560f120b4c16902ed3b8e34289e68f73099c3dc4e2988620102540c65108622a042fd8f94950313a42188a811f62010270ec06d03891946408868509d21944771824909a6270c00d8985133e25d44de847b086238a43fa84c31362231c446886b1242298c41b883107461e04518847d18ee38744a78e2b04de3c6c020817f02fa0ccc23c4ee38db61b5c2f586f69c5707cc6a54e29937a134c4ba847b145a298c4904e25955232ac36b4d758d0a35d40204e1d83fe1a1432886f709d22aa42188e289a430bbc29d82ea8ca319444084a818d0a09ac36d465189d22db454089830ca226da540c561150213a45b684310036267c4d8894f1242088c4838e2b0082) (ReplayFast.packedGroup 6 0x22fc71b501788ca40561d880791c99404e023804904e540462338996a01f19046dbc6eb1b6d3cde79b896ca007299c46f4275843a086409c82749ff7245c4c58a6711c13fae5558a5111532aac36b8e2111513f7640b850e9f8b24dc7cac65d134d3e4648f88d512320ecc4884f8d934626ec1d9c3671a010b6e16d83b29b5b00c47ed8dad04353de64bc896d12d63c0c45a4d9594f62e12033c3f91b220e3c241807100ce365258dc6e70c7a2c6a6d7cdaf012e04c408a41a7808217e40d341e987aa07a41e84f7194ca39327b3c041177713845dd8f5f826214aa745c8ef0b92239a1fdc3fb1d15100e20188eb12ea0fe44b14f198646307c78c4f53902e186a79fc4bb12d93cf64ad84bb12cd3cde781850e9e3f24bc2338930886b0f641e982b308693c762e489b69e33163c2a34433875e0ed41c184329e2f10ac50743b792ea11c44c943af875e18ec1db4f0f930e358446f891511f63c365318d971f592cb64c88983123e23a44ce89b907d212dc0a9846b16593c1e31e8a6e9e031c3c31e87b107a53ac631e85530bbd3a8e37384df0db13a7e2b48b4099f733ec2944af986ce11ac7ad48cd8082138c46647b58c8e149433d8e3509be1ed45d18af91a5d1496340852513c2128c12086b09d271b943384e718b6a19f429c853f1c970cac6a94e478d061b52717c613050d38ae2098fd89c533de44b94dd997461b541aa86d69bab03ac0b181149b97012413a4ad991ca269c4cc8ad912b9363e12486be906b103415985730fae20d41be4d8b8976143a680c15307fe1462619c4df0f69066e2e38fcc828f119c619412d8d061b4a042c0d7028e093c2668085033604b2643c649093a0ec2519c41d14652ef6379805a96ff081433b4a8988222a2224dc49b17791ece4bc847b138118d60dd86348f63023c5a0473d92220e2c28088db029e016436e895912ca3c646a785ef8052298a156c853154a17bc5bf41e9879e15320a7c96712220e2c28088db190e11544ac80d388ce034625d8a668157005c1b38467185a110422187f70ff20bd417b87430f6e183415687b10f661cf4680871b029e034c03880d1016602ac0f4808a9a0316846804d79803a0bc262bcc5718ce023c5ee4d758a5214c467dc10d02bd1c9e4d1881f07fe150a2ecc2f70bb2161a0b3c8b300b2233a093c4c1096e24f402c892e81fb24a42ab854111ae24c41ff836711e61f8407e8543187e1194233828f1bb624aa07ec8d71252005c49883ff1266155c1b3889f10ae21e43de874d0f6e1d2438187110ff220540dc87e102a62bdc67d8b630c3e150c3b28a1302ce049c2e8831301fa1c9a2a1c1b90aae0d9c00b81530a321fdc3fc87690f6e183457b82d30a8622ea68cc41f1a3135ae4e084bb1329079e6ea81e6903f207c4e04d6192fa261c235897a9abb1d240584d4b8f6e30fa692c93b0cb2270265cc21d043204e46c54c89856e392c0248c8898bf317c7838e92991317b42264c7d91be2bb44be4853954a214a63dc04903751a6e112869a98c31bbc20986709833138420983d2982b22740594bcd89be14a25dbc0cd0572011c04a4a119422086a5dac931097624ba5d9c947127e30b44a640cd881a0e0c0664b75870619141d940cd9a4a280a064c427019a032469f810d1ac12a5e68586b0839f0a84492853b0c7a19140198a970cee073c1018079127a0ec411a846515cb3ecc34c41cf8a76191454b8677054200cc348850111de073c2328113020e076c4928c7112a608d4531883d0e222f54565c249042d2a5e206829f0a762c1438941cf853e259c4d183ff138218f4492853b0c8a0ec433b806303b6242c0a98235039e1f7a543c63d124a14ec14f89670c8a107c53283b10ce219dc03186ef03b626ec11a890b14ef07244efc565037220ae3c18a5f15f51f4e20f8fd88f73006c4df4773853e108c322882f076d1d763c081f1149625e2154c7df036601bc38d42a7854e0aa44e8468594ea26544d0846712ed18de7dd895b07f2238a316c4dd1c8d149634085248c53190437585259a161ab2081c46508ce040c3c944f785b20a8c15b83a71a2113be6ea830289db04fc274c4f700b213f226cc0591699134e1c88a7508ce2652218c1ad049a33ea1e2c56d0a7d0ca635683290a650b8e1a483550a61068e18a853f0092068c171862c862b14fc5e6863705c70b8c60c40f981f20f4a17fc56b08a2389a179c23503722a5c13f42e183e208d423887d283e7253c5ad892082331b143638142820307cc4b140598d0a046402c84d90dca1b4c26980191fba040417042e78c5225ca170c059023235ac34284d90dca134c00c84ed18c635747ee8f570ad6190c718827c8233046417f801b0d0a016426c811905c21d1c17984d3062a13a2170c01b00b20c54269811909b20f1417382e109d10f1600d8e9f003601643708315129e26f437389b7127204642fa8c7d0f362c5c483431597660462179c05909b21a141c38bcb0f6a010409e81390ede1dcc23184111a050b86342805909b20bcc1738fc505c10bce2fe8fea85cf0f141368f0e85c301643b7877308220ae208cc11905e6006c1708f17136d0b8617981191fba011c02c84d90d0a183c170838717961b4c4158e2f069e0d4c51c8a7685c3006c179811909a63f7402c84d90d0a0b8451c84e885c3006c49c801b05e6)) (q (ReplayFast.packedGroup 6 0x99c137824501d6058c08a89dc8ca31a1448b89131f22248c3288b291b252dbe1d186851d06307444d887710aa247c46a89171232244c488892316de08dc0334c1d8f020e8c342878b11da268461589768bcf0e8c37286e3059a1b743428c1d0bce1b8c12482671cbe0e8c37283bd0dc620842e387810dba13ca60ecc25124513ce286822305ce31cc71e88db1b3e23b2162c54707060e1c31e8c1d058a13c436b86dd0dc61b943428d7f074613cc7414d7f8d0a1fdc41b8f9114c634c64dc88ed13420ecc4b244f38cba0b321ded01113350b1660e854707060e1c31e863b05720ef436b86db0dba1b8c3728685059a0b141eb80951a62352471184f31d9220dc1d185e78cba3a0a279c8ed1276248c4d089771e962542162c5c50dca1b8c36e83db0cd23ee416686850fc20b14279891f11e2235448c8543122113ce11a8a63106e0e8c3c08cd11d050ef660e863d0c760ef427980411ef635fc26f83830a8e0e1c16684b50dba1b143428d351cfa30942f3897312da25544b8896b1c52155c6f3c59d15f1179e6f388e3126208d42f34e7d91da248c4d08a6712ed379e39e8a671b3f23a46f388e69a6b18f480e4c1d9b3e151c1c183870c7a18ec36b86db0dba1b8c37285c50d0a07640e98bfb0106076c3358fb9058a3074605c5fb18150b164dc88ed124626844bb896507ea01cc1624c1d9f720b346128d3512da3eec60e4d358c6e307653188370e863bdc79c8e7d1e8d151e31e8547115234d48238c1d00822fec102856b19a60efc2a6504787921b142a8503d81be087a2a3d03d0d8e151c5e8cbd11161151e81e86c70a8e41161028cd28a8f19a41df8546a07b18f455588b10c76081455f5011a07a25c2081c537020518a68088978820718a41c183870ad6154c01881a3059a41140a79043208e040a0a7c14f12a9040e0d1899112e626ec48f810301a1411e7078afb0caa242a57dc1b91ade20543b48afaa08b0e0c1c382cd0caa268a821c65511dd00c632081a30cfa16d4820856b207e006410586dd0cd21bac58e84f5186240842c983010c1600c41908045034a03a47118f42963b19f46818b1c89eb0f441ea813f09ea13ec1a68590a07f190481f50418c821cdc81fc38316851cde3208bce858b054c1b383b30e6e1fdc3fc874306c60b1405942cd91ca26344d3896f1332257481d84670599026625d815301310b3616683b2828f26444748147123d38663408e18a07b239c4c78d4f123940ee472898d1332353c48d50398d021b747f550378972319281ac945128223646a7890ea067082c4624e1185ee3842702cdb30bea1d1c0a08e0509d10b960d182e4a06323641ff89469e7f1abc5c78c0c9c973cfc4b54da38552273a6b3cd4f11bd32ae6b38da3018632aa6d8c2511289338648c8ce1121d368e6d88e1f1b451ba636a814116c90316062842e834715d43748641034619c22a7ce4b0a71068e2a786410aea16ec37481a28a9f19042ba85bb0a7e1ba420f854f1f8d2bb657689189fe3105c2b982b303d1314e20b8c530ae60acc37986c50cee0f5c7328e49011e08126bbc1b90c1e24442b28ff09a97293437284df1aee15141eb4b019a5e00c40868b00975b15dc5d64ce9819e085a5c5cb8b04e614ac023837a96df054c0f28ce893f735a4404c8171add1d563aa880891a323444648b6f00811ed636e8e2b082627ec2bc87b497c324545f084c100b22492105cd4b041540be2b58b04a05b1b74225502b8ed2370a814c4131d25405e04f867308261bca1bec4170af22c4c1598c9906920df207ec0fd125d3f5e23388fc979f19f45e74c0d8f26303435743979a161e8a16bc2d7072d0c566308b0483470c540d181ba9c4b3fb47128e1f89c6387a6b7c56516c50d5633d86dd0dae1b546a4835509d127ee33d86e51796104c26f826f0cea35bc0e889fb07ad3e0e32c892a88730ecc0a984390a2d29b62b281fb037208941288a6d0141082e33e85b504161e4c08980329c2f385c33e8c631fae0c0270bc67d0b2d356e33e856b179d352e33e89f3163933a66ad83b29733352c3fb478f8eaa1e3a506c645083e2832543c2b717fa1c4a1d3c9c11346265c40f8bbf165235a20e7ce1712a615fc32286711216073c2cd8f830b6235644e0822b162a20dc3c083a70762299437943a780c601e45cc81c2839f191429f82a1039e270433e9027092633a20e7c6451216385c4a981cf11de07bc80b8c70839f254c11586451216385c0fa81c118e21e04232883707621a5c322853f039e2a1c1d390269c2f254c1c2863d0c86242c70b89c10456409c2cd9029106e1e040e081db03ea19dc21388eea0531a5c4e050278a7e165c6df8fd7869e164a70bc63d0b6a14fc2cb8dbf069e385a523c57f0c862c941c285e9090e3e0c4e044878c862c941c285e903b6121a2f4c53f204236fc6ee4487846a166c2d88d591376275441e87111fae09241d5cbd9020a388a1d3c3a707560e8421b859b204e1a24280831908ca0e2c467886f0542393430180ed148e121c26d85a90bd226ea813c50106320e2c467886f136a169424380ed1ee1073e4d19027039e1ee2813c3a1075618fa812c6410dd63d3a811c6eb0f2504c6099813103b1372e0238dca9d5b3ab449250218c7a407e2c9834f0b2d40761c3901b8b2616641918300949708d45255019856a) (q (ReplayFast.packedGroup 6 0x24c23dac0a1003e28123bfc0d30a82028431d877f003e281449888f30f6a24340f78387125e0e0c495863d127611c41798249160e1b945e54b078a822c8a3dac7b516451dfe32e80d28c33388c6a18bd881a7034c30c863b0efe1ed60d187b48eff0284715801f140a1dfa573c56b13591dfe2b58a2113591866050801f140a034c20d863d0c761dfc48d8f170c323ab251ec65912491dfe050801f140a28f447989010efe19644854a3d8142007c5028383070e18f456d8a3d15ce24ac497893b126611c40f7877f05e6092462f8d45160d2b9e050801f140a2b6c51e865915cd2c1e65c855a95cf077c1c1838715ce1dfc4bc899713822bee2388aed846a2b92573c383070e18f44b789ab040226b417984df0dca092436b4adb8c763f3a555c4df0da528f64d389370efe19644dd4a0588360e0c7df477f8c763c5c20d863d0c333a4c26f86e5140a352c55580b71a5d034e1c183871232266447f80d30d0a268412bc235029f07bc5a740d38142034c10189310836016c36e86591345040e12b8e3a81a7028420d8cd281430f2413a8383070e028448f88d5122e2464489891108ce0ecc3fb902b11e102861c3838301fa09d41e48103029e02840698dd312f1034e3428fbb01a6186425d8ae71ad5186673e8a6714c63d6447440d38d0a392c4bb8f371652298a050c031070603f41e48103029e0e1c31d80a10aa63ee42a6855b08a20efc1e685b90cee076410240a181a625e44cb88ef137602846a740d386863eec30c899111d2034c4b946198c3223742008afb11f118661b3861900e623844698e8b08ce12ec7ee8d6e8c3328f430c40a1946e1fd43e88a5f06ce34040508fd68c330e4480884670b922384167cafb11f9040e1e4827501fa0e0c1c3863b11c625b44c5895b133a01cc31b8a7b134223fc2b281b900621dfc08180a10ece1da451b881507260b3c30c410381fa18f40814a7b94ea2cfa1e4c27501fa0e0c1c3863d03461a141e48adb11c625b44c589a114c601cc31b8a7a95b7068c1e486851f762b6c46e89791c962cbc4bb4adb83460f243428dd315b623b46b58a66805300a46154adb83460f2456d84bb15cf1bec4704adb8346053c7dd83c90d0a3fec56d8d4f18ee0e3c23e827914c621cc148883110760d0c00287590e1231c43a784430a26052c06d4adb83461a143e583a30eb220dc2218ec90d32033c110821c87931a1444d887710aa235448b891912262444492892307ea12ec57687f70fea0e8c5168067046e1a6219fc99112c223a448f894d07f235c2193c21f1bc6086213ac41301fa0e0c1c3863b04ea0f241e584dd067e38ac2a6867715b60c9a19fc27509ba03f431e8ae702060cfa573c2750792289219fc0fd07960e0c1c38327067e2b6e56d8204867f075c5914275882603f41c183870c7a18ec086833f040a19d4375832715ce0f5c15c80491b96351413a4ae78592025219fc10d082618ec2b58b7e821b04342b5833e85c7057c171834919f514a60af81331a5d0cfe0868343082603f41c183870c7a18ec6308e2b0a9a11442a483cd03b209247ea8e73034a16e4099833f0a5223a446e88e111aa234c23882f28a530d0c2944a4b8f36331a294c249067e409c2cd85b7171611947898837107a0e8c3c087111e4e14a443b8855123e245c4898911164e019a294ca4b18e2250219fc9b91246242419f8950821b104c08686ef0dd60e1c07e83831f720c9c29488e911aa239447788ed11a608d42e781b91762166c2ce8ae711cd14a61c380fd06860e0c193852917dd2b9e1c3863d15cd14a67dc8387070618f42948b0712e625e44b788f90b9e36642cd859d15ce25c2583c3870a523ee431e89dd08e208044c8899711fa173c6cc859b0b3a263c573cddd0b26408468183010c1606946d683d693bb298c2f3cf9b106d0c9e5f7853104360c9c76488370f0213cc294cf6d123513ce11a8c7286870b147f488d4858b07c40fd88f08437410c472410d882618ec33882c507ae024c4ee810d0aea057e6978b0102bd0436209863b0cea076c338855301fa0e0c1c3863d021a14a4296835906de0d0c1a48f211ca61ac410d8bef09e60c9c298cfc312f10c9e23882010caa265a086c4130c7619d40ed867101fa0e0c1c3863d021a057c2988327020612c2086c4650aa6128c0868107022614c4171821b06b20dbc1a184f397de3b2441c860d09e616442cd8fe31ede3d6c3e785cf121513ce5f78ec9106e1da4279854791ca269c4ae80a1120113ce7b78e0f0a1a3d6c6388b92858b0ae41a280471ae903f61c1807f070e18f431d8547058a179c07e841309be30cc36984f311620d4c4ee44f389be344c5738ba31d9503f631d863d070e0e0c03f8547058a179c12484f303460b3407e88b104ce23442788f3f0da6166c2e28fb910422c1c5be8815103a0e8c388903516de3a825becfcd19ce185a5b7ccaf180a234a583c91911fe251c5708b09180927761eb81d10ce903f62a384f307060e1c0d182cd0cba03f449b44f38c7618f41c3838300fe151c16285e709e619444588b7c8ca313c458344f3870e0e0c342863d00fe151c16285e7059a2774458826711a213c432886d31cbe17145b7878109e52dbe3fb88371d9234c24eec383070e09245b78d7e8bcf1b7437186e51afe1b9437186dd09521b1c12485e716de) (ReplayFast.packedGroup 6 0x186c0c78f1a81bb273c400825101ba325a2c7c4530b1d180e818893e8b1f016400c8b4c89af01643894453870a192c38242ff85fe01645a684530b1e14dc2a444538d123c442cc85f70fe2010217fc2ff0c861a246ac85b70c06038468c80190ad618fc22b84510ed90bfe71882ff070a0064229845b0b1e156a229c68909b6135c229876d9e22010217fc6431c621a246ac846108ba163c26a82ff00321db468c8e311d56016403f8cbb150d2dee0e7892481f703ec5a5cb4b18c503ee07d8b7b00b213545b04b7b8b62016407d84b50b362dec5a5801b136e267c490897514fe11ec41d87091616258c5c586fb11d62d846478b4c971701646b94b7b8b6a34ca5a5c64b149103ee6ac80e30d12016477c80fb1eaa044c22e838716c12cfe02085f7008518b6208862c957f0ee428084b716961e22252c5c10542129419840c5818a106c55f898282e3197449b40c582e2190406289a70cba051c49b86dd17e105c606289a71cc205c449b8b3f12e6031400c89911372241448f81e316ab11c45a84171967e02e4048820302e12cfe59f8937018a3e52271c52d0a66138c1bd449580f212541d84b4b80b2264259fc4270172031455f89830706308469189ca957f031451dc65b134d28a604880cc944b0164372899108d626724f1c46b169d1a96221844101e20a244f143c780ba0a7c35289e100f234fa062c0c5028d0e6623d85ef0731031606283c7057f15ac2258b048557190c55f40c580b21b7437280c51f4224dc4c889b9133a11ac15588370f022d2a155ca63123d031602c89910dba26e4372899d08d60f1c4c184b7129a0aac1ed842d0cda109c4b0897314c220dc41d83a30e5e1c241c784d30a260afc03181450776020c06242ab8dba26e44a6805913221b944ce846b123e0aac66943c78ad60f1a50dc6871fd50f1e0a3841b078e1ff636e86410ce10f1e20d805b123e2e3449b89b9028e01644c881dd0dca32844ce41e7a08201f20a3c01b136e26ec32b8659130624dc5c681471376196449b8657130619544d380b9003626dc1e380a10ad63f5404982651832079a1e3c9bb003626dc1e38655144a269a1e3c3c711d21ff40a389731376195c4c18655134e02e400d89b7123e0284039856b123e19544d3801b136e190c669805b0a7e076c31f859b0d4237844dc43c79376195c4c18659078e24da3fec9bb0cae260c32c8937051e1ff41e3c3c703b11ff60a38973017225841fc89bb0caa269c00d89b719a6076c48f807314762c320a3c9bb0caa269c00d89b70ad6051a16dc1411fa9051e4dd86571306006c4db8659126e19544d38549028e280c73181d8828f26ec32a89a70cb224dc32b89830706006c4db840d203207a432286770406241405c896111d2005c0ed891f0ce2020c1e78e75133a1bcc1ff81531c1602c44a68743199902e605c875b137502e605c89a70cb6260c0a387fd123d051e00d89b70172269c32d8983082e197449b86430706051c37284df20523d3c16d4147803626dc0c0801b136e15e44ce80591322006c4db86dd137211ac05c89a70cb6260c1c18643082e19dc48f81db046a2ae40318cde8173006c4db8643003626dc2b9814708461e9c7498b3f106a02e450d4147920a006c4db805912e628a459f842d085223a44ce81fb028d2cfe00d89b70ae62af402c8beb1d2619dc36e8203165928a600d8a0b136d1ff600d89b712e61ff436e86e51372267437d88e91452190c6298c989453006c4db89a70cba230449b47fd80362a6c4db477b8d0623423adc01b136e195432b89a71416260a27ccbdd0a95049e4988127125911561c3841b011e369a13ec979134626243bd89c080fb2d9c03e41e78ffa26ea03ec07d03ce09f427c84fd0406068c00c805908aa074c80982b70aab16e42a844fd8406106c0488171803e05c227cc67f0c8228ac191c059174d09f603e801900b219043d28203174e01f4505801883cf01f402c84550cfe079c4f08033171e3bc20f3c07d003215ac22886410aaa016403e81e7003215ac33f86411dba0c8c13e80e11faa07645d3432383ce068c03e80190646016427c8efd05fd0c8e00c856b0cfe190476186eb1451079e03e801900b2115433f81e71de20c8c5c784ee864701f42b5801883cf01f400c83230ad613ba03ec67f0c82068c02c838b070a124c27e8b9b0dd601f47958ddb1fde109c33484231d1e3c2c27c8efd03ce1c543ad87d880fb13f4249867f0c8201f459f810504852cfe249867f0a7a1ad227ec67f167e1bac24983850c8201645c5840d084e2d547f78d7b1936357c27e8b7b176334a410b4b558cfe124c5aa4b8b8cfe124c1c28641075a2d5603e80e30542278470d8ef0967f2e6c6314b2f86a22ff2594cb550dad2c9e2538e18843f099c36a8d491a72087c12080e8960f190437585249587257c6b789028eff263439bc65d125d063606986dd0f6a18ec1c383830142106c307818d16450d8e0318d84831b1404379856b19a61cdc0ed855b08a215342e28609054a06343bf89bb124a18a4485893d12f2265c4b3886f1122233c2b281b907e20d9c1b187d10f061e7c3fc847d18ee2264561903716151dfe7c1877f0cb224da3bfc55b0b8a28143bf8adb8cb224ba502c65912511dfe25d846716161fe43068d6f0cb223ca069c0d30cba1dfc3da893715b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19544c6890111ca2e140fa85e682bb0e9c2d8859b12e625bc47c85cf1f9103f61d385b10b363ee40ae897312de03f447c415d8b623ee400f83a701be16d401480c91ab2166c0b184870caa0572393c0c511d10576472815d01962e72243c59b0b6200a406f83a70c8601cc3938d9511fa121c0fa83b919721f663458c828e4f3ee41fc896112ba03f447b448791fa25ec0fa87b5164a32e20b1c6850d2a20dc41c83a30c1a121c04d8073095236440b18990890f1a1434a883b0e12121c3674163931a058c4c546cf91b6238c17f8c2e890f190c24386f317e1121e20d8712874f037c2da80290192356407685b10b3627044d68925132e073c1d3897908e2121c1ed8695106e0e8c6c8807311de106c3b14487932e27042388967124a26b44dd8695106e20ec1d18709090e268c7768b0b1a9e1ed425a8c2111dd121e4e08695107a1c4441c860d137626b44858559119e2244280876d046a36640f781b905e60cec2e989dd0d9e0a1a1d3c925039e259c2da85b10052190c6ac859b090e14d439387c30f6a26246ac859b0b6216d401489c1124a1c9c48589bb074e127c69f823503de018c6be472787161c9c4dd4487871624940e789670b6a16c44dd86430052166c24386770e4f107c1d387d8890f24940e78967121616d44e085b1137600a40ed8203090e23bc5bd841f0e4d073e01489970b6a27042cd85790da22ab42118487039d1b4646088ef138225e42388695046a1a7e3ae8836859301cc1fc8d9082c7333c4ac40fd8b9e366206fcb230193190c01485b50da2032434281630592037c07e867703b6371c6f285379d8e2d3a18ec9331202358c4a440fd82c616d401486d101921a0c2d8859b0af21a146f28663063a03f206fc53701bd0c7618e8919126223fc31bc1df16a10c7606285790aa60c741cec5791236303c34f8baf1fc50c7618e88390c1a19741ce40fd8c8603f2254cfbb0c6e25b206fc2c901921b4406f84a8863b1a7c5df891685d325fc2ac88fa81bf1a0c32180291ab216c429e8c8301be17ec1578bdb063a0ba206fcf310082294406f44a98d06190c31f85b102c60b2433b8205018a16d401486d101921a142cd8fb91906034c2548917132a24bc51a869e895312a46f24bb38cba24ea254cbbf106e20e43c0860d073a1e2c60c439d91e62fdc49442c98d06190c1ce82c9083603f607e863e8757012c1d0cf9700810b2606482c8873b032420b82c980521a0c3218c8282c700a432186830192320c06486d1005235642da82c90f6a23040b182670755058e03f84a9048a2fec6ea40eb9342054c47640c98d06190c2248c8f0da200a46ac85b50b62166c65780c9084e058c36880291ab216dc2da85b10b360d0c62980eb1c11058e62981631c110b263418b6a81931a0c321863f0b621b442da8643191e00a46ac859b019214d41ce83a10cee080c6298e0902c63ed41228daf03b209bc6ea40c9991e32bc00f86d11ab20b2403c820301910b266478caf0a6e0b221a6c8370ed22bda0b1c5fd0bf622c402080df1d8e0d0c0b140df81be388a164c5b10da21a0c32180291ab216dc2da859b0ce20d0c6298e0901d617f42fd86c7008207641648ec702c7058c32d891a82c72cd434b40eb8d0616641808047069a058c36d8e43049209140758bb308ca04540318cb908d624645ad89469973245c5ad894497672ecc3fa87ff145a1c4434a8e86976734c47c88c71128a23644a384b7176532be46085791933108c14f801d1aa9323e34186430892198a629c983183b3c3c4be4c199aee23c2580c079084e031a368c6e514fe1b44466c683119209bc46646d195be29fc34186e5005235642db85b11bb23064215844b16021b44180859898331b947978b9b8826198a5c5c24b17fd2b8e4dc899d129a23a474d8bff13212b7e34186e514fe09ac13488cc950f3fcc49f4a7f8dca1a0c36b86d50bfa387a515c52b0cda14ba3b6c5590f9d163e321840d070630a429a87c285ff238c25d88e082af264447e899711c22514536895881f708044b740dd8f66268a014c4530b6a03ec2cd801b02ae00a44de894f124225d4475822b00e635f40fa8906805301642da864300522c0c0c740298b3616d407d82ff02ae1aec06e8eb71282243c46c80290d2903762cd80fb0b6a0bfc0ab86bb0b1e037441b458f962a29fc48940dd8746166c02c80fb0b6a16c417f81570eda195c0a3801d0b1e1aec21b8d5901da20e4418883b0c1a28c43848a2b11aa224c43988dd11be03741be88da9457166c02c80fb02ae1db432b86430d122a1c5158914950f0e8c02c82ff0b6a190c2cd80fb02ae1aec3f88b0317cd1fc623d8c2a8edb254c4bc88ef121624940fa8ae28d77251c48c89a111c625b458a822b106e1e0463941578036163c02c85b50b620bfc12e81571346267c2eac6590cae24c45c6897c84bb016412e864304fb1bcc627425d80b22d846478d7282af006c02c85b50b6203ec2cd8157137a26dc4df894f124225d4483896308f615941f8825c82af163c2da85b105fe03ec6ac859b0ad6055c2288fd500822a940d34157818a007c02c815708aa063c2ea8953124a2e9c1158203011a2b7c13e45d5831e2dcc32b8ecf1286245447d89570aca09761b38f5b0d7633620c7c9c10cae261a06ec47b07e20d9c5858c77098e131406e85d504ba) (ReplayFast.packedGroup 6 0x254c1db85790c861b3433886dd12a229c41d18a89906e3b22538c761003218544a384a32069185632183b7085215e47498b308bdf1a0c81344a389460eda2e0c6430dde36e21dbc3b70ec200644a289410b8211c430a89508b8317bc4a683b7127e1d844a485c1128e196c4a184fd12820fc446c854311e917061db87611282190c4a4890f0c2a254453188370f0213cc46c85c11e9d17be1db8761003225144a08643034615d44a884711512251c63081991286236448785ef14e12a2649f876112820fc42808019128a068c4a88575076e190c4a4890f14f601cc46c865b0406328c4a145378a6e2542146c3f108ce2c2c3fb87f5074628b43bc828c950315e455a47618ec22a044a485c18dca1702540c94911ea0edc3b0841f117a25342ac87eb1502254c3d588cd1296171c28648cd919a29fa540c7610c860edc20f86710fd6195c4a1853b16e922f63218aa28ec322f400f83b711ea243c0f78a89129a06e45408383166201644a2876112a219ec5b54761928e3b1c3b0883d0e222b141438b43828a032a598ce1312a52a26544840d15032a044a14a898aea25243218b890b812a0632d8948917b0edc460842303020a7c2bc801d05e20bb41a287ed0c562ad23f6cf6b15690ede1db89488f5719ec172471f851e2dd2366c3db085a105c46c8b4512851a9632284270ced185600c81a3129a19044a485c10cf61b7447a820b0ab2252c1b585c7128e3cfc2cd8f49102a0e8c81a8c5b1661170632a8952868f0dec02383471d751346320807d070a2d0a251c94911820ede32e892686d7191c1b5801b129d0dae370867b034625347c2836b0f461ac44f085c10442042c271841f0856243c46c8941127e31cc3c1838d94be370c47a436b8dc219ec25184a113c2354a1a0c5b5072d0a3623383910d320e3c34a83171146062443d844300c21a9213bc2970f560daa127cbdd18cd08be270808f151106ae33d8caa8323006c321894e8257131c6fb41258dc2233446481019c3e1b5a06cc8bd205101ae4db8553049e01ac540810080d726dc62c89bf0cf626f434189b10b3a01644c98191076e1a5441c883100d626c43ac844105ee0bd417c844301b2035c463888d10d629144db89bd0b3a00143668729045a06ac0c5406b936e31644df867b137a1a0c4d8859d00b20edc34a88310eb228c441c8837074620f44ba824f0322049425a8807137e01644c989b70cf626f434189b10b3a21ac44688c700d638fc06c80d50b1605f40bf812b0682161a095c63d18ca273c1ed86fd0e360f4414982a5051901ae1dc89bf0cf626f434189b100b2264c435888d118e10fc0358e91124101ae21f82f705f205f40bf89cf0e3e384437e87ed045e01ac2688d910a0a1caa092cc59137e19ec4de868303220824092812b0719093e4db8c59137e19ec4de86831362185402c83b712ea264c4c28191120e248411582770b3a1a5441e871110621d6441b878110d6223446381ef03720bcc64e889918860a1c1278e111c7e110425b84c901dd185677289a9130a26dc62c89bf0cf626f434189b10b3a01644c9855303220824435888d118e18f4483856512c6177c0c983db133e210455784b7107220c441d88070eb21c24522850f0c2a162262cc6b90aa626dc48385590aca26a44b1816f16c12cee03c8f70950318f43e4c40b0bbd06464a78687137e2cec0c88a81136e1f240804a81929e26dc34089bd0d1626c42ce8687137e17244908d99120d274e2ce85c915f11fee1bd834509ba1fea3e4c40b1d6106464db8a81129e1a344c98687137e195c4c2863d169a064425a84bb133e274c0804191929e1a344c9868b13621a1c4df85c90d0226f42ce83b70e1620e4403858705f20bdc17a85891ae62d345408831107e195c4c287590c1a20dc1d18975111a231c31e84430d7e048c0cb87290322241c3d687c90aca06e44b182970c3631641c783690a020fea610c41518412a064a7868b13621a3434389bf0d0226f41db870b107218342ce85c91501323e36e867b0da9305660a839098d726841b389b8981f15ac60789988d4b0024352421f80b2087a269c38b09a5151e7dc854698a70ee4331410383ba040a1aac1a306a90bce0f782f2827704ec7fe4c2f8ab239ea60cc387160912561c2849497ef01646f64bf19f0e01f25edcd9f11c50b9e4b789411c520b9a2a1c1fb0a852e7647e847111f10c9e19381d6953f0abc20c83d6864f006c19343c1916238d2193c3c10706024454f83cd0796024c041863d11d625d4490832700e6253c5ce840307f607c411181c30f0220dc5ed88b106da00746904bdb9b921b6c71a8c0b155d0c9e02c8267064d2e760f8807300b2264c1118d71038626f43c28a3f14d6353c1c880ad133e11940a286e10a592a7e54f87b4965b23a44698c0511b12ade1eb83d509e234d20f2c1e500e62ada57dc4671dc129462da80c91a65127e03c849f053e0eba367c997127a2bec4bc45e7930e163e32f893a8a7b26544d084b7130d121e0628b2c82c71b3c477415d83e231c207ec4b706ce35a428b846b01d5037e5238b7a8193356406480df01fa127c389853d1bb503f62d885b51ab2032406f86f30b1e1c4a06fc5b501922fbc1d380290b62166c06f891f122e246c63588f112262e1441c860d1f99037e1d380df0052166c07e88c102ba)) (q (ReplayFast.packedGroup 6 0x198a4a3c4130856237c20f89690852255c37289870c8619ec0d186d71306146c3588915044223ec4ef8c72927f104c372893f130e251633d89419c42040249fc90f013e10ac20988df083e25a402c897b07b61b9415581db124f35c448a490f8dca1a1c5948df91c3d23d635c814691b317c41d048b989ba2d1a456c4e1115921ee6f5869890b31b8c77986870ca20eaa3d8c40d04062dd23d2c645084e2a8230ac6e70d0e07e470f86d2876f0ad40498b40871b0ad43d842859c3e1b62138c409056a0f4208fc5d10c223c8c08f41e59172074a0d6c4151395064611a8d92813f190c04f40d98dd636d2068c2030f49027e04f81e5124e06b44a080d9118223640c882850dba1bac4a98947121e09c4068894484e3064414286eb013e06b44a08b6704e10a160c8809f03ca249c46088d9076e15cc5058e71128601f4142894486d701cc53d428d8de62faa0c8c951013e079449388c111b206b44a080d9071902ae7ce8836813f0794493809f129a03641db893f0c2a2e3446c80ab11ea15ac7158951113a20e476440ab813e25341b58953128e24fc0d68941076e07944938615171a23641fc83b901b2150442c88a311ea3d140c8895116d6252c03e8945097602ac6648b0a8323027c1db8f450ad624fc4a6894706ce0dac4a9819101b20a344a28c190e0a252c2e48cf8851b027c4a6836b12a624fc0d6894109760a3230ac943076e15ac538438d8c2a2a221b5c93f03ca249c04f894d01b20edc1c686e51eae38941b5863912a23d3c46c88f51966227441c438d80b2251449f81e5124e027c4a681ad128203644a3887b12a20a3425b8943171a23641d9838d0ff121ee0f28191124e06b41db86dd0cf63fb443d804104de22a42b58da100b521ee1db8aa90bfe2cba142c1ad128203641db8db5121e251c25b8af483cb0edc2b58caf10f6254414283b7074a06b44a088d9013e253406c894b0b3a0794487487b974a0edc50581ad050a23647158947013e253406c893f07661fdc1d1887b00b240d243dc09f129a236406c893f07661ffc38881cb18be2e8447a4285921e2e9414289510c82106c33886dd195d213e2158fd8850b03647638ae4813f0edc2b7884f0c8622f45c4828512a6236432c884f076e15bc4938203013d213e427842d11b210a4142484f876e213c20d8943057e1b8c666484f909e104c4a183b70ade29c2427c28511b119962f5855a8c070a3c321853e850b251c0d18951035a250437d890e835b03641db8859114621ec487828511b207c447a8b31034625447638c59128e054c7648837107620f43a187090e222b145ea81ad0c060f6c21185190a2624fc1b082a90cc9180e47a828511b2243c0f883b7166231644a381a312a23b1c06c8ec9107a1c4456281ad17aa20ec38488370e86054c00e856b0c8a2164451887b1712254c12d8ccf127e180c680884f06c2368a667c64515420a7c02e862b1aad3166322841f141d2cc61db856b050a236448781f101b22cc44a387d312a2298c76388370f02316465cca650ee5316647a894d076e15ac59889470fa60a1446c890f12a203645318cb910712cc64a68285003a23d41db88d901b21404158893f0a6f0ecc286c89d0ff10ac62b58423053e0bb417882b10fd90a161db8427168a0a121e3c6cd084e0f1a142c8f5121e249c0ef80d90a6e0edc2138b311792254a06cc3b701b225043228285083e3164507846519b2333c4a183831bb615ac0c982a120321fec286863f17763f540ec4cd9876e03644a08285083e1bac02d4ccf81b2250414283b70c8a107c2b58e93199b195c4a94cb9913a24fa62cc285124e31643728cae98b30edc06c8941050a107c02d428598b2249c4a38285129a068c4a8846b128a0164657c65912a531664a38285129a068c4a8846b128a0edc2b780d91282119462c8b8d13da13ac655cbdd0a9131661db8285129a15bc06c894108ca251c0d1895108d625141c28cbb16090a1662c828512a531664a380d91282191423283b700b2251423589510cf61b743c986b10b360cb44a184b70d9a24fc62c842711b20f941b381530a2e1fe430688f518cf15943e74c59876e251c02c894508d625445e4c6dd00b51b36322842317d50a1606c8941050a24fc5e4860f076e007441a86cc97930edc06c89410f4e080c5984285928e0a141db82bd0c1e3d147e085098b8a156a142c0d91282251c1b38465103620743848711050a142446c81530a2e12d425d84c1128a27b44a1450981b225041db8427168a2cc2142c2bd128e1ae4301850907ca250c47a8b8d0372249c62f8f9905092d161018cd281b311941db838b01b214042338eb7128a01f45a28b6b8c82356a5a2c50104e12a8e1c38ff084e301f40d1894d17920884487805912a623d40dc81ef0206249c46088d9158a09c43ce489d94be370a3b0c393113a02ba06cc3b70ad6251c1db87611546250c20980d91c56034c4a9895108e2251426a876f042a1434598c659124d14361db8093168215247a285c51cba1432551c76114e30ee458283b68ec30edc2148fd912a211c44a2805912a6128c366c657128518567ce890e89470acc1c384d507a10ede3218761128200644a283b70af2128c238846712a236dc4a344a38ec200642518615128e1b343fb83a320691b364a487610032251430a89470caa) (q (ReplayFast.packedGroup 6 0x251435d44e78d22104c2068a7501ba11944a58689070e103420980bb0cce15242fb85f909ce010422e81391921199e1c386670e092536209840d14ea02ec2b785490c8610342098417083629d405d856f17ba318c232869100fe25340988c91027227dc1228d3d022a276a4a6c69101ba252e32c8efa928b104c206841b08f623e446e869101ba29d4631809f1226001e0fa80071961243e64d8a10919b051c02c87ab813e051c033899d03b632d23b7c23515721dbc4c88059028d1dbe235899d00ce051a372c40d16e9060e0c180768dab191c54b46c58d1a32fc63145d38a7e18842ad45d189be306a2a3c8f31ade24a2156c2ad0c6914a6294808f1c92156a294c41b00b60f4c362855a8a47181428dcb01006511be3238a2284d31b4c36a826900950e860e68ac085c7387c1d041cd840a24347cc88f11b8e11bc48a8a3d11aa0b8c48880170c8601640338bf5122e246448f815307fe1594669840d1226119c7c887f70ffe1d0c3b4871101622bdc0e68ba088df197c48642e38c8615cc33b84170cbe245215dc9910e4e353c48f41bd846a06f44298bc705c623e20dec60f0a8208d44818559057619540de42bb8c1e25c415d890305e607bc11a898f1b2620f43888ee9023a006c4d888390c1a20dc3c083a300ce0ef44cd8151065223043c589348653240c2ac81b912be2b0c56685d10ba6169c2d4882285c720dc32788390c1a0e8c42989070caa242c03388ff0fe22e1c469865d1f3d0aee15d8b9c81f71a4407d8a63173a08b415dc4711322214c4c7422d92e6214c4b841eb804e104c6ed8d11175614cc0f587fa837b242c76f89ac816f365c58b4027804e299405b415f922223c44918565057502de209850101a62cec5b84027804e104c33b8199021a140406981e9056a07840af86711c56007c03381bd0ab618fc1168bbb1faa069c34780b70a460f3c06380811782043c10b40b788260f4c05b8a2a845b18fc6ff8a1f07a63c1c29f851b034e0cba0afc41309aa1dbc05b8e311455009e209801f0a02034c0af866b004e02441164027804e0f4a116c56b0219057e2b58f4f021b2c8c033c5010dca019c32188bd1d2619d42bc810d045a034c52680b702bd08b632186e5021a3d3c033805b0cc5057e26f83d11fa234ba086c0670c863a4c2bc86e500b622f40868adf14fe233434180c91746293c70f8528821b019c3218e930af21b9402d88bd0652137c116810d08de3524171410d89be019c3218e930af21b9445e810d115a2bfc0af83451ae908b603386e5045a344a194c6e500ce016c19489a51e5e019c3218e930dca016c45e85790f561d9c2a347ab845a027c372806700b6246c111890111ca22f44d38a2d15323bac67289ab0f5625ba194c3290cb623ea194c067117a196c4c089830652214c48a432991be019c3218e930af2255c45e86e5130e19ec58387ab013e24544b4822319ca01cc1fc8785147e29ac1c887df08ca051419484e290a71674617466f8ba63b622c7c2210456086404f451b834a3a02237c6d9174614a2226c68715a21b4c1348e1e86f719ec73c86e91e660102116c6e50d0e099c6878bcb0406214a033c66f00cd0786517837a80cf243c04f822d0492104c20f842908560f6c372805900ce255c4bd896911be1134496891503c235c44c3867b1296146c3c9839314a22602226c41300ce10ac46f841f12d201644bd842912ae243c04f822d04920f6c37288cd0726260221ec59d05750e4e440885f115e2454039822318e61df43c28a310eb228fc64b820f07220e4c21d843d02fa11ba033c65b121e027c03381a31236088c2c74067845a2e6c136826f00821b94466890f0492107c214842b07b6019c1b785f10aea1132033c09f00b23ee41738e09129a28dc5168a55044a25144a8899111d2222c4618067135d254659e8bc7131d25363cd82251476196c472890103f6305a07dc9ab01f6269a4a5c643121e08b4372867b03462d946ec9032921f243c116826708262c1c2f340fb8d22269407d870a928f28ec4c1490f921e104c1168059083e10ac13383db128e08d44ec4947986a251c34c89d9106e0e8c1c88c531389251e34880fb08e2249e32d897a845b104c2158927045a243c4298c52928b257c5e3896090a71a1c76981d8845b249c20f842b07b6016404f822d0cde251432d891b10a623924a2c65b1287246c4c6896f1ae22392337c42908261b94155866f160924fe47888fd11f235c4469451f92b224444aa8d7111b508b6493865b0a3e190c116860f0dca26ac33d86d70a361ac4110858f923610ac472841f12de10a4639878314be151a28fc22d124e107c214842b0a3e19ec4b2858f03a623b44bb809f00b2076c49f892300e6088c53b451f8dca2502116c41f085210ac37280590a3e250c4d3822d128a26e2116c9730556076c19f406788e228dc5168067045a169434e451f8a3e027c215841f07b601644a1898d123623944b781a3135635c4429c1f51201147e37285eb050a1b642b7851f10a5250e32d8926927f23c448488fd11f20b8446949278826107c21583db0dca01644bd896911be251c321893f130615d433981db1286249c04f49438dca1a1c7798100927f104c20f8a7f12d2251c49f842b11be0f6c48a89810b3a01644bd847100e636441d188370d3a088411589431a72) (ReplayFast.packedGroup 6 0x230449288ef18561f543a4871114a609ee5d0808304f50b0e09089ad0716176c77641218716268c31489b51376086c3b1896702421a84485853711dd04864d183f106ce19041c58629132e233c4378891131227d46b487f70fea1fe41d1872f0ef218341c783910882110c147829505ee03c468b859b159e186c1618dc102420eea350c96707e2190420d890b00b635bc0c688150c7e0e8c350838f051e345a3b1c38b0ec623043b7c16f174d1d8e4d18629003a39141be89f48d77268c4dd8de9138112062eb89a3136a26ec6f484808ccf175c1c5856b0af226b400c87630bb73b544d1862912ce242c4dd84fd054e410a2ebc9bb0bae27043088b070ad615e404f8b2312ce40942ed4611960e027c80789671376213c2edc8ef124a242c11181b90aca20ac72745d7936a26ec2ce869107161a54238899718c636922a5c9a101a223b429e89770d0a139e57a892289670074661448180b201f44e043cb8b3a2efa1cec1fb002e15940a983ff06ce29ac50c8709016630fc1d9806315910ca610186a48533257c4cd83b311cd09a62ce89f0845b20cc16d8c8e8437171410d812b0a91086e19481710b8a0a64116821b0cf61b744198269073a012c79983ca873b0ca413485c71302196c134c17106520a64116821b0c8604ac36e867104d22f8c20d866284d305c419482990b8a08b410d86dd0cf60e7410f82691ccd0e7653e817106520a6403385c502561f8c116821b0c861b74472867107b6323c1248833096a027c4148c490f4225bc3848423073908b611683290b8e04ac0b88299090212cc35282031dad12ce02c81bd14f9120653e83290b8e239c0b8829900b2019c24087e31e1a240a116c9a5096629f419489a50b3a05c414c80670fc60164240823514c620dc41c87810c1a3a644608fe7045912ce0b88329053201642e380670fc6120447289011e1a29f2240c7e3103211ac2e3898c86a3298c7758818865305c409585c50e4e26ec02c8067133a0ca44dc891f06a21bec4b9864514b60e0c590825e86a31714194805900ce121a194c6dd106619ec37480670652260c27483510a9628ea19fc97308ce3b12194cc8f04921b7433d8067018a09a4614882083ab081452d41b58aca06d42d48acc82e314242eb412b825615ac2eb412b85fe07542e2812b191e019c36e867b0dd220cc0b884e917461904593856b065204ac0b889a70af20cfa194c2ff02e20ca455e41718ad60bfc24083cb02e112062b58579045a075409585c5191e1b7433d8269013e0bfc1248067134e26946078933120229f40dc8223180a1e5c3cf85830c1a319a1e5c5c71dad0e7656c85c7182108b6116896085ff171409581d50dba19ec41986411e66012c17f8b9f018a1fac2b5833f83aa171441984b500ce01f411687e306ce0ca44d2898d12fe25bc57984670fea1fe43bc860d088216047f142ff83aa17146478267013e20cc36e867b1e66012c12484b500ce15e42b58a7d128e08b43f182ff0653171c7ae42ff86ce25fc4728b6f02a60f9473687a083ab15ac2bc85d70436075414c805900ce1f8c17f89a5131a1674235839c85ff171c40c891d120606e4531823503de20e441e860d0e220a1c0a8814b06510a9e1ff85428533383c4d6422d92ba171c4af41d58af224142e2821b0bae26ec7e2864303aa154c2eb89bb00ce267402c899108d61c9c4b083ff134e054c32d898303f6005c04f89af0bb603144618869111629f419f8e95045a1dbc6428837081a2dd403284bd0f6e0a9c7d1425f8f56247a0eac0c504ce390c3438ad10cd607541e5863e843726ac4dc85c7136504ae4dd8e0f15cd002e3228a488007139c206800312d62644095870b0016263c3fb894a8257105c0018959132e2644206896b11fa199c41c883b0c1a1c244a5898f0b3a2cca005c0031322105c4ac88fd083640ac47040038cce139c20684130836105c1ed80030fa20a3c00588ef05fe23a446e8b0b0fea190c51686950b3614fc2b5821a80170f6c20684170836104c27386670006002c4dd897302560e8c15d412b8fee2532005c3db081a105c20d841309ce199c00187d1001604ac3fb8f8c825710344bc83a31a9e2492005c367097622d43fb87f507461edc51687790d321a5438581890b4e002c221844101e60a2409588ab053104ae1b38d4f113623c401580170aca1f04169833d05f5000e4b0896712aa236c001812b04be1fda001c95512c212cc001412b8256097e1d18d4f122104ae3f288370e161aea001c7d110fa258479e885b114e259c4aa88db071e1f2c51b83a3107e1d643fa88370902110c220850f02561a6434a89f9066a18440c487190d7e1d2c3df825f05f6000c06d47d18fa22374781897311f23de42b28b988fa30e3c3e88a370e9a1fd40b1894d121632a44dd494d897630b40a3494b89ce106c209841702c6190c47e87b5122e2c940fa8c71013d25167c689668d7712ec22088b5185a0c3c1448335052e280417d466788262674333859d1336190c35d8b0313151aee209899d0cce16744cd864311fe106c471840d12da105c1ed87b5123227ac59281f51a6e027a333c413081a25b4273841b07b61a5441b87810d76199c4c546bb91fe238c4b68c63013e24644f5822b03ea070a333c9eb1b29139e348840d0826106c53a8c63129a3b342738ee70b3a)))) (q (q (ReplayFast.packedGroup 6 0x120449e44f5955a0a7c0c084230af238e4178862b150110a64dd8925134623bc2148c63013e088c3ae879d182510a64d189f50c5239121b1c01916d601f2043c087205e1c4a06fc68900522d7468b4087810e2e34043842912f20d8c4e08ad50346048420d80de86c72c8c00f8087085225e4492893d1216077c0d284f518be1a441c1841b19aa15ac02d86f303d20e341b1846516e202fc2914363846a0f541b1887a89eb2c8c348893d003e021c2148979124a0e0c322841b034a15ac02d86f320321cec31f81e9103e3c041c6886709f6018c09a80c6885310a41c5890b010e069427e893d03c603744e08b51124910a60438641034a0e2c0d189bb0242106c10590410ad60064820856b0b6a19f40d18b1d031a13d21eac09f04562ae2043c087034a23bc4858429034a0f544d1442991de259c4dd81210062268c06e853687ab068c4e089790df62492043c90b12ce23bc00b81a513460ffc206838308520f5471b8083096a054c0fd842b0e821d0c54c87f7010e068c4e0851308ca2dc40318a731249021e4d18087137510a6485896711de005c0d289a307fe0a94372828f085226b4066855f01060b443de87490857054c0fd80b0885310a4372828f054a0e0c2068645121623bc0d2842b0ade0edc1e982db03b110ae4b3801713460ffc4dd81210aca1c1431f82d10cfa1d3440f87f9128910a62148095976e0252214c40d208902561c1840d07aa38dc09f8094839f15d450641a5839e069445e89ba839f104c38981cf082606944dd856f160906960e7860f024210a42ed81a50826107c2158669160a1aea0d2c60f024210a44e081cf12ce242c2b28925034a166c1d385091b3106960d2860f024210a432181cf0da21a2c6318ddd0b261a8469e834f1fb6345c742860a8da3069430781210c86073c368856b1a2e287c69e82a30b2e16545178b0508a217e47b346d18c1e0484214809f034a25e44e08925121607bc00c89970d3f11c463841a58c1e048421489c10bb6249411a890b03de06e406f83a7034a2b545bd8e3b0cd62da20d2c68b1bba164c1a7860b034a3a146a18e2281bf24942b580df19a5199e3458b250d42408433345db8bb6107c02d87130bb6107c3078643039e009c797841f0c860e0c4568a6503d5176e30781210852270432189790bb623bc368841300b619d400c81db0d3d1b460e785db0c1e048421486d08e5f081415546d1a05e1aee477890b03f625e44e080190d3f265c23889dd1249176e321842b1e9e176a214c6430dd6082a0e7cf85039e1bac37789c102420e9c540801912f2265c23884290d9e2492214c8c1124a23bc11a869f14c5073e49286430b82048421485731fb2270411a86bb1182073c47783c515021d741478979106e13cc6c98785132e28fc5518d4d13111aee21485731fb2270411a8cd303b6242c2e089bb03721aec62f8e3a8d77170409084290ae63f644e08cd3148e318c36746a18b26165c1a783008ccf3f6c308c84b043113fe024804509fd175e21688bd085a190c2bc8b89124a190c2bc8b89046a07744d181a309021ecc5a7448195da119440f838519750d1e09082bd090204844608347018a15e446085d711e62434429876f1265175e32c81208947128c4608a208947230416444818cb23eaa1a3c6591269097612e801885ef0e2c09082f7118213f47e942f78242288450282c98af21dba161c6591261064e22589288243064c03e82c312ce15e480781208587064c03e82c30ad60b2409042c3858620dc49289bb1216159415e81930c8220e43068781043626b432d865d131224f43da8b6313461bac5838413004e027c45688ef044631cc4bc849d03d50b260c986110fa625e20c9c19313120b2432d89ad0ad60af458242c98592064c4c4892513820b0c41b82350eba23bc32f8fa685930d1c49282c3106e1e041648967138208d448581ef19710b264dd89b5058627042ce88390c1a086c48582f71375064e1a389b5137627042ce82c31072183410d82c90326259c48582f78aca0bda0c9c925070627044dd890b10a6064c4d642c9868e26d44dd89c10b3a249416188370902265c16489670da21b3a164c481132e25e449283a3057a190c01382c911dd12064bc8413124a1e0400c8c630946027c1158643004e3e021a3c9b5137627042ce82c31072183410d848112ce0d1c2b2890a8903249420389791346270437986fb089623ba1a3c9bb159e268a17bcae11375048609082f685870b0c4bc84810bae1bac0c0849d083e19143388667204a0b9431e8c87075a14d415086b3021e0d1c69d4667858625e4240841f0bae1bac2edc05b1645175e4da89bb13823bac4924481843626ec16182f7138226d42ce890b0902259c2b28d991249120616182f712f2101e379818085ef25e417b8407135a3bb4240851b998619142bc829f14b603046f74481935a1974514893c880f0bdc4d689a312f219144dd821b11de242c32d89890706101c259897885ef25e42b5807d0436242c17b832911de007424082b1160912064d1864513760e0c41a840792ce15945b183c7873a206a17bcfe105ee0e0c52d840d0c8a08147f8801f080e40641e380b5094e0ec21e3c2a1140613ec09a851a85ef2c143d383c704090b0e4da85d70cce120435d8121858604841c589a30c52242c4d189bb15aa) (ReplayFast.packedGroup 6 0x22446581a311861564027805500a20b4c1528b19033b197444f405180a201543de874d0e061fe40b48517113e12d4611416780a6229c01a8037004600e4010802500760b0404488cb0346230c2ac804f00a2224c1ff865b115e10340ce80cd0f7a020c6ae40538112232c0fe88cf0dba19ec02c816703be22dc01a8037004600e4010802500760b040d188c30ab21904029805100aa093c2e2821b106612d415988ab08ce14542cd8c0d13e61652159c089119607f446786dd0301093e04488cb03fa233c36e816703be22dc01a8037004600e4010802500760b040d188c30ab2345440d870900aa060454d88ab15e622ba0fec035006e008c01c8021004a00ec32a82c083bf022412e88ca833b0b5438f8f2882d300d401b802300720084012803b0582014c02781df02d1022644d823503de07f201dc03b009e01541278089114e006c463856b0566230c10d856507ee06740ed86770a9a0f6c1528eb91a290fde02980550ed21012159c01b118e0acc0f7889a8567226c0d188cb046a07f64f28f4c8113285c127803b05660fdc0fe82811156230c457805300a2015403f821b0d72019c0b388b708ce12dc1ee85110fee1fe41d1860d071e0a3c04483c483fb0fdc46182b3115e00ec029805500ba166c6c081fd118e086c36687a7199632ec0ed863d0c36205444d87810ee6195c46786dd0d8e163c46541fd80ba166c1fb88c300a601542b181fd0ed2205430f41fd83fa06721fec6cd1996188402e43f7856622bc32b876b119d093e3218280845f08bc12743eb999617d427a403b87d6232c44d803b00a6014411a81ef00360a1c463879d0f361e040c1878b1146227c345854908a215343088b911a890c7e2f18ba90b2a0c7c60f8c3887d700ec0fb82818036231a0fbc6471ce219f40d186dd09461bfc03f8b6a807700ec2b688a70ad6231c2a9889b03ee0fdc45388c707b60fac1fe8281115e22dc1e884e11cba15421fbc8c70c162ce201dc56d114e15ac2a9889b054a231c0fb86290076192c1fb88aa8c530a9446381f70c5200ec140863e8077013c02a803b05a50a061fb83eb050222aa314c8c70d061934467460b904e297c0ce44d98cae220214dc29b0065115e0c18bf91d7e0cda227c56905b510a6446886b13a10bde1b78040830b0164516822b0d32060c420833703ee2b4a0c1c07705ee01dc0438183145a08ac34880670d321a142138343066d060e03b8a2d010e016403381850aea060c4ce8cd71321060e0c18a2d0456190c03b80870d32019c02c8b150b362f1c40c86830c7e10a40ed833688534084114c8b103a506163218a990309060e3218a99030606167b28676830701dc54c8a2d045615d42b5808706be2c5434c80670b36060c5128bc710321a0c0c28aeb0385061634c88190d221a142328063075e0a84350418380ee15ac1af8691010e019c516822b0aea1a64342838b162a0c6432184290eee2a6410486751e5e076c466809b0ee2070c1148bc704761c8438087750e66060a08dc6450cee0ec40ed882e80ef28b4531877704a2046c07a89d5063206142148a990456071c00480610e3a1cc422781c103de07c403b87170cae2e7457583431b3623ea227ca2d13aa298c18c877704a2046c07a8185085208ac54c81c700121c743988061071601dc0f88a0888532a6444b81ef14110e9e5328d1086e30164441435f80b2021c26c42f780b2021a146c35f0972143a100c4bd15f5069634586ad13d21ac208ac6471c3103ee380871d0ea200141448b1e80ff02642bc8643010e06941a1807f01f605bc064801917de0374345809f0a6204540dec655123504566388655040103ee04c807f034a282c00c811517de06f44748973015603ea0dec2f706e20a340de896e86e306f44c642f7837a2692146c4710e1620dc3c081bd09e6239208ac92311e2247c48989171726247448d8b85175e066a03fc1a50132021c03f83430cae1d6c5f38987122a260464988de80ff069404c85790c860bdc00c8c630d1200a43828245078a01fc2cb829d0a9a2ea40198457089e0b642fc8115051a056459f42f78132021c17b809f031e23d4128865717ce24544bd88fb08e20bca17bc6430fb104861b8829d05e102662bc8643010e04841d38681094610a417b80988bb7195448042f791820af417b892b0cba0df6505896e8133097400e837d1f86097400e837d1f7a02642ebc3a30a13195481d40998fee1954472898d07ea0262214c08702420974284842909022f9c23385238cae25ea284c8c1174d128e2da9026885327d421484818cae25f2214c65717ce400c48a43a7813e069400e825d010e195432b8ea906fa2fcc298425d8af2403a0d2c4a3010d04860438bf10032318c551809f04a2195c5d388c11565037629f829d0d41021e48584811376021c2bc8643024203740dc867d074e14fc14e81a509ea249470b81ef013e409c1118e3b0032317c0688aa30851037604385790c86120409083a70a7e0a740d284f51216270406e892504ba23bc0fa8c71013e318c34586a084bb048427a89c11182097436743a7834a021c240812109ea25e432189a30b360e9c2da802904fa27044778895106e0e8c3f8892489eb15e420385b51569120649281a31382021c15e81a5046a120406e8a63106e1d7447785d71f4d12060d189c109ea)) (q (ReplayFast.packedGroup 6 0x5f42284705884618f47f2470391c212dc4714269925a261c47d89811ac209a2380c04104c6326c5d846ff80561eba139cdc504e51bf614f8d548df32dc40318f250199057e5c9815e8b5b195c48a42739d2e09ca130c261101616b2374cacf15c223da2c7c29f155a15e46aa858f075d1aae24e841f0dd61f4c36a86ab20451b460d1825d1986146c00e46cf80ce0d5436e81a30c52231437446c38a8e24da35dc15102960f9a21cc36708711a861c18cea8cdf18346b745f7961235ba2ccc5f70b3119b61fe8b048c9b2afc4c1462b8bc236aa314c4e9008237c436b46219ea6145a30fc09f04a232c45964615894e0eba305c99f096a12ec3dd8add132517861c18b048bbb3f1c63c8c7b06f116ae53c807a8b4b255c2b289828b2b255c2af897e8b1f030400e456392b623fc2b2899c8a2b23c44888565123d14465c48d2487d72ad453283eb1b0113d6150807b076913c614f8cec89b3086c78e89b0867b192c1c2873a851716942d181a081e7267c4c286c3096e01644c940dd8192037201dc779145a1a1438586950d32110c22085a90b4e03cc145833d005600ea265c65b13190b5616a81a088530acc0d04021804210a207dc0210b550036006802101f5047e010800d023d11e600680210cdd1146010800d1c211016010800d0bc10aa601082a881df003401080ee87ef0034010847887cf00340108cac87bf00343d443bb801a00846e04371801a00842ee423f804208fa1a6c00d00422fa217dc00d004231920f6c00d03d90b8e00686fc800b003400242d5801a1be2168c00d0042273a160c00d00421ca2159c021001a1c9201ec00d004200f2140c0210e01098601087208057008401541eb80421c720efc0210e3506860108718833b00844524177801a0084522416b8b8a1afa0b4c71119c105962f98ea282c318cc0d081ba81630504783401382ca05ac480401192d612dc4b6400f89ba1384020400d83d6003c00981691102003438380b1110a004443f83dd02ed00460588885001a1c1c0ef8887002221f42b981691102003c009819d11220164441816107760fa432f8873065221e2058c1691102019c130400d82d22204006865f10f10036008887d001a02c406cc0670b8201fa058c88510ee003443f873f002221f40078a53118221ca006c73f03be221c008887d0ae605a4440800d001e0ca443a887310ee02c444283e9085502c6008887d03be221c3d381db0c8a1df441880d9111e08d453184650ee500460b4888104c2004415e81691102003c009805900ce220c442816107ca0eec3ed874d17da159443a4011802219140b4888103be221c006800f0026222c62c888507ca067444880590dc62fd444187a503b6058443983bb0fba1d240a980b0833b05a426c41778776195c0b081768023067443981691102077c44382bf0022222c37182618cae2242008c1df110e067443981690c8615ac008888500ce06645d3401182d221dc440887f07be004443a417786e22242008c2bd002200340dc81ef0aca05dc5138bec833b06740fd8874833b05a4440887f07be21dc006800f02eb01cc73580ae82d3077c443856b02d205d40b7887d0f6a21d443b819d0cda098444286ef0dd622b4445888f0aca15242e28e5d1b321674444426182ea21dc0ef8887171a21cc43a856b02de21f4006800f07fe10ac3a08745145a227444581a3111e298c0c1846b013e1b14441419d82ea21dc0ef8887171a21cc43a856b02de21f4007805b1852104c43f888514a61d1444e86fb1116068c447417582d2076c0ef88870ad60044006819d111e068c715888b10ea22141308a0b00b621f41ed856517da289c0ba4261833a223c43c86dd04c1067643c8261033a21dc0b481db16a1098632c889082d321dc0ef88870ad6296c0b4888318c60e1c6698413110a190c651887310fe01cc382887500fa07d4447847b07a905a60ef888719a6104c44286430ad6328c4398a5b10fe0f6c006800f02d21f543a4887700e602bc0fa887483bf07ac0ef865b11022a6c43e865d10f221d42af86551122019c442864318b621cc1ff805911060034007801310ee10ac3a08745146e1d346a782d110fe0a3c372424f89e23c520fec4dd1841077e0ef81eb803622320efc011001a21d443b86551122016436e80670dc6220c4478885111611ac2ac81ef069a298a0cec05900ce220c235888482d3353c43b4167804211ac5df86990882110c0c4830d01e616aa0b0c4cb096e021c0338884826b191c73840cb8c9238b2044c96908ce25f202ac68b04d60862029cbe11231013e4c881a3132500ee3e082fa807335a41f3403780960982010c021112d00d62ff8e78804b1a1c373861503f217c417140238cfa0492010c281006a00dc01180390042009401d82c10112232c0d188c30ab2014c453804f1156006445981fd119e019c45b83f108ce196c1538f2d115e224c3fb84fd0ed2227c0b4889a809f0224465804f116e1bac01d841f0346019c467849d00a6190432b88af004e07ac79780930199013e44d804f112607d40b3404f8a02014c00f88a7006a00dc01180390042009401d82c10112232c320804f07ca22bc0ce80518706109c61180cb026a0582027c035006e008c01c8021004a00ec160804f0cb622ba027c053114e00d401b802300720084012803b0582) (q (ReplayFast.packedGroup 6 0x130425b808700b20bb2096c4b513021a2c5a589f50dae1b4c13585fb0c51039e09689f5096a039c36289f4825b15d409642ff802e10c4059c4bf016504b629385a9013e0164176846b096e154c25a864d0af2255c1b3812d087a16744c0871f05fd10f6677869a85ff027c35c855311f6346c38d82ff087a26022d4c05905da12dc25a85990d0e25fc51c865d125916663438b2881cf15ac073452792fa15ac32d899889a7197409340438ae6010a261cb350d3912fe39c82c0895f0bb400d8992890715bc2f1862e88ff1714723821a873319141c1840d1bb61f0c257412d8b8a04b410d433787063e3a176c11f122d0b3e29f82f1059e28bc2e142cf8a7e0bc417685b7198106fe67985188193190c59285e901923c642cc85f52035055e3418a90823f047c497833702ae021c36e8995046a3ecc08f892f03ba0cdc0ab80870dba265411a86e31322019c4c5869906a22754342859b150223f44ac81b91dfe1e7440a8b1704fe35bc7c5809e823f055c043806713160cdc36e8995023e25ec0c288e1037e1bec4b541bf82ae021c033818511c20cdc371899113161b744ca8643070623f400e8fad19861e841ce8958830b190c460801f00a213f208fc11f12d60b3c14f81bf0ad6061419488e0830b0cdc0ab80870dc6264403386430ad6178431f818511f90b3e08f896b066e055c04386e31322019c4c586dd132a190c0df856b1a2e0ca42cd88e113aa20f43888fad11f906fe08f896b07720cdc0ab80870dc619844c681bf11c20e641678959166e15e45568e390df90b3e19b8157010e1b8c4c88557059d0e662e2821b0d0603242c942cf866e055c04386e31322019c167898a837f263419b8157010e1b8c4c8806713161b744ca88c111fa2564429898f0d06032438e809f0306164c40985c51add047e1dc833702ae021c36e89950dc62644033898b10c211ec1ee8a63106e20e441d83a30c1a1c2437d84d308fa130c47080631182080c4ac8367090606fc28c84bf028a0eec65e8669073226342ab88bb159a16a408f439991822c120abc3370c86013c4ca81570a4e26442ba86ef131611fc48b85d3051e19644978329171a25ac1cc897a8a4f013c19b86b90c1e1bcc23f81570c8615ac0cc8ada82af055c23f42a98dde01fc2bc8423053e1bf417885271bb5055e19b86b9009e0aa4377899102ae25ac4ca88fd11c201fc4ac889d0f0613cc48b4157866e0aa43778991009e265435c8643083e334c399805d040a055c39486670b3a263a399c59b0e530aa420f856b11fa0cdc3778991037223840fd801d009e265448b823513aa20dc41c883d0f0218343888cc7013e1ca42f0829f0ee6149c17847298ad6264432185df164a25644c7821b0aca3af2154c04f0d720cdc37982a908fe2b6c392c6430aea0ff42f0863f0e321a3c58290190e4332ac4258c908e3b190c2fbc0c90ccd0aa602788e113160aa44ca452382a62caa027c3370dd6262c330804f0d72190c48b852311fa17dc3658959031a35bc40e8711198e029c04f46cb83461b4403f45f78346198402786430436173c33e898d0ad6128a265c659010d0cde0d980870cb206cc04385230c8624bc62d88e103660cdc4ca81a30e3a021c48b80a1099626342b580a71c5630a404f8db1131631244b544cb83660f0e32a8086866f24bc0d98087066e0f0c001805b08ff19544c643c3836625ec1b0c657010d0cde0d980870c8615d45f188e1122e0cdc4c58c610a450cde2ba81b3010e1bec4b58c290a4506ce033898b0786068c2ba8995099623840d9897b18520aa64b586fb122d06ce1e181a3132a0aa42fb822500ce262c26588e102a6190c2ba867303b62e241ed8729131e198443088fd122e1bec19b896b0e821e6c3fa8b370fbe1e446228431114201bc0d982b303420a2c23f836119ed17de35c809f17023bcc46c86d28997019c1e181a3132a190c2ba8b8917c6109c47e8917125e1a1431b43c387861c84365805a8787238403383c3132223f40c2891687871ca410d89910552019c4c586d704920f0c39088e109962a6c4ac88fd0bee2e82265c97b0786132a390c98d0c8619744978c5b124d0f0e02d83c30d97106c15f43c385521b5c55488b1125e2ca404f805b0492019c4c588e10cbe25ec206896b1892245a154c7330e4a24bc154805b0d962ff41e187208e671c9415482ab0ad60b6c45482bf04091c96154856b117e0b6c033864317c623f448b88e10cca26440c288a909db13b40ec418593161ae433d8b81132a06143cd8fac855312d4394806713161ae4321866110c22634392867b17022654112873711fa1ccc2ba8b8917c60f6c48b834305511cce4ca898f0e662642392c77f131a12d4394898f11fa1c9404f803f1322087c4ca873390a6245a01fc267007e3902392c8fd00ce262c321866110c21c940d18575171226545f183db122e0d0c11282a988ae238437d87410f361fd40a9896b188a10c43c88ca70a2e2cdc154835b05a11c9647e872900ce262c321899104361c9454d8c5b12b223841b38d6f02a60ffc5e147298d061c7c4c6872911a2249a38dc68314720b7c38d47298efe1c7e341856b0e3e1d1a392c92713191c8632f897a8e3f0b6c6d9471d830201fa38dc8c90da609cc36b47198ad2349a2dfc5bf0d6502ce0a981fb08563944059470782fe) (ReplayFast.packedGroup 6 0x16407580c91b022ad2075c4230b1d02b61c185de80bb01744d580ad1765039e1028b10815b190c11c80e700ce268402c82ed118223b40758295137209f458881db1c7224244918cc312ee0fd46a780730faa1d24388827b015909f607388c100ba08e464c80671342039c46088ed00b209f214ac64301ce23044768067134201643718c51151a09f634289770a7a299c491418b885a21c202ec0e704fa08e4139805d031509ce2fa854880bb039c13986e300ce017213ec0e71416019c476898700b2248c13e82730dc6039c2f384b30a9509f607380671342016431d86451fe21a144bb853d15ea261a139c0e700ce268402c86cd14161a144bb853d130e09cc27388ec84e7112c07342398af2039e07385750472261c0738e0902931b8c64481488477005c215423981ce190c371896500b2019c11c8c290ce219cc342897707b6106c47680eb1212076c00b8c1500e6248a11cc57501cf039c11c42378c0230a402585451c6d039e07389ab1aca039c4d58067030a2eca073c237121225940338c6b134226e402c868512ee0fc411d851902a20bb4100828d0aca21b41d289231366086c1f3881507461e041c8838f11320a5414880e6847725942b287f70ff20e8c306838f0f9e0a3c321859b1a2d08e64dc890912ca019c4d0805911da03ac11c82370d0a14da11cc1fb00ce26844b283ff1372159463580591356150c32d84650d0a261c37c8ddb0e8a0a3c75942378ad62c14491856b0c86019c206838303d20a94590809f044608dc8068036846f24244b289b90aca268447683ff0acd062e2258a0b0c86016468283890d8218fa02ec05d053e2ab46618423003a030419783ae81ef03dc72b88f081ef115c40986e91f4903be3218b20816716f4165401181660bb407b846b10c61a446b084c9099a29d4322847708ea004441b879d058e00a44fa86e301de06e4029823503de0d4411d89d504fe06842cd82b304a609340938667013d03de008883714c6014a008c0f7016627d400883a50cb610f207bc011058e00a405989f50dc603bc0dc869112fa358407b85c50bea0ba4029823503de298c41c883d0c1a1c4430e8507050d03de34880b31ac200444fa868300521b8c07782c7096a1b6c12482f300a5004601480b313ea1b8c00880ef8c9a2672008c3ed005202cc4fa86e304361e0416382ed0b3a00442328a7508d6014c11a81ef1b321dcc2b1401187da167416381b9005202cc4fa86e304361c2c41c860d0c363af4008850700a606e40f7850280230b1c2b2859d0e1620e4306819b087a06e419c883d0e2220c43ac86430f020e8c05982ed005227d4371886312fa158c2668011013603446718053024e076c11a82f310ce0a1c129889901ee03bc2288444802302cc176897d099a0b1c2ce870b107218340cd8c0f03720ce441e87110c8600a44fa86e30d22007438181fb04720044096c29f08460b3a008c97d10c600441f1831106d21f143e382b303be08dc0bd818a81cf01b403a82d481670c8c02c80290d221bcc05983ed1f12135a059c059010e02cc32a879481670b1c02c80870d8a027c12880290d221bcc2b7805304fa060c0f783290f36195c4be8c8d11bd00a625a812d01660fb416f89f50052027c2488c62805302cc1f6812d096a0b7c043825113ea014c0c1879b058e07bc3898d89035200a424140b3825a039c059812704e60f5432e854908790f564fa85eb0cc509ce0598059010e04b4073827d0caa19143ca86730f4a0812059c0e707aa1914338842300a602cc58284d68167039c25a89f505f63b1c04f82ed07aa191433883db0fd60d0c0e582c70cc2060c0008741016625f426684c903822d3c3be8781087611dc51888370422285412682b3051502ce21183db04d612f425c82731902255c126801701650f5607384b504fa27d41768a7505f63b2441b83a30f02190c5f18e3d04d62f846b3896885f71a1c51c427d858e01646318087013e3b1c128865717ce217c4be89151d3a1c5c26384c5030607bc1ea887b0eae20dc3cd86b701ee01b4282817f07460bea139c26b17fe237a096c2c7025a09f421e805904e61a44243885300a510f64cc826b12fd0b1e47f826b11f504b621e809f044a04b407380870c8619cc0ed8a15107a195c389871112fa0afc30f8ce084fb10f404f812d01ce09cc02c827d0c720afc50a88370f0219cc176857f04361a4412f8c1d096e38f438284be84fb016417682730afe086c21e809f025a12d436b8aa91162049c50a82c7107210fc403858684e712d41f6827304fa2f5c4fa427d84e609f41f6427387da09cc4fa8453003109ce1f6827304d612d438d8d1a84e710f425a8481010e1a0c36b86d30e8e17f413984d3133109f6321802904fa345a21ec12d01ce12d421e8c63098212441f644c1887a01640438c630c8a19c433981db0f121724260826b1902054c48a88fb0372140a260c43d00b2021c3c485c918c619143388423097f246447f85631b3110f625a89f50b321a1c51c866287db266c1358980825b039c2cd812d133a16744cd86430a7e09f613e80590d12114c2cb807f1a7909f625a83ec825b166c07384b50c9a16741358981025a190c339853f03b609f41f6c9f50d061b4c2cb85fb1b7d09f604f86430d2201643448453010e165c05d8e9d1a7a09f41f688de84d7))))) (q (q (q (ReplayFast.packedGroup 6 0xe8c1c5809f12863b1c176893f0076304c05d88d510a60ef2055c6430772072c001805905da028c3718fdf0aea2a343398c5b07b6076c01f809f00770e2c49f851f1d8e11ec7648837107620f43a187090e2200ec10084b905fe31c446a403b88f600ec6348b2a807f1b8c01f82fa807711ec5a84003814611ec1c580870156195400180190e2a263448d84bb14ce06144724003814611ec04380ab071600ec5c68343000612ec1768c63013e3b247638c7102d220f2001c0ab00762e34001856f014611ec0438643071632ac387816f008a024c7dd8dfb02c60a3c1c787cb07461d6441b86991d920884631826505da33a422141638ade174c31a81d90b8a363a01dc0030ade028c23d80870156190c32b838b002224545318a67106e237c1d180d117c6174c5b98ae88007190c043800300761c5206ec715010d00ee001838b00fe40ba001c0ab0146021c23d838b000620dc41d83a30e1200ec5c68a0b0952037463188f50722047c58586bd1f2202ac5c6838b141612a4051847b072201cc13d411f922201cc46d40dd81ba021a01dc003106e0e8c0558087071600642848691023d000e0558691000600ec08fc6f318b5000e05580a308f6282c08f80030d222ef208fc38b18c6037c659403b871601fc1c5801905da028c043803b12c2028c043838b00320bb425d847b028e2c2c2eb87f681bb0bb415d81630976353c58589108157028c043838b08f602ac06e82ed01be1964494811f028e086c73f83671eb61594479411f974e021c32c838b014603741768c63013e006423d890d0e2e20dc1d1827d1d05037e00c864301bd037632180a30d2211ec06e8b230ad637ec08f83db1779047e06e88450746210c0558087014611ec0c5811f071d062e2ba847b145a1a542cd860281bb0374591411f87e2281206ec0a30156037408f416780c203c406d411f8ad6028c04384bb0c8602ac23d838b0cb22e9c49483f1071e0a3c29f859b177e20ec3848b0b126e3a0c20d85d300b5037604384bb08f61f2c51b83a30eb21fd441b844108861a5434c80cf0442196442b89291616059c2c08eaf0d7e2b2c04f40ab85922c8a051c38b023e028c03f8919023e028c4ce88ff0156266405d8853133502ee02c85790c861a0c06e40ab817602ac49840bb80b20bb448c811f0af2190c1c5818b032a27ac1f18a7a815723fc02c838b14ea18dc48c40a3823e0e2c05180bb0c86047c051857b052a2c4448c820311c60bb40558190852b047c2bd80a3082e190c5c482c3010d028e32180a313460e2c14a801905da25f408f8f7511c60b8448c40a3823e15ec32180a303160b0a051c2950716006417688e307c6028a14ac11f0af6120453489a2823f0e2c48c811f095227ac163829500310b1e1c58a7b05d9047e08f899d07160b1c165829520150b4e3218fde8597199427e8ee2858f0e2c04384810cb213f44984295823e267414a8665054b17540434295871612a4471891907160a54631836b05d90a5648c88e303e227ac321838b013e38f45ad87850b3628fc61b8d16823f24641c58295054a047c02c8c63010e027c22b879b198e23fa14ac38b00320bb414a900b030a3b8a152c2a513462464321829508e223fc179902f01a606145908fa8852b0a54152c437071624642ea88e309520daa14ac9a300b2262c1c584a911c6028e1b58918807711c4051860f1f720e2c25484370d2212ec32a88e512ba24041b38b0b002e1fdc3fa87b700760b4a11cc20908ce072c1258239052a31241d042958496082446a827b91a6236c30782f3165a01743cf803104e3183410d8d6e8473027c12584670cbe237c4ab88fb076633c45d0418f9c7a23fc76887828237017433d81a3028d013e02e804f00ce021c0758e2b0ad606f2075c5ad010d013e138805d01d6019c0d1814700ce021c5f8804f013e046c320818f047209ec5e78fd907b6094432b8be71302255c1c988de84f715ac389423980ce021c04f822304a238ac2b585310caa23944808c73153a30120c7c11b0c821aac24e841f031e08e2138cb0700b909762c3858905f20bd40be82d484731bac36a863d0c821f4c24e841f0d6614d41d6418f8c7a34aa08dc641204a019c0d18027174d03ae12e805c8143191441a87d7162615cc290405d80ba063c075811b04e209ec05088ed124615d43218c6113420a5411c840d0a2236a4655423980ba270411c8976852b017408d85750c86318413d88ed124626846b5829512ee1a145334295823609c42ba864300ba1034392851084f701744e08b8d04f509f62ba870f08aa2d0213dc6591275046e138827b00ba046c20d8bbc823726e408d827b121223b40758965134201744e0889d0a6e1e7c3428ba118c63a2213dc11b137203ac4b28643004e23b41388909113a1d1447680eb12ca104c2b58909002e334c0ed897707f2248c050820500e622b47ea8ca484e301745f7411b881a017408d86f300b62fba08dc11b0c8603ac013853b0dc9046e32180eb004e0e0c20689b900ba2704614827b115a242449182710a3a13745b88701013e3a241118c050f3a1e0408d427194b6103432180271c6e09c43d882b905420d14532803316be0e9a138c38304e216ac1d3427b8c8603ac01381d481770e1c7f880ba81d70174075819517dd08e66318f69013d03ae02e818e8193) (ReplayFast.packedGroup 6 0x40b436e8b27180e3ee43f58949043624cc1118ff51ad9032648d89010c86269c033899900b226344d5846b14c620e441d860d0e1203244ae8d6f1ad2086c5ac897e8193019c4cc8059131a26ac235891b14c620f43888235134e15e428d87051182032418e40ad80ce26644d5800312de04341ed83e907fe25fc4ae8c0301590436033899902a6269c001896f021a144c28c83b30022303c4ae840d015904363fa8a2d14c6246a07ec9e100f2185206cc577053e10741bb8d788157192c66f40a380ce2ab40c08e390551002e03380870caa043405181cf00ce021c20f86450d22269c48081b901a6027c005833d08ca1c745318171134a20e42ce860d1b32186c2a98fb919ba0d6414f8e3905e1002e03380870146073c4d3890101a6027c08686910156002c38e40d38306292a055c90103de269c11a8171134a16747758d99106e3ee43c087728147000c0338fc3010d010e02084dd1ae9000e32180028077137410a40038076028c0018413117a009c02190450006010c08640a38086000c0338ba68087000c03380a30ad61c4c051857500860bb401d80030a02034c0138343015615d4238803b032220dc1d180d911d2258403983f9072103660c8883d0e2220e430688370f0208d42ba856b0aa611c401d800300ce021c06c8b25025637f42ed82f30372366412c825b1d7a187414385a712be239c1ae814d104503660018067010e027c2798cc711a502ae05180030ad6019c0de80868147010c17684710076000c03380870a021a4405180d318c2405c0ed80ab11e2247c28a81b901b22c9404f8ec91d8e094472d40d9923e000c033808702e2247470a8baf1d7902ae0018c610d22019c80b81db16a9028e00181990086000c0338087068616b417684710006019c043865713ba237a021c38b003215ac01d800300ce1a440218ba718c2009c10290168087000c1c580190ad600ec18a838b003215ac348803b01be3fdc631800300ce021c47a8c190332027c76380430f36018426a9017042a0784718845b1e4228aa030c657122a331c47d40438d2228b40c1900080770e2c06c800280732e2c4694003800600ec6e380030076028c23d803915da24ca01cc65d0076028c23d8f41106e08d43c08aeb0381000e32180390716010c1f180110076000c02c82ed01460734102823517ea018455e4043800602ac1d280428157000c01d803914161994051838b1f76016417688e906d60732021c0030072282c332821b0086016417680a30e7a11ec1b380ab1bd2167441d8af90e12159468088d281570a64473850d1205010e3488003007600e450586650fc2016417680a308f62de450d821b013e32cc57188390c1a08e436140398072282c32180030716010c02c8c82808700440518003007215cc53480c5007609cc02c82ed0d221a1c04f8ec704d20f740304039800600e433280c48073000c02180390c7a14a201cc00300861a1c04f86830146183c01d805905da11ec3488cb304d220ec3848038808715ac00182730ab6000c2ff8601008202ac0978b050146190c021800308f6328c0ed860f04361a44549809f18e2057a055c0030c0217fc020801f01560e2c582841b011e031c5e081188157010c00188a9057d010e321856b0006010c36385488087028c001803b189e010c05580c50b3211ec0b1883b107a1c24388856b0ce23b1c20d8a8700222c2a055c5990bd615bc5d182ac808700ec001804314360afa021c141174613a420d805a8077000c055803b0406010c07e86c90555010e055803b0406000c02185ff0451010e01d820301560aac00180fd1c8602ac01d82031bea028c23d86e302c620ec384803b00061b8c06280a301562e34008847b161609bc124804311ee0bcc48840fd9efe00ee055800301fa00ec0c5c50b009500ee1c58003015603f41dc81cb00b20bb4051816f1c86027c5538fbb007505be2ff8e6502d322c40ec4163874a32ca07ec0a308f6000c07e805905da364c1108d391d9103f641d87090716000c05583e30022016417680a308f61a4463e856b02c603f4534816882c70e2c00180a308f620ec38483e30022016417688310eb211042878335106e0e8c1c78289061609dc307818b00c102ae001816307b602ac008805905da028c23d838b04f20184110827b085e026c0b78b0b0fea1de422180cf13b20fbc115809e84f7028c055801108f60af40b78a6713b109e6001864302c60f6c055805905da0e2c13c842f057a02e40b7803f13b20b146b8809e84f3080c06286e31895018623d8d93106e20c441d83a30eb21c2413c8391071e1104221830f1616018414483de82c702ac008800300b20bb4051847b02c609ec6c9883b0e1205a45858b0f02df05bc32d8fb712b909ee055816300060044051847b04f61fd40c5427b8442016417687790886033c1f78ec683170044051847b02d22c2c11a8b0f1222230446a416f9efa237a0b4cb0f0e4d058e169800280770d0c01d40ab830a0d0c055800301460e2c0b183f50952235439388e511a602ec42988e682c7028c0558643000611ec3488163003a05a42bc841701760b3c147838f074620dc7e541698156190c001805905da0e2c16687b5164a30941b58bdb11b5058e05180ab0772072c001805908f63b2441b83a30576028c23d800300b23b2441e8711106e)) (q (ReplayFast.packedGroup 6 0xc5f341798d0a095c48941718dba0bea0b1c5f50459029e053815f8d0204b66318c82814f1a0463180a7094615e401840a7814e40e409640a78d961ed4053414d91f225cc4b689550a8623720a0c6410dba0694096c68103461b7410f4127813e253a092c087137d048617c82f505a9047635d8518811708cc5638d2d011502ae20580aa81bf2db422780de81fb0ad427c40e78b8a279a06fc6df104903061bb84111ae902fe12a82d0817b1a043708125089a087c36b86011c3d02d63738aee815315b405a85df084a108c05e8207015102f62b680b50f9203042ef40b5853e15b405a80bd017e037c1d783eb01cd037e05e83830183108c2b040bf817a0e0c1fe8560817b0e0c05e83fd0ed62d8205ec0a9016a02f400e80bf0846081a05fc64b053e15b430a83af14ca0b3a05ec0b5053e15b46828383156a0ca421283af1b0217d45b040b58ada34145cb8ab5073602f405a80bf00f23b046ac88b10b7102fe2b68ab5053e34141cd80bd016a02a40318b97070618f400e807b19360bc4087821d0fda02fc1728206817f076c2cd8a830bea081c043805d013e2d6c2d640bd853e213431180791af102d61cd829f0ada0e0c55a80b501fa05342b040b58736018c2b6864b053e0e1455a80b5059e00740608ce300f2356406f40b58ada2ad40738067155a02f410280c1017e02d45808d5881cf0e0c2b040bd8736192c14f856d1a0a2e5c1c18385156a18245418b5309fe01ec09080bd0935037e4e38d33003626dc4c9899f136224841e589cd038902a62b681e48133195c47d4095827e3d7a01ec03d015100be6ec86ce802b00bc4998141005e026400a8095040a2ab204cc92b002a235c001804f12620fd449d81a3126e00bc00c8f1f126623cc2a189290af202643fe8417024e057a017c56b023a24dc479801511ae039c49480170fc2037c017890d040a296c33b892b07b6104c0398765113a1d1208ec0df002a068c2b7893b0006075449540e781be00bc00a857301cd037e08e8127025a183c5d3805902be037c495415f9262005446b8f1f14ce24320a6c2050f4d04b649b81a30ade24ec001866d125504762b58015009e000c495841f005e2dfa06fc56b01be24ec0fb821b126e005400e82b1002a235c498815311e600bc494854707fe0d9c44e881b0ff20e7428b8383024d037e4988015126e0074479802f11ae1a44001892b0ad604b449485370a9211ac2e282ed0a8e0e141e3402f8cc21914017800312550056486814d002a19ac06f8427155a15d466989330192047436e8b22823b24dc494893106ce2bac479885712761bcc11a8059125e11ac5318839107a183438886c3036a1db4717811d0b4e05440ef401581be109c32280150ced05360c980df084e1914338814d127615ac499865b164624b433d84a71bb614d43c9414d857a053449880df084e243447986450ce2057c4998575126e214c49a81630cb6034c4968337013d058e2ba893711e624f41af81b308d6298c17988390492183423f86c282bf037c21386451439053606f8427121a1914338856b0191037e06f86611256000c017893b029a1b7449e8b230ad6328c0c6414d81be24ac0018661005e19d4155841b0ca5050632d892c81bf24ac001893b034624dc02789310cc200bc42b81db121a23cc0dc80df125e3c7c0a086dd0896082c494821b02be15941f886c30ad6205440d893307461da43848c77071e08041468291033a05ca0a0c92b01be000c027893b034624f45da8163013224a206fc92b000624ec00c832300fa0e1c7f880de802b19140c0893b002a05c4232890d070a076c638809f0d1a2a2a00ac181084e19140a080151d2605e40a68347093e35620bcc90d028200540648645004e2c1200ac8f3121a060449d8141126e06e449782350c8a109c33881db12621bcc2358699106e20e43b487810c1a06646618773002a0fac499855902f1066647989370372191449485470aca2b3410d859b0bdd060632284d1084e1ff449e8141030216d44f08d8100f22dc40c6c6571259060621387fd028224dc338814d0302063458286628303109c33890150d462a2a0b8c427070a12547264163927a0af4348804f0716058c1b18f1e82c70e2c15e81a3126e1a44027893116161fe430686c30436173c5b5893282bf23cc0d189370d22013c49886410ce2109c20d892b125a0c8c4978f1f13f604d410d414d956a01fa0a0c1a31276000c4958427125e1914352867103b61bbc4868ca1126104be32484a716ed04ae32881f9075504763098479021b09fc08e82868193002c02740ad8bfa012a009c9a700ce266402c898d10ca190c056896f0006119c4d586dd0416086c06488e5205a24047dc895d037235bc1f889fb102a206c4bf83a30ed21c240c28391071e08041468933123601b414881dd05c60b4400981728193000c02c80670c8626ac36e820b043626344cc8467134e032454d812b12b90326033899900b22634233843d14ce246a056c9a700ce266406488e5015a1b74603818104362574086812b87661fe43068d6f1201043603389990dba06044ae83ff06ce190c33d8b271292301c0a98059131a2194232846908da1e4c358859b065a10f44bf86cf123618840428333077502b6033899900b226344d5846b0159032606489011236190c4d380671332) (q (ReplayFast.packedGroup 6 0x14447f809b1772256c0668cd512da000c02e81a3133a22743c18e3c819b002c0bc80c98192033452d8051013615ac5dc807e819b032406687a7205d0336064864500a2026c55680288193002c028809b12da000c02e86410dba19cc33a8c75001623fc4b6800300ba068c4ce86dd0c8219d402881fb082e03244cc865d00ce0052064c96d0006017436e82aa8147267401d809f1336086c72c402f8dba00ba028c00b11c6034c00a8051083603247714051819a014436e86410016238c0518999189e40ba069c051019a1b74005864111c6080c62d80a305562662066c00b054a238a064c0510ad61ff426540a796f23812028c00b11c60174001896d084e029c028879b133203245a28014819323fc001896d084e191401d809f162e26742b78b890995014600588e300ba000c4b686450a823b8c10180c9003e01447b940c98016338c47140a7801600ec04f84571231028e0058f72805f082c01740298016402c02c84af001600ec04f8029087a25fc4ae891b11ca0f940a980a3134e068c02e846b1909028e307801280530164005803b013e196c47d891512ae237c2ca822307fe054c01489831e1e06e41538c130cf61b74232879f0e1a1ab2014c059001600ec04f81a30dc601746b08029190901fe1a180cd010600c432e8015004e002c033803b013e2674482872712c2247c053874108ae046c5484077801606141a1406780b212bc018801f0016019c322805100ee1b7402e807f11e2246448888d508d60a9a033c0590062009c7dc800b007613f40a68643095219ec36e88d1043602642cd818f16fa2c240334099801600ec79f407f8076027c02e8225004e3ee40c1879b02ae00ec04f800b043603dc2ce8c2680ef191400f800b00a2033401d809f004e3ee452b8a9103a21a0c33d847f00ba089407b8b930b3a060c3cd8c2680cf01642578031004e002c27e814d0cf61b74468821b00ce23c448888d51226119c2a1406780b212bc01d809f04462dbc753824908ce31746c18073023e026440488d28063009c00f89a700ce00c448d800b1202266401d809f044607bc6098ea516862392018c00b004e269c4cc8fb90076027c3cd879f0c1a35b410d891b08ae00c402e4067804e198403f80130249009e01d81a300ba000c013896f081a0b4c0438eb51646002c01d809f030a246c027c82908ae1e6a013c1a300ba009c20682d30785009e00183b9001600ec04f896d11f200644aa8bc50abe298441b883b107a1d0c3db87090e22197400a84fd11ba12a40fd8017152a04a417f400b8076027c0338087009e000c00588f91226032403b879b198e25cc01388dd0c863c5a013c04f0006002c01d809f11f2244c033808700ee1e6c66389730192026c5f3856f0b821bbc20983c90cf208144568caa8017073c03380870cae002c0338087028e009c03f841f0c8a013c3488067007623ec478838301460324456856b2032010431f85490bf21a3a013c03b013e013c0338087001619140698911122a009c53688d481471914244802709aa27b2005c04f0152002c0518dc682e31034169402f807619ec36e802e81df1a0c2f24097884615e437e403b812e00ec0778662829b12a402e8685000605344b740ef81de025c0d1803b002a197400984ca82bf19744b740ef80ba03bc04b800312de00ec32e801481df0e0c04b803b01de2c8a0a0cb951fa9025e01d8015012e1a1c26540978ad6025c05485e1151504fe2b580a9160904ee3fa80998a1e1f342894097812e0264001805d0c8240e40af412d8996005204cc03b002a132c04c805d007640e436e80fd857e1cba04cc8f9122608d401d801503c61a4463186610cb204940338685169d025e043803b00ff196400a403f922235bc478403b80761a341ab807e8077025c01d8687007e099c033807f094e026407e8bd307de04ec6dd4099940e2f6204bc03b04ce026430c803b04ce03f40ec803b01321a1c01f826700fe343c101890f025a2dc404b412d9a9204fc72140fd80761a1c133807f0c8a0764416863e8133099c033807f0dba323c0b88141046e17fc276403b80760174340807f13de0e0c06e80a90ad618aa01dc0990d2201fc32285f70d2200ec0438099095e01fc07e84071f723ef41e189a7134a274c4ae40fd8d2200ec04c807f025a03f40bcc3c3133104b62ba829f155a108c71c86fd189a0dcc1cc40fd810e12bc25d846b00fe15d419480990caa23944ae891b046a0ffc29140a787fe08ea04cc03b00fe02a42b585e11f1e0264582856b014e324465540998d22021c379821b1852026424340a78ade099413180fd008100ee053807f015215ac01d8b048133026409686570b4904b604c812d0b3a195c4c0412d9b3216b201dc07f083e15ac05485e106521914456803b0e020e9a053c087001606f203fc64318c601fc3458c8300fe1a2c053805d000604b448980c9171a282c13a863e825b029c02e800311f2318c0bc407f814e017403f81810d0e04b20c0c00300ce25b44b888f918c612bc42c8973043616741e588390c1a35bc0cd837d12a901fe053805d000623e4631808703020634209819900fe064a0ccc003141e002c4894193800625544b88973080216742b28d9912250636043805d00061a14725865512de282c001896d09fa12a446e81530fde2caa0c0c0a700ba) (ReplayFast.packedGroup 6 0x2c48d805b00521bcc01380d28053000400a86dd0995009e2b588f100020e8420683832032050402d8007123e002c00a80510076027c02e86f308d600dc4f88045154a069c5c9401995360004008801900b212bc003800b0dba146c01c401980220164257800301ee0172001c001002a00ec04f824b000e0144001846b12e6244c17988f8802304b4000c0010022000c02e80190d960064008800300ba03dc0004019804e0004330803100ee006432a806702490066008838b00a2000427e8fbb004e01dc00c84af08ce001c01d8029013d009e0008b8d068600441c58a0b00a23eec001805d000e00ec04f856b03ce12bc233802700531c9c48f8d9d00e63172013c05108ce001c001805d07162dac10d8027122223c429b88d4804f014423383430076027c1c58fbb04462aec62e881500e6047c6b788d280230004028803b013e00440148027122625bc1118b8d1416237475388f912aa40ac3ce40278002009c027818b02de38dc5018bd10db20ad40498e55045219ac7a8404f804e0044009c0070025009e00880010016009c0c28007001600746618030804f002c000840d000e2ef40008007171a007405083830c8a0144268903f0436009c0288087095e12ec043800700a200ec04f861f007f302452040298022001c4d38973028e0004003803b00b2062c0b78e37140620cc15a809300ba010412f8df480230f0c00882bd0a82000403b800700ce031403f89728023001c2a086610caa049401486430016004466284b28023001c2a086610caa049401480b90002105c00840298002001c4b0807700cd004647c8559002215e43fe4011800e00ec05d82e6800300a40008c35000e004406282030052000400c803f00a2002c01d809f00060174320871300261b7433d82230cb619cc5cf80990aa6255c2cd8367041623ec1aa8617037207bc1248ddf1039004600087130052000401f8c350076027c00c800b07c60d0c257805108ce014c003865b0025000601f8029000e002c330800100c225cc027842f17ca0494008805a809f0144014806112d209ac000800700163c0c5b9803f00fa013c15f407d80522f9c030c001000e000c02e807d018a0214043800700a200ec04f865700c223ec4ab879f0ad607dc13840858006017436e82be80fb0004014800b085e000c02e8bc9001600ec04f80870cae3aa2000c643005215cc00084af00b2021c5f2800300ba07dc03e4001886e15cc01d809f007e00a400380510016198406883e3000211942338685011211b44b9885d17be23741118153010a195c09286dd0cf6058c35688f91d4e086c4b8859b03721e743108c9d0f0222640f640018052002c06883e3086e00fc00380510076027c000897317be237411181530a2632543ff400181a200a400583e30076027c2b9803f06860004029c8df00e6088c62e40018076002c1f18051000e0cfc064805d00a209ac01d809f0cc20d0c00080070446299c6e888d303722aec3ce87e50fee187c5b78c4508862bcc092824d041a058c0f688e70b421cb201fc029000e0144005803b013e190c42a8913122a247c029800300ba03ac02c84af0dba19ec23380990b3623c44ec80a7043624744fd891101a22354587834d0fe50046028803f001600ec04f8059095e1b7402e801108d6115c09d404f8076027c02c84af0dba336c02e4029800e04fc01484270fd6013c02c84af0dba004c028805d08d600ec763809f000e03141018a61107a1c4432d891511f606e40f78287157205140318cbc809f04fc06e4029803a04fc3228713012e00a201fc03f0232237a01fc3e50199009e478891111aa247c1e3803e800f009c332800b010e068c02e80030076027c32c8015000e244c5f3845704a22e343cd8fb0800f021c32c8015004e15bc0d1805d00a200ec04f8329000e15bc65581411921001e32b891511f6001c46f40278016046c04380270346017401d809f0aea19545918eb512360ca4027411b804e3144169840d084e1914014402783460174001866112de195409282d303460174001800b00321a14330896f0caa049408d80c9082e009a08dc1a300ba000c169841b186904661ff895681a7016425740cd87d2236a064c00b000600ec04f8a6110761c2402888dd02a60f8c0088512816f046460540a38b121c1c2c3403980ba014423587e1002a002c01d809f15c600e405b8a6080a3002c051897d06c2002c028809b0146033400e86430192034c661902e81a701644b6800300ba19ec64140c98016402c051c661001623fc066899d01a6266432a81250ab20324028809b040a07ec033811b00ba02ec051411b81a60324028809b040a002c066899d11fe07ec33089990caa049403380f78dba2a6a069c0510136002c48c88ff019a267401d809f01a6021c663879d0f361da43c084571c7a01743688dc312b5034e0648051013608140b7855a819b002c0d1805d000625b40668171010e3ef401d809f0016068c02e800312da03340b8808704a2032402888ff03f6026c2b78919040a115c42180d30d7e12d471b83b71405034e0d1805d0076027c636856f0076027c12881a300ba000c4b682250f1a20dc10789d514c6160c2cd846513360c7c6ed40cd8016068c02e800312da25f41b08c510c8a014404d80290ade0522064c0c9010e002c240803b0016)))) (q (q (ReplayFast.packedGroup 6 0x48c054856d078a00c4044828f08ce0e3c3ea878719a2088411186b5023e049a091c00100fa016c0158125042a014433d8059005e017406980770b3600ec0c38123024e129c4eb8e1b054206242ff855106960d14198418986fe0774252418780fa016401780d30062022403b846706ce167c2d080670372048c0c3825504a606242e58809051906262cf85a102960acc0df82330475061e0dc84670aca0d9c0c38d6f035e172c0a58eef0a31061e233881510260e8c3bc847d18ee093a091c1b90496088c60287970f3e160c337402b805600ba058cb0b00750226018807707e200dc01fc195007500ae05c803f00ba1ae42cd802b024e02c410a805909b2014470185a10112048c05d868104ad048e232807d006201dc03384bb023e154c2b6803b07e20d9c58587f70fea1fe43f983a30ef2183441f847d088611040d786bf0246114208fc6810a7e153c19586a91a8207ca058c6b90056049c05c856901621c3c39080c881fb047c0e7832109dd02c635c80ba805700fc01886b900ee02ec015847b08ce014470180a1833203f2015c0b90d7202ec0588199005615a4050402b8d7200fc05d80b1033202e402e802b014308540508e0301fb063c31f402b8d7202ec0cc80c9030e01f401880670c1e32ac11c8093036a0f4c07e841903de088c62e807503122d3c01541898b360c242d182a31c0614fa0c3c1870312168402c85691956024c0f281d903b6092471d40b180ce017403b84bb0161046e31f854d079a0762058c2230439014e0c681150d5e06f470d403f8d72031401f802900a6014425380a90c961ae42cd80b10d5a01842b4862a81631ae40c780cd016203d632b80388163103c58c8c2301220ad40ec80b103f100fe017803f024e014c04280508173195400c40858d02195c5218038807f01740298051007e021402c80771962094411186570f361e6432a80390eee20fc00c8383041e18142b485830e1e1afc181811a810b01dc35c860f00c2058c0938cb10f4219543848019076602a401d403f80a6014432586b900ee166c232802f0172018426c80890a72049c042803f196102e6029802f03e20c6403b815300a2019c2cd860f04c602e401589e5142502e623280770136192c07680f508da064c0c789d7017213d470d40b9805e049c65882510f361ddc05c40538b36085435c80c519fa1ae434880530c0a15a42ee4269802a053c03e4235844208d46c3805084c708c4119802a84bf01fc6e6425b81a6192c13384a71b0e07645498241011a03a212cc5e10c7d095e0cc863e849f0e44004838e847716842cf81a0805700ac40685ae84730e2c03b80eb07e2315c01d423788ce2bc2109c7790eee084c2c28446845b074474681d4845330f45c18edb039d052e0a8814b0851087e0f7807c843b094410e88430d7e160c2c0820f0f1e110210ec7770ef205dc107421b8dc2250210ac05d0b3a0162102c469040908362fa83a882d3006c01740d981b205a4802420b8c8e16ec1cb42078a320c4c102c46d0775012e686804a804b099c0124203886e1a3a0fcc43709f507de21b84b083e710dc25540e9886e03a20f3c4370711078e21b830483c310dc18041dd886e0c1a0eac461095d074622c84ae839f117425741cd893212ba070c0e1095d038e07184ae81cb039425741c5892612ba0dec497095d06d627584ae8367136c25741ab89aa12ba0d3c48f095d069624684ae8347122c257419d85fa12ba0ccc387095d064e1c284ae831f19fc257418d8d1a12ba0c5c689095d00362ab85c71bce034c2a080c480130024006418587fe10e20c1c649202906063fd838082f31a047c94171883a0a6a05ec64b1ee1009601280bc82df19246de4169884a127a0b1c647164d055e3438ff881570e0c055414d8c8e2b5a095c687025505263238b7682831b841bd413f8dbe06aa09dc6470a4904ce0998e52825b2b4c03e412988b612ba08fc463095d000600089c681e70004079411b8002182a08cc001086503f6000843480430004010406b800201aa07bc001080503ae00083fa81bb00040f940d180021ee2066c001150903260008d72818b00045a640bb80022d8205cc0011a0d029e0008aae81430004699409f8002158204ec0011021026600089c8812f000404e408980021a4a043c0010fcd021600087ba80ff0004103407d8002241a03bc001133d019e000886a80c3000437a405d800226c202dc0011271016600089b680a700043784051800226f2027c0010ded00ee0008962807300044c240378002270a018c00112e900be0008920805300044754027800215f200cc001135100560008f08802700047824011855e05a2005c08d1c91001e13381d904ce1a1c02c8e0c80073a8c1278f3a800300440018007027e004c0008059095e00540288541001601746e3846b15d9002e2a0800a80070044001805d00160044001805d0dba001c00080fc8007004402c8003095d002e3218007000200ba003c001002a197400c8031004e001c20d801100b212bc2b587fd00060172003c0010742009c01d8015000e0144005809f0496088c4108b6f00be1e72013c001002a197400c8031004e0e0c20686450002016c2b58029095e00dc02e81d5094e405201bc03b013e000400a81dd0446278c02840298032001c005805903ce1bca013c40d000e) (q (ReplayFast.packedGroup 6 0x1cc0578741146e0364070828f0ec103860bc901281b311941c840b989ba0f5c0eb841500fd009e013853f1a7a0a8c50f83250f4612b2059c2b506a6050405c40958116030c020808b1096049c124805900fa06e40598091005207ec04a40b38492212c093805900fa06e40eb81db012b0254111802e812b09fc3ce8781038200ba020c08b0056166c020809501b2040408380e10dce045c20880b31162000c0498b4881671b9c024836f0be202ca08bc6e7115a2f34001836f1161041e26f80c48203025404e40f5827e0312076c4dd00f7192437686b300ae043c03d8171057101ee02b810f035a01ea05cc0b90249038604a80c481b30254015808b01360312061c1d903a6024403f409b8c7a1b9c58d80c31162040204ac59b0056022c0768569195603d40288041188217ac04d8b57012a03642f080e0812b166c076802b0116014407a85691956310404d8b57020e011c02081171cde04c408c82b7175a0b6404a82db0a55046627083bf0a55045e2cd802b011603b42b48cab00a203d462085eb01362d5c02080e1808e2e0c31f80e104ca045c10b40e1840606cc09480e119ea401a04dc5eb024a171402385690c7218ec3258e010c2200c4093825108ae210c35f80bb096a15c40498c21013600a40f88d7103b204e407e410780560dd4076808b188217ac2e285691956011c07a80510082046431c863b0c96380430881270a9a32dc08341198b3600ac045856919560dd401981591882189c1bb804116ae2c14026c0470126138402683d909ee14b208bc13703b1041e092803104a2115c42186bf017612d42b880931842026c0e881d70052076c6b8409585ae0a8c0ec82d9012903d6734859b0056022c076804101ea011c1228247109640f207ac5690c7218f45ab80f50e1e39a404984e1115a0f647ed84f681eb18e45ab8e69008e15a45828377175a3ffc019810b0a9a079427b82dd00fe025406340ed8056166c076803102de022c31e80f10ad2036458240f1881222b473440ed8716166c015869101da0ddc1ba8e0305462d5a076c59b00561bb42b48fc6816706ec3194041805601041b7859b016601242f68569201102ce062802b00820dbc024859b0dce17c40b08284808300ac02080b309be138473480c4816702340ff80390cae0492046c01900e3196c01c4041811600ac0388125116204642f9804103b2074c046807e80e303d40158d0b011600ac03880411cd204740624071811601c406288b1192101c60458093022e047c015859b012e0144232805d00ce02cc0768159020e0a2c0a1874b0492212c0aa8127024a08945308371106e20e441883a30f02201c41f8a3101e21afc108812300e102ce2b4809700a211940fb80b30c7218ec700824718421844014815d024d047e532802a823b22c40b241198dce1b62078c031072a0a3c5ab81c71c01026e1ed8a6f01ed025e0d181a70065022e015859b011608547018051072e0322045c0c903fe004a038c4cf056500ae2cd802b024a026c08c821500a2380c038808b0076025c14f867b0892097c212861500f2096c73b839f1e85022e08c821500a200ac09280710cf6017404d801900b2171c06982bd0116204c40d881d10061c24388865b007203c408f807706ce0af42cf85a100ce166c014808702a634040c2851708ca11b42c684bd0972275c0d0820704420acc0cb828281e3026c04bc0190cba016a045c05d003201642e380f100ed01c602e809b0032046402c85c7042a380c015812501a601dc033803108ce01c401d855707e2022c51b838f051e025a078cd6f00f9025e2cd80270a7d022e1b387f510260a3408e407180560494069805d0136006408c80590b42167c04e80770062119c2e3821500ce0af4009865d012e012c01480eb01e212f425c814f00e2022c1c8407181a612e425e80290062119c033807102ce06840f5879b0e960acc3d6880302460a5c17c8444829f034c01884670fca1fa41d1871102ce0e42078c0770062119c033816d046e1fd43bc80f0812f026c009802b024a046404e814f02e6012e04b8091009505ce03b80d30062119c01480eb071e28dc3fa816d961e01da0a7c09b00321974009802b024a034c02e811900b216842cf809d00ee00c4233821500ce12d425e84b9012e00a4075838f01171f543a487870e22022c11d802f046631ca045c0eb00520ee403b8735029e022c017414f856600a4018814f03e22c320a7c02900ce053c03e4167805200c4033807300e2068403e82b3029f10c411f8c12812f024454f8d0d0c0e22c404b4123887e375c0b340f18882110c17c829701e21bfa08cc02b024a046404d801301a604bc003807700a211ac093822500fa053c017411f9632348c6114119813600ac09280d30232014436f8149029a044c0f9809d02562e3a08cc02b024a00bc03b80d30062119c134409b8056049404d8e0303fe085204dc02b024a07fc015812500ba166c10a805900a2047c091867b01a618fc11381e70cf6089c079859b0a7e154c1e2807d0396150406984a713ae026c12d825e813708840dc802f03de0e2c2cf85a100ce049c1218c3b193a03b408c81a103d6026c3af873102da05cc3b38a990426347c0e441238a7619ec2a7854d03ca15244ff807f0d8e139208fc05b0056049410a80510cf600bc06980770b36) (ReplayFast.packedGroup 6 0x4041800980ce28dc1c8838f18ee1de404c8c550011028663b87d50f0e387204cca370ef231dc1c8800502421d3c58f40958036009403b86e1027619ec36a8b8f0c8e0e5c6ec89e1005a042c2e8809e811b02dc2c9408b841a0092042cab7015a0f5a041c07504663172030cf7707c238ca029c3a30e45013636f812a80830f6c012867b00161b8471a8aef078230cc13780f706da010a01fc1410cf6086c2ff88b0805724ac1f98930804b0094005801b00560224062402b818a006c0128077001600c40158467024a12ec01f86470b760324017856916ae0a3c1c78a370fea143c1ac865700721c3c03e81ef0166049c340884b023500ae01580ba807f0314020801b00b2009403b803f00c203440058135011200bc2b6803b00fa0d9c6b7881b103a1c243888053198e049a020c0d9007f031401280d10036136402c807700c2002c32b803900fa01046b7803e808300c403b881b103a1c243888041024e04540268465097606540584053822a01342328d8a809b191c08a8053039a2782012c025019203d400d8083004a342c06486ed0d22021405d85711c0616ec5ab8e690d6601340ac8242810f11cc7b04085971e16fa041c46f004901fe07281b3039d009601280bb032a0312024c24101d2388a012c0250036016409280bb0092049c128807d037200bc11181ef1c75012609280490b6a19f4618901f00fe12840f0407f8b6a19f4323901f005e01f40dc82350206016c42580c2809316d432380491bba067470d4025804a006c02e4025804a0342024c18f034a1ad2012c025028e172400d80170076049c03e856515c220743888041998e00ba015c6470141009600580bb003600ec02c802b004a00bc02e812509b200c402c801700ce01f40f78ae1102a204c3c08803188636342c38e1d024100ae340819913dd00962b2807c8017002c05484a709e20272005c0410cf62bf400d804100160834046400b803600ec0128041025e01640698077005e005c02e8049024e088c00580190aae171c56788130eee200c03d85d9101e162404182f905ea05fc0be815108da035401580fe8017006c0178049024e088c0208017004a01dc097805900760d9c33d800b044e01fc02d400b805e049c111807700760d9c07980991cee2c142a9807d0f9e025440e81530e2200a46028d630492016c0ec8e070016389a03fc07d1fea319a024c04101a6006c01d8025025e016403f80190aae196c02480390706103c045407f804a006c020812f00fe129c03b805900760d9c00b86490cf601f4633881d0e2206e401380d3005e361c11a8e1b04fe092431f8e07031101fe02081630c921a9c590838302ae027c1338e068083010405480c48083009432480410cfa16d4603806100fe165c2c9901f0c4a14fc15081e080ff00940208c0700c2021c0624041818a006c0428127024a00bc01280bb0082087c03b84bb04a200bc111807f015e18142b4870f06f202ce1288223038238ec3be81a9107e05ac31840af89b2300435f407f80ee12ec12882230c9216ec253805909b21afc4228843108e21243c087770e121c440e1807b00c61a8403f4041803604940128077005e19240c781c50166021c207806100521ac40f88040810b006c092801b0109028e32789988117129c0c140878ad216ec3248b570c0a063c0e289d700660c7c05c408380ce005c02e85c7014501fe03b802902a6019c01d8087017a054c1d98205050d01ee06b8f6280f3093468e40578296146428b846d03be020a013c1db1a1e0002012c49d0196009c33d813f1be60094370808b171e00cc087810b00ae107414f861480af2e3c271842104bd009e065849d004e1bb405d838300ae10244568079015e2eac2dd8e6901da14b203cc057070612742b8807f117201ec03c8ab0815f10241c189cb03fa03c415c407f8dda1274324841d017d009e05d83830812009c05d8057093a19242048383075a032c4568bab146602bc2958c9f09ba031403f81d703a60f3c2aa40d98cfa039a065c0c90cf61b8404f808b8706102426f808a817f0ddc69d85330212042c63f83b08173064c087810501720ed205ec35b0972145a059c649032602cc1d840b983aa30f40e740b38c92063c0c9822d04520eb2057c3250301025628b88170f9d0106093822109b2322c3cc883f148212ec020408b87a62a3c1e84083897a0b42034c253017d012603b805900ba005c00c80290076171c56788131036200c3848185101d011e2bf801700ce0972020c1c50326140435c8649096a01840c786b103a2073c4f98f34801f10540074035831616440ce8032801f003c07c402b80ce0acc01080690341009e32580bd00f20e9a00ec19d03a1005e2cd802b008208540288017006200740658a43017500760658681024e02ec065812500b2015c031802f044601f40f78c47198d005e00b809d004e010410a8051011600ac00e867b1162086a013c01700820854028802b013a00d400ec0bb002f00ac0458041042a014404a80b309ba0124023801706da104431683d10122066400e82eb05de010c14e856d0dc2078c25640178116009c01d807d0716076404180910052005c07b802f03ea05d2013c07d008200ec015809509ba022c10a80511c0602cc1c5859b004e05542a8834f069202e40418091005203dc00b802f03ea))) (q (ReplayFast.packedGroup 6 0x171c41c806500de201c023400b87061a0c52e400580360064000805900460054062816901a6008403b877b08d6017455c800d00c60012001c0310046005401780010d2e06440018214801300bc0118001145a115c4ea812700120852001c0970005002632583831649000e0d5818d0332073c071803303320072000c0a5005e087c00081ff003600040b480d3013a004c003800b001e1b9c26f800301360022007c01b000205a401180ef0026001c093822b002e034c03b846b0985002e009809d016a006c0098023000e049c115800b01a5002600480268017278c03b400987b603dc45680c0800300ac00d80bb01920314011802f024a39a4049801500120004018800f08e2157401440098ad2019c011860f0022002401c812707b61024014845704a200c4039879b00162d6c6a38017062e35442bf80fa804f008c093802f005235c4018401f8152192c12c400f89c208bc20a815b011e007c0638c4101020444016852c800315a4387864b0c0a0e0c2048035008a138400783d3027a1c6431f8a65074e00cc000810f004d00d62b4870f168100460c68569035606643878e9f01ca004407e81a70bc616c401a4039833210540f4838d001100ae00d8023005e01dc015846b006f00545a7402b819202ec0628e69003601dc092802f004606d4015803108f609a2015c1990046192c611863f0052062c0c6801719fe049a001c6e7013a004c1c1840915de22b4001826d005500b6313852a80570bdc0214027842e086464d86391a2100060008202804b0004053402380020142010c001009d00460c6807e801708f42428075157100260d5819907a50016055803a8003009400281491a160094002814d0292044c00080d3001600dc0f9804d171d001600083db004a002c00280090062008c03b80eb006e0fc4048803b00220024000800b004603ac01b8005006201dc1f8803b004a19ec0104023804a0014000803f00820272004c00500020f6c012800b0012008c07580371dea0244008c011010900260128005000219ec005800901d600dc77a8021844e012a004c025000a0004005803f00820182002c0010016002400280890025001632380250682001401380250dc219ec015809e801300040058009006e3bd40ca80208013191c01283410012009c01286e1000219ec0058061005738d45558dd91189009e012867b0dc21b545c7800107b6191c10d839713c200b4085852d09c615b416d40098002002c0028ef50012008601580a307e6057a004c001001600140ca8036800b0094370813a80030094069800b000205340a48113000a07cc5c780df009a0272002c0250416000600d80590d22002c012867b0002001400485b5011601dc010803d0f361fd4409802701a600c40b48127003202840db84670446317413f8073049200a432d8d090071009e0698169006201dc09380490afe119c02c8067004e09841b28317061a0c4c579838f028a054c01c87cb00521dec0488759088a033c0464027806201dc0938049003201640508077004e088c033807903da1db403e40498446119c0a8808700ea0354029403d82d2006c00080090042049c1118a9901420702010c0250b6a00841338c9f01a6002c0248bfb03cd008602a8c0b0b65002601280d30016006c0188001000a01dc233805900ce05a400b805d0012049c1118027004205f402b879b0fea00f41468c5d00f20b4403682e301a6017400b82f9015a162a02bc17d036e088c3a94027840201ec51887f2804300940b4801b0012049c111805d002e034c00580310002001403b80590cf6009c3cd87f5012a008401ec0a102d10086233828d0446019c62e807900da11440f683f7004201a402b402781a601dc2338067146e1de4401808718ee017c1268451101e110400c822701e5002601280d30036017400580310002001403b8467039601640b486b904123ebc004879b0fea08041468027010606dc13f803d033e05ec02e80170b1202b6402807d0f022262050c1ef025902660cd807c8107002c01280d302d2006c01880590002001403b82090cf6002440987f50402119c1468faf012a020c036802718b90256069805d002e01dc2338151010e01d46e787cb0faa03cc4fe872b044e10fc40780188107017400b846700ce02b2034c2930161002601880091532226403e400981a6119c51b80870412002402e4005804a002c00d803102d219ec37086d5007e0504110809d09be38d457783c1005204cc1a481f100e614bc2328c5c800300040458012800300940b480d30016006c018805b00020254233808300b2019c02e8005024e088c1258c5d00da017c3cd8d6300f9017e1118467146e1ddc3bc807b041e05f40bf817709720fda002c01b00ba00940b480d3001600c402d8001012a119c041805900ce082404c8c5d00da02bc3cd87f51026080414680a1036e09fc12980690582200402f82f90009017e58f805f0fc902be0b4801b08be016a04cc00b004a034c0b4801b0062000404a8467046202643fa8813040201640698467051a08c410480a180ba005c233808300ce0284056c121015a02bc1b2829318aa02c61d1831a815f077c14082d10ea2173406d85870eaa1112050c467014102b602e801700ce001401081eb036217341b2861a8133082400d805d004a05a4069800b0062) (q (ReplayFast.packedGroup 3 0x8c00a800100b200bc22b879b00f2204c00181250a8215fc52c859b00fa06e46cc87cf021a0cec20240038d7202ec066800100360164011802f00fa06e40048003024d0026000801b00b200bc42880228007000c3cd8d890492030a001c01b005e008c516800914c600c4001847b00ed0016009801b003201c400d80c502d2002c26f800503b607c41938c2100510016062801b004605a40698005006211c401b400b8002006c01180c502d2034c0028031032220e4306801900b200843bd821501320172002c01b02d2087c00d80190002016401180c502d2034c0028bf709be049c61180290016085402e802501ba) (ReplayFast.packedGroup 2 0x6c017821f003600bc003805b0046000451a89d48003001400d8003024a008c000859b14b20852003c01b000604940698001004600bc00381270012154c035800b003e0012005c69f0061002600d8023024e0004017800918de0092004c0050036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314781 : (runProg 6 (evenMask 217) (s2314781,get4 s2314781 0) p2314781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  intro h32 h58 h59 h64 h81 h82 h114
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u83 := (R u82 (R u81 (R u65 Z821 65) 81) 82)
  have u85 := (R u82 (R u81 (R u65 Z824 65) 81) 82)
  have u89 := (R u82 (R u81 (R u65 Z826 65) 81) 82)
  have u113 := (R u82 (R u81 (R u65 Z828 65) 81) 82)
  have u18 := (R u82 Z845 82)
  have u84 := (R u114 (R u82 (R u81 Z875 81) 82) 114)
  have u86 := (R u114 (R u82 (R u81 Z878 81) 82) 114)
  have u90 := (R u114 (R u82 (R u81 Z880 81) 82) 114)
  have u96 := (R u32 Z1587 32)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314781 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3801,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1395,Z2242,Z2850⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z3959,(R (R (R Z472 u66 66) u73 73) u90 90),(R (R (R Z472 u66 66) u73 73) u90 90)⟩,(R (R u32 Z1610 32) u64 64),Z2345,(R u121 Z3138 121)⟩,⟨⟨(R u70 Z661 70),(R Z4042 u84 84),(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1900 u69 69) u97 97),Z2435,Z3321⟩,⟨⟨(R (R Z1025 u5 5) u17 17),Z4127,(R (R Z1025 u5 5) u17 17),(R (R Z1025 u5 5) u17 17)⟩,Z2063,Z2703,Z3566⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3859,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1481,Z2262,Z2887⟩,⟨⟨Z534,Z3986,Z534,Z534⟩,(R u114 Z1736 114),Z2369,Z3186⟩,⟨⟨(R u7 Z697 7),(R Z4060 u90 90),(R u7 Z697 7),(R u7 Z697 7)⟩,(R u70 Z1940 70),Z2469,Z3378⟩,⟨⟨(R u71 Z1144 71),Z4145,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z2152,Z2757,Z3618⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3881,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1517,(R (R Z2297 u41 41) u61 61),(R u121 Z2973 121)⟩,⟨⟨Z567,Z4006,Z567,Z567⟩,Z1801,Z2388,Z3239⟩,⟨⟨(R u71 Z732 71),Z4079,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u7 Z1978 7),Z2594,Z3433⟩,⟨⟨(R (R (R Z1291 u18 18) u25 25) u58 58),Z4167,(R (R (R Z1291 u18 18) u25 25) u58 58),(R (R (R Z1291 u18 18) u25 25) u58 58)⟩,Z2200,(R u114 Z2796 114),Z3670⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3921,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1560,Z2327,Z3052⟩,⟨⟨Z610,Z4023,Z610,Z610⟩,Z1833,Z2415,Z3293⟩,⟨⟨(R Z789 u96 96),Z4109,(R Z789 u96 96),(R Z789 u96 96)⟩,Z2022,Z2664,Z3500⟩,⟨Z1378,Z2226,Z2832,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3808,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1428,Z2250,Z2856⟩,⟨⟨Z498,Z3969,Z498,Z498⟩,(R u1 Z1647 1),Z2356,(R u121 Z3148 121)⟩,⟨⟨(R u70 Z670 70),(R Z4046 u84 84),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1905,Z2448,Z3331⟩,⟨⟨(R u6 Z1077 6),Z4131,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z2112 u73 73) u97 97),(R (R Z2722 u49 49) u61 61),Z3589⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3863,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1487,Z2266,Z2896⟩,⟨⟨Z545,Z3992,Z545,Z545⟩,Z1752,Z2376,Z3200⟩,⟨⟨(R u7 Z704 7),Z4065,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u70 Z1947 70),Z2482,Z3385⟩,⟨⟨Z1163,Z4155,Z1163,Z1163⟩,Z2161,Z2768,Z3632⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3886,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1534,Z2303,(R u121 Z2978 121)⟩,⟨⟨Z577,Z4010,Z577,Z577⟩,Z1817,Z2393,Z3247⟩,⟨⟨Z746,Z4084,Z746,Z746⟩,(R u71 Z1994 71),(R (R (R Z2642 u83 83) u113 113) u123 123),Z3439⟩,⟨(R (R Z1295 u18 18) u58 58),Z2207,Z2808,Z3696⟩⟩,⟨⟨⟨Z427,Z3931,Z427,Z427⟩,Z1575,Z2331,Z3095⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z4028,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1846,Z2420,Z3301⟩,⟨⟨Z907,Z4113,Z907,Z907⟩,Z2033,(R u114 Z2674 114),Z3510⟩,⟨Z1383,Z2230,Z2836,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3825,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1451 u25 25) u61 61),Z2254,Z2862⟩,⟨⟨Z510,Z3977,Z510,Z510⟩,Z1695,Z2360,Z3158⟩,⟨⟨(R u70 Z677 70),(R Z4051 u90 90),(R u70 Z677 70),(R u70 Z677 70)⟩,(R u6 Z1920 6),Z2457,Z3339⟩,⟨⟨(R u7 Z1116 7),Z4136,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z2140 u41 41) u58 58),(R Z2747 u113 113),Z3596⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3873,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u32 Z1492 32),Z2272,Z2908⟩,⟨⟨Z552,Z3996,Z552,Z552⟩,Z1778,Z2380,Z3207⟩,⟨⟨(R u71 Z717 71),Z4069,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1952,Z2486,Z3415⟩,⟨⟨(R u32 Z1172 32),Z4159,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z2166,(R u114 Z2780 114),Z3644⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3903,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u32 Z1538 32),Z2311,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z584,Z4014,Z584,Z584⟩,Z1823,Z2407,Z3257⟩,⟨⟨(R u32 Z755 32),Z4088,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u71 Z2002 71),(R (R (R Z2646 u83 83) u113 113) u123 123),Z3446⟩,⟨Z1354,(R Z2217 u123 123),Z2812,Z3712⟩⟩,⟨⟨⟨Z434,Z3940,Z434,Z434⟩,(R Z1581 u96 96),Z2335,(R Z3099 u123 123)⟩,⟨⟨(R u6 Z638 6),(R (R Z4032 u84 84) u90 90),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1851,Z2425,(R Z3313 u96 96)⟩,⟨⟨(R Z972 u18 18),Z4118,(R Z972 u18 18),(R Z972 u18 18)⟩,Z2048,Z2679,Z3519⟩,⟨(R u32 Z1387 32),Z2234,Z2840,Z3757⟩⟩⟩,⟨⟨⟨⟨Z162,Z3830,Z162,Z162⟩,(R (R Z1476 u85 85) u89 89),Z2258,(R Z2881 u64 64)⟩,⟨⟨(R (R Z526 u67 67) u73 73),(R Z3982 u84 84),(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,(R Z1718 u50 50),Z2365,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z688 7),(R Z4055 u90 90),(R u7 Z688 7),(R u7 Z688 7)⟩,(R u6 Z1925 6),(R Z2461 u64 64),Z3372⟩,⟨⟨(R u7 Z1126 7),Z4141,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z2145,(R (R Z2752 u85 85) u113 113),Z3614⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3877,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u32 Z1497 32),Z2278,(R u121 Z2931 121)⟩,⟨⟨Z561,Z4000,Z561,Z561⟩,(R (R Z1795 u67 67) u97 97),Z2384,Z3211⟩,⟨⟨(R u71 Z726 71),Z4074,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u7 Z1967 7),(R u114 (R u82 Z2582 82) 114),Z3425⟩,⟨⟨(R u32 Z1181 32),Z4163,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z2170,Z2787,Z3656⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3911,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 Z1543 32),Z2323,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z599,Z4018,Z599,Z599⟩,Z1827,Z2411,(R Z3262 u123 123)⟩,⟨⟨Z769,Z4104,Z769,Z769⟩,Z2011,Z2654,Z3462⟩,⟨(R (R (R Z1374 u83 83) u89 89) u123 123),(R Z2222 u123 123),Z2818,Z3719⟩⟩,⟨⟨⟨Z460,Z3949,Z460,Z460⟩,(R u32 Z1595 32),Z2340,(R Z3103 u123 123)⟩,⟨⟨(R u6 Z647 6),(R Z4037 u84 84),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1869,Z2431,Z3317⟩,⟨⟨(R Z977 u18 18),Z4122,(R Z977 u18 18),(R Z977 u18 18)⟩,Z2059,(R u114 Z2687 114),Z3530⟩,⟨Z1391,Z2238,Z2845,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3803,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1411,Z2243,Z2853⟩,⟨⟨Z474,Z3961,Z474,Z474⟩,(R (R u32 Z1611 32) u64 64),Z2346,(R u121 Z3142 121)⟩,⟨⟨(R u70 Z664 70),(R Z4043 u84 84),(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1901 u69 69) u97 97),Z2437,Z3322⟩,⟨⟨(R (R Z1027 u5 5) u17 17),Z4128,(R (R Z1027 u5 5) u17 17),(R (R Z1027 u5 5) u17 17)⟩,(R u121 Z2093 121),Z2704,Z3568⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3860,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u32 Z1482 32),Z2263,Z2888⟩,⟨⟨Z537,Z3987,Z537,Z537⟩,(R (R Z1741 u66 66) u97 97),Z2371,Z3187⟩,⟨⟨(R u7 Z700 7),(R Z4061 u90 90),(R u7 Z700 7),(R u7 Z700 7)⟩,(R u70 Z1941 70),Z2471,Z3380⟩,⟨⟨(R u71 Z1146 71),Z4146,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z2154,Z2761,Z3619⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3882,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R (R Z1528 u86 86) u90 90) u96 96),(R (R Z2299 u41 41) u61 61),(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z572,Z4007,Z572,Z572⟩,Z1802,Z2389,Z3241⟩,⟨⟨Z735,Z4080,Z735,Z735⟩,(R u71 Z1988 71),Z2613,Z3434⟩,⟨(R (R Z1292 u25 25) u58 58),Z2201,(R Z2803 u86 86),Z3674⟩⟩,⟨⟨⟨Z421,Z3923,Z421,Z421⟩,Z1571,Z2328,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z616,Z4024,Z616,Z616⟩,Z1836,Z2416,Z3295⟩,⟨⟨(R Z790 u96 96),Z4110,(R Z790 u96 96),(R Z790 u96 96)⟩,Z2023,Z2665,Z3501⟩,⟨(R u32 Z1380 32),Z2227,Z2833,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3816,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1436,Z2251,Z2857⟩,⟨⟨Z500,Z3971,Z500,Z500⟩,(R u1 Z1653 1),Z2357,(R u121 Z3149 121)⟩,⟨⟨(R u70 Z673 70),(R Z4047 u84 84),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u6 Z1912 6),Z2450,Z3333⟩,⟨⟨(R Z1079 u18 18),Z4132,(R Z1079 u18 18),(R Z1079 u18 18)⟩,Z2117,(R (R Z2725 u49 49) u61 61),Z3591⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3864,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1488,Z2268,Z2899⟩,⟨⟨Z549,Z3993,Z549,Z549⟩,Z1754,Z2377,Z3204⟩,⟨⟨(R u7 Z706 7),Z4066,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u70 Z1949 70),Z2483,Z3386⟩,⟨⟨Z1167,Z4156,Z1167,Z1167⟩,Z2163,(R Z2776 u50 50),Z3633⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3895,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,(R u32 Z1535 32),Z2305,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z578,Z4011,Z578,Z578⟩,Z1820,Z2394,Z3251⟩,⟨⟨(R u32 Z749 32),Z4085,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u71 Z1997 71),(R (R Z2643 u83 83) u113 113),Z3441⟩,⟨Z1322,Z2209,Z2809,Z3707⟩⟩,⟨⟨⟨Z428,Z3933,Z428,Z428⟩,Z1576,Z2332,Z3096⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z4029,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,Z1847,Z2421,Z3302⟩,⟨⟨Z916,Z4114,Z916,Z916⟩,Z2034,(R u114 Z2675 114),Z3512⟩,⟨Z1384,Z2231,Z2837,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3827,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1453 u25 25) u61 61),Z2255,Z2863⟩,⟨⟨Z519,Z3979,Z519,Z519⟩,Z1698,Z2361,Z3178⟩,⟨⟨(R u70 Z679 70),(R Z4052 u90 90),(R u70 Z679 70),(R u70 Z679 70)⟩,(R u6 Z1921 6),(R Z2458 u64 64),Z3341⟩,⟨⟨(R u7 Z1120 7),Z4137,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z2141 u41 41) u58 58),(R (R Z2748 u85 85) u113 113),Z3602⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),Z3874,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86)⟩,(R u32 Z1493 32),Z2274,Z2909⟩,⟨⟨Z553,Z3997,Z553,Z553⟩,Z1780,Z2381,Z3208⟩,⟨⟨(R u71 Z720 71),Z4071,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1958,Z2487,Z3417⟩,⟨⟨(R u32 Z1174 32),Z4160,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z2167,Z2781,Z3651⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3905 u84 84),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 Z1539 32),Z2313,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z587,(R Z4015 u84 84),Z587,Z587⟩,Z1824,Z2408,(R Z3258 u123 123)⟩,⟨⟨(R u32 Z758 32),Z4089,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u71 Z2003 71),Z2647,Z3452⟩,⟨(R (R (R Z1370 u83 83) u89 89) u123 123),(R Z2219 u123 123),Z2813,Z3713⟩⟩,⟨⟨⟨Z437,Z3943,Z437,Z437⟩,(R Z1584 u96 96),Z2336,(R Z3100 u123 123)⟩,⟨⟨(R u6 Z641 6),(R Z4033 u84 84),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1852,Z2427,(R Z3314 u96 96)⟩,⟨⟨(R Z973 u18 18),Z4119,(R Z973 u18 18),(R Z973 u18 18)⟩,Z2049,Z2681,Z3522⟩,⟨(R u32 Z1388 32),Z2235,Z2841,Z3758⟩⟩⟩,⟨⟨⟨⟨Z163,Z3831,Z163,Z163⟩,(R Z1477 u89 89),Z2259,(R Z2883 u64 64)⟩,⟨⟨Z527,(R Z3983 u90 90),Z527,Z527⟩,Z1730,Z2366,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u7 Z691 7),(R Z4057 u90 90),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1926,Z2462,Z3373⟩,⟨⟨(R u7 Z1127 7),Z4142,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z2147,Z2753,Z3615⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3878,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1499,Z2280,(R u121 Z2933 121)⟩,⟨⟨Z563,Z4003,Z563,Z563⟩,(R (R Z1798 u67 67) u97 97),Z2385,(R u59 Z3228 59)⟩,⟨⟨(R u71 Z727 71),Z4075,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u7 Z1968 7),(R u114 (R u82 Z2583 82) 114),Z3427⟩,⟨⟨(R (R (R Z1210 u84 84) u86 86) u96 96),Z4164,(R (R (R Z1210 u84 84) u86 86) u96 96),(R (R (R Z1210 u84 84) u86 86) u96 96)⟩,(R Z2192 u41 41),(R u114 Z2790 114),Z3658⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3915,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1544 32),Z2324,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R Z601 u5 5),Z4020,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1828,Z2412,(R Z3263 u123 123)⟩,⟨⟨Z772,Z4105,Z772,Z772⟩,Z2016,Z2655,Z3470⟩,⟨Z1375,Z2223,Z2819,Z3721⟩⟩,⟨⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),Z3951,(R (R (R Z468 u66 66) u73 73) u90 90),(R (R (R Z468 u66 66) u73 73) u90 90)⟩,(R u32 Z1601 32),Z2341,(R u121 Z3132 121)⟩,⟨⟨(R u6 Z648 6),(R Z4038 u84 84),(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1875 u5 5),Z2432,Z3318⟩,⟨⟨Z1008,Z4123,Z1008,Z1008⟩,Z2060,Z2690,Z3531⟩,⟨(R u32 Z1392 32),Z2239,Z2846,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3805,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,(R (R (R Z1422 u84 84) u90 90) u96 96),Z2246,Z2854⟩,⟨⟨Z481,Z3963,Z481,Z481⟩,(R (R u32 Z1612 32) u64 64),Z2348,(R u121 Z3143 121)⟩,⟨⟨(R u70 Z667 70),(R Z4044 u84 84),(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1903 u69 69) u97 97),Z2442,Z3324⟩,⟨⟨(R u6 Z1067 6),Z4129,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u121 Z2096 121),Z2710,Z3569⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3861,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u32 Z1485 32),Z2264,Z2890⟩,⟨⟨Z540,Z3988,Z540,Z540⟩,Z1746,Z2372,Z3198⟩,⟨⟨(R u7 Z701 7),(R Z4062 u90 90),(R u7 Z701 7),(R u7 Z701 7)⟩,(R u70 Z1944 70),Z2473,Z3382⟩,⟨⟨(R u71 Z1156 71),Z4153,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z2155,Z2762,Z3620⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3883,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R (R Z1529 u86 86) u90 90) u96 96),(R (R Z2301 u41 41) u61 61),(R u121 Z2975 121)⟩,⟨⟨Z574,Z4008,Z574,Z574⟩,Z1803,Z2390,Z3245⟩,⟨⟨Z739,Z4081,Z739,Z739⟩,(R u71 Z1991 71),Z2626,Z3436⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),Z2203,Z2806,Z3689⟩⟩,⟨⟨⟨Z424,Z3927,Z424,Z424⟩,Z1572,Z2329,Z3090⟩,⟨⟨Z622,Z4026,Z622,Z622⟩,Z1837,Z2418,Z3296⟩,⟨⟨Z903,Z4111,Z903,Z903⟩,Z2025,Z2666,Z3503⟩,⟨(R u32 Z1381 32),Z2228,Z2834,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3817,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1442,Z2252,Z2858⟩,⟨⟨Z506,Z3973,Z506,Z506⟩,(R (R Z1661 u41 41) u49 49),Z2358,(R u121 Z3150 121)⟩,⟨⟨(R u70 Z674 70),(R Z4048 u90 90),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u6 Z1915 6),Z2453,Z3335⟩,⟨⟨Z1110,Z4134,Z1110,Z1110⟩,Z2130,(R (R Z2726 u49 49) u61 61),Z3593⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3866,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1490,Z2269,Z2906⟩,⟨⟨Z550,Z3994,Z550,Z550⟩,Z1772,Z2378,Z3205⟩,⟨⟨Z709,Z4067,Z709,Z709⟩,(R u70 Z1950 70),Z2484,Z3388⟩,⟨⟨(R u32 Z1168 32),Z4157,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z2164,(R Z2778 u50 50),Z3635⟩⟩,⟨⟨⟨Z315,Z3899,Z315,Z315⟩,(R u32 Z1536 32),Z2306,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z579,Z4012,Z579,Z579⟩,Z1821,Z2395,Z3252⟩,⟨⟨(R u32 Z751 32),Z4086,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u71 Z1999 71),(R (R (R Z2644 u83 83) u113 113) u123 123),Z3443⟩,⟨Z1339,Z2211,Z2810,Z3708⟩⟩,⟨⟨⟨Z431,Z3935,Z431,Z431⟩,Z1578,Z2333,Z3097⟩,⟨⟨Z633,Z4030,Z633,Z633⟩,Z1849,Z2422,Z3304⟩,⟨⟨(R Z924 u17 17),Z4115,(R Z924 u17 17),(R Z924 u17 17)⟩,Z2042,(R u114 Z2676 114),Z3514⟩,⟨Z1385,Z2232,Z2838,Z3754⟩⟩⟩,⟨⟨⟨⟨Z141,Z3828,Z141,Z141⟩,Z1457,Z2256,Z2865⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3980,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,Z1704,Z2362,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z682,(R Z4053 u90 90),Z682,Z682⟩,(R u6 Z1923 6),(R Z2459 u64 64),Z3351⟩,⟨⟨(R u7 Z1122 7),Z4138,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z2142 u41 41) u58 58),(R (R Z2749 u85 85) u113 113),Z3611⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3875,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u32 Z1494 32),Z2275,Z2910⟩,⟨⟨Z556,Z3998,Z556,Z556⟩,Z1789,Z2382,Z3209⟩,⟨⟨(R u71 Z721 71),Z4072,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u7 Z1962 7),(R u114 Z2579 114),Z3422⟩,⟨⟨Z1176,Z4161,Z1176,Z1176⟩,Z2168,(R u114 Z2784 114),Z3653⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3907 u90 90),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u32 Z1540 32),Z2315,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z590,(R Z4016 u90 90),Z590,Z590⟩,Z1825,Z2409,(R Z3259 u123 123)⟩,⟨⟨Z761,Z4102,Z761,Z761⟩,(R u71 Z2004 71),Z2652,Z3454⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z2220 u123 123),Z2815,Z3715⟩⟩,⟨⟨⟨Z440,(R Z3945 u84 84),Z440,Z440⟩,(R Z1585 u96 96),Z2337,(R Z3101 u123 123)⟩,⟨⟨(R u6 Z642 6),(R Z4034 u84 84),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1860,Z2429,(R Z3315 u96 96)⟩,⟨⟨(R Z975 u18 18),Z4120,(R Z975 u18 18),(R Z975 u18 18)⟩,Z2051,(R u114 Z2684 114),Z3524⟩,⟨Z1389,Z2236,Z2843,Z3759⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),Z3832,(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,(R (R Z1479 u85 85) u89 89),Z2260,(R Z2884 u64 64)⟩,⟨⟨Z528,(R Z3984 u90 90),Z528,Z528⟩,(R u114 Z1731 114),Z2367,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u7 Z694 7),(R Z4058 u90 90),(R u7 Z694 7),(R u7 Z694 7)⟩,(R u70 Z1935 70),Z2464,Z3375⟩,⟨⟨(R u7 Z1129 7),Z4143,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z2148,Z2755,Z3616⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3879,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1500,Z2285,(R u121 Z2940 121)⟩,⟨⟨Z564,Z4004,Z564,Z564⟩,Z1799,Z2386,(R u59 Z3230 59)⟩,⟨⟨(R u71 Z729 71),Z4076,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u7 Z1971 7),(R u114 (R u82 Z2586 82) 114),Z3430⟩,⟨⟨(R (R (R Z1215 u84 84) u86 86) u96 96),Z4165,(R (R (R Z1215 u84 84) u86 86) u96 96),(R (R (R Z1215 u84 84) u86 86) u96 96)⟩,Z2197,(R u114 Z2791 114),Z3660⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3917,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1549,Z2325,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨(R Z602 u5 5),Z4021,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1829,Z2413,Z3291⟩,⟨⟨Z778,Z4107,Z778,Z778⟩,Z2017,Z2656,Z3472⟩,⟨(R u32 Z1376 32),Z2224,Z2820,Z3724⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u73 73),Z3955,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,(R u32 Z1604 32),Z2342,(R u121 Z3136 121)⟩,⟨⟨(R u6 Z651 6),(R Z4039 u84 84),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1886,Z2433,Z3319⟩,⟨⟨Z1013,Z4124,Z1013,Z1013⟩,Z2061,(R Z2698 u84 84),Z3563⟩,⟨(R u32 Z1393 32),Z2240,Z2847,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3806,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R (R Z1427 u84 84) u90 90) u96 96),Z2247,Z2855⟩,⟨⟨Z484,Z3967,Z484,Z484⟩,(R (R u32 Z1613 32) u64 64),Z2351,(R u121 Z3144 121)⟩,⟨⟨(R u70 Z668 70),(R Z4045 u84 84),(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1904 u69 69) u97 97),Z2444,Z3328⟩,⟨⟨(R u6 Z1073 6),Z4130,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u121 Z2102 121),(R (R Z2721 u49 49) u61 61),Z3570⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3862,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1486,Z2265,Z2893⟩,⟨⟨Z544,Z3991,Z544,Z544⟩,Z1749,Z2374,Z3199⟩,⟨⟨(R u7 Z703 7),Z4063,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u70 Z1946 70),Z2475,Z3384⟩,⟨⟨(R (R Z1158 u83 83) u85 85),Z4154,(R (R Z1158 u83 83) u85 85),(R (R Z1158 u83 83) u85 85)⟩,Z2158,Z2767,Z3627⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3885,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R (R Z1533 u86 86) u90 90) u96 96),(R (R Z2302 u41 41) u61 61),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z575,Z4009,Z575,Z575⟩,Z1811,Z2392,Z3246⟩,⟨⟨(R u32 Z745 32),Z4082,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u71 Z1993 71),(R (R Z2641 u113 113) u123 123),Z3437⟩,⟨(R (R (R Z1294 u18 18) u25 25) u58 58),Z2205,Z2807,Z3690⟩⟩,⟨⟨⟨Z425,Z3929,Z425,Z425⟩,Z1573,Z2330,Z3092⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z4027,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1839,Z2419,Z3298⟩,⟨⟨Z905,Z4112,Z905,Z905⟩,Z2028,Z2667,Z3509⟩,⟨(R u32 Z1382 32),Z2229,Z2835,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1450 u25 25) u61 61),Z2253,Z2859⟩,⟨⟨Z507,Z3975,Z507,Z507⟩,Z1693,Z2359,Z3155⟩,⟨⟨(R u70 Z676 70),(R Z4049 u90 90),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u6 Z1918 6),(R Z2456 u64 64),Z3337⟩,⟨⟨(R u7 Z1113 7),Z4135,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R Z2138 u41 41) u58 58),Z2729,Z3595⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3868,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1491,Z2271,Z2907⟩,⟨⟨Z551,Z3995,Z551,Z551⟩,Z1777,Z2379,Z3206⟩,⟨⟨(R u71 Z714 71),Z4068,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u70 Z1951 70),Z2485,Z3390⟩,⟨⟨Z1170,Z4158,Z1170,Z1170⟩,Z2165,(R Z2779 u50 50),Z3641⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3900,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u32 Z1537 32),Z2307,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z580,Z4013,Z580,Z580⟩,Z1822,Z2396,Z3253⟩,⟨⟨Z752,Z4087,Z752,Z752⟩,(R u71 Z2000 71),(R (R Z2645 u83 83) u123 123),Z3445⟩,⟨(R u59 Z1342 59),Z2214,Z2811,Z3710⟩⟩,⟨⟨⟨Z433,Z3937,Z433,Z433⟩,Z1579,Z2334,Z3098⟩,⟨⟨(R u6 Z635 6),Z4031,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1850,Z2424,Z3307⟩,⟨⟨Z958,Z4117,Z958,Z958⟩,Z2045,Z2678,Z3515⟩,⟨(R u32 Z1386 32),Z2233,Z2839,Z3756⟩⟩⟩,⟨⟨⟨⟨Z161,Z3829,Z161,Z161⟩,(R (R Z1475 u85 85) u89 89),Z2257,(R Z2880 u64 64)⟩,⟨⟨(R (R Z522 u67 67) u73 73),(R Z3981 u84 84),(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,(R Z1716 u50 50),Z2363,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z686,(R Z4054 u90 90),Z686,Z686⟩,(R u6 Z1924 6),(R Z2460 u64 64),Z3353⟩,⟨⟨(R u7 Z1124 7),Z4139,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z2143 u58 58),(R (R Z2751 u85 85) u113 113),Z3613⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3876,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u32 Z1496 32),Z2276,Z2911⟩,⟨⟨Z559,Z3999,Z559,Z559⟩,(R (R Z1794 u67 67) u97 97),Z2383,Z3210⟩,⟨⟨(R u71 Z723 71),Z4073,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u7 Z1965 7),(R u114 (R u82 Z2580 82) 114),Z3424⟩,⟨⟨(R u32 Z1178 32),Z4162,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z2169,(R u114 Z2785 114),Z3654⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3909,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u32 Z1541 32),Z2320,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z596,Z4017,Z596,Z596⟩,Z1826,Z2410,(R Z3260 u123 123)⟩,⟨⟨Z766,Z4103,Z766,Z766⟩,Z2005,Z2653,Z3458⟩,⟨(R (R (R Z1372 u83 83) u89 89) u123 123),(R Z2221 u123 123),Z2817,Z3716⟩⟩,⟨⟨⟨Z443,(R Z3947 u90 90),Z443,Z443⟩,(R u32 Z1593 32),Z2339,(R Z3102 u123 123)⟩,⟨⟨(R u6 Z644 6),(R Z4036 u84 84),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1866,Z2430,(R Z3316 u96 96)⟩,⟨⟨Z976,Z4121,Z976,Z976⟩,Z2054,(R u114 Z2685 114),Z3528⟩,⟨Z1390,Z2237,Z2844,Z3760⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),Z3854,(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,(R (R Z1480 u85 85) u89 89),Z2261,(R Z2885 u64 64)⟩,⟨⟨Z533,Z3985,Z533,Z533⟩,(R u114 Z1733 114),Z2368,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u7 Z695 7),(R Z4059 u90 90),(R u7 Z695 7),(R u7 Z695 7)⟩,(R u70 Z1938 70),Z2466,Z3376⟩,⟨⟨(R u7 Z1130 7),Z4144,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z2150,Z2756,Z3617⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3880,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1506,Z2291,(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u123 123)⟩,⟨⟨Z565,Z4005,Z565,Z565⟩,Z1800,Z2387,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4078,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u7 Z1974 7),(R u114 (R Z2588 u113 113) 114),Z3432⟩,⟨⟨(R (R Z1290 u18 18) u25 25),Z4166,(R (R Z1290 u18 18) u25 25),(R (R Z1290 u18 18) u25 25)⟩,Z2198,Z2793,Z3661⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3919,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1550,Z2326,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z609,Z4022,Z609,Z609⟩,Z1831,Z2414,Z3292⟩,⟨⟨(R Z786 u96 96),Z4108,(R Z786 u96 96),(R Z786 u96 96)⟩,Z2019,Z2657,Z3498⟩,⟨Z1377,Z2225,Z2821,Z3725⟩⟩,⟨⟨⟨(R (R (R Z471 u66 66) u73 73) u90 90),Z3957,(R (R (R Z471 u66 66) u73 73) u90 90),(R (R (R Z471 u66 66) u73 73) u90 90)⟩,(R (R u32 Z1609 32) u64 64),Z2343,(R u121 Z3137 121)⟩,⟨⟨Z656,(R Z4040 u84 84),Z656,Z656⟩,Z1892,Z2434,Z3320⟩,⟨⟨Z1019,Z4126,Z1019,Z1019⟩,Z2062,Z2700,Z3564⟩,⟨(R u32 Z1394 32),Z2241,Z2849,Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314781 ok2314781)
