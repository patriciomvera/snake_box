import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1866862 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1040487) (lf 286739) (lf 286739)) (node (lf 783718705347707014) (lf 12080021511) (lf 783718705347707014) (lf 783718705347707014)) (lf 860289795624386718) (lf 122610379350171)) (node (node (lf 1812111379) (lf 141304224751841) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 11275124776) (lf 4228259887) (lf 4228259887)) (lf 8412670172895966150788) (lf 122610245099727)) (node (node (lf 101715094462613) (lf 3162411) (lf 101715094462613) (lf 101715094462613)) (node (lf 1499191) (lf 13422608456) (lf 1499191) (lf 1499191)) (lf 15906513101) (lf 1908841)) (node (node (lf 14966841503) (lf 3391851) (lf 14966841503) (lf 14966841503)) (lf 9224218816401005428890) (lf 119311307415701) (lf 130307900350669))) (node (node (node (lf 303109) (lf 1153058409375531192) (lf 303109) (lf 303109)) (node (lf 128105521160357) (lf 16107233392) (lf 128105521160357) (lf 128105521160357)) (lf 141300197744801) (lf 68725718605909)) (node (node (lf 46731190509587) (lf 3219847) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737416622121) (lf 131953475846196) (lf 35737416622121) (lf 35737416622121)) (lf 44535120437257) (lf 106390194929469984315408416)) (node (node (lf 50031738740763) (lf 3211583) (lf 50031738740763) (lf 50031738740763)) (node (lf 35737953558569) (lf 119861129461846) (lf 35737953558569) (lf 35737953558569)) (lf 14966972619) (lf 136904835899561)) (node (node (lf 123708011454617) (lf 3506553) (lf 123708011454617) (lf 123708011454617)) (lf 68723570810925) (lf 999917878962077846) (lf 9298240007367613317292))) (node (node (node (lf 7379382255801213173892) (lf 141304224768221) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102815948431523) (lf 1187942) (lf 102815948431523) (lf 102815948431523)) (lf 14161584323) (lf 121510733455517)) (node (node (lf 6641530511650192507012) (lf 3162383) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8855234388183685070992) (lf 138550679928886) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8560262142083443769480) (lf 9445746397716005126304)) (node (node (lf 2214830107) (lf 3162443) (lf 2214830107) (lf 2214830107)) (node (lf 101717107875993) (lf 125359358771296) (lf 101717107875993) (lf 101717107875993)) (lf 132505178595533) (lf 130307900137643)) (node (node (lf 8338730055520019054755) (lf 10200743941) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100905971885) (lf 53332287234073) (lf 1974385))) (node (node (node (lf 1433735) (lf 70927023841377) (lf 1433735) (lf 1433735)) (node (lf 7315234853) (lf 10201382936) (lf 7315234853) (lf 7315234853)) (lf 55531042086981) (lf 1826911)) (node (node (lf 118209782145171) (lf 3522841) (lf 118209782145171) (lf 118209782145171)) (node (lf 1387141674337476644) (lf 116561118134336) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 981897982156300482) (lf 130307766132963)) (node (node (lf 8117414157133615939732) (lf 3342685) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1414164371881811994) (lf 16912449638) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 14698602707) (lf 59930565189709)) (node (node (lf 99517413531813) (lf 15301640197) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956063) (lf 119311307448473) (lf 9445818464107210014928)))) (node (node (node (node (lf 1204357) (lf 843831) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 13422362631) (lf 1384489) (lf 1384489)) (lf 96718788228421268288241696) (lf 138003676356763)) (node (node (lf 10403094675) (lf 141304224555201) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 11275321384) (lf 11879702699) (lf 11879702699)) (lf 47834058006599) (lf 1008928926708908190)) (node (node (lf 101715631349909) (lf 3178801) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015642841239) (lf 138551887888456) (lf 105015642841239) (lf 105015642841239)) (lf 8707854109071898132676) (lf 62129454243913)) (node (node (lf 53328528793625) (lf 3375473) (lf 53328528793625) (lf 53328528793625)) (lf 35738222026797) (lf 972894631594852500) (lf 139104396091621))) (node (node (node (lf 1351813) (lf 16980598971) (lf 1351813) (lf 1351813)) (node (lf 6789194545579406164104) (lf 1106046) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728433) (lf 53332555767837)) (node (node (lf 46732801155093) (lf 3449251) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695672361) (lf 102266795671606) (lf 62125695672361) (lf 62125695672361)) (lf 99135754527527676485877768) (lf 123710025179345)) (node (node (lf 120407194837147) (lf 3440961) (lf 120407194837147) (lf 120407194837147)) (node (lf 35737953542169) (lf 128657222615126) (lf 35737953542169) (lf 35737953542169)) (lf 16040845519) (lf 136904835670185)) (node (node (lf 1335331) (lf 3375485) (lf 1335331) (lf 1335331)) (lf 106115557187741) (lf 48934106603593) (lf 69826572574823))) (node (node (node (lf 630801) (lf 141304224653501) (lf 630801) (lf 630801)) (node (lf 129204361715875) (lf 1187966) (lf 129204361715875) (lf 129204361715875)) (lf 15235342531) (lf 139103322218709)) (node (node (lf 7822230220957885309060) (lf 3358995) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12282405043) (lf 116560715481146) (lf 12282405043) (lf 12282405043)) (lf 58829979607107) (lf 15369789635)) (node (node (lf 6241361941) (lf 3211601) (lf 6241361941) (lf 6241361941)) (node (lf 106115288703129) (lf 136354475212896) (lf 106115288703129) (lf 106115288703129)) (lf 132505178579145) (lf 9224444023324234498250)) (node (node (lf 55528894275619) (lf 12080021509) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808194401697948) (lf 119311441764553) (lf 111225898279995991998988336))) (node (node (node (lf 1695919) (lf 70927023743041) (lf 1695919) (lf 1695919)) (node (lf 11611234469) (lf 138548666662936) (lf 11611234469) (lf 11611234469)) (lf 117111478853827) (lf 53332690034719)) (node (node (lf 7896026205551489900678) (lf 3440925) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11363464596172608667668) (lf 125357211287616) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5167996997) (lf 130307497681061)) (node (node (lf 6375612447) (lf 3440993) (lf 6375612447) (lf 6375612447)) (node (lf 105016045559963) (lf 138554169589866) (lf 105016045559963) (lf 105016045559963)) (lf 14698569875) (lf 62129722662989)) (node (node (lf 6641602578041397330052) (lf 15704342533) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 96114251527134608588390430) (lf 136903761928345) (lf 9445818463007429755056)))) (node (node (node (node (lf 1335431) (lf 141303956185305) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678582280) (lf 14630469639) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691421873) (lf 9224371956933029609626)) (node (node (lf 12013723795) (lf 141303419248833) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 109963242962996) (lf 11745452199) (lf 11745452199)) (lf 118211393167559) (lf 53332689952801)) (node (node (lf 7969714099905612644488) (lf 3424565) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 855785096552530070) (lf 123159530176596) (lf 855785096552530070) (lf 855785096552530070)) (lf 5302214727) (lf 62129454227497)) (node (node (lf 53330676293661) (lf 3482023) (lf 53330676293661) (lf 53330676293661)) (lf 68723570860085) (lf 119311441748119) (lf 139104396091565))) (node (node (node (lf 1122439) (lf 1135045110511911098) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 12080783412) (lf 1400875) (lf 1400875)) (lf 9445602264933595480224) (lf 105180088500219139439820828)) (node (node (lf 117108257235091) (lf 3383707) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318524526761) (lf 117659958689846) (lf 97318524526761) (lf 97318524526761)) (lf 128107668906183) (lf 141302345474265)) (node (node (lf 102815008776339) (lf 3178821) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524816023577) (lf 14362329174) (lf 66524816023577) (lf 66524816023577)) (lf 62127843434569) (lf 1117024664621220008)) (node (node (lf 11476967587) (lf 3473789) (lf 11476967587) (lf 11476967587)) (lf 139100906021045) (lf 66526963769431) (lf 69826572574767))) (node (node (node (lf 1679533) (lf 1153060609606910140) (lf 1679533) (lf 1679533)) (node (lf 1053937981860438178) (lf 102264782405656) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1613893) (lf 139103053717709)) (node (node (lf 84023517546408279781031942) (lf 3277077) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550856883) (lf 125356808634426) (lf 12550856883) (lf 12550856883)) (lf 120410416455883) (lf 1053967672365564066)) (node (node (lf 12684861595) (lf 3424597) (lf 12684861595) (lf 12684861595)) (node (lf 136901614280857) (lf 128658162139236) (lf 136901614280857) (lf 136901614280857)) (lf 8855378520966094717072) (lf 9224435015574619766954)) (node (node (lf 55528894341157) (lf 12885991488) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 123709622509721) (lf 141303419363505))) (node (node (node (lf 401425) (lf 70926889590849) (lf 401425) (lf 401425)) (node (lf 12685025453) (lf 102265856147496) (lf 12685025453) (lf 12685025453)) (lf 125908377182403) (lf 52232909938719)) (node (node (lf 31337759301641) (lf 3359011) (lf 31337759301641) (lf 31337759301641)) (node (lf 103916265447573) (lf 136352327729216) (lf 103916265447573) (lf 103916265447573)) (lf 6241755205) (lf 128108474179749)) (node (node (lf 10805829783) (lf 3539297) (lf 10805829783) (lf 10805829783)) (node (lf 105015911276715) (lf 16107159664) (lf 105015911276715) (lf 105015911276715)) (lf 1531272257522401300) (lf 68726792429645)) (node (node (lf 8412526040113757855876) (lf 16644087928) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691372719) (lf 52233044189211) (lf 1859795)))) (node (node (node (node (lf 1597603) (lf 140754200363224) (lf 1597603) (lf 1597603)) (node (lf 128104447402121) (lf 1106022) (lf 128104447402121) (lf 128104447402121)) (lf 106115691389089) (lf 53332555817045)) (node (node (lf 7748434236364146507923) (lf 1157561459784024256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 123157382692916) (lf 16040452263) (lf 16040452263)) (lf 963883583378350214) (lf 106389051217826615441096736)) (node (node (lf 1269787) (lf 3359035) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 131955623329876) (lf 1515577) (lf 1515577)) (lf 14027448519) (lf 136905372803301)) (node (node (lf 123708011454623) (lf 3408249) (lf 123708011454623) (lf 123708011454623)) (lf 35738221977629) (lf 122609976533143) (lf 9298240007368016167084))) (node (node (node (lf 1122313) (lf 1711438235534458940) (lf 1122313) (lf 1122313)) (node (lf 10994520702001000833058) (lf 14630469649) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5033730115) (lf 139103322218715)) (node (node (lf 99516339658901) (lf 3244301) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751766697) (lf 12214648886) (lf 106114751766697) (lf 106114751766697)) (lf 128107668906181) (lf 123709622460577)) (node (node (lf 981871590655615122) (lf 3424585) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 136901614297269) (lf 128657491050586) (lf 136901614297269) (lf 136901614297269)) (lf 62128917192781) (lf 1630363545496281130)) (node (node (lf 12013854883) (lf 3383707) (lf 12013854883) (lf 12013854883)) (lf 106115557138589) (lf 66526963769429) (lf 131957436268750))) (node (node (node (lf 647185) (lf 14093889002892771967038) (lf 647185) (lf 647185)) (node (lf 7315234859) (lf 117657945423896) (lf 7315234859) (lf 7315234859)) (lf 55531042021443) (lf 9298167940976811344028)) (node (node (lf 118208171548823) (lf 3408153) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550824083) (lf 136351925076026) (lf 12550824083) (lf 12550824083)) (lf 120410416439491) (lf 1603340847951945764)) (node (node (lf 14832378013) (lf 3359067) (lf 14832378013) (lf 14832378013)) (node (lf 7084382990303170461848) (lf 15301853284) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 14430150867) (lf 68727060930667)) (node (node (lf 125905424130211) (lf 14362386518) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956091) (lf 123709622493385) (lf 141303419347153))) (node (node (node (lf 1450129) (lf 70926621089889) (lf 1450129) (lf 1450129)) (node (lf 15906349229) (lf 117659019165736) (lf 15906349229) (lf 15906349229)) (lf 125908377247941) (lf 123710025195727)) (node (node (lf 84628054252200188107210760) (lf 3424553) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 846777897163571348) (lf 117661166649416) (lf 846777897163571348) (lf 846777897163571348)) (lf 14832738507) (lf 1044961022799544484)) (node (node (lf 12819095707) (lf 3457381) (lf 12819095707) (lf 12819095707)) (lf 7010609527555859234970) (lf 121510330785941) (lf 139104396091627)) (node (node (lf 96218610196643) (lf 139271) (lf 96218610196643) (lf 96218610196643)) (lf 864796144299327662) (lf 1558296054712582170) (lf 1040505))))) (node (node (node (node (node (lf 548883) (lf 1040471) (lf 548883) (lf 548883)) (node (lf 819747502366670982) (lf 12080701492) (lf 819747502366670982) (lf 819747502366670982)) (lf 1581121) (lf 122610245066907)) (node (node (lf 1812127763) (lf 141304224751809) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 128654135607336) (lf 7449485359) (lf 7449485359)) (lf 8412670172896167501956) (lf 122610245099679)) (node (node (lf 119307280507029) (lf 3195179) (lf 119307280507029) (lf 119307280507029)) (node (lf 101717107957911) (lf 128656283091016) (lf 101717107957911) (lf 101717107957911)) (lf 14832738501) (lf 62129454243941)) (node (node (lf 1318945) (lf 3457387) (lf 1318945) (lf 1318945)) (lf 9224227823600260169882) (lf 121510330671253) (lf 130307900350637))) (node (node (node (lf 565253) (lf 1153058409375531192) (lf 565253) (lf 565253)) (node (lf 128104447385737) (lf 16644104312) (lf 128104447385737) (lf 128104447385737)) (lf 106115557171377) (lf 51133398294557)) (node (node (lf 46732801122323) (lf 3227907) (lf 46732801122323) (lf 46732801122323)) (node (lf 62125695688745) (lf 136351522422836) (lf 62125695688745) (lf 62125695688745)) (lf 57729796874249) (lf 123710025212121)) (node (node (lf 50031738707987) (lf 3350935) (lf 50031738707987) (lf 50031738707987)) (node (lf 35737953558553) (lf 123159664394326) (lf 35737953558553) (lf 35737953558553)) (lf 16040714443) (lf 128108474212521)) (node (node (lf 7084274890716363292816) (lf 3539321) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570810909) (lf 999917328870719638) (lf 1957999))) (node (node (node (lf 7379454313395251101828) (lf 139105067180253) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129204227498147) (lf 15704342545) (lf 129204227498147) (lf 129204227498147)) (lf 15235326147) (lf 139103053766861)) (node (node (lf 7822122132367603810436) (lf 3211535) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8855301943827497320592) (lf 12214845494) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8560262142083443753096) (lf 9445746397715736690848)) (node (node (lf 4093878299) (lf 3195211) (lf 4093878299) (lf 4093878299)) (node (lf 136901614297257) (lf 15033221216) (lf 136901614297257) (lf 136901614297257)) (lf 123709085573321) (lf 131407411962059)) (node (node (lf 1351717) (lf 10201636888) (lf 1351717) (lf 1351717)) (lf 139100905971869) (lf 66526963769369) (lf 62129856946257))) (node (node (node (lf 1695879) (lf 70927023841345) (lf 1695879) (lf 1695879)) (node (lf 7315365933) (lf 128653061865496) (lf 7315365933) (lf 7315365933)) (lf 97926090784102505085681668) (lf 53332690034775)) (node (node (lf 118209782210711) (lf 3162395) (lf 118209782210711) (lf 118209782210711)) (node (lf 1387141674337476628) (lf 117660629778496) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 1053955576194228418) (lf 128108474425541)) (node (node (lf 1302559) (lf 3318163) (lf 1302559) (lf 1302559)) (node (lf 11584834534455803985946) (lf 1032294) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 14430134467) (lf 59930565189677)) (node (node (lf 125905692598437) (lf 15301910628) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705591) (lf 136903762026649) (lf 9445818464107210014896)))) (node (node (node (node (lf 1335429) (lf 712759) (lf 1335429) (lf 1335429)) (node (lf 57727112241161) (lf 13422878792) (lf 57727112241161) (lf 57727112241161)) (lf 96718788228421268288176160) (lf 9224371956933029675210)) (node (node (lf 12013707411) (lf 141303956250849) (lf 12013707411) (lf 12013707411)) (node (lf 11879702695) (lf 100067638165556) (lf 11879702695) (lf 11879702695)) (lf 56630151028807) (lf 1008928926440472734)) (node (node (lf 119307817394325) (lf 3211569) (lf 119307817394325) (lf 119307817394325)) (node (lf 100617327796375) (lf 13422805064) (lf 100617327796375) (lf 100617327796375)) (lf 1695823) (lf 62129454243881)) (node (node (lf 53330676293663) (lf 3408241) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311931) (lf 990909030104334484) (lf 132507057823949))) (node (node (node (lf 1613957) (lf 16846250203) (lf 1613957) (lf 1613957)) (node (lf 8560118005452542083208) (lf 10200743953) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7121298999747529801888) (lf 68725987057741)) (node (node (lf 46732801187861) (lf 3482023) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446957) (lf 105565330604086) (lf 62126769446957) (lf 62126769446957)) (lf 99135754527527676485861384) (lf 141302345490649)) (node (node (lf 102814874558611) (lf 3473729) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339638497305) (lf 131955757547606) (lf 31339638497305) (lf 31339638497305)) (lf 8781650092566125297862) (lf 1117024664621449416)) (node (node (lf 2885984291) (lf 3391869) (lf 2885984291) (lf 2885984291)) (lf 139101174472891) (lf 66526426882133) (lf 62129856897103))) (node (node (node (lf 9887797121271134814212) (lf 141304224522429) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167055019) (lf 92369177608216) (lf 129205167055019) (lf 129205167055019)) (lf 14161633475) (lf 123709890928797)) (node (node (lf 1237015) (lf 3490067) (lf 1237015) (lf 1237015)) (node (lf 12550840499) (lf 117660227125306) (lf 12550840499) (lf 12550840499)) (lf 12175256455500821782594) (lf 15369789603)) (node (node (lf 85837127663781805736280084) (lf 3342673) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 136902151184565) (lf 138553498501216) (lf 136902151184565) (lf 136902151184565)) (lf 132506252353741) (lf 9224444023324234498218)) (node (node (lf 29140078370853) (lf 12080685108) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401632412) (lf 136903762043093) (lf 111225898279995991730552880))) (node (node (node (lf 927837191354318982) (lf 70927023611969) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992683) (lf 10201579544) (lf 12684992683) (lf 12684992683)) (lf 125907571876035) (lf 69825498701911)) (node (node (lf 7896026205551422750854) (lf 3490077) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101716973740197) (lf 12885737536) (lf 101716973740197) (lf 101716973740197)) (lf 6241755211) (lf 125909316706469)) (node (node (lf 6375596055) (lf 3473761) (lf 6375596055) (lf 6375596055)) (node (lf 103916399648939) (lf 15704506474) (lf 103916399648939) (lf 103916399648939)) (lf 1744981) (lf 62129722662957)) (node (node (lf 8412490009117514285188) (lf 15704563818) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691405495) (lf 8265118743802991411352) (lf 2056419)))) (node (node (node (node (lf 1597575) (lf 141303956185273) (lf 1597575) (lf 1597575)) (node (lf 89464347826477860678565896) (lf 15033491552) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691421857) (lf 9224362949183415074970)) (node (node (lf 14161207443) (lf 1157563659344281792) (lf 14161207443) (lf 14161207443)) (node (lf 12819226795) (lf 116560312827956) (lf 12819226795) (lf 12819226795)) (lf 118211393151171) (lf 70925010329633)) (node (node (lf 7969822186296669536392) (lf 3473717) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 828762948696850582) (lf 125358553464916) (lf 828762948696850582) (lf 828762948696850582)) (lf 6375989319) (lf 66527500738633)) (node (node (lf 53330676293657) (lf 3506545) (lf 53330676293657) (lf 53330676293657)) (lf 68723570860077) (lf 122610110881943) (lf 139104127590605))) (node (node (node (lf 1237127) (lf 2072701) (lf 1237127) (lf 1237127)) (node (lf 58827831877675) (lf 12215001142) (lf 58827831877675) (lf 58827831877675)) (lf 9445602264933327044768) (lf 105181121517887267174711324)) (node (node (lf 99516339626131) (lf 3227913) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751783085) (lf 119858981978166) (lf 106114751783085) (lf 106114751783085)) (lf 128106595147913) (lf 123709890961569)) (node (node (lf 120409073901723) (lf 3227973) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115288719541) (lf 123159932829786) (lf 106115288719541) (lf 106115288719541)) (lf 62128917192783) (lf 9150666052578913616040)) (node (node (lf 12013838499) (lf 3506557) (lf 12013838499) (lf 12013838499)) (lf 139100906021037) (lf 53332287348761) (lf 69826438324327))) (node (node (node (lf 918828892453732484) (lf 1153060609606779068) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053944579064430763) (lf 105563317338136) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 46734143692867) (lf 139103053717661)) (node (node (lf 100615582834835) (lf 3211543) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282388643) (lf 12483084346) (lf 12282388643) (lf 12282388643)) (lf 129206509478091) (lf 1876069)) (node (node (lf 14832345243) (lf 3473749) (lf 14832345243) (lf 14832345243)) (node (lf 136902151184553) (lf 131956697071716) (lf 136902151184553) (lf 136902151184553)) (lf 8855446076609906966672) (lf 9224444022773874507946)) (node (node (lf 88255274378863047984037892) (lf 13422362629) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356244535) (lf 136903762043081) (lf 141303419347177))) (node (node (node (lf 663569) (lf 70926889525345) (lf 663569) (lf 663569)) (node (lf 15906250925) (lf 105564391079976) (lf 15906250925) (lf 15906250925)) (lf 117111747322053) (lf 69825364451407)) (node (node (lf 31338296188937) (lf 3227941) (lf 31338296188937) (lf 31338296188937)) (node (lf 101716973625493) (lf 138551351017536) (lf 101716973625493) (lf 101716973625493)) (lf 7315628109) (lf 130307497435301)) (node (node (lf 12819112095) (lf 3375461) (lf 12819112095) (lf 12819112095)) (node (lf 105015911276699) (lf 138555109113976) (lf 105015911276699) (lf 105015911276699)) (lf 1531274456545656852) (lf 68726792429613)) (node (node (lf 1368103) (lf 16912523388) (lf 1368103) (lf 1368103)) (lf 106115691372703) (lf 1558297154291458122) (lf 1859763)))) (node (node (node (node (lf 873787397950718084) (lf 140754200363192) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101716705222821) (lf 15704342535) (lf 101716705222821) (lf 101716705222821)) (lf 141300197744825) (lf 68725987057755)) (node (node (lf 1220629) (lf 3162371) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 125356405981236) (lf 16040583343) (lf 16040583343)) (lf 963883583311200390) (lf 106390194929471084095537184)) (node (node (lf 32437673631771) (lf 3391803) (lf 32437673631771) (lf 32437673631771)) (node (lf 35737953558581) (lf 136353669906516) (lf 35737953558581) (lf 35737953558581)) (lf 14966989007) (lf 132506789388489)) (node (node (lf 106113677893785) (lf 3424633) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311925) (lf 999917878962176198) (lf 8855504637150434525356))) (node (node (node (lf 40134926082057) (lf 1711438235534327868) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736874783114616866) (lf 15033171985) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5033746499) (lf 123709890977949)) (node (node (lf 117108525703317) (lf 3260685) (lf 117108525703317) (lf 117108525703317)) (node (lf 132504104607917) (lf 128655075131446) (lf 132504104607917) (lf 132504104607917)) (lf 128106595131529) (lf 9445746397716005191888)) (node (node (lf 981886983952629915) (lf 3457353) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115288719529) (lf 131956025983066) (lf 106115288719529) (lf 106115288719529)) (lf 62128917192777) (lf 131407546245291)) (node (node (lf 15235080355) (lf 3408255) (lf 15235080355) (lf 15235080355)) (lf 139101174472885) (lf 53332287332377) (lf 131957436268718))) (node (node (node (lf 385055) (lf 2105473) (lf 385055) (lf 385055)) (node (lf 3288703013) (lf 119856968712216) (lf 3288703013) (lf 3288703013)) (lf 46734412161093) (lf 9298167940976811278492)) (node (node (lf 118209782161559) (lf 3424537) (lf 118209782161559) (lf 118209782161559)) (node (lf 6863008549520194945170) (lf 138550948364346) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 129206509461699) (lf 1603338648727093284)) (node (node (lf 12684861589) (lf 3391835) (lf 12684861589) (lf 12684861589)) (node (lf 1531963) (lf 15704342630) (lf 1531963) (lf 1531963)) (lf 14698586323) (lf 62129722712141)) (node (node (lf 99517413499043) (lf 14630469637) (lf 99517413499043) (lf 99517413499043)) (lf 35738356211759) (lf 136904298930389) (lf 141303419314385))) (node (node (node (lf 1712273) (lf 70926620958785) (lf 1712273) (lf 1712273)) (node (lf 8707709976289488486564) (lf 119858042454056) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7822338331541218279556) (lf 123710025195679)) (node (node (lf 84628054252200188107194376) (lf 3457321) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 828761849185206420) (lf 119860189937736) (lf 828761849185206420) (lf 828761849185206420)) (lf 15906480331) (lf 1062975421309026468)) (node (node (lf 14966579355) (lf 3506533) (lf 14966579355) (lf 14966579355)) (lf 9224227824150620029098) (lf 117112149942421) (lf 132507057873101)) (node (node (lf 100616656707747) (lf 10200743943) (lf 100616656707747) (lf 100616656707747)) (lf 864796144299327646) (lf 122610379350227) (lf 991335))))) (node (node (node (node (node (lf 548899) (lf 1040439) (lf 548899) (lf 548899)) (node (lf 819750800968704134) (lf 12214919222) (lf 819750800968704134) (lf 819750800968704134)) (lf 70922862583841) (lf 138003676356811)) (node (node (lf 1234000593027235859) (lf 141304224686305) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 4228243499) (lf 131952670539816) (lf 4228243499) (lf 4228243499)) (lf 1630279) (lf 1008928926708973774)) (node (node (lf 101715631349911) (lf 3309867) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015777091735) (lf 131954818023496) (lf 105015777091735) (lf 105015777091735)) (lf 15906480325) (lf 57731273498697)) (node (node (lf 35736342749213) (lf 3342701) (lf 35736342749213) (lf 35736342749213)) (lf 1548349) (lf 990910679573217476) (lf 139104127639757))) (node (node (node (lf 1122437) (lf 16980599019) (lf 1122437) (lf 1122437)) (node (lf 101716705222793) (lf 16912539772) (lf 101716705222793) (lf 101716705222793)) (lf 106115557171361) (lf 53332555767885)) (node (node (lf 29139004497941) (lf 3260675) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446959) (lf 138550545711156) (lf 62126769446959) (lf 62126769446959)) (lf 99135754527527676485877828) (lf 141302345490653)) (node (node (lf 10404224882845128286226) (lf 3375425) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339772715033) (lf 125358687682646) (lf 31339772715033) (lf 31339772715033)) (lf 14966972615) (lf 136905372803273)) (node (node (lf 8264866511433774596240) (lf 3187075) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557187765) (lf 1777753) (lf 62129856929895))) (node (node (node (lf 237585) (lf 139105067180221) (lf 237585) (lf 237585)) (node (lf 129205167038635) (lf 16107044881) (lf 129205167038635) (lf 129205167038635)) (lf 13624729795) (lf 139103053766813)) (node (node (lf 7822230218758660702340) (lf 3244303) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8855301943827497287824) (lf 105565599039546) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1663051) (lf 9445746396616225063072)) (node (node (lf 6241361947) (lf 3342667) (lf 6241361947) (lf 6241361947)) (node (lf 136901614297241) (lf 128657893703776) (lf 136901614297241) (lf 136901614297241)) (lf 132505178595529) (lf 131407411962027)) (node (node (lf 29139809902627) (lf 11274616837) (lf 29139809902627) (lf 29139809902627)) (lf 7084401006900703232156) (lf 66526426767385) (lf 111225898279995991999184976))) (node (node (node (lf 1433759) (lf 70927023808577) (lf 1433759) (lf 1433759)) (node (lf 90673421238059478307651620) (lf 131951596797976) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 97926681079912863791333380) (lf 53332690034767)) (node (node (lf 6715326495144419672198) (lf 3244315) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1387139475112755220) (lf 119859653066816) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1679437) (lf 128108474425509)) (node (node (lf 2214846487) (lf 3375457) (lf 2214846487) (lf 2214846487)) (node (lf 1414163272302936090) (lf 131957099724906) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 14430134419) (lf 68726792478765)) (node (node (lf 125906229469349) (lf 835589) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705583) (lf 136904298930377) (lf 8892402629997261095088)))) (node (node (node (node (lf 1597573) (lf 2039929) (lf 1597573) (lf 1597573)) (node (lf 89464347826477860678582308) (lf 14228185172) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 96718788228421268019740704) (lf 8191345281055680184474)) (node (node (lf 14161191059) (lf 141303956250817) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 102266661453876) (lf 12819243183) (lf 12819243183)) (lf 56630687899719) (lf 1004422578034032798)) (node (node (lf 101715094446217) (lf 3375413) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015642742935) (lf 117661971955796) (lf 105015642742935) (lf 105015642742935)) (lf 5436465227) (lf 57731273269289)) (node (node (lf 35736342732825) (lf 3441009) (lf 35736342732825) (lf 35736342732825)) (lf 33539064504365) (lf 990910679573102740) (lf 132507057823917))) (node (node (node (lf 73735) (lf 16846250171) (lf 73735) (lf 73735)) (node (lf 8560118009301034123400) (lf 10201735192) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933595545776) (lf 68725987057693)) (node (node (lf 83418980732527781374738436) (lf 3514795) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62126769446953) (lf 109963377180726) (lf 62126769446953) (lf 62126769446953)) (lf 128106595147973) (lf 141302345490593)) (node (node (lf 120407060603027) (lf 3522881) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279119897) (lf 136353804124246) (lf 66524279119897) (lf 66524279119897)) (lf 1712209) (lf 1117024664621449384)) (node (node (lf 1306066984232058915) (lf 3416479) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 103916399665325) (lf 48934106603545) (lf 62129856897071))) (node (node (node (lf 1417373) (lf 139104127525053) (lf 1417373) (lf 1417373)) (node (lf 129205167022243) (lf 98966247473176) (lf 129205167022243) (lf 129205167022243)) (lf 15235375299) (lf 139103322218701)) (node (node (lf 47830433718291) (lf 3522835) (lf 47830433718291) (lf 47830433718291)) (node (lf 12148170915) (lf 119859250413626) (lf 12148170915) (lf 12148170915)) (lf 12175328513094859710530) (lf 15772442819)) (node (node (lf 10805813403) (lf 3375445) (lf 10805813403) (lf 10805813403)) (node (lf 101716973658265) (lf 15033417824) (lf 101716973658265) (lf 101716973658265)) (lf 132506252353737) (lf 8781713157805590528170)) (node (node (lf 55528357437477) (lf 12214902838) (lf 55528357437477) (lf 55528357437477)) (lf 9298010295745849426076) (lf 119311441764505) (lf 111225898279994892218925104))) (node (node (node (lf 139273) (lf 70926889590897) (lf 139273) (lf 139273)) (node (lf 15906218155) (lf 98967321215016) (lf 15906218155) (lf 15906218155)) (lf 117111747289283) (lf 69825498701855)) (node (node (lf 1253401) (lf 3408159) (lf 1253401) (lf 1253401)) (node (lf 101716973740181) (lf 128655746220096) (lf 101716973740181) (lf 101716973740181)) (lf 5436448837) (lf 130307766132933)) (node (node (lf 86441664369572614550798358) (lf 3490145) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 103916399648923) (lf 136355548954736) (lf 103916399648923) (lf 103916399648923)) (lf 1531274456747122756) (lf 68727060930637)) (node (node (lf 8412526037914533249156) (lf 16107044869) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691405487) (lf 9150593986187708924056) (lf 2056403)))) (node (node (node (node (lf 1335443) (lf 141303956054201) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 15301927012) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744829) (lf 9224371956382669815962)) (node (node (lf 12013756563) (lf 1157563659344150720) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 117659824472116) (lf 16040452267) (lf 16040452267)) (lf 927851487757353094) (lf 53332555735073)) (node (node (lf 7969822190145161576584) (lf 3506485) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 855785096552431766) (lf 14227914836) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449862223) (lf 57731139051561)) (node (node (lf 87046200935750735069642768) (lf 3539313) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570860061) (lf 119311441649815) (lf 139104127590573))) (node (node (node (lf 1368199) (lf 68726792364093) (lf 1368199) (lf 1368199)) (node (lf 58827831894059) (lf 13422362641) (lf 58827831894059) (lf 58827831894059)) (lf 9445602263833815416992) (lf 123709890978005)) (node (node (lf 117108525670547) (lf 3178765) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751783081) (lf 123157516910646) (lf 106114751783081) (lf 106114751783081)) (lf 119311039013061) (lf 141302345474257)) (node (node (lf 120409073868947) (lf 3342661) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107974313) (lf 125358956118106) (lf 101717107974313) (lf 101717107974313)) (lf 53331750395977) (lf 1925227)) (node (node (lf 15235063971) (lf 3539325) (lf 15235063971) (lf 15235063971)) (lf 139100906021021) (lf 48934106505241) (lf 132507192090831))) (node (node (node (lf 253969) (lf 1139548160517701820) (lf 253969) (lf 253969)) (node (lf 3288703019) (lf 109961363914776) (lf 3288703019) (lf 3288703019)) (lf 55530236715075) (lf 9298167940976811344076)) (node (node (lf 118207768879251) (lf 3277079) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282388627) (lf 128655343566906) (lf 12282388627) (lf 12282388627)) (lf 120410282221763) (lf 59930162274341)) (node (node (lf 10805813397) (lf 3490133) (lf 10805813397) (lf 10805813397)) (node (lf 136902151184537) (lf 136354743648356) (lf 136902151184537) (lf 136902151184537)) (lf 8855446076609906933904) (lf 1941613)) (node (node (lf 95119098552483) (lf 13422862408) (lf 95119098552483) (lf 95119098552483)) (lf 35738356244527) (lf 119311441666201) (lf 132507057856721))) (node (node (node (lf 1187977) (lf 70926889525313) (lf 1187977) (lf 1187977)) (node (lf 12684992677) (lf 109962437656616) (lf 12684992677) (lf 12684992677)) (lf 125907840344261) (lf 69825364451359)) (node (node (lf 84628054252200188107210772) (lf 3309861) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103915996881045) (lf 12885934144) (lf 103915996881045) (lf 103915996881045)) (lf 14027432139) (lf 1062977070778040516)) (node (node (lf 14966595743) (lf 3391845) (lf 14966595743) (lf 14966595743)) (node (lf 105015911211163) (lf 16644030584) (lf 105015911211163) (lf 105015911211163)) (lf 12544200349672429617172) (lf 110016382146554406048989228)) (node (node (lf 56627600613411) (lf 1032197) (lf 56627600613411) (lf 56627600613411)) (lf 105015911309487) (lf 1558297154291458074) (lf 1728691)))) (node (node (node (node (lf 73733) (lf 140754200232120) (lf 73733) (lf 73733)) (node (lf 128104984289445) (lf 15704580202) (lf 128104984289445) (lf 128104984289445)) (lf 106115691323553) (lf 53332555816989)) (node (node (lf 29138736029715) (lf 3187075) (lf 29138736029715) (lf 29138736029715)) (node (lf 8781505959783715651750) (lf 12080431156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1646665) (lf 106390194929471084095471648)) (node (node (lf 50029859676187) (lf 3440955) (lf 50029859676187) (lf 50029859676187)) (node (lf 31339772813353) (lf 138552693194836) (lf 31339772813353) (lf 31339772813353)) (lf 16040730831) (lf 132506789388457)) (node (node (lf 123705863938201) (lf 3449251) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311917) (lf 999917878962176150) (lf 9298240007368015970476))) (node (node (node (lf 79790579942186610048679940) (lf 1711436585126035516) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102816082665643) (lf 15033573472) (lf 102816082665643) (lf 102816082665643)) (lf 13356277955) (lf 121510733455565)) (node (node (lf 117110136316053) (lf 3293453) (lf 117110136316053) (lf 117110136316053)) (node (lf 132504104607913) (lf 131953610063926) (lf 132504104607913) (lf 132504104607913)) (lf 7969930299079227113608) (lf 8302034753247350751392)) (node (node (lf 981886983818403986) (lf 3490121) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115288719513) (lf 138553095848026) (lf 106115288719513) (lf 106115288719513)) (lf 101553310987325458780586000) (lf 130307900334251)) (node (node (lf 12013887651) (lf 3441023) (lf 12013887651) (lf 12013887651)) (lf 139101174472877) (lf 66526426865737) (lf 131957436039342))) (node (node (node (lf 9961593105864873607174) (lf 70927023841401) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315267629) (lf 123155503644696) (lf 7315267629) (lf 7315267629)) (lf 55530505183301) (lf 9298154428528259072156)) (node (node (lf 100615985488019) (lf 3473689) (lf 100615985488019) (lf 100615985488019)) (node (lf 1482805) (lf 12483280954) (lf 1482805) (lf 1482805)) (lf 129207314800843) (lf 1603340847750348836)) (node (node (lf 14832345237) (lf 3440987) (lf 14832345237) (lf 14832345237)) (node (lf 34638710399003) (lf 16107044966) (lf 34638710399003) (lf 34638710399003)) (lf 14295916739) (lf 62129722712109)) (node (node (lf 125905692565667) (lf 15033171973) (lf 125905692565667) (lf 125905692565667)) (lf 69823350956087) (lf 123709622493337) (lf 141303419314353))) (node (node (node (lf 1204243) (lf 70926084087873) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 123156577386536) (lf 1433647) (lf 1433647)) (lf 8412634141899923931268) (lf 123710025162959)) (node (node (lf 88520954929301) (lf 3506473) (lf 88520954929301) (lf 88520954929301)) (node (lf 846776247694688404) (lf 123158724870216) (lf 846776247694688404) (lf 846776247694688404)) (lf 14027432133) (lf 1062977070777794724)) (node (node (lf 12819095703) (lf 3539301) (lf 12819095703) (lf 12819095703)) (lf 9224227824150620029082) (lf 121510599237829) (lf 132507057873069)) (node (node (lf 100617059377319) (lf 10201653272) (lf 100617059377319) (lf 100617059377319)) (lf 864796144299262110) (lf 122610379350219) (lf 991319))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 843863) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 819750800901554310) (lf 12886007872) (lf 819750800901554310) (lf 819750800901554310)) (lf 96718788228421268288241712) (lf 122610245001371)) (node (node (lf 10134659219) (lf 141304224686273) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 138549740404776) (lf 4228243495) (lf 4228243495)) (lf 56629748359235) (lf 1008928926708973726)) (node (node (lf 101715094462601) (lf 3457325) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107859607) (lf 136352864600136) (lf 101717107859607) (lf 101717107859607)) (lf 15906611405) (lf 57731273498665)) (node (node (lf 35736342749209) (lf 3285391) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026805) (lf 990910679573217428) (lf 139104127639725))) (node (node (node (lf 1220741) (lf 16980599003) (lf 1220741) (lf 1220741)) (node (lf 128105521225897) (lf 1032199) (lf 128105521225897) (lf 128105521225897)) (lf 106115557105825) (lf 68725987057749)) (node (node (lf 46731190542357) (lf 3326211) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416605737) (lf 12080627764) (lf 35737416605737) (lf 35737416605737)) (lf 99135754527523827993837576) (lf 123710025212065)) (node (node (lf 10404368998033204142098) (lf 3408193) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35737953542185) (lf 14362132566) (lf 35737953542185) (lf 35737953542185)) (lf 16040714439) (lf 136905372803241)) (node (node (lf 8265006124671624773776) (lf 3219847) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557187757) (lf 53332287348821) (lf 69826572574827))) (node (node (node (lf 368657) (lf 141304224653533) (lf 368657) (lf 368657)) (node (lf 102816082649251) (lf 1032209) (lf 102816082649251) (lf 102816082649251)) (lf 14161600707) (lf 123709890928845)) (node (node (lf 7822230220957683957892) (lf 3260687) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8855301943827363070096) (lf 109963645616186) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 58829979623499) (lf 15772459235)) (node (node (lf 4093911069) (lf 3178833) (lf 4093911069) (lf 4093911069)) (node (lf 106115288703145) (lf 131956428636256) (lf 106115288703145) (lf 106115288703145)) (lf 132506252353743) (lf 129207851638955)) (node (node (lf 55528088969251) (lf 11275378728) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808194401697964) (lf 123709622509781) (lf 111225898279995991999184944))) (node (node (node (lf 1695903) (lf 70927023743073) (lf 1695903) (lf 1695903)) (node (lf 11879686315) (lf 136349643374616) (lf 11879686315) (lf 11879686315)) (lf 97926681115943859833552900) (lf 69825498701915)) (node (node (lf 7895918115861830975622) (lf 3277083) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1387141674136010772) (lf 123158187999296) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 5436448843) (lf 130307497681093)) (node (node (lf 4228128799) (lf 3408225) (lf 4228128799) (lf 4228128799)) (node (lf 105016045559979) (lf 136355146301546) (lf 105016045559979) (lf 105016045559979)) (lf 14698569923) (lf 68727060930661)) (node (node (lf 125906229502117) (lf 1089638) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705567) (lf 136904298930329) (lf 9445818464107209818288)))) (node (node (node (node (lf 1204359) (lf 13872528070709319761976) (lf 1204359) (lf 1204359)) (node (lf 89464347826474012186542088) (lf 14362402902) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 96718788228420168508112928) (lf 9224371956933029675162)) (node (node (lf 10403111059) (lf 141303956119745) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 105565196386356) (lf 16040468655) (lf 16040468655)) (lf 118210990497987) (lf 1843297)) (node (node (lf 119307280490633) (lf 3391797) (lf 119307280490633) (lf 119307280490633)) (node (lf 855785096552530086) (lf 119860995244116) (lf 855785096552530086) (lf 855785096552530086)) (lf 7449747535) (lf 62129454227529)) (node (node (lf 53328528777241) (lf 3457393) (lf 53328528777241) (lf 53328528777241)) (lf 33539064504349) (lf 1761367) (lf 139104396091597))) (node (node (node (lf 188423) (lf 16846119099) (lf 188423) (lf 188423)) (node (lf 8560118009301034107016) (lf 12080021521) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933595545760) (lf 68725718556749)) (node (node (lf 99516071190675) (lf 3547567) (lf 99516071190675) (lf 99516071190675)) (node (lf 91880723694654925561987088) (lf 116560447045686) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 110514274869385) (lf 123709890961617)) (node (node (lf 120409073885339) (lf 3547567) (lf 120409073885339) (lf 120409073885339)) (node (lf 35737953443865) (lf 138552827412566) (lf 35737953443865) (lf 35737953443865)) (lf 53331750412361) (lf 1080992018976014504)) (node (node (lf 11208532131) (lf 3441021) (lf 11208532131) (lf 11208532131)) (lf 103916399665309) (lf 53332287348809) (lf 69826572574799))) (node (node (node (lf 1679517) (lf 1153060609606910172) (lf 1679517) (lf 1679517)) (node (lf 837765199746654370) (lf 100065759117336) (lf 837765199746654370) (lf 837765199746654370)) (lf 8338874188302428700867) (lf 139103322218653)) (node (node (lf 47830836387863) (lf 3227925) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148170899) (lf 123157785346106) (lf 12148170899) (lf 12148170899)) (lf 113813212455107) (lf 15772442787)) (node (node (lf 10537361557) (lf 3391829) (lf 10537361557) (lf 10537361557)) (node (lf 136901614280873) (lf 15301656676) (lf 136901614280873) (lf 136901614280873)) (lf 8265082710607389065360) (lf 9224444023324234301610)) (node (node (lf 55528894308389) (lf 12885426181) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808193998979228) (lf 136904298930391) (lf 132507192074417))) (node (node (node (lf 270353) (lf 70926889590881) (lf 270353) (lf 270353)) (node (lf 11879686309) (lf 100066832859176) (lf 11879686309) (lf 11879686309)) (lf 125907840311491) (lf 69825364451415)) (node (node (lf 18143619768329) (lf 3277089) (lf 18143619768329) (lf 18143619768329)) (node (lf 103915996995733) (lf 131954281152576) (lf 103915996995733) (lf 103915996995733)) (lf 6241787981) (lf 130307766132901)) (node (node (lf 10805829787) (lf 3514795) (lf 10805829787) (lf 10805829787)) (node (lf 103916399583387) (lf 138554572243056) (lf 103916399583387) (lf 103916399583387)) (lf 1531274456747122708) (lf 68727060930605)) (node (node (lf 8412526040113556504708) (lf 16107217008) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691405471) (lf 1794139) (lf 2056371)))) (node (node (node (node (lf 1597587) (lf 136904835801273) (lf 1597587) (lf 1597587)) (node (lf 128105521160359) (lf 835591) (lf 128105521160359) (lf 128105521160359)) (lf 106115691389105) (lf 1810525)) (node (node (lf 14161240211) (lf 1157563658807279808) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 119858847760436) (lf 12819226791) (lf 12819226791)) (lf 963880284776317062) (lf 106390194929471084095537232)) (node (node (lf 7969822190145161560200) (lf 3522869) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 855784546461073558) (lf 128657088397396) (lf 855784546461073558) (lf 855784546461073558)) (lf 14027448523) (lf 62129453998121)) (node (node (lf 123705863954585) (lf 3252619) (lf 123705863954585) (lf 123705863954585)) (lf 35738221977645) (lf 122609976631447) (lf 9298240007368016167116))) (node (node (node (lf 1630343) (lf 1711438235534458972) (lf 1630343) (lf 1630343)) (node (lf 58827831861283) (lf 14227767313) (lf 58827831861283) (lf 58827831861283)) (lf 4765294659) (lf 123709890977997)) (node (node (lf 117110136283283) (lf 3195149) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607919) (lf 125356540198966) (lf 132504104607919) (lf 132504104607919)) (lf 128107132035269) (lf 141302345474209)) (node (node (lf 837756402579759250) (lf 3408201) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101717107974297) (lf 14630568026) (lf 101717107974297) (lf 101717107974297)) (lf 62127843418185) (lf 1630363545496281162)) (node (node (lf 11476983971) (lf 3359103) (lf 11476983971) (lf 11476983971)) (lf 106115557138605) (lf 53332287332425) (lf 132507192090799))) (node (node (node (lf 385041) (lf 1153060608667254972) (lf 385041) (lf 385041)) (node (lf 3020251173) (lf 116558433779736) (lf 3020251173) (lf 3020251173)) (lf 46734412128323) (lf 8265136760400524181660)) (node (node (lf 100615985504407) (lf 3375385) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550824099) (lf 131953878499386) (lf 12550824099) (lf 12550824099)) (lf 129207314784459) (lf 1603340847951945796)) (node (node (lf 12684894365) (lf 3539285) (lf 12684894365) (lf 12684894365)) (node (lf 136901614182553) (lf 138553766936676) (lf 136901614182553) (lf 136901614182553)) (lf 8855446076609772716176) (lf 62129722712165)) (node (node (lf 99517145063587) (lf 14228168788) (lf 99517145063587) (lf 99517145063587)) (lf 35738356244511) (lf 136903762043033) (lf 132507057856689))) (node (node (node (lf 1319057) (lf 70926889394241) (lf 1319057) (lf 1319057)) (node (lf 15906218149) (lf 116559507521576) (lf 15906218149) (lf 15906218149)) (lf 125908377215173) (lf 123710025195735)) (node (node (lf 84628054252196339615170568) (lf 3408169) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 846777897163571364) (lf 116561655005256) (lf 846777897163571364) (lf 846777897163571364)) (lf 13758980293) (lf 1062977070778040484)) (node (node (lf 10671579287) (lf 3424613) (lf 10671579287) (lf 10671579287)) (node (lf 102816351084699) (lf 16912466044) (lf 102816351084699) (lf 102816351084699)) (lf 119311307530437) (lf 132507057873125)) (node (node (lf 56628540153895) (lf 1089662) (lf 56628540153895) (lf 56628540153895)) (lf 105015911309471) (lf 12765570287955624935450) (lf 137454121795762)))) (node (node (node (node (lf 172037) (lf 136904768684216) (lf 172037) (lf 172037)) (node (lf 101716168319113) (lf 16107044871) (lf 101716168319113) (lf 101716168319113)) (lf 141300197744817) (lf 51133398294605)) (node (node (lf 46730922074131) (lf 3195139) (lf 46730922074131) (lf 46730922074131)) (node (lf 1450033) (lf 128654940913716) (lf 1450033) (lf 1450033)) (lf 48933703852101) (lf 106390194929471083827036192)) (node (node (lf 50031738724379) (lf 3522875) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339772813337) (lf 14228111444) (lf 31339772813337) (lf 31339772813337)) (lf 13893198023) (lf 136904835899593)) (node (node (lf 123708011454621) (lf 3473785) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311901) (lf 972895731106496662) (lf 9298226494919463764140))) (node (node (node (lf 6198790635083801870468) (lf 141304224768237) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129204361732267) (lf 835601) (lf 129204361732267) (lf 129204361732267)) (lf 13624713411) (lf 139103053766869)) (node (node (lf 117110136348821) (lf 3326221) (lf 117110136348821) (lf 117110136348821)) (node (lf 7084346957107568115856) (lf 136351656640566) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8560262138234951729288) (lf 9445746397716005191840)) (node (node (lf 1286173) (lf 3539273) (lf 1286173) (lf 1286173)) (node (lf 136902151184567) (lf 14630764634) (lf 136902151184567) (lf 136902151184567)) (lf 123709085573325) (lf 138004616011979)) (node (node (lf 15235113123) (lf 3539327) (lf 15235113123) (lf 15235113123)) (lf 139101174472861) (lf 48933972287513) (lf 131407344681134))) (node (node (node (lf 1302663) (lf 70927023841393) (lf 1302663) (lf 1302663)) (node (lf 4094009381) (lf 125354526933016) (lf 4094009381) (lf 4094009381)) (lf 55531042054213) (lf 9298167940976408625308)) (node (node (lf 118208171532435) (lf 3490073) (lf 118208171532435) (lf 118208171532435)) (node (lf 33538661720085) (lf 109964048269376) (lf 33538661720085) (lf 33538661720085)) (lf 129207314768067) (lf 13134568226422339960868)) (node (node (lf 14832607389) (lf 3277149) (lf 14832607389) (lf 14832607389)) (node (lf 1414164371881812010) (lf 16643981414) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 14295916691) (lf 68726792478821)) (node (node (lf 125906229436579) (lf 15033475168) (lf 125906229436579) (lf 125906229436579)) (lf 69823350956079) (lf 136903762026697) (lf 132506789224625))) (node (node (node (lf 1543675923) (lf 141304224751857) (lf 1543675923) (lf 1543675923)) (node (lf 3288719403) (lf 125355600674856) (lf 3288719403) (lf 3288719403)) (lf 8412670170696942895236) (lf 123710025162911)) (node (node (lf 84122774184073) (lf 3522857) (lf 84122774184073) (lf 84122774184073)) (node (lf 846777897163456660) (lf 125357748158536) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832771277) (lf 61029808136231)) (node (node (lf 14966579351) (lf 3359083) (lf 14966579351) (lf 14966579351)) (lf 9224227824150619963546) (lf 121510599237781) (lf 139104127639781)) (node (node (lf 100617059360931) (lf 11275395112) (lf 100617059360931) (lf 100617059360931)) (lf 864796144030826654) (lf 138003676373211) (lf 991287))))))
set_option maxRecDepth 524288 in
private def p1866862 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ce267fc5af19fd34ee1e8830e9a731b1c41687f68b8b171440749ab935620da69bc39b1075263e4c8898e9a6b14ec2524d3385961fda5f5c5590b3525564aa8beb05c52316462805c9337064c43d869b1336203a4b6c96f12d934c63ac88369a5f1d5c36c4b8f8fea137c5c783770c2934b60e186d89a570e4441d4d29936a245c1704d278f7a1d22692c2cb06f9348e05e81169a43064c1cd8d1f8d3620ec68ecc1912cd346e1a281149a3304642fa4d138136344a68bc0b705f9345606d8c0a9a2711442c44d1199f61fda687c1cf0db134362eb8c769a171d5436b4d098ba6207a683c5bb1a0b064c34d4d0381520b92680c5b719ff14ec34b4cfd839e0b845f08bc499f7005400b86d09893259c34d499b9892266a108c2ad042133e61a8811699ef025c09c4cf5855a1f1a679c45f0ad933c6439883699df06d43fb4ced8ad204da675c343062522a645489510add33a61a7881a99cf209c31c8852925b138c30a48af915e24b2672cc311079292629d88730f992906520880114912df65be897699c70ce416482f699c314ec3e24cdf90fa14ec3e64cdd8c5215ba66dc61708a2162a66cc75f1071335e3b084610dad335622f8570913f269c44f48c39186017212fc25f04b6103a669c0a90ae133461c38408999f18642b648b5916a012a666c83b199726bc454891105c53326054856e8e271c4c663c45f0dad33161cd82e299871c3c660c0a9113b2fcc36b489b913a226a65fc0a905c532f622f8cbb8dae2fc42b64c25905615846124cb9846608dc2fa85f3023e048c26484c7171932de0e78cb1196b2f8436c4cb390d20f6442c4cb18152073c19582e4928326944a043c9887e13dc24043c7879201341e34caf8ab6183a656c85310a2194c62c4cab812203925fec3bf17f932a628084fd0de9329e19d830e994b2eac270479f8a0e014c327879e9947140c23d4ca19682173c5924c9f993e2bf42e78af8993f174c2f28b22993b140c2404c8d991a327453a871115fd327638b870f14fd326e585871516b132366468b52992f324c3c98795192d326664987910f1e325e5cb8053192b0efc4294c93909e21441de8b9699230cac01d80fa991f2cc42e58b1e991b2c1438a8a849917322c58087151501322e382870714e92e5e3228b9699130eec17c4c878fe21622605c5cd181530f60ac85071879321623586f8990707ec189493b932224ea640c7550de931fe356811498fb09d40294c7b86a2206a63cc1f306252fee2eb881e92f32fec49b48ab92f222ac48982e498ef0d4440e4c75855a084a639c6c70fed31c615a842a983f008c00f8c1e98df0b2c1d282f698db0e441b04c6b8a761a7a634c7f30e9530fe2b08c3e9897312c2ba494f929e26b44b34c67887a1252632c82b0fed318e19c881e8f171e2c02948ff915e23fa47cc99d11f131860c0829707f9317e62b883a98bb2fcc5e24c5b88ee1bd262cc78f1879315e5be891098632df44a849cf87d630c24e2c0230042007440e881906860cfc38087250e3e27144e789ed13c20ab410986db18ab25d447b4c53936e2592628c2e9189f243c46c4c4d852e01aa625c9510d4231264548968988f20044f24c4586722072621c90f124d31061a5881c921f26b44874c3f8cee16724bac9ad12e930f63c8805291bf25bc46f4c3b8e4a2062471c9a511c530e63948be4986f1d9c38186d8986b0eec199842e98670ec41be4c3185a20c42617c2f50df530b623c805298570b2419c831098530e2c41d4c279226083c47dc8ab11f5309634084dd0c29308e3ca805298430d4c40d4c1f8c4e15d260ec1b104a1306e19d8314983326b44d54c178b9e305644788189827172c40f4c118b962072607c023003e15c2606c34b1035302e2ac859e9813174c40c4c07904e183a602c2c906660c42601c6830b4530062ad86350c1d245e457891697ff0d4c15e822c97fb0ef40294bfb935a243c1724bf985920cd418948ad915a25525fbc88310392fd6440881c97e715c45f8c9791322254a5f7c2e517db25545f5c96f12292fa649b8be7935a253a5f2c34f103d2f8e36d8be19736244a4dbc9b9136d2f7e3f982f697bb186c41d4bdb9106246619f881a916322c448c4bd9867e207249ec8ad12792f5e3bf882510a12f562ef881897a70d2c5e8c88d10352f3e2ac85c90b3d2f36164833906252f2e445881897930e441704bc78a06014a5e2c45f0db52f0e1db8052975713e45d54bc18ab2172c2ce423984fe08e25dfc941134a24c25dec6f90dee14143c6805297771be437b850508f52ece2938bb2977309343a94bb78eae1ce25dac75f0e6d25fe4dc897e97670a6c0354bb18736218c41c4baf8f4a2d0a5d6c4fb0c252eae27d884e97531fd41b6860e974f08f41bf4ba58d961fda5d1c0a915312e8604d856e973f057c1be4b9d826a183a5cdc8ab12f12e6637d86f50e4207a25cbc64300a52e561da8b8a97271d2c3a9827909f6014a461c8c3116f012c450c8a1116d2e4644e80a31137226c0034b8f8d9a137c3a84b8d800e012c44d89a511692e2e3c3878500a52e2616583a506f92e1e3b38b85873620e25c1c45f15f92e06461805c96ff20dc5bec8a9135d2dee221843f0e912de606d859e8b73075c17d45b1817a16222d5cb790b562c342d88b108b5716e42d58b2296f32c6c59685a71691) (ReplayFast.packedGroup 6 0xb824e6c4df089d272e2ef89c78e3e207a4e1c74904da1d4a4dcc193065e103a4d6c26903d1269e0e686d8934b1c1c6b74997904e32624c8c875170d006e4f7801a930f27644d2496f93ae265a4adc9d1132125664e68986928727cc4b7492f93be256a491c9f112b1247e4fb8942923727ac497490793aa248a481c9cb123d24064e1891a80f3279c483406d93c6240a035c9c7120101064148c32805300a464e4031851201e2012c025006100fe012803e807b0094020402d80da00b401e4013802601aa008c01100d5003e007806a8037288400d49a5941e006a4cbca0d00352646503801a930f281400d496f944a006a4adca1300352566511801a928728a400d492f943a006a491ca0b0035247e501801a923727f400d49079432006a481ca15003524064ff801a80c3018400d405f80be006a01bc037003500d601a801a80c7018c00d40338066006a025c9230095001e491800680bb261c02e48a7930e229a452c9871149228e4cb88a291e7265c47948cf932e233a459c997116523c64d3894291db269c48148eb934a2402474c9ad12b523864d6891a835b26e40d648bb937222ea466c9b912b102164978084919724bc48f48c9925e23820a5c96f029522fe4b788be84cb26444838264835b23c40d6416d91da05b20a5c8eb0295231e474814a810b233404248bf9196021245dc8c901090176463805c809722fc02548b99172012a453c8bb0095001e4538006914b229400348a39146001a5dcc6cf105a2ee23ccc82d0f3133f638a8cfc997b1d9c6aa4c3d8e0a32f203bc0771879025e04a80969a9315a46a44d418e12350264cc887193131a64168c689b0321cc6c04cab8d8e37625c7c82b171d30ce1658c32855f1c1c687419580de0652056c01f0159074e03882ae81a300840e9402f805e0342232c02308c9118e011846288cf008c233453d80e614f201ec01d00792ea63f78ba899471c7c6844c9d84d23712633c8831b8d099e1a58c6e80f301e41334557868e36ca2aac03718cd00ae0158ca28aa700ac64e449b806632aa03dc07b0aa9126601b849a892f00dc24b4495806e126223fc0370929010e015847e806300c4021455180f6155a2a7c07b0a9d0b1e03d8552818301ec2a84027804e0302062c0270189030e01380c2818f009c06342c180f20b0215fc079057d0b1603c82c484ab01e416341a380ee068a01fc031007d010601880408473095411c41a580ee06925d9c0371765039601980e481cf00cc07340e9806603a2102c035040903ae01980ea88f700ac23d40c9804e0322161c079058507c601481f0834f01dc0d34203806a080a103c035040d080601a8200890300ac240447d805611f2241c02b090507be01481ee83d700a40f541ed805207b20f4c02903d136b603b8dac9acf13dc6b343c980560f226f8c721103d099e13382c29bdf064c19484089bdb057c32f8deb80a20f3a6f4c4dd0c15379e26e87509bcb06843624de3833e10d23f1c7e30a3a1fa26e3c8291b8d260e4c889829bc30d4c6d5499d8e82184a488c99d122126064d689809bbf05342174ddd88ea1bf26edc805155d37663c0874909ee1bd26ebc17b06f930f64288c3d10a51df63bd877d00a53756122837a9183230402e4dd384da09424b1c1830d4110de25484ab086e119a1d1c62d074620ea45ec04b12c622f26e8c7591071373e30d8b0e8d731ae43f44dcd853e08ba485cc810f89227e44f800691430abc02588a1121531a6634837a9267265c4994dcb84960dea6e4c09b05c5371e1d588509b8b06c40f741b9837206dc1bd4dc38c3620da6e0c26906f536fe5578805163d36f63f6859c9b7713ec3ce4db98e52174c4104db7849a0dea6dac48f0b3d36ce0f28c6e9b63123c2cd4daf8ac21fda6d6c16f029a06926d5c721103536a64008b149b4f368c58a4da58e5220826d1c801163d368626d844e9b3f1f1c41c8d9d9832262a688c4750de91e661c1837b02a22e4a3c6c77f0e951e2e3c6878a8f2f1e5c0288798812f025c6884d9b90561d2a6ccc71119e936566ca8d97900a202c5984d959562200c5614d9396c636464018b269b1f013c026879a9b1b156c31f8853195e362e305827902a22eac02943fb82fa06045e043f987f601941fc4147935e25a4316883b028e1a6a67bc2d10fee0dec1c083f719ed3626329865100a5361e326864f00a5087e110821f0985361602780510789360e0c083fc9b0314ec3d287090eb21f126bfc2fb05ee056c0614d7d905e2b725ddcbbb00561be26bdc8771a6d35e63938ce8997716dc65d4c4d806a31326bbc5b719e535d62e98c3a9ae71c6437e4d718ab2172c2c34d6f839e35a46874d6d82fa168a225c60f0c22112c2714d6b82a2184a62acc55041d23064d288c09ad32f841704d67887e138a6b2c02702b631626b1c0270056162a5f8c56d17e21b6a6b0c70308be12945f4856c9abf1d7c41b4b7f855a1f324bbc6d716fe25da6aec7030dad0bce17986f89ab71d9c22f8d59906e30c42b64951933a25424d5c7c51356262a6abc2d10fed3556439870f106e354e5be86d89aa326744bb48db933a236a6a7c88d188135363a386149a971c6440f4939933a24e26a4c017011e24b26a3c7470705351604a81369a870b243fb4d418ece331a69fc45f0ae926ae4d689aa9a7b263c4954cb99972)) (q (ReplayFast.packedGroup 6 0x156c31a85869a5f1c440e78d2e9e1b179473a4d6b9c26193c6b54f0b8cfe19f4733407180e601c43e54c238f26308a784cd510db13c1e3248f058ab2161a71ec98b0f8935ae7098b91077a361a5c8c8251ad5252e29e804b12950e3e71e838f05ca2e4445a4f038eae1b5a780ce1116693bfe3aa88549dfb0cbc7534eb18c5a0e5441d493385a63ac2233c467126622e277dc2a90f993be61c98ef78ede20e277ac32f03261032779c43f1de313dc23e440987b21022643c5df0e3e11dc64386f8916722cc45c4e7d838639f2777c5590b921612755c55b0c7e161a477c8251d55065647781949ddb17a44e34eeb8dee1bec38f847a9dd3315c6954ee7865632fa772cabd14ca2cec74a8b2a9dc7169440f4ee188ee162276fc2a90ede1f1a76ec701103d3b3e5e08d71010e3b3a76dcd2b1a3a1a5a703c0731c0d3b661948e889daf14ec3d487c49a37036c2eb8d1a9dab0f64715c3871c553b4e6b786129da3177c74d4ecf8b96156c6b885851d5e009c21e8caf0c1a013c415851f09c53ad675a860a9d9b1ddc37a4ecb8df63b264d687509d8f15a475ec2d50fed3aee29d8eba8c3b187475e4ec587b23b0e1c38dee8eb714dc3ad87c49d830b4c75fc6cf0fed3af608f85f49d771c5c6c64eb98076129a75bceaf0c253ad60bd861291df01744774eb38d3e13bc34d4eb183fe0c3a757c14f0112009a756c8e1124d3aae3bf88549d531dfc37d452f91b625a212cc393107209641af44898a5e122425449a78ee6269a753c3d91d4b0e2c204c193081128c6518800f002600444814dcf8c4e373a4fcc4cd128a012c4fc800692bf1c1c36d46318c62229c4af4ea3802201aa750c011124539263158e48981717346054e9f8e322462605c0db0622302c18a82d305aa161421e80349d3b172c2f18a589d3711dc2c24e99838a2e3274bc4710b093a562b085d71c993a4e051856e9d23029c07d48c5904e214c4288795172d1a5648a88df115a244c49d80a90b7600ec22f8cf319221a5425546258d8e1bda22bc8c11702231445188b50c4a115a747c1b7049d3a3647b820c9d1732545c58c929d130e1c7374e878bd239d2742caf507a62b0a741c9550add3a062eb8e269cff0b4c16a891e88af115c2b64e7d88a21bea649c827192539ee22f86de9cf31ea45754e7786aa0cfc5274e758e3e206264ac8270c8a3252730c3551cc139ce2e984c29ce31f1c3e282a31c0d39be0548def1cdb310c1714e6b8d9e090c6cd438f871e39a605582e29ccf004c00780349ccb1b1c3c186fa9b1b00ec25549618ed214e43e24633809625843194d8b904e214c4278d8b0c1d35ae5c588509ac7209c31f8853109e09e42ad8d631b1a35ac3bf879300a605440ad86130b16398e2908d669ad7209c31f8853109e09e42ad8d631b1a35ac0ad80531756184c0448d6e9ad709e42ad863f1ac6209c2c3858b0bbe141423e8053087e35aa730c5d7103918963148625116d397e22f89510ad92fbe0548bef1cad397638a8bc49cb734045324e598a76170434b4e578b76332272ac5cb1031394e51f8a171185344e0e78d129ca31c945b84d1392ea243c36d8d1305c9393e2ac85cd1c9b036c2ce4e4b870e0b8a724c5350d2d391e0e186f69c8b05fc3444e438df21bd413b81e8995332a42a74e41855a101a71fc0db062138f61c68e3b83960b8271cc2ad13713296412877f194a36244274e3795be0cfc5564ca58f2a1b1c412885104ea09ac37d874b0ea211c42918ca49c6b1c64411853b16b938ce4a7856c9c63057c32b4e2f9c5e2c442d48afc9c5f169c2d78af6937f22bc4df4e2d8e321bda715c2ad064e101a411c71f16010f961aa882287130f9c1f288c284cb07341c482a704660992714c5e31c4f0d1440e4e2582462e32710c5e31c41388e4128e130ca619445c58bfd10a138861aa881c997323344bf8cb882cb059404181410249387e4018a949c3b2c7c70dc803161938665ac8e1790062c92132c76304c938561a2881a9c2720944278853077e2e2a708c38713a119be7088e13166619bc5914e138cce19ac5904e11969a2cc43318b3e847f08fc3a74e0f8b1210f42cf4e0d8a3614942604e0b9bf611242cf4e0987a60e2c2034799849a1e62703c5390a66230a702c0bf07720be23ffc7f90ffe2b0a701cb4d0c362cfa700c175034937fe23c86fa9bfb0a5414c81c0938701a429087531386093a6fdc0370066167a6fcca6514c2360452a40e982fe03a26fbc1930d3937d64028df390022ae26ecc3d907c62aaa6e3cd551b8b2dac3af8b589b671e9439b4d6f82f604da6aac6d716b132763af86d699330e2c66c4a0d941a2d943af8b5298672d8c5d7c80915852e1e2948689145301943de4a258a521ef4511c0650d1528863678687859a1fda342c68700ce1a1250ec06300be1a2a50cc55d0d9a1fda50ac17f01cd284e0bf80ea941f2ebc5a2407585f20bfc16681ea804b01d40124a0d8eb21d9c5a84a0b826e184a503ca050cb61612502c58902ba1612501c2cf0abe1fda4ffc0e1062127f621f846d13d5276600a82cf13b127ce69588370ece2a6a4f8c3910ece278c62b883893df013c09b49eb8e92270c3d049ad836226b24f3ca4d068a2a2a4f1c1cf1791277e3818a8093b302dc4ebc2fb05f209d40f549d58ab6137c26b85fd08fa16124e8c327039e) (q (ReplayFast.packedGroup 6 0x412e18e89a4a093110c7fd50478736332a822c117022a021c0755043817a161a60ec4c11e9a130a5c4c3eb06660134821814f02aa2e241bc842b105a0a2460e82f6a0870ccc17c4cb58e2a073c65a8e10a0831c9c81fc343103540f61d882cb06f540ee3ab87369de32dec778503990022b7281bc8af080d40d61898fbb062140ce416824d0ea140ae17d82f702b640aa818c2cb05ee40be1d683af00a540b616686cb05f60bdc37b86f902b61414815c27900a540a616b82d912b1409e1a78351007d409643a8d9ea0471d5c663501f8ab2407a810c6cb0df5407e2e58584a03b141c0af8052a0370b2c7ae50198c161834417816f029a04da80bd0151052193c6c38c590766214280ac82910a6213c1da8c58a02720945c583c310a540466a886da946728cc008800f002625624c2c17f01c921c631a8f0490cb2174579886516ed217642e887115e91dd602589850ee9403e05b80bf02713d9e2ad8f67195d40364a7856e945b024c50a4901945a0044009800f1201402e3fa830f062605f40734f5b89863d6c25f40c5811a0312804c15b004d401e3d28a9ea00b2a744048a8aa00712e40154bc78556230a004c009178d3d560048f549eaf00247ab4bc380122f0a7acc0091eb13c2e0048f0a9e6300247984c238012308a7b0c0091ec12e460048b909c4700247114c7d801231f2616c0091859109600484249b1700246c548c580122312605c00918153a2e0048e8a992700246494e678012399a709c0091c2532960048ca48f3300243cc40618012018250ec0091439017e004805e8067002401940638012018a01ac009006937ee0048dfa806f002401b4e0b8012382a03bc00900ed36260048d888f1700243c54d878012361a3bec0090ef935fe0048d7e995b0024656479f80121e7a62cc00918b1325e0048c9697fb00245fe49978012265a5cbc009172d2ef60048bbc973300245cc40538012014a5c9c00917252e2e0048b8a972b00245ca500182be054c1bf4fff80f23ff6400891e9ff7141423e4ff989f6138a7b5cf6b130d3fce00487f51fe53fde27b84e09feb09c41614ff38b9637ea7f8c151026d3fbe134824e9fdb0eec20c815902aa214c7f5c7ef05f13fa60a981389fc73f8c7d7cfaf12453f9e3d480789fcb0be417e834f03d53f8e004891f006600d45e68d6b900a2562444c009111235aa7f0c1c905c93f7e3928fd29cbb02a472e4fdd8e4e2082795c88f1e553f6e3938bca9dd33ba45e44fd982ee039a7ebc1770271397622f8bf31cb93f564408fd38bca20627e8c39703a20ba27e7c47f0b453f3615381cd04193f1e01d8fc69f970e1c4d24f9f84020a647cf4c79819631e27e4c19301e93f1e24384a69f8b189c2b64fc38c1614a43a44fc1867a036c4e74fbf81b6174461f4fbd8b9e179c0734fbb852e08027dccc9111be23f27dbc29904013ed6156839b1b3d3ece20388391f6330644934faf8ff601e2754c6c71d512e362298b8c9f5b0ec417e4fab8c4220ea7d4c6210add3e9e1568fa58a761f2a71dc3971c75021605180849f4721dc3138d2a9167092c1c1402d916600b27d0c927183234da7cfc2910e953e7614d83fe9f3709441c04e9983963a62734c3991cd1334618d83d319a13e660b880ea9d070e6c05486270b763a0a664c72706b1255605485ad12aa33227cbc81d10321c841ac4f959052214a66ac5bf19a934fe2df8d3e8d2b02a434a4f93911a1c944104e5d839e3972665cccb10713bde3d38bb687430e8477b4f918ab6162a7c7c45f1e9d3e3631788368343179c0d04f8b8872132a7c4c0a91e6d33fe3318cfe9f0f07f41f883149f0b06040bd837e9f07173c7c0c88f18813dfe40480789efb03640d34695839e1a5417249f78b7e3322454c5d7001b0d5c40e400b91522632004c00d001600244fb4f7b8d82204435e49f793ee200403c4f7988be22727bbc1cf0e220ab47848929080d3dd608b811302e2069a7b9c5a71ee3064c6648f6f929e1a6a7b6c45f17e13dae40380789ed31ca440f4f678a42184a7b2c175034d3c162e38f049ec7074436c4f618f061e040294f5f86a23d7605e82f89eb7111c28c84989eb30f041e18052978f214442783c107862f1a63ec851109e1bdc0af8c7c9eaf0ecc1da8d8900a614144274f559ac618fc429884f07660ed428280529ea7186472b4f4b84ea3d2a7a8c12f0c253d3e2d680a912aa15c27a6c43d09313d2e0a883ce9e9316b46644f4786fa09ac1c14dd39a4a0e041498dd29e8b079437b4f43839e3c227a0c7110f4e1b5c78bcd99129725d44c544ef907220dc1cf839d09de252a4eac82b0ab63c3c31a8eaf0c1e275430944258c92213c42982791e2e014c28086bb0d8a109479fc17503453c5e0ab815b1e2d118e2748462947b28f4008800f125d3cf60f98d3a9e770e843b988389e730ce41874f37872218847414f3582ee0392799c09d05c53a7e4468e9e985b161c2c4815f18592f0e7028bc29e63004400980328343068408b4f2f8b3e14942aa4f2d8a4e1552795c5db17b13ca63ea86c49e4f021c0134f2585761f9a791c88510a53c860d5825704753c7e4478e209e3b223c5ec4f1b935223342f948cb919626d278cc06701cd32fe1948cbe9e2f2204324858d0d8a1afc28d84fd103212dc0604f159ae216243238f13895a3c4621e847c9e1f) (ReplayFast.packedGroup 6 0x384a652ca4119491e66520879880232904008400f9482003a009ca41002536265208d888f1729043c54d879482361a3beca410ef935965208d64995b2904656479f94821e7a62cca4118b1325e5208c9697fb29045fe49979482265a5cbca41172d2ef65208bbc807f290401f403d948200f25d9ca411765014e5208052972729045c94b8b94822e2a5caca4117293fa61c0837b02f23fa28c2ca410c8218f402951838ab217342c45181817a055c0ac8f5d0fea161a8bfc827167d45f613a81eea2f7054409c517986523cca8bbca411eb221448bac27705f93a8652080131d4145ce4158748a2e31d7c61e516f948207947a286f90a0a40aa074c59901d145b655a81f7168545ae35f86c309fe03028b4c56501c9459e4458d74a05f2904817516584ea458e0af83caa2c309e413b82fea2bf3a948aecfb120ed456e3138d5ea2b329045c5874aa2af21848534ea39482004c751486f82a64472436d15710da21bc5a35157969221cc5b65155a2a616742ac85650185454e04380e49baf06046eb4c5598aa257a8a8ca410c8e192c029514f8c7a184a8a6c7510e920a54127514b8e921d3c36791498526093a8a3ca410c8619147ac8b90a0272904809884ea28b057417c514390ca2dca8a0ca4108ee3a6c37a86f9140a141c13b80529fbb0d4c4468fdca27f147c22284e0a27b290426b80530c7604a4307513b81c20c5a89cc01701cd44760bb911ca26f05540d151358eb22a7a899c12f070144c6248859aa25f0aec21a512d82fa02626adcc31106d08965208225007d335e2d48d5a91e3030435d48ed900a2a9a44fc80515151a460fe8ca6872b174c824427f8b9e166a0a5c8011539028643986271abe26c44c18bb7176a26a4466898f135e35444d9875f12ee335c36c87c50f8e11640d582570a6609fc7038b8111da23c444f82390996048c050861d072a1a440a5512b953a44a64008aa6a24f13e427146638b4e198c34b512586360c9c5375123809a197a890cad70ece2b4288fc0a9219944760478136a2370c8c1e98e529a6b1c3c22f85b71a694466382870316093cc6520800f1e61445e0e790dea22b2c54889ca9d16862bac7418a60a00f2a848038a9ca223373c58886211665443e4d789390949443628b84f5058d442e1e486150c16054c281865e9ee316ec7b8510983fa0c3a7e4c0a906523f22883c15b079d44161a18383036e0802881ca410022004c0078942a20312fc26084fd090143fe3aa8749141943f6146822ca163073c5f74fb58532399a77ec0e30b39399e5208e6699e3373c67849ff90e63ed234ac32b0d29170e3ab8efc8663170c19847638ec63d8a3ddc2d513fd1ee6520814f00a519663dc80690f75195632a804f0cb1414638790509eef0c9c7bb50878ece40927dac70f21611a5638a86949e8321d47da4efd90d23d02753c86b1df9102643584089d4b21dc7534e5390ee3a924fec44313f9383e2ae8e0e9337279472943318662266a7e5c875210d3b161938fca9c770c9c71d4c0b8ab2302a2d7c86b1d8912262d78488938714a44e14e0b8fe2382a4d3c707134d43ee4318d36a07b20a481e50338d9e40ca7c3c33b1f0d3c1e2e38f0688c710e42314e8f85223a3a824c51f21291b9e37390489fdf06c47f74f35811e3cd287cca410022003c0098078a1ef2904008800f0026256a7ecc08f1fb131365208c4c9ccf004473350f596ee43ce4018b2ea1e30ab4877c90f124e26e2876c8c912ad43ae1a28eec9f2b0eac7ca50e98c4e2fba873c90f05c143961c2809b05f1438e4138dae98f300540ef8d7e841f236c47c80f918f2083a870c39b21bf0c6c17044418882156423d471d8e3a3d1286ec2d70fed436e333861b0d2d43662eb8351103d435e01d832f0425435616480db066e0c4a869c015004d309e01d8c271a0543461648d7f20d6005481a50cf8e322f4a866c3911995432e054831f05c543264a88e56a1871c8486150c7869a0bea694c39b1a5143161c88838a187178c860c357103d0f9644683e4a17f06c40f550bd8762215285dc24d0e9542e61cd8f43135e20e285bcbe70ad942d60fd830ea16700540d78d7ea163117c857c62712ed42b62c685870aba11f2455c31d115542ae00b8026a1532f6473080e4a14f189c41b46d58e2a00ec1978193055a14ec34f896912d623e449c898f0426363436a8cde9d070ca474150a585923ce2851c8291aad428630c869aa13f15846ab509d8ebe336436c838503860bda84dc1af03d542663b588b4a12f08bc11681af03dd4256222847ea12715943fb50918ef2213a4fec47113f9423e3de8d9aa11b005409b462f8c5e116c2b6508b868a207a844c82d1a492f1e1528bc6a10f1dbc15587c6a10b2f341ff50838ace1fda840c1c311f2084a83fc0a905d141f62b48135105e183a83dc71718eb00ec1978c7499031144640507998623ea283bc38b107141d61ce8406a0e7137c3055071855a103a837c4410fed41b61958f4ea0d70bec0438d7ea0d3062434d5067889211fa24cc4490931419618b82170621418e09a8380a0c31d7c36c49778ece25da6acc7591ab1417e3108836a0bb1a242ce505b8c4e34c282cc4430901408e3879022a0af1c246705055826a184a829cd810c4e262c60c8d30a0a314ec22f87c512961b5a827c6270b6e30f2826c44308f9)))) (q (q (ReplayFast.packedGroup 6 0x40cc25d899f0fe2158428586030cf20d341b3c855109e0eac44c434da43e21b42d5922905ae01a400a8701141a1cb46ca83eb03f60d9c1c081b1069a1ff21b3c3cf06ce0b5c0348067074a075c1ff81fb0381142e22883c90032010c240804f00a212e425d899f0ac2127481984fd105e142c3808b7324321e8c60786bb0d7a10844494c0f90da43d42d58a0d2446486c9178c0f10062c7a917c8031b8d303e60783eb1b29303e4bd8b9b12ea22b44d8898b0ada303c3e280710c4e13bc573521b90062dc24cfd033105e182c30986810cf20da44cf885711320fac90d499fa43e1cb416b870119de48a443685ab05ae01a4917899f03761fda4cfca0d0ffa3652407c62716811ff61f582c304520c641a0880f16aa1ff4592480f8dae2e6c4cf9113101e48c64008b74a45f00541a6c2f705fa0d34061522d96e248ae4018b2aa4532c7c3fc8b1aa44f21d44398ae6a44b48949138a570b662c42913c5a70b5a2972912cb23161a16ec52c522396462c345958b292443189c6ac4b73905e2dcc268918c96e720bc308836910a921e600c847b09ee13f424b852a90db21b45b78b7310f22d2a90fc7fb16e548765c2883715c2189c573521b8ff62afc4058b2c842f20bc0eb82171ece11cc1ba812f2062014c113827a842f075c16b882f0792442c30887f106ea0bdc10b81c0a433182c2ad8481008613f4256852aa42f2a8c5af8b6716aa2db45b98af107361e9484351bf89a20b5c00c8015105e485c307837506d204bc42a88930e3e1ca43fb81b5237d485e417855b09021c7c8c68892a42b12d427e847a9d431fec7505133a05e44ca909c17d02ee0e0a908c29707fd483e3208d708e9f2d843108b368e9b1d3c3f5874c879b013c02883cca41b045c6f88024a0e720ac2b39072973b15a45ce520b8fe2167c2ce852520cd06260c4869b02d603e2904c67f0cfa47ce00891f2a40f13f428186c4a40b0fc4219520387821e444284fad85963eb2728c75516b20f24240874909fa2dac26087571ca148062ad8f671ace184a8ffc7fb16e947f631f855b118a213c3bf8c2302a2056c7b386131ace162a42ec85d15e2218c5ba51c180a646f48e051fb8a0646f28fcc7f7059a0b3c01b4c818fe60bea46bc97f11ad12962b280df0b4506464c7893b0f8a3204252402d8322064c01651f7823e0d82712c0bd2305047e08f8e24832b059c0ca51f58eb23d028eacd2f0eae3c5a8ccc17b05a20e0c6eb826b04a144c601a831691970e4486288cb06c1411e169805e867b036c19e83148b9317248984f238b1228140134eb383fa0c526aac6ab0d4a16124d1d1510b0e475401349a18eb2411a06bc0d7062926660548ac51e6e2bca432d1ef23e91c4e362867d018118ce1f5837c8bdb1d543c48d548b8b07645dd4331851a1f9a132cf6f0add052657a85a515122d643808661148e27d4535880d16161ccc01d88650b8a26644cf89a1134625d413288df12da22bc3898b4d0d1217b40c98e53066217bc2b580fb1d66052431947138b8e1aac3548b1f0fce1d54389486595ea216c432887b169a1a8c42791991e4547d60c08529053647ce0078013123d47c678b86d8a3df14a40c0829b00213a460c68e90a3db03842b285a284a70ae412951eb87e63134164833307e23cc418951e98aca158c48f51e789be453281bd037136947961569024a3c7055c0d149878026003c0088986a33f0e2c729919f124d47866ce87c6a3bf08b4115826f0585477616483352211476e8ed815d22a2030a8edd1d50186476602984790b094756027815523a9475e1e5804f02ae057c8eac0c10d79474e6bf91d1818601340f551cf84de0b028e6c1df05f5472e0f3902b0df51fee3fd87f916c544f633d913ca3930b3c166891ea38f184c305817b0d15471614582c09087141c4218883238a10c4216815906aa014c136837f06f636b40b782d90c7204e28e2c507108609cc029815320020df414482d705821de412851c386a610b421782b902b2014a8e0c0b905f146fe034806700a604e426e87dd058a1e5c13d47dd8fba1f4c13d51bd87720edc02951bb9ae2407c0ad850500a546e6307860b025e135c02951b78ace15a403c51b5880e310c17051b3911a35d28d8c345068600fa8d7c5cb17d5375641683b31ba946b639485df23570d0c40f4f3f8d8a3cfc35d51a9a016469e0fd8034a34b308c376815b0b1938ce30c845f1c66198a8d1c8290fed3bd643e8ef4a343076437c4e239106388a8cfcc1917b93bd61568ef4a33b075c17b519b90a6213c8ccc78f1eb1465e1248010a32b2c9c8c8c801166137fe0fd87308af315e41e083c31bfd15e63fa87ed05fa46442bc8c2310a91f6e3ed86bea3270e040bc8138a3231fd405f82fca31f0ea41d38052a31b21548c5c3b50766014a3c6c7ed0fe21e326ffc7f100a6308c6ff5017910a405a8c4c3eb061d461e09c805302f20ecc80ec24106f52906520901ca04f2904813502b948240aa818ca412061405e5209016a02b290480a502d948240b2444ca411111002652080089eab29047aa4f5794823d5a5e1ca4117853d665208f589e1729047854c239482308a7b0ca411ec12e465208b909c4729047114c7d948231f2616ca411859109652084249b1729046c548c5948223126b1ca411ac53a2e5208e8a992729046494e139482) (q (ReplayFast.packedGroup 6 0x88436586f11b36070491c923b1ace0b34169920109a204640a8814d10aa498c38c87210bc6204440b85cb0bb610d487a922f244e4992934c807165d48be802926524ce20245558aa9157629bc1c5922ea4cf2b4c9118ead18d9499655e880b1655498e626801105261b2c0e082d30e59267e0c08179195e18344158d6684430884367882b24a10886032871b0ab6085c00a87011ace088425c84ad133e48c439487250b0e094c90088271982497c33b8bcf1bea49861f88305112e207292fd24924a70fc4923523b8ab6005491c923b240148e63f59238933f156c91d860c8443085c6b3828d0536019438d8019002a114423e847f009e13f409b92010c1a1fac2689231133e216c3f3872f044220742e58c998bb61a2a4cfd231051a0a6c380925316e6156c00a85cb1ae2167c4cf81d7004e036c6fa499f8386209c380872f0fce22344cf90450db62e6c4d8880115a62d6c64c8aeaa4a7070c4138d7d16b22dac5bb90610ebe2e6c4d8907715ea0fc4619524d941a494c5ab4abf900a2ada396d1ff0ff6201455f471b842e0064396882f249a1b2c378925d002204cc0c0860d1ace135c126847b0e961c6c3de525d85ae0a5c92dc247038149363968217079249340c092598022495e1fa9246a4ab217c1b3525396d21d5c5b7524d905e492c305523fa08a20045408ed396ba2d6c2e18aea8e5b006400a872d0fd61fc437184810792013c769860a8e5b085c91f84ad09721cb4378871f249a359c4159251002206044159251002205f42d0834ca4a30a6c149874aa49b134492681810022313414981c1249f0b4c923524d8c1a04a40088c4d052607043fa87ef0c151cb610b923f096e12e400c8481079248f402784d100a2005409b860d0e5a184c925c561198149265448b7716b22d8c56e8b6b15ea2dc415687a50716421a396c0110e5a491e6fa8c32a48b201455c524391221f9a396c29b051a0fc439681f10e5248c2396c82703ae1cb43928c452482225a396c72d0fce2254920c677198148fe00c804308f61b2c378804f09ee1346268923d830205e4306c60d0fda1842268c011189a134414992398fde0702268c0150022313409b82930c261fd40e0421789a2085c25c84ad247148ee1298586a47336bc5f58cc0a46b2b744008ad29d9f0b4c90c80bf03b6014a129c14f026d085e033821700d2100416983fd09a248d43788479243236bc2ad8253105637a2129ccc100ce01a420086cb07fa393c01e923704a637fe76791ae84a70b4c3988dff067607041298228a46f1c64918c7fb24622d7a91ac067042e134400c801508fa013c27b8137044e3d9a8dfca9d100e2a52268c019237e134428f852108f612e466092338ac2166a917c2ad0f4a48a63ac8d9e818f044c08a8155018d488e5a18ad315d62a747618a60a4372b5c5778aa1168e3b64532516da2da29f28dfc2171b5e46fa90cd1bd242f0ccc17b51bf80ce330400c80150ac2183409b804f08f6217625c84ad0b35203e4078b12844f1fb46d7860c842f20bc16b82270ab62e9441782270ab6085c00c885d0e4a11f427b919d9b5e182a192c325007631528a1cd510db641164008b4e9eef1b6c64e8a9f039e2a0a42ec41710b92cb61a48f5c90bb089c417855b0c16134442e487990f22cb242ec01908fa17241a6460390ba450a113c2170032089c39287190085089e30182270699180e1e486030ac20d32301c82f0c16105e340834d96e647fa10bc2d7105e0d342ad8ba5105e0b5c10b834d0ab63d9c1b48855025e0dd400a84510c061a0429086792066394425c84bb0e5211cc2c3841700a53946380894b929643d26fcc34f2339252e9168b73129533be1a782f692972d345858b6b16c6371c4a58d808c0720bc16b8217069a156c7b38369025e0dd400c80150c16134428f847d00a646bc25c84bb0e52161c20bccef082d10765b088091581105e034806704f60b1420b841d07d6099c8228026869b085c301871f069a36be3408cc196e6284e4368b30912737e4531486d900e2d8a102c2050381180e10b882f00320f44228870109020f24021804f09fa40cc25c84bb095a1ca432c86030d0219e450987f110da43d463390bd10aa213c1c2885b11262dce4008d929127010c5b88a8916b239445538f7715e921b64198893244a21b46ca4a138cf21a0481982d7105e184c1b48cef05ae005442a8a130186489417e8893154a2dbc5b48b57163a29a43ab8cc09127224c2d5c5ab16e221845a345ab90be16aa509c06900ce21b41ff8a1304ce0d54063811290db0fac44b8e268b5721cc5a6436796e2218c577421785ae20bc10b86cb06ce142e2ad87f686cf20bc228850b0d02148433c903306ce16aa285c21708a22dcc113834d097212b425b860309ba142c2d5c86d0b56303e5bb899f90022d822d5c5ab1127488c43cc8071b251ff64008b5c8c0740cc32c852a869b089c00c847b10f213dc8198658844f1b2c16b882f1b5d085e4178019069a3d9c11384d10c0e145c23e84b9042e142e35d86bd084246fa10bc34d105e3d9c1ba8369044e181c00c84d108fa04bc02984dd10aa1c04396821703aa09ec14f82b90a15089e417834d1ece0da442a812f06ea40cc395847300a61c0439681d504f60a7c11382b92062142e3fd9216869b20bc00c845109020f24021804f00a2) (ReplayFast.packedGroup 6 0x161c238847915460184047812d0626014c18c827b070a0f1c19b834d10e21caa933cad50eb22b5a910cb6b0eb22dc2395c7fb0e562dd2756cae3100e2baa578c0671ace48f256cc149042e0ff40348d670c1a2b6400b808f15e23302728c38706c12bc62d184ad08fd2b661fe80691ace183412981190fde1bc42288061026e10f40a882fd19820fe41e892330b46169406d92310e32173c5194a6795422a745488a99153e414c5494a33a45e303c519880124ce2a72519cb1f16d62d349108b708d57200457542278fee183c30580950831052610b82270ab61ccc0a4882f240204d420c860b0d560fb41f58d950d0247cc4cfc80514651aae113855b029220bc10b9201026a106430583730e661aac1ff80610886142a355c82f07ea1aac33c867723e6261e40189868d57156c35587f7088628742e58dfa8d570d343408ea08833359c21f80628293089c399855b07a2106441388552402213c1c2811904a6054420a8eab026e447425c8811002e0254779847d0c16361435583fd07f201a414d8297051a1a2c2e68bf906260c640a4872b8ff62b645788b4914ce0d84756840882932b745b5814916e910661138217133e1064923873307e21cac7288f2b0cf2106a728c72b0e661144380929d1ca212e44a5529585920bea728c72b0e664a742ad8451069a0cfc2c3825324021fbc72884690e524a5450e529d87e2156c94e9296a537171c949472b87e21ccc2ad872b19814a5604390348e574a4c25c85cb0e551b7e2ad929f0c191066113873325364a5420084190dbd4a7e1298586a537267c1138733252a1004034829b051a4a2c3f3888d0e594a564cf82270e66085c1f892952536330494ec3f10d02172c20d529b8ab64a5c6605299911a2f6294bc6810026003c6fd52958e66156c91887250e4e22347798fbb17b2182c30685810fde2a8a949c59d17d63cc4948c0e1092600da4cfc2270e66085c1fe83f90dbe267c9208069112e1a2c948872b0e5e172c1a1881ca52312b42348bcf251f0384030499f844e1ccc1fe86df051a0a6c03483f92482267a946cd7d15ea2a9c5858dc516ab32d45444a0d8cee0d32354c6a90d561f9a4cfc55b08a21c04945868b251a1f9c42d88951ae21c9439382530aaa4804465c59f01b6303c3ffd27910022a045698b5b169e2bac5a18a61065e1d7c8af473380ce267a36fc2270ab60f440348065052e359c305860d0fde094c2c384b9251e4a441f886df0bb61caa36fc55b1ace1834129860b0b0e1b7c6b88d948dbf48bc25c81190fde11443808733243e2834465834705f20bec1c281c3141a4a0c4d78d510dbe1ffc5aa52918972094c1fc872b154735c42f188170626023c07348cb8ff62b644658aa2a51f089c2ad806504a6161c146829b00d24a441f8928f25161f9c408872ca523089c2ad806504a6161c146829b00d24a34947c5db0b8e0d32946d28b0fce204444a5227a44e2bbc43b8b46a51712dc27e854ea4b337ec50e4227844e085c923882f05a249642b384430fed4a262db8b22a4b31b4492c8ffd8ad23ff48db525985a220bc3fb519d806640d220dc00f1d41106633b8d94844f085c20d8227083132261648c8888330f2491e840107fa106420b89ef2339106692c83c90c2618343fa85670ac215a40218033143a00d425c8419062527be2b3856900c5089e20d925904420f2411381790c1249ac25c84170a5627bc392865893df1fb4304859b0699105e009800f13de1202113c7ef08360f2410b860d030210041fe8417067e4a243949035044e3cc2944c41b079218340c08043044e004a940cb59163e2c2c5bb8b7113fe2d32879d0f310c23ef65a188071645105e0c084170026003c7d7441b9f7a0f2410b92730c26106c03280971fe22152929c1512239106e1e48fbd042e49cc309928124a64a2220cc41b0831094e0448252a5130f2493986130c16019493584b9044248c4920926107f14a1e5b78af310fa2d2a940c06524d61c9491852738ace15a40304fbda46249cc9298fbca4fb48bc33b927ca4ff207420cc4190d8949f687a922d10be284a931c807166148be2d58b7716de219c5a54fbd904e1fbc3f6806508a21c041fc927d10b649fc7de84b90e52311492f922f24c53ef614b806500861cbc00b8343062620747de927aa4ff216c11083c908a21c04306926b097231142cd922f21e949f61fc8221104e1fb4228870124f249fc25c928124fa4982942cb5716d23c0c5b75283941a20e2930c06500d249842cf868aa503166c5b9527f8e021144413927907f20a5c3f7806507921cbc93583430c1a0c4c93d927d8cee2dca93dc06500d249842c9868aa4f3209c6be927796ee2bd46e2926d24eb2df483b5273a462209c14b829b0fde0a34032806924b20f2410b87250e4e1f9c241926b111a222c40980510e3618341fc831303d61a2c17b80db24de49c64008b1515022d3c5808a9d16861a54530526f96b22c7c5858b7716c637148278b4ca4db371c5bb526b8086120c00b89eea4b312dc27e84828e37013c02883ca844312b421e8042842f088410b871b133e4962932cb7724c72dbc4348af2a45f4954917523b95d20e6c54d522f96b22a9c5b88af51b8e2df44c844d196b22a9c5618a8916c62bd46e2831d07362692110c2170e36267c008828d05260a6c62683d10e02))) (q (ReplayFast.packedGroup 6 0x34c291ecadd16d62d8c5538b0b169a2dc48db8d2a9f5f2f0c7d74daf80ce36ba91bc3352529486691b8148a36f36746c0491b82921bc4371806b0a06246a8a4c2c92431427e0e08060a0ab2c64588887d15c137a619b9294829305246604bcf90563b045e74de79056090c00886cf1bcd2f3e0be817900be0b5404c450b87220e2c547422195a230a45744149844220ac03585031e26142c0c085fd0d0205240098f3109022f3c23e450b8ac201ac2818f130a1612e42cd450b8ac2140c241857d0b35088666092311bd2060403582210c7e15f431a855b0a063c4c340859f1e62142c93d92469f7746f417f450b9bd21a040c0806b0a063c4c110855b0afa48c42cf8f31053618d494585ff230a1c94750904d0a160c241fc433185360cc27d7c3f9112e31127b5c81d1e4b0d0c3974ef19de22d2c4358af29de3218c4308ae69da72d649468b769d4322347924de980d608842818f130ab615f41b94daf80d210024c3c2d305aa018a1b8d24d06e1248e10b8614882f019c0bc8d670c2908860358503079208842a990590906005c2b384b9042e105c41386390c2a060491886090d1601a41fe84010ff3220c5ec46098b3e1fdc184849b07f2106e4418e60882f01ac28184830aa6114420b8181083636bc009441b8e0248c4392872924be491c40083f115023b4c5a7441780d6140c1108553090612e42b383738b3633021b8c975183220dc942421782a605e409b406b842e01ac41584170c121b8c92887f908e2156c399837324fe018c20d87190f7a366c1b88d3886e7156c4158caf06e634e23fcc6090ff21c7c91847f98ff2060420b806b1056182437192510e62248c2948de908351fe603586090dc61bc420b90730ff2135c48dceeb2461219681782fc8c13246c3998417130e3a8493f855b00d6085c30484b908d23dac93f8dfa8c131ccc77989230a5218244324ea1a4ae105a4c3c91b0ab6105c035882b042e41cc5ce860b006600dc77984b90b423daa48dc41700d620ac10b83c9247a3af43fc891b124614a4009804300c63a8439287bc924720ac8b9874d0fe20dd4309491b85362dec03047f99056182c30687f106ea1d4220bc417130e11c410b873300d620ac37192510ff2270c0078609123d1fe62ad882b24a232bc305891b026e137402691491b36247c3fc89231bd31c643de498780d620ac20b86e324a2085c4c381811386004c113871f0302106a4f7c561252d261e035882b082e1b8c928821720e6089c38f88711f5e246e41585691bd2003a438c17900be15a430742278e62089c23d44179236085c03584170e66156c4158af1130e005c0078f670a52094c4f78870930f246c10b806b082e1ccc2ad8ef1097211a494b8063130e247a778c82b1de6184c09b804f009a41348a648719de221c423e4af18ab6182c3078ef304a627be25c85869237085c03584170ab620ac14d814916f63bc403084b9095a161c0438bcf1981105e41583c9247a052420b89ef0c16270c294905910e301448a54417879220ac20b80130c2612043f8822780a245320a4c29b047e452a035c21702921bc45788227105e21c4035885506d20ecc1da83ab2402014c23a846f20aa0ffa035c149044e20bc371806b0ab648041b987f680d7085c0a486f1044e21c457886e30e02427c38c87210e3e1cc475e92471f7620bc16883eb0fee159c4f791b712b6250c48f891b003601ac01987b30eb22f347a08a30a13f085c0a486f1044e21c484f83eb0e5949ce4178b9d0832182a84fcaf1213e0ffa438c82f00d20a4c14692731ace3af4309806106d204bc2378870a4ff003c2908ebca13f1b8c301834ca0ab1b8c30187311ed63af6417856920a9180e417909e844f180c5788149042e089c238855b08ee11e491887191d7a10040348061018211fc90f92610d16176c447927ea4c335c42e580870b3d487e8d78cc09d7b156c1f88cc10b964a5c9494eb9a37a345e1678d1697870b241998bc305ed12365818a8316b62ca42468a62844f089c9234b6d9076189c58b8dd116312d9e9178b6b16ee2c7c5858b7116c6414c5a64b49957a20245ae4b1b8b46166c2eb8f34960f2b745bb8aa724424312113c60307e22bc40a4821724621c7c398822719820fc456cc681154747cc304c80121f1089e39087190cb20cfc38f86e3198218342b08609044e1cac3f785cf206a44742ca804f0aa214aa519c895163d1cc627b843f08f51cae2ce929124651aa688e860c8c133cc42aa85a28c072bc40a486e3042e0fe41fe806924e6359c301882710aa184c0a88ebd026d180e3958af107fa01a410b9273051a0a4c14b829b07f2052437886e30c0611c423b847900c228cc2c382d50fee182404c83050b26034c345803d0d5208a42ed8730946702dc05a83c710e309ec02946038e562bc41fe80691ace085c939814908a2180c38c871f0aaa21c4660436786ce495443a8af4912b2c2c2d48b3090e30a5c1fc83d10cee225c93d92611d022f342d2881706261fbc30981191465180e1a6872b042e2bc41fe9273051a0a6c03483f9029219dc94588950fce21c4301921e90e312e4256846b251e167a301c6770c061fec58d8b67160e2d245af905316d912362468eb88e572bc41fe80691ace085c939828d05260a5c1fc81490de20f44305860d0fde209c08c825315b2) (q (ReplayFast.packedGroup 6 0x20045ae8b5b15d6268454e532596e22bd45b589a1154d4aee5388ad315ba2b5c5468ac515aa1ea48fa5003a09218148d745c7a576038c2e34f198ab620ac9238eb98fee0b4c8014d6b844e11e491886f11e320d2c75c9149237a0bdc8e482cd1ad54c7e341868122a611fc2cf46df8182019c28d86de9a4f20ac96e8fc31a4d3c6603592310dc61bc438c871f044e491c2ad8c2b05920ce494a87f70b0202f405b882b188a225c78c92ef0b8e039a78cc82b0c0a41246b38beb1e31089e918871f0e321bc4371806b1dd600ac398804f00a2089c98f87ed0fde4c941e69329248e1c8438c833f061e0c448e2911d085610b4306888f198238fc7005329a48e4ca440b8311223a18342c98cc0a6531c64932871f0e42009466086a90d06198433b81a716ce346c400931524cd4c9698f87ef0e421bc49929329248d1aa6354859ca6530d2c993d30919814c9638d932385ee4c8619c9246a63f1c7c398802b0dc6013c6a2931da4961fda98dcb4f15022bac7088a9ca6332df436b49f1863227c27bfc2c906724a543fb81b513ad25667bf8958a62f169c5f852898ece3b12943c98b0f8d489e91392869c5f38bc57c928916194c5658a92e3a5c62d82989c2fd05ee0d440614d458fea184c75a8d44a62320ec2858add151a43ec562530f9076142c5678a8d1af62b12975c50b25d62a32986c5610cee182a985ce7f0fed4c261648e3f21a14c1e1878101062d4c1656383d915bd17762ee9042a607399c7988314a603167497fc52508fd171e33b85c70dbe359c28f8beaa5fb1d643e352fb8ac219dc42e52f9a26e1afa97bc08f006544d689a8aa0a5eb24f44c94e859d0a2b72601c56118054bce56983d915d54bbe0bf92eea5e32b745bb8af5244241da977c1770c194bb633d860d02de1b027e1c82b09ba3f0a96fc2b304f5427e8cb909e983700cc01a8c1a9cf339e4577433585920cd417b422790561cc423d82270e921d4496e804f002a4b7c03387bca13f366c7da909f0f794ba63fa83171cce4ba401a425d8f9609743e2507194ae29dc71c8ae086c32bac8388a80850b0d941b0828504754bae1cd8ac49bbf05446ef52e98fea07fc18b52e79646189c58643d387a62aba972c08700650f4e1e98ae0a5c7189c5a152e1868e0bea96fc82b026e465c2948610a5bb1d2414a8750a5b71d34034824ea59720ac30584dd0b0e2bc451492caa08f0b5482352d98ece431296bc1e105ed469e33b8bea994f1fbc8328ca7010e469a962d0650fde0cd4187821503f600d40439236a5574aac90092c50b0d4b5656283dd15514b4e2cf80871bf54b4636791971b354b3e2cf87f701c21b3c01952cd8c164b1430952cb9056183c57887b9011239ac02f52c990062ca2963c311061e00cc0ff8f30a58b05ec12952c38d021a0c2cf87bb1e6224cc6fd50658fde41927ccc11713b23e64089526d96b22dac5bb926d16fa357a960c4b9096e1aea95fc80515814af630686bd02de1b7a95dc5c7187d4ae656883d915d14ade779847d0a06182a95acadb07b22bca959c63f0aa54ac60078136a55f18d42a952ad802a07aa955c60b15e2019c6b347b38f661ea43d38b5a8f672d743d98b648293340456f406b829201ac954c4430ace4a9e41792a4979f0fdc1fa8aa280d701ac2819231029220bc5e786e30de23bac2ad92a59aae491a948c55b235e4a442cf4bcf80d6140c49181491e2612042ad8bcea54726bc4d88d5113061b5c5a88b531b662d3a5e7d24707ea2f3c6604de78596379a950c7190e4a11f294fc293051a09ea7cdc3f505a23e6a94ecd570e594a5e1228750a5231a04798441787fe060420b525f8dc61fda6f3c2d703d92f3e1fb92330d02004494b4865859621924e1cd9b0ea213743de42178f4a3d020a4c06b0a06052437186f1042e20ac92889c324623bac2c19185248e156c4159251179e1fdc6f390039cfe0b547f98b72938720ac00c8309138606040094c978bfa45cc29487bc924715f480143098ace0c22200c7f714420b3c02f43099056005c26f8922842f052437886e300d6140c10b8309087a11ac238923108023302304c883192d100638c8019002e06042ff85fb0cc2185c34086770fee004c92f8b970c1210042eb8d4307e2499c947d28f25222d1c4348ae6a523219c4358aeea51f2d345b8887d15e94a365448aa71dce29aa933d28510022c545308b4324ce2a72942cb4d163e2a9c57a8f7114d5497e39080250e32185c5b3865f245e05740ac815f24be0b6c60788011a360fc45338b1514c22d0c933cf7115d5497e6a182ff06960fe248dc63b00a50c2610b806b0bfe17ec0a486e3123611dc2c1857d246233040c086810fee11fc2cf830909360fe41aa8e610842483290cd25f24ce20da200c3f90802325c5fe841f052609ea1b9c2cd059e37ea10bc14900d6185c2288373002e159c21f843d08d611c410b8615104e48649189285198149961b39264a50b166c2d285cf16ce48bc4008c0f162a2d746ac8b5aa4f73a54660525f9a5648f65508d31153d3ebe17e82f7066e030a6d7c15d02be0bf21b9c14900d6140c30b891b0ab618d423b857d0c7e48649188faf1b5e11fc1b94faf88ee156c37884511f5e33042cd8e4d221f12149178c0f247a443c400882314c217045a1510f8e0248f44008b5d16b6208c5a18e35221e) (ReplayFast.packedGroup 6 0x4074634923124960c94417806b1cc63af4309836d211e213c408881311021fdc92c81bb061e491a84fd04516b1423e192882f249640746348e630c260db41c284510e02497c7bbcf77181e20045ad8c9d169d08166ab82049933223471080270b0e35c464c501d98d2492c192882f00d6423c9398d9f05ae4072847c82f1cc6423c16b837b213706fc3fb4c69a462492c192882f18d2426c5ce860b0c1e46e45d4813304ea13dc95084dd1ffe1b3c84f509b80d60c94801909b18d20dae03583252006423c03583252006492c41785211a8e0dac3fb4c69a4960c94417806b1b6e43d48a18b9d2372018403182450f7a31a28a1c06b064a20bc6db8607211d0dde3a883770fed181e417860706fa0b647ff50f580d60c944178db7213748c438c83250e4a3bcc847cebd1ffd400e41790330c0e154a6a3c7f3105e181c6a34db785ae36da1b5c2d906d60184847455385ae154a7bbcb5916d632745bb4dc196c23ddc5a74d9f905e182c30784f7025e014a407c2d90fed17765ae885f16c5171e1cd8dd08aa709341c14419864a20bc03582cb0832154c2818583230a40bc6e088648aa710642ad8325059620bc91885c70bba154c25c85810b96205c77992b705f61fdc75e81b51439154e20c855b0b0e02dc8218325105e48c42e382cb00d6154c779847d256e453c660868108fe426c79a859e8aa702dc05f85528bbb106491885db1e1e02dc05f806b0ab61774192882f0b8e154c779847d256e3ad498684fd0cf23ffc01e90bd05961c048198011048e0dec1c283a505ea0bc479f885b11161fdc39790f5249a06ec114922d053e284c3d98d9e8aa70b2c2a945c78596497a2a9c473205e014c1bd82411ffd1066192882f00d610642818553005640bc69281350b8d1066192806b08323af441790bd08a21c048a184810086013c91887250e52400c7ff9033101e0e141d28cd9a49a489c1b886d7173625d44d8898b25062a1c5b08b6f16d22bcc3d28d98901f0b2c1bd81b126250dc6913924d169e2d5c5a98a7f15d22d4440787a5055a0dc49434c9d993a2df466c49f1802207fc4f8525b826619ec3065143864a20bc16586e32639443e5ae8b1516b64b8c6ac509b98560ce497792c6a00720bc9868cc09f7749945bb8b6316e22a2457a8e6b96d648843d282ad1b3d35161a6872d0ac2350a512c7a7157927c692d801092b345cc96e87bc8b8f1bc4165882f08ea40bc432837b1a4a04bc3dc8faf0482256220cc2cb105e13dc1e4902f0de20dec6928865026a1ee4122824108310c960359231044e0c9441392b3109e2154408881310fe220444185c71b0a3c4c240847d0ab63aac9558729259a056c965852100a6491c9618a250d1639ac823817f2069171e9188325104e089c959884f102221547ac84f70b8e156c9668eaa8b8f0c944138227256648c442a83c31eb213dc1e0884f102601ac0218729248e35142e346a9a5de039a192d00324623eec113806b13e21c949508ef3009e140c19293250d51329e5ec92468d53156c2c38cc10d521a0423f859f24c2009c511c0db248d12360348a22864b1c9477992a1009e140c78c80510e4e156c2288701194e22341a5881d0b4a16042f185cb00ea0bec4eb83850386426c0da8f390fee20ac61992bf091a21845a08afd168629f452e8ab522da0c92246d143135e2afc36d8cd912f624f42464ca78a0601440278ef30e36329c2c0881700e9329e78c8f5f0ab6161c05b8cc10d521a0c340847f0b3e039419c92c293e3400c9188fbb0ab6089c03584510e0227c4779847d009e0144281910f079a49e465385cb129620ac9444ca78e5e0d4c2ad87010b0e4b344158ca712964c7c35486830d022a8c23f82b50b3e03f607e842aa4f3225c9929278a513182c3098eb5144a35bc345801525b6025a93cc72f0ab6161c40e834306ae4c7c660510f9de611f402785031e321cbc1a7910f24f2160440885e325c208742198e011b5a183293cc72f0ab6161c96692c5248d443e02785031e321c6c44b82f90b02207278cc7ef1a8927c67dd855b246201ac25c84ad13e23304923885d067e4b0a4f8d2310e5212e4801922f044e225c78c910f181e200440e8ad316ba2d3c54089f115393c66801923109723c62927c82b24f1400e9188fbb0bb6089c95790031de611f427e932b1981469e9729034a21f2d6456e8b7716c62dc4857ca89154e4a2457a5003a4623eec2ed84ad234e33027ddc2272462114438080430e4a3eec9178eb9181e20045ae8b4f162a4b8c4bb4fbb844e010c97d8cc09d7348bc5ac8b7716e22c7c8578b4c92470d2c16485c79e72426c9934227a4621b8c11388270b8e156c31f91fd0fee20442c3808b249e3ffa2e3c227104e48c438f86f10dc63bac0158731009e35148718cc0844f48c438c86f10dc6114411384790b8e248c2c18fbb248e1c6431a86170ab61c7c75c882b0bfe330474a910f235d3eee801834b1f75400e31a8f19912e35ae62292468b8f089c2ad92310dc601ac6b585c71e324c942c393292006491a98fceaf263e1832995c6772579400e3f7871f067e330418887bb1c7e400c0718eaf0c1a1a0496345c7844e48c499285c7248d4ca62ad92cd2402359c0338252a64b172c66045c7a4621b8c38c82270ab635ac9328f190b0e026c66085c7112e207418c8c0f264a))))) (q (q (q (ReplayFast.packedGroup 6 0x216c2fe85ff0c721a8c31d86790d4e423c932805312b2196415942bb8e321c9424142b5840a216c91880fd0a0615f42c1863f0c6a0ad43418fc3245e4a8400b90a91c1d0ad607e86350c7e4614102885b246217f42ff850300d63f0c91784f7091a0aec392904d074e4a2c3458ea102ea1efc218826b0ea1081691880fd0c0217f42ff85fb0cc2140c30b806b08a21c0420c8cc10cee1a043418205056a12e425d84ad0e3e1ca42cf905909023cc44ac801700320db41b88645143a438c7b2892312970b24923492385b6346c91f928486e3197c75c804d02ba057c7bb9247203a0ce403a436d86da248c5cb436d8c2e1c0432f815902be40041b8828912950ad61028cc10d0219dc918841901fa17f42ff85fb0cc2140c30b845109061b8c3908959004a1a443228a1d1eca491c6a18d1b24cd0816660867701fa18042ff85fb00d615f48c2820508d20db4192420581fa18fc8c286410afa48c466086830cee10642fe85fb0a0601ac22882051e2611f482690f50b3e005c64c87010e5e0ac415a8813112e3ddc1c2842b14463802102c0fd230a1a0491886010bfe17ec035925f08e2155419290f5040a0b64030441d94ee2c5c5898ae123aa2a4a1b8c371249a1b5c5cd89b106fa0b2c1688cd9083a48f41cd8d5f15d928764418c92929710c4409842a89ef03f430085ff00d611c48c28325040a3d1c16c8a1c85670acc5ec8431040609ac14e4419a46203f430085fd0bfe17ec281861700d6114438087190e4a1c9c9508f13209a120c0128017003215f43208583230a18fc31a8cc10d064a4470787f71932106427b8f7f1a9e03947b28cf889ef0b6c607926d060620744469311135e20046a88dc08833355c11e82cb1bce10741bf84f709a20e14822883b193a10644d78a83039e4042491c3b3174d232e7a189ae86db08147a382d924b1081616b8241070503f60358205002e00642b3843f087a110c918836b06da03f4305860d24e6248c4a58c03119635bc6cfc85d198135be93592ef0e5e41949234c0384fe33024a5c923087e159c00c9273002e406421e84510e0211c423491af08da252c2ed86df0d79248e21f8567003249cc306843d0e321c94491926b25de300c6604923887a487a1e6c5e320850db641388550c263ad43fb836d1fe103f66cf83cd040a10fc221836b246210f42b38019002e01ac2288701237201a403280fd248248bc34588cb1ade12e4394859f1d723ddc92380db203a311444b82c9067e248c02680c313ad4076607880115a60e4454e4d6f8906013c78c872f203a491a465c45108d61a465b3922f181e20044118b43162a16dc88740fda3720194034843d087e159c00b84510e0211c42349241245e1a2c6b785cb1ae2167c39782b5112e232c07e42b5903a00341a180e481fb01941a98691056a03f407251b99982450e3408683002543d634190f38b964a426b7c4510e02184c9668d6f241e252a847c6790cf6004a80ec3432211400e1bd82d1248d26f692689bd1376354460c86d716ae2d4c5a88a9b0b8e2ba2465c3851eed1ffe6ab8d9489ef463c27b8052879b48c41e6882720050f366cf924124621c9c3928719040a10fc221836b0032005c03584510e021ffc42d8fc31196120c02783cd163e2dac5bb8b4d16b22d8c6e3875f0c4e201c5cd8b3113621a043418e61107a004c0d28385056e10c21e6c04f00a207ac78c8fc310b60f341a58d7f188231a62eb8cc0879b013c7e1885b079a329c42d8817085e38042eb90f291973f0c21f8567002e216c9238bd9067e38a42e5901d142a184c3f783108fff081421f844306d6367c92092310e4a1c9c01287190ace006400b806b08a21c0484788cb0906013c6b78f650c2631a460792471a361ffa465d231264a48c403582050032159c21f844306d649046cf908f0e4e1c6421e84510e024aac87a88cb18d32dcc63450f59bea31a2847c7270e4a1c64446908f0906013c78c8ca7102e491c188830f25de164c10080690d15423e9928ca6a03b377c6b7500390fe213a1b5c82b06d53f0e7788b77169a21dc57a4de58c06491a6cfd2a9040916b61b68de704f516a62d48af90b7e29622d4c5a90b5a295264cc82b25b91f6e3ed86bc8d231fbc3484c69a4ee2b725d4ca93039e29da303d02f06f513de11e92de88332a6c5528c9d153d0e9e28d85290fcd0dbe4028aba86d7159c75a8fc325ba004a102c325105e492c918836f10b6213c1028b9d0c16367c27b92a1245e0dac96092731ace3bcc16b824100d21bc487a436b864a13dc950882f00d649947ff83a71b6d0816192882f06de216c427927d064a20bc925923108320dbc42d884f06d6398c75e860705ae184c0978eb500d61c6439287272542010c02884fd03e231a41bd83cf193201a42948679040a1f9c0dd8423061e2ea2634c82f048e06fc0088d570cf22ea620e8c3310c2250e4008b428c0f250c48f8861248224ba1b5c06b064a400c1b7923108322ea41b586071d7a250c48f885f00352ea642d87190e4a4a84779804309fa3af44a1891f10c621844ad892f0bb637944ea436fa462492c192882f083201ac228870118d240741c2908f173a182c30792731b3e2ea426284f71ace0dbc1d98275254201a487a92b70792493425c87290b0e081480481bb260e10749519282a1eb1b8c3908204a11f) (ReplayFast.packedGroup 6 0x357c76289af154e236c2d88a6b00761704197819301f5180691887190e4e1c0497793190c022b4c5408b4f16862d8c5ad8b610ebe330443085cb103a3b4c54e81cf1aa64312769c31910c20d2c63b8aeb22be2982300cc0f263248c438c87270e4a4c1c4008cc115ba156c2e58bc1235e41244378d6b1b8a2a247698aa717b21804561531f9c522f0c31e860d0d5204dc0bc8c2aa6334bbc91887190e4a1c0498f8b4f16862d8c5ad8b1516022d84430875f08be4c648ad531fa4621c64977931ea6573a548685327a4621c6498fc725263b2004937530790022d6297dc80116154bbe91892ef0ab618d42ed86bb0b0a1f5403552efa5de48c438c87250e024bec5698b4f16c62d6c58a8b0116c22bac22f88630716327297dd2310e324bbc3938725248e33042e78c3f188a200476952efa462491c5ec92e38b9e3302970c01701c94b7e6608c3f8b9e158461f92d18b36412443752cb8b1e3302962c7930c86213a43dc87b15d521be305886f0c29421e15287ad210d4b0e3ca81dd0df54b065cb884703ce1bea617cf911806308c6178854a567308c42a86fb04ea0f12957c1e5246d4aae033801709b204dc30a4ba784ea054402940df89622e9c06f8f30974f2e9c01984b0a5532e5c425912183c20cd26a4c08f1a92185427c860e9eef41cc25c84df20e63ddc8e0504b82e605f408a4221844220dc41d91210ece0e2c5774af195e2412a953c04f0a0e33b2853c569214d4a960a883caa09732bc1298f908fbb0eb43ee46018722412a036c011002601b227bc60109ed24b6958801312594a8e28588389a9b1fc409a8d4d1add300e0268c02a5430bb450c49cd8ace2732948c38505c54a2e31f855b104e214c42783b11eb2141427d9289a59a3e42943cb8b0c8a209c941cb9510a549f62c391e51d5e480293cc2451add49de5cb8847057210b2939c27504e208a2158c78700620ac48ac875123f7148c3de499d825e267489951478ac20b2472690d51c7e1a043418c4c965b209c8a390128bc345848c243738baa38942f0846906e5178671285e123f62cb2936c7bb216a3ffa8d4c5670ad246a2935c24d0381499e0aa815705f136c66d88372a4c31a0434192608bc3178482147dd8482076c3ee47bf8c2a05743df5261905e181c8f9891f049635ba92fc2d7070148fe149837c99db182c6768610a45308f41bd4d65904e18fc6569091109e31646b2815124023e4290fc791077a215a51ec0131479479e67d880ea3cb156c2c251b9904e2e5c2fe86010766091494b87f3070142d616990b4846308c41b250a985a20fac8c790a8a21f07f473343938726443a3b1c76316fa3cea3b8c62b0ee220da1c9c773072620e2303c6cf0c0e46e400851c19056006436691e6a3731edc96841d583aa090c13d512d95a630a4575492f92de189c497491b85b2246c896800ea2670b2c8998052a34f1584415813505b2246c612838322e71a0c125800e8f331b3c16b8798a14f0b6448d50658ee241945be90a6974f1b3426f8ba69d47003c75151239eb22152854c82b2151443e7588388a1530df41bd812f215143d606580f4a17f0ccc1648491091e47ac3dd92c6939b1b344e650a9848a014a84ec4d70a1141d615390748bf7156c2ec85fa9a171c042288d0b00d5423e13490be9b3720bc6cd506588c21dc436b4923a0c61fd43f78922a0c725d460c909c829b05bc0a681a29247260460c8d5f12462ed2814c0e1091e00da80cc05123953efe7df8a7ca02302dc7c85001a002079c5cb88eea00309d43bf86c703be3d6426b914c9fe3201455e4faf8d8e137c64c90731eef18540a98f609d730e2c8f24ea18bc216c2069c0d30065383e16486fb05f61b2436591a69c031bbc3c0902a8b63156c2d849c39f3e38040ff89c28963168c258859c9807156c05f8c0282d305ac0b44e01836e3e7a1afc39106bd05a60b480f89bcf1bb4035463385a218ca6ecd185195d372e09783ce9b830ecc5cb4d9f87ee0fd40084d9b85ae0e0c14e8133002135be16c906299f342f40f38b9699b3159c64cc4df089e45cc293895899270a643de4c03a30a162a5d3c48f089d2e762b3860f0c1604bc26a80529247185c262860a923704d45ce8f4706fa18548c2868b02be1efe27c865e86930d248e046a785a240a2351c7b70496366a348d2511b951a2e31b891a8cf3004c7988fce8c0f13743da91728bf718d42c24483a3da120a27bcf47230912e6028912289070c942d144819a4a0e0414982508833158430a8135048208f401b8493044d0c9636486cb00650aee1a589d6844f159c00981330c2903f6156922880d701ac19280fd0a06089c24184810ace367a113c0fd05761064113806b0ace10f4322843f104e185488e85a319810aee22880fd0a0601ac1928419044e159c21f843d08d648c415d8cc104fe197c0a9861510561a42256cf591f5d12366ec8e8488632c4429d8af6883320bc37886e3064a03f428192311dd6159c952437196d62a7c87d8aec86db078417d4325a46201ac07e850306da156c3718471254e0c921b6cf13243d0ad643282cb04d2181a159c03700661682102cb4510fa2bb2035c0fd0a0648c415a82bb040a01ac1b6837120b2120c240872905650dc6918820501fa140c15a82bb06da01ac37186f10e420acc775436da45e287494742b38032)) (q (ReplayFast.packedGroup 6 0x1cbc5408eb91da62baa26acb610eb22c543808b43262a455c4d589af1c6a14ec6a88b4f1602418440288030e52070c55c8db1164d037e06f924684a71ca4580845f0b6e3f1206fc2031b2648c430089c304a6037a101d23109aa379c1018cc10ac2142c578c5cb15e22f02285cc0f248e080c660856124621354390871f0c021c0442e8c3f0b9e20ac78e92bb0a1620047dd485d90022d9c41586c71eee4c2a26ad23109aa33045e085cb0ab6080c72f885d15e1397e91884d519822f042e5855b04061804993882b0f2e01ac578c589010e3c8c354ce95248d17ee31a85fb00d612dc3cb8f7b105630040b78af089ab491c857923109aa1ca410186010e021aa49268cc10b9e3c749328c0f20724a8c4d78d51260e397c36b8b1908be2c12354c6a909a942be300923109aa1ca41fc86a990561aa48574b1b8ac2183c3059049163542be83992310e521cac6609047a0e6158430587f720921b3c2d191ed0065335e4008c0f16e22b748578b588d531aa466b924699b3124424784e310dd335e66b86012462336439492de99b31c0439785e519b22f6498b4cd9911e4c5a66bc60124620fe439484d48d531aa49234abf96de1ea45bb4a2980ce28a24c3cb4b14d22bcc55292b51db124b6367856110de168c833852725b51aa691884d50e5218041a192df0d511cae16982d51ffd1aa630b84b90d521b942b091c124da1cac3678fff23da4124833852722951cae3fb9251208e261c33c46e58a0e1e82354d269245e20045b88b1f16b22c2c66b8b308d0f2c7c598895514d5135692382030c0248c43808c0f100233045b88b1f16b22a245538e950ece32dc535449b8d961a1a1b6c05f00c6018449642efa4620d3c394855b0c0220ac1778ef3256e01ac305846d0f42160c8b042efa4621ca44159327069e156c601849b05de404416780b706da461224dc82b139a4aac24a43cb957e2d62101c203248d0c263d987a516d50bb6300872f0ab620ac176806b08e611a43d0827904ee345c177ca211ffd0bb630092310e5e177c750855b0b1202dc2c29185178620ac5108fff0d9a286418484df19b20bb4177861504e620746d6842b112d080e101855b24620ce4164849b1bce1c8460186e120324614029901f2022161440885e30dca0f2c17b81df206a00cc26a86a88dcb156c1648339203246142c285e32022407c60180530dca077c37d84fb263d1b961648339206a3ce407346e18dca1b84707449ba462080c30082c90672156c24d879700d62f0c39585df235a3a842c28589188a276431e88971d9e40d479c80e7217e46ba79cc2c900ca0fcc1008f388e57126c3cb806b17861cac3974bc38ab618d42ed85848e5733042e5901f188a18f48c2889703c22f0a24dc2c90672156c4158a210fa6286439492b71ffe404405b918503c24a52101d2472462330424d82030e421c7c300833905923a546d88c7903ce40d407083f91d2a0b2419c85611f06173c39591d723b60be27d7cc792069126e91882030c02270c92344018d8e20ac2b0915f1f5e10043fb85d723f2126c2d15249859a31e291bc3510bce02e40ce920c93871b1c41587211bce0ce41648d431c0215a42b386fb1386077c0198bcc8407080c6074db186724caa101c203260d0aee97289d68407330430092312072080c39482bb07f23e0c9328e5f0e8720045b843f990022d9a15dc2031982094c923429d88be2c2a129d2310ac220ac510872905921fdc3668fff23da0384824847f179a1854033821504a648da101ccc1248e180406f856124621cbc2e9859b09621c0440080e3217e492206fc72f0ac248c42e9859b091e12446d884b110ba20ac3e98a210fee21bc06f820325ca1d0c3a382bb07f20a7412a826f04e20bf2996c5e518894c5e4009248a4eb21d483b4e5f8ece200458f8b0b1cbe2bd2769c5e51f0101b6007806c9cbf49d46a04bdf8386026c94a4601a4621c94300882b262e397c91887190c022d8c41587270e4a2f7c6608c3f22be175c9384bdfa4621c94300882b25be180441592310e4e1c643928cc11da62f7a72fc601105648c43928e5f262f4c9c6604e5fa4621804392882b25be48c438c880116b21c945858b1f08be2ddc56e872715121c045a686271cbe2a9c1c881cf0d2a33f498b8a6b063a2cc474a8ac29cbf48c44008b1f16ee2d34313871915ba1c94585932d15ea397c7e189af1851397e58f8b4d0c4e16dc72f8b58a65b48c430087250e321c9c7698cc097bf457c40b8bde9f3302f41a885e31f314c9e2e5915ea6330c9c67e52ef8bce389a62ec45f05f20bdc04d81c318b94b460d78034a58f200c53c4d53859247ac9634bdf8ac220ac51087d31aa6412430a860b02a612e43be83cb03d62f7c8a6515f8ac24b442ce47d386721f4a769c56110560d2c51087d31aa6412430a860b02a612e43be81eb2382453401b80891901354e2b0882b1442442c2d18b1b139a21bc30792e509ae12e432f815f00e91f4e51082c91efe1fdc81a86cd25c9180691887270e321c94380860110b6204444687d3111601ac6a98ad315022d3c5a18b6316b62c045b08aeb0ebe0e2c65a9077193a2a744da845f115e2c5475385b114c1354e60786010fa601ac918888b111a204442d87190e4e1c94993855b0b0a162430b809b10022a245858add16b22dac6e28b4d15ea) (q (ReplayFast.packedGroup 6 0x27ce8a591a92642335c1ab880122ad24b664e91a9125a225c06f881a925b327406f892d16c22c545a78b5d1b26207c2e989ff160124b664e922f1982303c9238801125a40e474a8b1f16e22a9c53586271cae30c44f9492d993a037c40f85d307f220ac4968b1b0592411a496c5611056288406f881f0ba6327425c86e523823ffc16787f7125a13e432f91bd228932768578c9d198247b48ed8cf2a3db0c6498a86a91ca5476e6608c9d215e303c92388011d2a0ce48ab51d79db20d5c53451cb8ba63cd42ce4c9d993a46a65a18cf390022d3264ed0af19e633048d48b61162a2bac54e8e83193946a66608cf3215e303c92388011d2a455e58f8d6395ea3f145534cf3a15e3f0c06f8d6316c22c545b18b4f262a44b44d7895110062c9c40f85a50ba633cc5804d63a15e358c06f8cc1103e174c8ab882b26392e9e81082f905f61c6c5d3516184ea014a8abc0df103e175c2e9856116360b2430787f72042320417c8f7f03c24a92805c2c90ad2159c80592d11afd42be857914b867e491a857c0df17a14086044814f0185358e06f86170972358c42d888d22c6330460792471d2a0a5c98789af12a244544008b1f169a29ac72b8aa6852f0ce440f85d3052d2e865d082f8852f0b2417c815d0186005c8f680e10f7611fc5e6829700ce0ff27fccb4d1f8b3a0c5354fbb865629aa6b1c61701be358c40d8319198220642eb8e531002303c9238b1f15ea2d3453583391d0644a2729cfc315a62d845b18b4315d64bcc530912d1f62394a6b1c0df1232491a657c50709fe1fa215dc70d14fd037e91880df104e0aec2ad8d630c7e20442c38caf0b0a053c0358b8b26513b960e791b49d172d0c43e8aea9ccb2a3c43e8a989c1f486c58c4611867243421b6c15102ae112c30885170d810aee06f882724620aec390871f1bce33042b0915f102e204446292c51b1619145cb884d04ea399481086fb0fe61b241b6924719db038481a4c79904e23149628f58943b1c846f3882706720b2410185690ace467416481df18f2473470780b91845248e6738639104e32545fe8bab0a024bb467644b1943a220c7458ff8895b2a9c5858a890d2a29aa15dd2472462037c41384b10e520d0c256923109621ca449187c10576037c4138cc10ac23a548af85a51022362c30b8601251e3b94568cae915a22a6c5ac8b131682297c773c3d91db13b963e0928f1cbe3b3e4008ad31d432c5454e8b4314c22bac9798ed89cbf1f049478aa716162c7c57a8b4d14d634fe22f853b0152064c6254601972e19143218343143a2ff415c9277086a0fcc0d244b192461f0491880df0e5e330441385610962174c070886f0b36111428f803705a6438c3678600987f17a47134af191063a2a491c2bb2462037c4138af10e521c9c1a18b1916a62a8449184ad910218e461f84ac92472b5c5b88b0508be48c418080df104e1c042f78b47245a163c2b0915f1dca20440548d8b0c2e34fc4a98957173622bc36b85af12452bc615d923101be2bc45698b5d162a2d3c5408a9d0e4a265c5808aeb198f0e1c98c4af1a462330457887250e852bc69188e950ac20aec06f88270e5e21fc4cb8d8b0c8a31644288385260e44a44008b0b15122c7c57a8a6b065e33f2491c755143a2bba15dc2bb248d1b7e41388810c72339c4278f5909f6140497692a6895b4bbc8d48d8a85770aec66082c924621ca406f88270ac2457c8718811165a362c67d86430c8a2e5c0f084ac85770aec923460189c6013c321911d180d0aee66082c924620ce406f82ed0e5e209c2b090e31b6212c443781b5089a0aea2fdc8812659142e5b5875723e113564408b4685df2d344028ab485db209c43f9203172e466a101c72106721b846a140dfa462037c2ad820305da379c1778af11b250bbe17692310406037c6f3872116c6200c4028b271572407c19c82c90dc218f48e5918485db18041018b610bba2d8c06f8b5d15a648c43808b4f0ece0bbc5a182ed153a1354862872913622c044c7853b0f8a1ecc41593271b250bbe31a85db178617ec779806b0a0a1b7c95e42ed84062d843008b5d169e1d9c2ee8b6301be48c438082ed0e520d3c1778b0116b61ecc29d89231c790bb61018b61169e18045ae87670bba2d8c91880df0ab62b4c380872f15020bb42ef87b30f2e3ae40358aeb1d4216142c4803f0c2e18f405b89ab0a5a200c40284bd164e2ae42478ecf1bf5094e15691b481bf080c5b08b1515a618045ae923116c6177406f8a9d0722094c663882b16b637444d78911100a2ae472f8b4f0e422a04773850b1b25397e5ae83911ba226bc6a88701204613543948b00998f18041018b610bba48c46638b4f0e3e30fc6c94cc784062d84569860116ba48c43808767218a26bc6a884d50e52331c58044d596ba1d9c86289af1aa21352129c20315a62d8406f8a9d072218042ee8b1516ba48c498a8d2b135e35444a8891104a62d3c3908a8119823b9c64ed2470a173a54530425396861c043b38253153a13566878a8081bf18041018b610bba2d8c5698b5d24621c0406f8b5b0f661d6426a850b0e422a0475c8e5e8a1748c41018ad30c022d745b18b610bba037c5ad87b309aa2c543808b4f0a161ca4580845f193a0e2c72fcaeb1f06364a285d23104062b4c3008b5d16c62d842ee80df16b61ecc26a87590e02) (ReplayFast.packedGroup 6 0x87e9828afd15be2a4476c8a5483ab037c03c8997012e18344138cc1020e235c578928f22be175c56885a5163e2b745a68b711cbe3fe430b8e8520e639fc82341078ac2183457888270ba616742cd881f103221bc247910d09ae0b6c1e48e732362041c1ac8f35044a087c3078b971096211c0ea827b05661d1c04890e285b71b1c3bf8eeb21c6024418181b305b518365788827110218e436f8ce7109e36145c5815102ae206430686c10bca137406048d78d8e1dfc37a91c10ded1aa66c58ad686db209c363877f20021bda04bc0970d52330214bc801169e2c5409bcb4316ba2d6c7d88b00812f0a5c03c836d1102220c42d8997104e037c04b8cc10ac2301c3058137098a0e54065911d011e0544192885521c6350c3aa8303103e16947678b1f16c629ac5b58af5169a2dc45538db311ae3f221cac59d072a168a491c8491bba3d6204bc29700f2209c04b8cc10ac2301c3059021026e0ce41648f7f252a438c0eb844d0da104de2b091cb1635025e14b807906da220c4cb882719821584603860b012e248c026911d026e16742d180670ba64252491c92310aa05441e2492389f61e6a14bc07906da037c4918297248e0d444258b9725520b2440f82f705f2076c0819034852f248c1b680791096220c06f8cc1052e491a491d24724f6248c923836d00f2211c5cb86171102220c42d8997104e037c660856113e6070c0ee81e319b2383c5698ac9159e2b145468ad714a229c42dd819301520ab43858fcf158e3ee486b4fcf8ba61674814859a99b32c7c5358aa715ea2d341948bee9247491c93d80790c86185c1b688811106265c4138923212233042b08cd8924701e41b6888110b6220c56892470c2e265c06f8343103e169466085d312461ecc7078ac9159e3f3c56b4e0f90023a826c5caef07b2383a4f9c5610dee1bf4364802b0ba616742cd849113e533662ce859b19b2457a1b6c99700f2037c1b692471232455c70a881b10320d0c896924b1b1544b641386170c8619145cb9091118a308c13a8c7d0dfa1b24015911f8ba63302848c5a5251e2b4466085d324e2248e72f8b7086db209c31c86df19ce213c13c89231b0a0db41e24ff994d62a9c76c8af48d0f1a1c55344ad895a2d627e7cad5158e3ec63ab9050932f01e441380df10fe265c84886391d1235d46604f7790d63dc24cbc079132e0bb443f88271eee18e4673884f1b0a31640ab81510d82151c2254f7780f221fc06f8cc10ac235d47448d8a925b21fc41388c50f1224b442786c9172e09d41388d73242a1fa2752c5e910313a2641386430c8a2e5c62c885104e2153e3f487e30a9d3996571886b1645373654c8a8f10d62a9a6ddce65154124b641392c50f1231f2449caaf15162ad47448a4e80f3037c66080790b9e207c9908cc1125a037c03c85cf103e0c6440c888b10b615842ce8c17248e3a5418180e1064a1fdc4158c0f112636c64008b1515d62a745ae8a6116b602a44d04893963e2a9c56e8a6b2442447a03cc0792296224a6b3cc291f623a924f9c9f310dd224e449932100f12e9e93b840093e735246b384e3064a49b2449c079198247b49238e95100210067fc8b1e80f301e460740958dea36ec2274079998224b406f881b012a22342008ca316ce1ecc03c885b103e175c01e8893262a2d0c5ae8b5b16021d6429d89ab0e2e201454084291571224e4968cc11946037c40d8095111a0fe4200ccc1125a037c40d8095111a01e46518561105649447bb8b1b00561002214c1e5066a10a4117485d90ba1c343848a8490bb2c143858a74812b303c8d4923501be24b4660881f0bae328c01e881b10b601e46d3862710ba2bac5b192f314c2394c896838b03260cbc4da8a81115e025242ec80101be24b4660881f0bae328c40d885b00f2369c31385a50ac22bd45358b0b1852064c4d789b5115e446c56182c9174e27cc3f5916f1b622a240e1870d041f0cbc01d820e812b102c0f28dcc80f3303c660892d01be206c952888d194601e45b3885b103e175c8db8893128501e6660892d01be206c952888d1946158441586c71eee1fdc5dd81b3012a0b6c42e8078812b158404a8091184a3f3a449c62714ce48644d789b112a2263c72b8892a36f037c49692a51982206c446885b194615845648b1516222a4c57b8391236e20ac3638f770fee2eec0d9896f05aa36fa8dbcb19162e46dc5b652a59982037c40d885b103e175c4c3cda71ff24a944c38adaa54b3fe493bc80122293fe657a8aa71ff22dda936c4fb0de9494641586c71a8540b60ef902ca4372c0429d8eda883f107c11652038bce47c2845c5e7211547c61ab8820a3b730c41918a4ca3af077c5dd51c18e6245f696e8fef0ea1458e1ab881a93e727cc307514586a23bb2703ce070d4142be36486f4a0ef0d5c776492d981e24b406f8cc10b9e305491a909f198224b42e790af01be45145ae8b1515d61d9c43a838b20ee26bc48892471d2a298465f8c6315394516660892d0b9e42bc06f9247228a207a8abc339103545161a1833919ad42be496888b01be330481cc5cf103132760b881a28d730af4116822f035e45f40f7843504ee1ae2618c31b063e294a4f9c615097213e48b191450cbd24b664e892d229627cc8f68cc093e7452c8d4922f13e62b6c58e8b7715e64ad46188cd723ae2a92618c339257d)))) (q (q (ReplayFast.packedGroup 6 0x301c158882f0ac2468c85182ef095a2e3c40286a6980f0ac42eb882f0ac23d4487190830d9e37ec06a8135109216746129173132d010e6609085181e010c158d2871b81010e66091a51e8a20bc2b082b10fe61b3436780430ba637ec09a8849132e35341be824b0d060ffa424c84b2316135c75e404399823d1415886cf0d9a158401e8043180e20546fd8135184a01ec83388490b3e166c4cb817f04963cc2603c6cf0d9a1fcc8d2882f0ac2301c09a8c2500f621244cb8d4d06fa00a40188683242208a2424c84b2316212484e4c079bf600d4030881123bd0ac68d2882f0ac2468c16b8f51102220542e9803d040e00a40f7804d0f0e36cc1588c0709ba324c11651a5905e0b44301834321061b3c85887bb026a03841fb8c25233b313418950b1806600d41895085981e0d5c2eb882f0ac2003440f87291ea2438c84186cf1bf6035409a859f184a11fa7a8c82f0ac20b5c16c8dfb171f137c5c78b8b108e3d425c7c36b23722e3a7a4c5d70ac23a5406d86030d02419c2cf4f4599821b1c6f24eed886610b40ab81a49cbf1c1462e4db7951242c45354d8b92a23d22693c3551dd933be0f28cee96a32d3c5748a7f16ae2d4438582ad0f4a409267ccb53169e2d045ab8aff1cbe2d4264cc2f50701325e09a87f1105e353464b8614933b0b2c1d8899d1b6e375401a806100be00cc842499d972e0f243c2899c992f135c8174bad8f421b945d64c7b8ace137c6938c9925ba325c8854c2f809e01343ce49c3809a079c5de444b8e420d3c8b744178d8e0ce49288ec7210630bc20b87190eee40b47a2919c882f225c4e18c7a847b0b2c4178c79076246948db844b108e190c3228b9719f24c4c8188569026a265c4098041047a105c37e444b876220bc1e48c230f261e540978d8b0082374c12383ff0302019c22551b7a34a0ec4165882f0672287481682f719f2308c0978dd2a34b20bc363877f19f2467e37d806b0ded3e963848fa49c5f38bc87592249f8b3d1c128440d9f8624b494743db9f8a2dda152c3db054a1032744ce8920294666168830ea30f1bd43aa89aa9d9b1c6476651778f8e34f4207516385a233aa78bcf17055d3706417884f1b8221428afc5e921831ca4860422789be089a8acc4df0ea512e625c86e4977320bc26e87b521062ee4031510585a20c448828316a29f0c4418b83430401420e3669082a28f17a4392881ea27b49145b1513b8e423d124e3c5e5138d44ce0f2902d040d44b67ad87f6840f08bc115828b040d3b363638ecca23b202455550db869e1ca440d50bda4a21f4a759c3411d6536961a98da4a12b2d643bf8b6aa1231c9c8f846b986a61ae47ee508795ea32fc535506595d232fc52f4f9386aa17a47c950539e9229aa4b7c80b1585004e007801312dd3ec63d28fb0920f003c0098011120d40fe1ab8daa92df00444b7501395c20e1c53b907118863842805c729207d39967328b309fef29744358a6a9ec70e1c65f8e11149524b643f8719125a206276ac87f0e4e458a719c501058d33765708877162102ae0558cdc99db1dac7b1499d9056267248dc82f1235169e2d38e328c0318e4300413d802a04f236ac5c10da910964408424985f158480549ef802a33b2370c6e30dc117fe2ff8c2e8b8f21d42e3406f8d0627ba00ec06f003939c60c08ff69087210c6334ca590d23b525cec82f17390c263e0830886d7137c1b54c8983aa32225c4c8252025224616a913a875f0ebc5c4460d8c1a3292277c7290bd247c21c9c861072501c60388e7080e701cc27740958d92025235cc8910d7126764ce8052923704d448d505190ee467a737c3291cdd10a619984288c03220c3004377905a0dda823c86120c940a693292f092b320ac4ac413da30e04f2613c32b184d31563838c548dab21f436a44258bb61092744c6391d1133b616a8ceca0031c0c8434d538666354a617c827185d120616584809ff31564949402d8ab24a6a00ec01d0059268643a89a09fef01948cc484d9dda4832421c84d10853fb602891769f8f1c347e34dd38596374a2ffd2c118f113de2ff84f69f9320ac8004691905a1a42113c82f044d0ad602882b49f73160c9944871830221c24f8c2d313e139762df8e5c9f1721348d24f57905644f27aac5bb1f913a8643090da8cc718643314e5f90e6414a6fcc8271ea9377619b914686e715641b94db7905a49e21b5c6cd06d536ce41692969b1720bc89944838fe2120a6b7d27f20f933661668df8991309e48dd45c98ab21722625c55b229d301e412915897130b245c44b2d88423fb258dc8291ead12361ad848c9483100c8ed4887910e487a516c6cb258527ce31f91e4932f20bc6b74609904e1822437c82d1b6d154e41685528dbf0ccc644460d904e47f22cbc2cd23990f2641490bc86db13a47c542db8b2e28b2112c43f1fed075613c8a40820f1dfc312409781020a1203cc079012e037c4cb860d020e0db4660882703aa491c5968561104e0b243e992a9208d07562b085d30b3a207c4379027221a0f24261410781be01e44cb80970c1a33042b08af1251e209c083915f11ae16942eb8ad103aa1aa41128ad315922b3c5628a51151a2b1c3d4853b032602a422f905118961d5430b860b180e21549298394844b075406f8079132e025c3068cc1104e041c8af85d715e24a3c750880103a9) (q (ReplayFast.packedGroup 6 0x4d407087bb01320fdc6038d6f0d021efa260c4c1097e13f41634035806a491a204c40914990c8e394829786ae2fea10fcae114ae0c8c557406f8e420d3c8994043843e2b1a01ac043198200d444b806f052e174c6228c0f143a445473a8cd6943b174c2b080db068a08f42cf84b310410a5e0378035008601e49478cc11b72175c2c98a1d026e0a5c16483391f5d28766608db90bae01bc01a8561105642f450e4db980de009401a88971982311411e8a1d88020fe693b8c0e80df00d444b8cc1008601e43418681251e0d0c67c83f9154604dc0fe882b1b72164c40e4035808633042b0882700de00d42e990131d9e0b2419c90d1143a438c4f78f7f036a4742767d28f1d9e2b7458f8af5169a2dc45448a6b154e0ab41c390ef2519404e2e9856101b60d145fd823d0966167a01ac06f006a330402180790d061a0480985d70b260a5c354c6a91799404e0378025006a010c660823d052e0ce450e8bf98e5e207a50ec339143a207a14bcf9d251e3b3c5b18b1f15ea2d345b88a8914d62c2c55383090076064c2dd80a91f4e2654464832701f508f66ee80db068a27bc063406f998201bc2e9825480df0d0c01a8cc1008601e43418681047a175c2c9803d052e1c840374b9997f21aa66268c2a852f0a5c0fe90fd06290a5e73391de847b0d0c01a928f1be20a5a01ac8271982010c03c86830d024a3c2b0823d0ba6004412a90590fa600d456886a915ba2c7c57a8b4d16e22a245358aa7070e43c465846a992864a3c0218cc1047a174c12a8561104e01e434090590fa61aac3418011006a1aa45688b991526404c5644b99998208f42e98043251e01e434188270022095401a85610d0241643e98b989d9f4a3c76740358ba6158406d83450b3e36e44f7848f03fe00d282cc8270ac21b1c3bf90e31d8e256416984df1bf509561a18f68847b209c0218cc10ac208f412a87d30e5e3acc1a28bfa9d6749c4256cb1f095a2d3212ac8271982010c03c86830d020d0c12a8593221e36e618983150fe60b4c16a83fd05260a6c8ac806084ab0d0c6608043104e01e434086610ac200440fe82551b7228841648bf9210603848584db9a51e3b3c56e8b1f15ea2d345b88a6b16162a9c1c381930b7614ec65f869f12da24525ccc80125e6298454e8ed915a5095606d8eb30b3e0a4c14d904920ce1d4a11ec82700f21a042b092510d8e1dfc46b90e312b2379c16985fd0df62e6413a88ee80874a3c6608043047a09542e981371b72491a7cec85d16ba2a0438b8b009b730b4466082550bae08f444b80430ac2180c36486cb1ffe04d4070809919f240d419c917302ba032267cc3431b552da679a8abb8c2a449c3074255a48e010c11e8897251e330462282551b4e04dc1fc86a716d22d8c57a8b5916e22a245b58abb154d2da63d9904516d220048894b6996d22a945798b6f23aa2a1a1fcc3431b7104de6d3928119f20fe43d9813684ab158440c86030e3e1b24365920b01c237ea11ed28f008608f46608561105e479c12a85d3052f190c3d982968c87190c58f48c58d021a0c2c98e6722c5142e2e9859520ce11248b181fb00c5095692388c5047a010c32c928f1982158416890a31f3a095400883f52372166482c850a8c23107458c450b96c62bd45ac8b7115122dac184870323aa142c55381c30c21416666080110d0200fc2b090a3221246dc88088131b8238cc25e850520b146e670581bb062d440625f8443220146de1fa9199052240f482286ab0f6646dc4008a9d16ba475454051b790022d6a884c72f103e0ce493842558ac2428c168882f246611246fd81bb037e44242488d9f1b360dec1388254a21315842ce82d1105e1cbc6a68819103e212c182837a9f3b08f40218343103e1ca4037cda7251e3e7432140118d021a0c008806e9f630b441fa91089f3b1ecc8228801026d231666088c51e8935265ae8a810eae366255dc30923a9265e5458abb15562af48ea8a6e918b33041ab8bfb0e523d24923464396c62d645a68b7116163ec45b5423d9a923e7436586c90fe608f40218cc10bae174c7ff91730c8619145cb802b2316308c4628997102209a437e5173826a158483e8ebd0d02164c2718099009e03226a4cf9d0d961b243f9823d008620bc66085611bf604d46a486810d06003c8429247213b04d441785610d4e03841fa809906fa056c06450859be2400e1a19246989f313c7aa4d498ac2166c2ce8d490a3e18527ceccc10ac2428c9234bad8ac2166c2ce8445101f3cd430a4043905e33042b080430596288469c87f7210626747ff91a7026a325c6128683179e003c7ce824b132e40bc1d684d7175a1d32021cda71982010c419880f0d9a1b3c7ff91a7026a30945e792469ea309d40f84f458d4e491a6a6c5610b3641243054c938ba6320e3948818971f0f6c57a480f80863d144178cc10ac22e3c86e882f0ac2203c7ff4c0785b203841fa83f71cce0c4a5c7c833105e158426f8c7b097241cc3099143025e092c3a9829b20060f3e13c83ce933f491c424c0db19050ac62eb8e951c7e0fd403740439e8a330402182b1181d1a9e1688e9501b60d1471f86811b3e40d2158c561056221248d186a70ba63d42424c2b1105e15843f9899f026a2124612838122e635324cfc6cf0d9a1fcc6fd8035123e018c019806100be2054189899e8d4f) (ReplayFast.packedGroup 6 0x14a2c9c801164d137641782d121061b747ff8135214e185426e8bce8973138c1688d570d920c9489844b18df209dc37a441f9be62b0a176c31b199908f616c8d38844f01940338226826f0d5c6f8406d905e220431c8ce71b823e541da918b0a022eac36086bb24b6179c0d1401ba49a2d445a9401399820bb403c86830d0200d42b0801300da174c8d9801b026e2a8c3cb914b07f2207c0359247202627bc1f8803f12663ffc24784bd221a0b1c27f844f009e1fac5054137806a330403685d31106329a00dc0351982006c036d247006a04dc660888d1cc20bb403c86830d020cfc0368aa2826f004c66082ed00f200d411e8137248e220c7308c95104e1a0c340856117b224642c9872f1f0e18048a192b10962184a11ed247006a18240098cc105da01e434186810cc2158419f841f004a27bc11e84b91aa61aa436485930b32350c40f86051bce113a25ccb67245e250c6078801101e299c5ae8ad3262a486a20fc33f1be2378439085d70b2600f47c393031cce107a009ccc105da01e43418681006a2bc400991b30036452c25c92468037452c6514013a48e00d4578882b19820bb403c86830d02158419f801b0972223426c8e610fa6004c036c2b707e23bb2009c907147a004c751890114621a5403644b990562a8c1f887bb12663ffc84186cd09be31ec25c8f1900c3013c02687a0803700d419f882b19820bb403c86830d02158436387f71d8e0b4c00d8de7154601841f884df139a1664421401b8f7e20ac66085610d8e1fdc1698ec7006a2bc49288e9f245e0cfc17680790d02207c72185930e6225643c0801b07e2210e18a829105321d4a3dfc82b1982158436387f705a63b1c01a8af11d3e48bc19f82ed00f21a046f887210b263e1c3de8cab0035197e4f48a1b1486230a305c5d3105e15842cd859d0922123c36e856105664b948d383ed12350bb6176924689b30d4c44687271035006e3418681228647cc881890721f228f400d892f08f61c2429d8fe7230d04de917813687f3174c7b442ed806a0fac17683f905a20cfc6608e3f007e46643dd89cf105e15846ab8325037642c4100908308861124145829106f60e0c1c28dad0866216c44681372352369c2e98fcf097a19842968c0f16da189c4d9896d0d2e16ec20bcbad14d50fe644188431f290bb66608035067e273c07183eb0f7646641688e3f105e15841fc8fb1216a399c60d84d909261854305812f0c02197c27f85030a0e14ac4e68659111a0af439387e88563036c1a2919d1c7d00d601a924681d32d845b48b56806b00d415882ed198203a403c86830d020ce43df8417118a240c3548593103e1c9498e8aeb1502298498a832f1ca5240e2eb8ddc918b0b2419c8719205a207c2c99034882f330401a80e900f21a0434187bf05920bb42b0882b082e1f4a3dfc72717ca164c5cc42b18562491a206c727052d0ac60748035198210341588c0f118a1efa158cfc30e4e0ac2206c40d006a330443f8ac71aea3a0475948c5a0262e9a206ccc101d200d42068719125a0ac460787bf21d62e9a3dfcc0f198200945d3823d8bae08f2158c297130d03a61589246801f158441782cb0fee1b7401b8135192e1a0c074800f01320bc41bb44f58c4e2312271c6cb21b90dde91f838081ab16742cd80d5091e0c9486e8dfa856333041bb85d3006a1c9440f8645056220bc2b082d10c060ce48d889030f7e44048f38491091e00dc6cf81bf06f646e46f685990c16442c27184f51ce51efe16885d30ac21b243658dfb0f7e3f3a481c2d11982174c41785610dba420c7e792590f7f427400846a78fd21f8414782be86ef33041588377072b491c2b0882f05961fdc353833913de43440da90b10d923dfc847902119310dde01a8645056233041bb8b1f15ea2d3455392470d4e0f6a1bbd2470f7e0ddc01a86451982180c6d482b1105e33042b0890315d62b9c5798adf15da203c313917115d21b24365895b173a0e52481c2b1105e33042b08c0f17722a7454c8a91153e203c313917115361b24365890316fa0e5609a80e1072a18525dcc9431d062eb64008a608c8b21fc6e090150c8a31621bbc2b1006a33041bb87bf24e12e76341868105a243dc84e895a96fb1a0c34082d11462427448147bf99823d14158ccc1056219e62e98255248d142e6fd80e51b690ac63df80350e4e20bc66085610a160ac45b18b1f169a2ddc9378b591616413c3aa8b7d05962f941a78a21052e469433c90830b2600f448f9261040e04d417a809896fb00d4393850b05622ddc5a68b1f19820a5c6b142b18562491a5b4c705178919e641782cb2106158451087f7192e2ee4030805f0cf123161b8915b16d22ba236ec2d71d7d142e43f8e8887f30d0c7d888c500210ac63df8035158e3f0c66082b106860b4439385610c06469440f8cfb0a1623142d183f920d6070c0f081d700662e7430b8801162a2d3c5808b6116b6117c3af8d5f16fa1b721fcccc1006a2b1c15883f8918b0d0c7d888c496d320dc87d83710ebe2a6a563c87f20810ac61a182d110920ac23dfccc1006a24b43df9246943b15842cd859d175a12445b4480f901e2bdc2dd8a54901f16dc2e08a568d4715842cd859d2092203a1bbc82f0ac21b1c76687770e621a8c1bb86150c26450c01547bf905e158416883430c063ec436486cb2162))) (q (ReplayFast.packedGroup 6 0x15647ad4f8d88ee177c768858d0fe2026c37c81c305d13c260e787110ece3c227afc71f16c62d640e78c36854f244465f8b1e814b324415380a5116d30ee4468c3a9e9b1fd42b192d105ed3d268888b3d1696186458e4f45901e2bf42df8a5c9e632a6c59a8b411ddb18647b84ecf8966009275fc8291d7d3b3641488811d7f214442783b31b0d3a8e44d83991169135630b861909aa213a744cf5f017a212c7ac84730b1934460298c231a2139d60578fe29ce3141c32b4e698bb6206442d888f170a2bd244acb59163e0a7444a889c9ccf43ac9234e53909e14043624e458a3a14a43614ca9995239047228c329ca315742af891e9c8b02fc19c8c63252a0be4378815f0b1939062b5886d191d37b64058c8e99531fd416491c908e228142e58d9498f30ce44b74899817e0d442f19181022d1f863f186f500d20a3c44c87e08fc71bd43f187e9113312d465445ff83be070c201868f0bfe2d8c38f87190dde2c2c5b8928f0a7639042de889924c647a46f686a1032631e45354ded8e322dc415684030d1e4a3c38f8b0b0e0225a44b588f9131e435c7d38a6b0f460c242eb88251bda1d242cd859f0a423912720c1e716c6362480f92628bff17fc01a4c7988061a3c9478b7123d238942eb8b1f113234043308e4d175d226658f868f0c322cfc63c8035113100764a98be71276259c255801d0d4138f61dd888310a1258e4b389631a352fd62b68b1e8cc72204428884f0c9a3d622decb0b163e16942de85bf0b6e2dd45358b4d06a22fd212fc85b154e2bd45358b1f144e27d434781931d0618647a985bb16ee4a145f7895717ce21fc3348917115e259c5b88e69054a097c703452f84aa46b42f285d300da2c7c5a68b310cc62cfa07ac0f50a5e1a7a6fccb1f1662323c80f8de7103d313e57a8a6b189e421a6f9c2cb05f240c405f827700a5149e36388250efe37b429387bd20924b726f6c6c720921d226f5c5cd16f137963fa8e969bbb0e6c15688751f42101a6e5c6c71ec21bec0f381df229a13e40294dc1904e3ee26dcd2311bce407c036429d963e0a745ac4db58eda3e32039c07316fd36c66d793129b5b02a46664d9b91c2394255dc13315750e365758b011f4e2a021b2c89b114622d44728233071a049c1b24d7584d209426b7cd6f15d9230e22d88c297072c445c18b409adf2b7c8118ae89aa7416c576443188622c62222c4450c293536148837a99f70ca48664ce78e46468228fc08b1ffd111628f844515750db62318bbf06d9335e8918f5922e91f9627884ed0d2d0a26779847d0e9a13f414487e49933056c64c4cab8a761e943e24ca78d96077437b4c999846014c42a82750ded2c6e58d885290cb02dc4324c9785ae3ffa5f0ce1117c234ba432c2cb10ca0eb41348380992b2d0457f8e5914bd322e7a684c098f70b4427b4c1b864e292a603c2d317490bb61cd82ec97ab2d747ce8b7f1501006e91d801a9773354461b4ba7834e05540ac8586973b1b1c8a04b998e2225da5bec55b16f9178605885888b63178c2ad9043017a0d442f085e306a216c4035881e96fb4b342c34b6d9646202c55a4b698bbe30e25a8cef30e9a3bcc373875295b7178c0064ad5968621dc5754ac5a6362b4a533c6e700d5290e6fc89f2947b156c31f928b10a637e4804858a9463177c6414a2592ea14ec71e4a1d8e3e2f5250dc8811031282e5628ad714e22b5456d91f5151927a68e989d6939b499c0d34997962241c458c4987911a24624adcbab1d792566032805f05b218ea3eacb7116b21c3c58546599ce2365231dcfc5070518de5a98a65150a3974582460b96e22a246cc8b588c0b2c7c8298b308acf159c7fe4603809e37aa2d6c9af12a215b422f8394848309041c044dd95ea39045444419944a265a1cac80315f10c964418f94847b2c7c5858aa7151229ac72e8b5883b747545ac41bf90022c02082c0791e62181206ac88b0e4e480a03cc3431f6101b60098cc10cee173c03c806d105e03544478e611e3a1a8c3058a1c81ab004c660867700f220bc2b085cf04fe041406a82cb0fee11240df8c39072906fe009867700f20b2c417856104fe173c6a690490c6e18ec3458615205e04d498981db006d041641786770ac2173c2ce827f1116459c40c881d1a9a412438c87270d16185420c81bf0d46041436185470faa1f7c83385ad0fed06fe41786770ac209fc8b390490c2a222c2e786031e92419c0a685470d8503560098cc10cee01e4036882f0ac2173c2ce827f01aa0c94248848f047a19648f3803705ae1fdc0df81bb24263cc492b82d7105e366c1bd838304e2372a11ec56104790c960098cc10cee01e403680d52256369c932882f0b9e353430b8325249a491c7a48c0f106e26bc6a884dd16c62c2c5b88d4116b113765d686ab065236c2192c013198219dc03c856100da08f626e924681ab20bc2b0867704fe173c271832501aa123c7e78a1d047a00da192c561105e19dc13f85cf0b3a412430a8135064a3792497cbad186524b63858cf492372b8c4058aaa879f30bc1e742bb99160aec57f49079602202455646b991161c9c35c920300790aee15d8b4e92074474575490184ee07ba462c96f1661210e17c80530f7f055421a46a98bce003439788188c132c144348ade8c0b0b441a19163189a0c42300c03d045d12c625886f509f6) (q (ReplayFast.packedGroup 6 0x3b3c2d046718f4a24b2161c77f0d8e3b2a139c2730585048e0918ebe830f2e2c42a416d8c322fba091cb951dfd0486090818707ae19c40678d9b02d9027609180cd013a3ccc45f8914a24725a44a88f5297ff1c9c5ff511d8bbe30ea88bc6490b0d0ace34482b2a227444c40e511586ae0034889c81f0e4e225a351c52509221a8a887c5890a0635c21bfc5e321810de61bf87ef06f100a601480310451443658f862716ed442e164916ea213216c883cb0b15222b7c2b58a5500da2bec30c8efb8cce3dc23aec75d1df53df62e58351113202f486e8113022e220c7be49cd86a20b2468d8e3f02e62732881cb372203200459f50fd90022cda704d15d1c1143e635d86c302b2068a87bcb4d20d6170437f50098c923c1c8048856a1e30d0c6f84da5911e17946d24dfb83aa057c36686fb0dee140c21f806b00a6197413588250ea137962ae84710b16075437d4d338ab2280c24d87f71a6637ec2388dcb1bc943be2e58561203e161c56d8deb22a61a0c5f54ac18c3618645608037155d1bfe15687090a7600ec0c986a112d225ac47c8939131e084425486ff1f4943b66f38bc2a1bb15642f188990b62389482185030cb53c3e2ed8f0ea16b013432d50a78ab2365284ec82d1a652cf65bb8667167942661e88d24a0e32f7c07d506b9c062dda4ebc9d7010e27a2742c80515e91236742848d25a937166e28b76a0b33ea42b88b579612117c5ab50538186057442b504fa2ae3b0c6ca43dd95660f74572503994b22c8c6828ae2965f2cbc4318ae29e5f0ce46ca4ec3911640e275bd0ed01f539b63938be49bd72b6c2aa806722a5302e1a28e4f1816036c6f582d30a4a0fec8ce4e4b9e8e441c1be4b1b9052192458d4d83900a2dee55a866715650c2e2e585590616026c2c38617261e2dec4da4d41900a2aaa662caf5154e33145bb430b861624a4402891115162aac7258aa896f722bc185c805061528c68189152937f0e1c7368cd0806f00dc2e58335a006207a185cab51516293c55585af155100de51888811106172c2ac8729102600dc92380db1c9e37ac56d8525140a27cc7b286891a360fec10c83148483185c80f40f585ae090201bca310e52172c01b901f1466362442581e1066a491a01bca3110261ca43908adb1a8203d416480371b12212c96b40378b96156451888830e421ca44098adb01c2038c01b859b059222046b880bf06163d64420d2d700a50c2e164850508da01ac1e490b10d1242d40348d82806f3c4c21e8555006e19442828069216a0f241fe40f58e522b6c3908d4101c203d48d78f13009e19440138d7081eb15642e587210e523bcc75b8adb1a82038c2288a3110262204441885b178a19845c3868900d203d42c386170ca22104423847d209a2dec85189bf16e22d345ac8b0b16c629ac5b58e590eae25a46a88d5c81eb0384065803d0136009c027804d08fa41341618019214607bc114830b0fee209407a89bf8f661aac4008a6125e62d0c54e8ad310b226fc76140f596e22bd45a68b0b14d62a9c2e0853b0652064c07a4eb79d5618fc4138eb695b7172c2ac8f2e9463172c2ac8a311caa207456d8721069e0d0c5198d411e5f3cbc5e04d418b9615646a0903180ce05fc809c555235d35068a980e50b0e005c328847c978b1c9c43f8e54946715642c48f23010e005c5e092ff0b3d17862f1855f0bc10b7e16f91fe8c8b1da484c42df893a0a7458f8b5912a20b7c3228a33169a2f140e78d40978b25445ac8b1f093a0a7416f864514662d346a88bc5193635065448ccf8ae215b4054862714d63b545bb4a33a026191616f849d053a2d646a88b710faa28cc5a6864516ee1d9c36b4a33963e25440368ccf167d19166a88b1f16b2408c5b5882505be127414e8951110215b430b884f16c61d546ae42df9aa240c416f8d4116ed0b7e58f85bf14d616dc5a6849d146616945ac89111102191473082df15e940c658f85b7169a404e24e829d16b2404c5b14d41963e2d645b88d4116c5191644092ef1cc200345618af5222e2a2216fcb59163e1fec5ba849d053a35441c2839b070e2ddc56e88290c8a2dc43ea902316d60b7c2db8b4d11023b3477fc8530f0e361a16fc38512a235442b8856d05be185c77f8e7a8c8b0e1c56e839b16ee127414e8b1f12a240c43228b4d167e16dc66750319ffa127458f8b590806354481880d51512073c64d8bc4a06324448435013963e25446a88705178a073c54480d514d602a42df85709ffb0e6c1c38b77202e2b727d7c0db018d108668d84211c7d3146653805292f311e47d78aa70de21fb40e18053264a206440f885b12f20d141aa80bb15862bd42c3839b0c2e20ec62b90de92f31bc4992881f1032216c23c80531f5e20cc3478a6b12f2185c0af815318a2452c57a4c5183860c645538ee915ba1fbc1cd8d7b135e26d448888af21be37bc56183d1068626b41bc497988ee2c2c5a685c116ee1fb423c8faf154e1bc40e1847108a2161c40c881f013602d418c891f03b22a2401d8979111a2bd40c9839b18a232424bcc319169a2dc429d871712f212aa7f3c7ed08f2014c7d78aa70de2070c23b8b0b08e2176c8a885871032207c04d80b5111e222c18c891f15ea2dc40ec839b15120ba438b82ad12263f8e47d90d69f8b176c50d4faf99523e860f38052992f0b6464b4f958b12) (ReplayFast.packedGroup 6 0x4a430948738eaa1d9c6338b7690cb296453c8af9161a397459247e7866e38fa3cdc7ed0b0a161c23980bf00a51d062ec8e9a8e77047c2fc471d8fde499c0d146eb85e2215a374c7890e3917fe4018ae28b67461494445518fea11c4791452f8c92214a1f4c92117020fa43d5892c8a0b14ec439861b135514064038ab0894b20a475f8c230c9e0ed442942f38e3e272c23b8a1d204e130c35a8ed10b1a1fc417944818b9e365215ac6c70efe209442786f50a0631f2136c26d1112220406c83850792245445680a90569111e2e78a1a879332fc8658aaa876316fc22f8cd2856b3354483426d910217944448c8301da0b741ac881c81b32094429864f1721023e16e838705c2023c7b18ba8815f2b947808a7a811f4194589408d8e9a2e4c3f3844d0a8e138202fc34b17ed01062828584806320a41d882cb015e2204441887f0062005400b808f0082017c2af80b7056a0be47f28339204e204c40a80510b12219423e8131191601a41ff405f811e010405780311106017c16583b11052111c810808d010e0ddc8d18cc101b20ffc0338dd7094a09962ce85d320cd036641483b100be02bc440887f006202e406c808f088e02340438015204209940598b8b0792185c1658cc10b1e0ce45e687d305ee08545f283f9038616944008b59191e1f5414e8bf084a3117c52a408f9982017c1d882cb19de00fc12880b90062005405788810aca468c69c82650256023c0448c2305f23eb41e48813102a1bac32b84ff0986482a132c2cb076220a41c08481009a09b206cc0b9006202bc43f88831102216c02f82cb076220a406c856504ca094469c8aeb14c22d8c58a8b43166e1ecc0c985bb0c32199c34d896712ca23a44db85f510b2046484c426581b20b2c01880b9002a02bc440885b00be0ec44149143056a111c04d902101660e04136848117160f245308b63162a2d0c59b8617032616ec333826484db014413686570791111e05c8031002a02bc44082cb076220a47f28051009a195c66b42b5808200c42b280b9015e220c44082cb076220a405b8d170b9600dc1fd8f7f211e0ffc1c08069011e417206cc0b9006202bc441888110b6017c16583b101b2111c05b82b4888f2c84591866f244a2c3430c903912d225442b7809b056b3654134c33905f1094601880af05960ec42af80b71a2e0be40f388151b12161a06cc0af110202e4337803110b6017c16583b12286200c5a68b3f14d6064c2d980d9163e1864405869b158625a419c89511741036605b8c7905f102e60188017002a02bc441806d0ab6088c83e8ebd2022267473140418062005416583b11052010404482b51fc900c6057887f1102216c02f82cb076220a405c83c9006201b406c932105ee0be404d80c32042013c6c783811a4a1cf439d824d0e82423c7ff924707ee04146ab8563088e4894342852b0a5a15446c9919110062c7c5a68b3f0a5e186480640d981b202e41e487950efe0ec4018805f105240842409321249103661d882cb01720f2441482f91f5a0ce40ef86e91ffe1fdc2b18d94806302e41e480af076200c46118793017e37cc7d688150de61632018c0d901720f24057887f05960ec4134803104a21404029879b017e09347f24501815e017c282850113e6456401f89d91026130a128c0af079221fc128879b0a0a407c4f9915913b2204c6318d9484a32e2c3c280bf215900c6057887f110600c402f82cb0762205440885df05ee37cc01e81b1211e1e141288291045909a605780d901720f2443f888311020ec4414903d04d237cc28282b3a03e3302134c2cb070205e419c9027102620541ff80691c6609a42ae85590ab630748078ffb0b1909a62c285870a0a1ee206cc0b907920ec402893211be502e6057805f05960ec4414884704463fa405c8d8904d24c8a05ccdb1036209a47ff80d902ba02e417c86c9102641bc37a40d99ffe030c02982f91fca140c40990ae815f0ec4414885301b202bc111c63f00d903661d8882910a2214c2838eff0596005405c8b9100a6374c0448fec817301340ae8fe4815f0ec4414885110a6141c77f82cb1fd209b46c480531b6205740d88fe480bf0b2c1d8882906a2406c17b82f900da02e405785ff04d2014c02f88510a0e214a02fc2cb07620d4417c80af05ee406c03680b90bfe06c413488291102088c02f8d9480c70b2c09c837707fe349202fc2cb06a20be405780b9203601b42eb80d900c6017c15940d98596158c3fb8e0b0d9a036409c84808bff0b2c1d8882922b5088e43f88831102216c16583b106a20be405780b9203601b417b822322ba06c413490b100a63d345988b1f169a2cfc57a8b7122de423c5448c230d9211bc2ff86f4a2df33bc8af8b59161614ec2d34f4d85960ec41a882f905ee02bc44088831e99457616583b1105240f41c083f702713d361118b729e673ccc6804223a1b2175c1a889cd21aa036c1118ecf1e9a167a4ecc2cb076220a417b82f913b2423c05f915ba32640f28acc2cb076220a41a78cd925ae0be46f980b7017e1e146e9813900ca05e4128903ca287220c898c6ab15e9383670684c0a24f186472c8f33929e35da77fc2cb076220a4428885317ae308c3ca81531b5e077c2404e3d904a38f2765c8730ece370a73ed0d71cfa36326cdc1930b821a8245fd0d90bae273486a80db0432)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20b4165826505ee0be4847837b070205e41f78aa284cb0fb441682cb067213bc847824d05fa380c3fb86cd1ffe4b94044837d07fe2a8c0c0826513390ffe03383fe89df20b427743ef8112053c81081390ab2172c34087d322a90fb641682cb04ce0e941a5908f05f20dec1f7838107d60fb45518089029e408479a81390ab2172c351859e9c0715942b18ffe9bf30e6c83f48b3905a0fd44594dd3855a1c441064d97a31621fc32890149a83178c1a880bd0225335e58f8c938bc631461aa881e923f161474b84791ec2314448f4c678c2e37e47014b7b86aa2fda5b6c7c10d1e2bd49478fa692e3019c03483fc86bb2bd415681930b761f04347928f167e19bc34d896712e223a445785f513720d7477a4ac7855a1c5c5bf87551cf9225630c8b3e8b4f400c2d3480b8ba636522d3c3f91981128e5b88b5916d61d5c44a43dda5f62c021cbc96912ce254460c905921ca3eaa152c2d9212507460368655006244ac0e891a883c70fe401e41d19b4e33040368655094621fc42d8c670062185c0e8825f054a36c40f18aef1ee229920f1c06d0c2e19540188c67094621fc4238cc11b4e074412f82a51096216c41483991cae294c1ee8a55101e34045c1856d12ce1c8422888e90dea1bf42fa83970fe61b1c36581e302323e6c1be43dd8ba609541cb439990b62f9c4b38d012212174c12a8d41072f20142d3425f95ea2cfc5b88a6b06523d4c12f8be71586259c1a18d1707f24422152c85b0cce2cec52d80a90cce2b9419481930b7628444ed866d10162bec2e9825516f60f747378399072e15bc4ab8be7115e259c1528e069017345c864896883a3369c660806d0caa128c43f885b18ce185c10483570646175c5fd8df10e02202c5b781d11153199c87e41d195ea2dc45858b63053a35dc2db853b17e230f40e8801d8ed20072405c85b10162dc458582df12d23402405c85b0d3320042f6cb5d16023ccc5a744ef87020dec0bc83fe8947319c0368655006220a430b8cd709de2b1c2508b6d1b4e01b430b8655105200c46338cd709de128456384a31236169c30b806d0caa00c448d880b152a29647328f70894701b432a8ed509dd12865638dbf0e4e20642d2881b063222a46498ac705de240c2d38dd31b9a3fdc43580a903262cfc5858f5312a6255c5f38b9b1192245c4b380fb21961a6425084a3070a17b442845a79516293c7bb8ac289df335c633806d0caa00c430b8da71b2e13bc45485a71c0a0d0c55e8aab1516293c43e8f709c0b169c036865509de22a46d38ce51926335c63380310c2e36ac5c1d28f1bae2e0c8834dd794be3cc45744b839bae2e0c5509127152d2e0e22f8dd717062b948938aee9baf3ccc5324b838152064c7b785748b4f01b432a84ef1152369c6728c931b2e319c01888290c2e2b9c54c8ab515fa297467c8b831682255c5a18c3d122e1d544288385197d13be7de8d971b4e335c633806d0caa00c430b85a709de402c5278abd15562a2c558887d1ee5169e6cb8da718ce01b46eb8b3716ba2c9c5808e8b157214ec2d38cf91c31375e6cb8da719ae319c30b8dd7100e2be26ebc807156238144b48cf912a235dc5924d979bae22a46cb4e0596562b8c43e8d009baf369c66b8c6700da195401886171b2e324c6eb88091685375e180892f11da0c045a4814910fa240a0a4ce5717ce259c7b881489b1f363c4284dd3900a4a126d8ca9715ca2ccc7b88a5a99af01b466b8b11161e199c58f4d1790fa345a6b6caa1149a2a646dd8a8f1a2e2a4269fc80914c1335e633806d0caa00c4414866f19ca335c59f8b4d154e22a45358f5319cf2f9c4b38957122e324c585861714d634945638ac321960e1467388509a4b2d3457a928f16e2345e29d8d9a99cf1d546498b0b0f122d6461e8b6299af01b432a8c670062185c66b866712852e0e2b7856d01522e0c81f8a5c99cb324c2d2800d1e89335e3378c93152e2b945998afb10d616dc6c190411d0233e459d8a5b1a7e2dba633c06d0caa0eac63388830a0e470c1f59246971b176c64185871d2e02d605a8ffe950f41cc83e8ffe907f0e6c355473f80da2bd459f8a6b07363eac2cac2a7135d133e02786031fae0df2107cb1f16222c3c2188ea0812b1bd43aa8339205a079421982c9206a079c0e18c630b4a455c42d80e71ffe173c2e985cb0b2216540368d43089e20fc262873f09f602548678831205e0be404d91a9171a083c5448a87099e29ea5c6cb0b15f6133c584420f80da0ce4164820f22061c345b08b15108741e482f420f9e92210c57a890714d6064c10789ae9087200459b8b61099f199c669443385920ce481a806502fa080485242038bae205c2e5924900da204416486e113de434479c90351ffe079c37885910b2a113c10184db099e42948e2843289b7499c0d244cf85920fac8f583f109b6133c8e788311eb2210a317c5bf1f5215b431780a7013e2e32178c09b05e23b8c2b74cd5905a093492f4cd38c363c6c6e14c8b8abe15747ff87f108ee339a641d15123b131f637b86f503ce11e40294c79817e192c2c3427784ee07aa60ec80314b130363338b1097432bf43338b0a96df2d645a0866716692c365b78b3b16323ea43108ce487df0fbc1bd49d9a09631324cec1811ad924864418c0c908320ac9664347868e38148de8840920f20dc5bb41299056) (ReplayFast.packedGroup 6 0x1bd443f86e91036086c0f482bf00320cfc21188570afa202c01547e3896a1c643c486f704de1bd443f85db1b0e215c374881b0436108c0f486a70032485225ac7890e3221fc25a88190fc63b0c66044b58f121c6443f87e90fd6206442788510d5e32bc0af854f00a612d413a8d72857f1f8c15f86f698cb2a645478dcd1a0930d68ea814a91e345ac027815911e12e262b08c6488230b241888c3502e2136a1decd87077a44ba1d3c85708220e9a15bc2b724091dce7f08fd11d460ba2128c25114ad061e41281868ecb214c738885087870f0c6c7466391060eec7098e3d17221e1c3b941d5971203640ea86628d031a043b24ac791f224e44c78ac6989b207c40d85cf112d1ab62eb8d0d06a21c841648d1b01b6435421087e71c0240d40db89cd2096313435680630b3930064128c7289833834260859b0b42019c8b449c380321b2c8eb400998020f0c61180090df50bd617a90528f7f1c846744075877631643c887d70f7e01d2442c84f1c6221423f0c6cb03d10afe3f0826f057d1ba63748789219e21fc38c8819138622143f187e1057d318616682cf1ffd3006428885318461bbc6d74885910a361c35388570a963d625ebceff104a1dfc5c48bd70012057c6e5499d90a2214c3ca8d8692f302cc7ff491f8e2e3e9a41ac7d708691ed64418de08f1b1c5c6c6893b12d6083a3c2c6c70eee38b2160c42f086a0a34160477382ba0d2c86d80748ecb2094363877f17ae213c0af805304ea37ec77547338d461b1c412806d23161384477852303a226b43a546a38d8e20943a8917d135a462c0e888ee8d0320943c2884f1756140c161467b8e3e344203dc6550a1201ec034851d0b033fbc3a640d78682035a2a6c5db179514de393834307d34c9440f416796ee2d3459f906b1b86347467f402782ce0f545858add0da61cd42b5881910b6421454480270eaa42543bb8f610f062ddc5b88a050722431438b8451135e244449c808b0b0e45445a688970a76335c53585c11b19022e04d80bb1f760b8a013d0850d8e0b7437a8479004e2ddc41286310c7e3aac64c88ee804f1b1c37b81c3210a2a2440c885b02ce2b742b5802714d6335c57a83271dd2185c2c380bb0162247a013cadd072220cc36386f703864214544881910b6059c1ea8b0b06560b8477489131222185c47d89af0b0e20e4013804d123e022c0b78c6520d505be445888f16e241ec57a40278d8e1bdc37a82dd03d205bc7f380270c610f562ef8b9c82cf1b1c2ac8e511662059c0ec86f90aee43c44b7416795ba156c3f686c705ba2a242c08b77072218c43aa877702ce1be40e183d5135e244417083190656207c2f18a6a87ab2ddc41c8e69245d059e7b0813f0eee2dc43aa8391151215645238a2713ea11dc2bb8b0b1032207c2a6871710b60c644478e6915ea26bc4d889b5055a24444c788af1c121f3471d840f09ba14dc0b383d5116e0fa45b146318d8e1bd437b917d135a089611285230e9516063f686c70efe041c37a917d135a0894291878c85b30b7439a8b5905b216042ad8e510c0e154484a8b768aa30b742c0855b1ca2181c18c914b0aa1181e12686c70dea018c11290328aa32bd41cd87550eee3d845b88367170a26d445784dd07a221bc0a8855285b320b416e8b590ad6430c1a18ac3214e1b7469c82d91ffe37b42a84581905a1b1c36e8d391c860b642388ffe8a9b1f0440c8833112e12be19f8d94865b207c40e8725112d065e3da87b71545009e3aa8019002a15ec2c086170bde01ac19684af00a20134653847d004e2d643b38b710c0e15340cb867b0d7912be2c0857b0bde1d54035832d1056185c2578b590ece2dc43038f571d6912be2c0857b0bde1d54035832d10561a3c27980150c2e15ac52389f508f2247c3dc813f180218c433d876f0c0e2dc2196c68f09e61d54419856b148e27d45b58dc50eca329c318813f190505be41a84f30eaa185c4198b4d20d618b4035816f0fd620ac6e28ca70dee25e48ff416f8eaa01ac5a6857b0b02026c41987730d9e05bc399814f02b602ec309868114d60b8c48789270ff62dd43fb8ec103662b0c37b911b16b23bcc57a876718762dc20b7c8330ee61d54035857b0b020b7418c816f0c1e12bc05d8a6b065a207c5ba44af8eaa01ac00a857b0b02247c5ac876716e21a8c303416f90661dcc3aa806b002a15ec2c0814f1d5e247c5ac876716e2181c75a817702de05ec7798115095e168466047738eaa01ac6e2920108f2329c3dc47338eaa01ac0d480150af6160404d8a4713ea1cd448f8b590ece1dcc5b888b50c0e23ac399899d15ba04cc2a9499d85c6243445882850232183c351c68319811a0656e8d7d19aa480233bc1f303ee2b0c1a280db06261fd473f848f16f113ee66084ef85920d1471f90d518c222fa1ffc88125dd0fb6440884e86ef3c6c41b42778bca225a11fc6d30f82182c544850f0e222dfa0f5c2cb070105e616f8b0a80c71fb43f8874b0a461d42007c17907da20b4165806904960ddc1bd83f505363cd403182fd05f20fbc36e87f7001e07ac13b86cd0b96014411f806d09c10fbe3f885630ac209963a5875309f61382007c069105a0b2c36e87f70b3e07ac13b86cd001e0144270823e80c70b2c416837704960dec1fa8f3500ca02240a7902100c615642e58a19178219dc36e925882f3)) (q (ReplayFast.packedGroup 6 0x21fc5ec80a5006a1c94393841b02061a1481a852b0032125a150c121006a01dc392872703d21b7c0cc820b883633020ccc56b1d65039e422883480ef01d4090833f006a21fc03b8c59108a1f5c6f1407790fe04845ec833f00ee173c1ff80750fde029401a872710ae2ff42a580e7056e3dec0cc83f3074e1a320ccc311061e082c50a40e7884e104c0cc924306220c3c07382990417005410040778d660ef203ac121067e00d443f807710a2213c03a864d17f901d60f480350e4a21fc6608e810e4e15ac090833f13de01d475940778f1e1f5c5fe8077086906d654e8b4f15d62a046638ad2824300d439283dd014a440c2b581210416117c01880350e4e1c040f4887f054233049238339188a0b2486889ef0b4a173c0e189e9036a06bc5e690a501c616441fe87f718ba2fc436d88450c3225ec1988a5d14fa24f42968d8c8543048443f8d0d1981086e2f38c76841707a484f41218ad600d4392872703d221fc9238cc11d0208f4822887f248e330474080350e4e04840d6ca9d15023974530412183d200d439287270ad621fc9238cc11d02200411e40dd981a2c3a067c051009a195c44340758dbe0b2403a82f51afd03363248f07201244dc79440a590fe3594036404390fe20a46cb8cac806b21fc40c80430b96128443f88190086172c40d8f2f10fe206402185cb103612bc43f80351032010c2f185db0bbe172c2d281e910523864052880315962c8c52c8a9515c6082c53c40a5904a20a48bf8b0b13ea289c5238aa7169a2cc45b58add14d62bd45448715024200ec0c98e11196a073c48989150ec223ec49d88df21ae122415080a51701010e43f88191036010c2eb8a70808721fc40d932110fe00d440c80cf0b9e03342d2881b1052209c0f481ad0812010c19f83c48087037410d804316662bec53d8a970d2a296a10dca9315c22c4453b8ac914ae082e7088c430b5d010e0218a7d15fa297472e8a9880870d6418084b50086199c30c871508be15b45f88be7039e259c6328a4c835b20642d2881b06323084820848d0fc62a9c56e8af5070e1e7a067c0cd10fe206c18c881903d217ac06781ad154e2cc45358b1f053a08f47a78c211ffa2bd20d6c87f0942033c06681e91006219454a40cf819a21fc40c904f0bd5033643f88191036174c797803510fe3f7c40c85d310360c6441381e9035a03348bf8aa716b22d345358a89019e2c7a0d6c8190ba61282066c319035900d643f821b18b20afc80a919b10a60efc40c87e9006a174c7ef85e9019a38744018a9515962c8c52c8e651dce2b8a0d6ce191c3e4b1c70e8803039e2c84591816d14b103363c8887f057e466c40d821b18b2214c1df8819006a17a47ef85d30fd2169418c8385202a04fc3bc875503d20332067c1cf02d903364fa8a27148e2a9c5ac8b4d16622dac56e8a6b15ea2a2458f8687210e073c627906d054e02a40c984f10c32243448a80cd019e116448e836511be32dc11b80fb041606b201ac87f0f22086c62c82bf10a60efc8cd90150eaa07a401a8aa716b22b7457a8b55161510260f485cf095900d63f4887f10360c6440c87910436316415f8853077e0e148cd90150eaa07a401a88930b9e108c2eb83590602010c35784b50812294c547869515c1102625a87150812202c549440990d6117c36b897d122e22bc2048def1ec62942021caf71c6e21ac021489390fe206c4498a71868a3652449c87f10360afc429838523361e4410d81e90fd231641df90150eaa386418c8395112629c470f8cfd101732d456440358fd221fc40d831910321e4410d8c59057e214c1df8385233640543aa81e9091a4c1495c8e15006a173c4058893949629dc53c8f8f14d9202e53883d9151a33f45644035a5724c142f58423096a202c01a88929017202c538ca53151e3974570480b8cce0f644358a8d15923bb452847e990fe20643c8821b18b20afc42983bf233640543aa81e90b96177c3f4880a91272b941ec8acc90171e4443f82bf1036086c62c8853077e20642ef83190eaa07a45ac8a8923362a9c4298385202a073c56e82e11016244c56f8b9b0e2a1b62405ccb516151fa69638e1f1c2e200c5658ae3196a2be2204ca99151a1024547409981323ffa3c8c87f20822064240887f20822064405821b18b221fc15f8853077e4054820848d1032169440d83191daa466c1c281e90f221e7c3f1c80515562ad4554886b11251e7e5538b4d163e0a748438bed199d1e4643f9041178a3652250d0411b290afe10d87911b122e5c0f487790f3e185c43f881b1032169415f87e31daa0d0c26c8d950ba612846c18aa7169a2c7c14e8ce7199d1f8e923821b0ef207a415f887f10321e446c4879f1c2a447c75947899ee2298206ecb4116de2c4c574886b1bad00ce06e80328dd336dc55346af95d221ac56844b594e629b45388a4b14ee0f644358ed88847174c2c78a9914fa2bf46508ae7196a2b3a1e2c3c5100a08f21e2ca8b156e29bc55a8e77155a1a5455742bf90fe4c8440d426f869e0be210dc87f109e21440af88190436014c5fe82710fd21abc2a785df006a221210dc87f1036057c0288caf0c9a194427f84230d4e07446bc83c483d321fc38c8789096a07a43f5881b109e21440af82710846014c28184ff1ae6086c35341e98e3221fc40c87e3096a1c643c486f704de) (q (ReplayFast.packedGroup 6 0x1f144c58993183225b472c8d9b00e9002e5a38a5d15ce2c445078a9914fa3d14054800b125905ae061879518461e4c0ab87550fe21fd47018559001215843808091019a00d4429838517fa07a494791290e860c2467981990a761f144c68995122222bc4cb8801210d055e01a88811b0e214c0ab81498e261afa061c7f10fea380c2ac80090ac6030c44083ed10a219346c382751dd5002692481df10260022061c5590ac2158c3f8870101220334061884f103a185c01583190df6070c0a4833f02d636fc0c88d3f1ced06465f7900482d729745888afd153229f48b68c2682931c0401a81e9251e05245a38a5d15ce2c4457e8a9914fa3d140548c750ade22b447e4149806a203c0cc80e502d62bbc5708a8f15ca2bd43338148818715642b087f10e020244066803510b6220c0f4810b101e066407280c302d705ac0c84199a20e2bda0c8c03516762c645b88aa109aa3bea0b5c309019e14ec156891f131a23e449c8e7c821715642b0819081cb20045354091819a00d441286c70efe042c048806d01ca1a044418811110206640b58e030ac615940de87311d5226b4031874b09c21ef402784f900ca0a6c09c8553256506f62b18e030efe20941619033088200ac6c288ee83331dfc363882520920b0c796874882d7166c2cf817f170e1a24290874881cb024408586c7104a00d45eb88131022149c9248e031802350c2cd859f059e2612048c77f104a00d42e585591802024480f8a33140a00c46e540918d8e11c456d80911fe60b4c0de80e50ea21d2c03291fa82171dfc41280cd088e041c085816b0b96156440f8c0105d606cc28f8c971d5618c20b5c6c70efe1bd4083882511ae1cc40188ec882171b1c3bf86f5020e2094238846f087e235c01886a2819b00dc3908447052e03343648121007a042c102877f020e1bd4237843f0d4504862b18019002e0fe42e9848f0686166c2cf817f0a15042e01b8da70e420a5c01b84471e8a1ed401a806d019a1b2401e8205021607a40b5819904ae08b452d812119f224ba116cf53045a2b9212bcdbb1542401c54b8a910c3214ec3848d6d0ada25ac228898f121508b67a980a906522cec57d857110fa1e9429d870908a21be437a81c30eaa1f144c689111a05066601a80370e42111c14b87b500da0334364803d040a064667981e882d700d401b8721088e0a5c3da806d019a1b2401e820502160824369894d12ae25fc48b816b168e297457389dd14762ccc5078a99065206440e186f70eaa308c39c873704ae06ac06888f3027e131c45c41919a062a620b5cbe712ce255c4648953131e1c8414b8037088e3d143da803500da0334364803d040a042c0f481991676276c5088a3915ca296c57d8a9710fa1e947aa81930a761c2468b8fa50d3e1d6c0c886290a2605ac5e3419997ce259c06686c90e420a5c01e8205006e00d403687b5088e18646b6819914a6299452a892f10fa340467c866704bd06663da8035019a1b243908297007a08145f38967088e18646b6803700da066467c89031692345c43e910683d32bac5308b3716ba2c545a18b0101ce18640f442058e4201bc1a7910a835b1b2c2e240cda48e06b40668037006a01b43da8721052e111c2c78cf9068643c40fd885b07f216947018fff05aa1eec60083d1040a20046478b3f14d62c2c30c8d2512d225447a9856f154e026c957420595d62c045308b3716ba2c545ad8b630a76064c33386190f4e1a84629885883b3199c0c990a0835b1c8422391a8819b1ed43908447035a033417741ad852e00d41a183f9007a08b48ef828d126622447ff40cd806e00d403687b50e420a5c0ec81ad0b4e033455e8aab1566293c5458aad15823d4c0f4c94f1a2d033639082970f6a07640f180cd035a00dc01a806d088e3a144768d3f032602a40f48b3b159a21f44df41e983263d4c4ab8809115e2d247458cd115a5078e5208c31151d0766390829700de0d3c0f141ad806e36fa066c0cd0d963ffc92380e122c5048601b806d0c32039c40081208333216c01a86190242199c7b8839915dd048601b803504bd042e01a8b6515da2d145318b39153e081430c8f710cce2daa066c0370e4203347ff81d90cf22eea073ca61166e2d0c7a98a9c819b20a415240c390022bd203acae715c22bd43338ae521c62e246a98af2808700d42ed8425103900d643f9247006a2f6499280751b4d00d6923807510fe33042c78035188a172c6d48c8e806b21fc9238cc11d0201d401a87250e4e07a402180c3162a29845758ad326362a745b185cb121e28cc4938adb0b5e038407180cd1685030e021887f248e33047408075006a1c94393870103d2368c2e58a3308a24c1c06180cf90022a22061c0c3039e44a2061c80115ea2a9c56e8be31c21029646d80f8808721fc9238cc11d0201d401a87250e4e07a480b804324e22c7a03ac075248d01de1d88a4a80eb04842b580a5006a1c9c0f4887f17b20cfc03a87ef00ee033c073819907761b7c17b926702164ab40614199998201dc01a81e910fe1c943938e810331039e090820b0ad6048403b80350e4e07a407383bb0e4a3aca081cb4f035a2c02073c87f006a048419f807501ce0adc03b8bd90ad60294392872710ae10bc21a83f30fbe1f3c55182a102ba195c27c81030bd627bc061410380ee01d43f78121067e) (ReplayFast.packedGroup 6 0x5ac4078b1f1c06158c06280a7167e3d4c5f3896716162dc429d86a1031e1a5c334866512a226bc5238a2713ea2d8c18487ad170223040418b5901222afc6da83a1116d020e3228c3c800f15646d480070ac243f2003ce030ac615842ac80c5014e203c00481a90fe2186433381610316001c917886701222c144f68a1f148a29945428b6501523d4c195803b129a255c46688c9122e17cc2fa8c9101ee132426381410106229474c838f11ce0592003c6670c32203c0d48199035a27ec51589c114ca292c680853b12d2259c4b5895111d2263c055856d1d2617cc229845b000e226c4a2810b116906b633386191ea62f9c4b38d010ff9066630c86670316203c52a8a751ea60cac5f389670d2e20045f78e3503862eea0c5c1f912ae2f9c48b89670c6e219c6808c9514aa32c453a41618ab2158c701811902c2219c3fe41618cce186434c40a7901e06a45178a0113922a845268a9715262a44553853b0c32199c4338e59224e25a44b3896b15362544474898f0ada15bc2f9845308b6029c04f80071136251445a810b14da046639081ac82171c5c3ae825d0f5e133206ec0c50012156470181a90ac21fc494780dd151e2a845268a9715322a4c5488aa7045a14ec2dd86190216345c066896912d62b1c53640dd818a002494785590ac203740cc811902af20040f44119963e2cfc535816b22463492085c6190cce2e0a06ec009021603160048559018a380c0d485610ac61fd43f687f1006a3d241028fc3045a03745738a5d16222ccc5a58d3701523d1483c40dd835200d41168fc31e92203c08c8ae114ae2c7c06e8d21163904660d48035045a3f0c7a48b8f02322bcc5348b3d1ee104660d48035045a04643338ae51d06296a08cc0351f86066440781a9045a3d246d8811902ae07e47a98e930ada02ac60f8d370e3206b45dd89fb08a626a44d9814d0386228c466896d1dd223942fa869b0316049208cc0351f8619547a4894d17ce25444668967135e17cc2fa869b261e487441d84c50232060c3aa8385206605841c084f503621c645de422d9f863d245178a0113922a3c5268a9715322a4c5488aa7154a16ec3338c6512d2259c4a88c190c5e0e7441d4205840a3a7c923416d969a2c7c59f816d14d5081626c80090ab23aca0fcc80f1cae15b41288a5e8013173c0048f1d248d06d60fc8a6b16162a9c0da8adc83f3217c59d8b0514ca2a8456b81b58b7e3e22015c5dd16c100262e785590ac215942b18e0300560b6c33f867d00123b0c223881f24ca400c1238158801300ac33e867f15460b6c70187f5001207e46759246801300ac33e867f05b6173c2ac85650ac6380c0048719111608f40c892e91b3e06d2004c02b0cfa19fc2e787ed0e5e00249328aa305b615642b085650ac6380c3fa87ed0fe21cbc0ac822d040a091e1ac8d9f25d108b62b085651c06002c8f7855322f621ba102d26502b2091c11681c1040a49740dc422da5a20c4c92342058c060f3c775402b8056491a074c927194900ae2e7803d0ab2158470187f50fe200ac42d888b110208141a181fb21e200a40e08da72256070c20b80a9045a2c245ab85bf17e603a2116d12b1b4e105c054873f0d5606fc41f83290b7e0ba448a88ad0ae23ea422f8b34840b158442d85591f3a05641168a5314ca29345308a6b14d2292c1cd87a9055a40943aa8759040a298a116c56110b615640ac822d181d08162b085650ac6380c3fa87ed0fe20812116cf9d0ac2380c2ac85650ac61fd43f687f1225608b458c8ae1163e2c5453b87a91e821d543ac8205162d08b689885611c0644ac7ce85650ac61fd43f687f1037a18843a78b3b167e29ec3d48f410eaa1d6459c8205849a40cc3a58063209213843de829b099e16820dec0a91a6e26bc4a8856f0b7e0f720acc14d181e369c03a841702b24c444d789112256068e1cd8cbe829b05345298c1b149905360a6832b065229ca0a6ca8f065e29b2015c5cf0ac620741a18205037a1684071802b029a00d42ac85cf103a0d0c40c8563040a168407181bd0056053438c823d0ac2380c3f881a3009a07c44f881b5900206d20d1c1a30fb61b0c2a5865c829b45ac47881a28057173c40e831910321c042ac85610ac61fd43f687f100561aec35f852d0a8e145c29f851d029a478c0d1872f08f6214c1be8c0f00ea08b46d381598c4244043a7402b8b9e207418c88190ab215842b187f50fda1fc4015815903461b0c2a384ff0e5e002432e41598c2e1c04327815902a6057c3618e4506fa14b42a385170e5e08b403acae114a62b7c2df8074845b499460793111362263c11687490eaa2f543a189ab16fe1ea4544422da4ca303c98889af11f230bc37d81c3045a29845ae8b0118ea2a02116d2650e860c2450589ab1dd244d2102c47f0a32019c87c41bd8b420c1440e41b5962a06d458041919032332440e415795c22b9c72b8a5281871c04384885d223206b457f407595c2294c547899915c9002e70187ed232e0fba004c03501861e4c3ca8c2302ae158404887550fe21fd4701855900121c040668075110607a4005810b100205ae44a8b1e80eb030c3ca8c230f26055c3aa87f10fea380c2ac80090e0202440668035103a05ac30b914b001715642b081e9251e002c0cc80e500ea2cec5778b1916e23bec55040758ab21fd43f883090a76)))) (q (q (ReplayFast.packedGroup 6 0x433456643b1a1d61c7c2ef8477007e3d6c1ea43a78c962e321cec1df03810e6658e8b0f1592295c570905116210e3e35e88150d810dbe2f2854309850d263858b7f135639e457a43318b96156472a86ed140902564a58094816729743338a5a812b1dfc3c18f610f021ddc36393211c0240ac3798331237a0d2417c80b3012a491a198d321189a3302182c16f14d50b3e3a78b14825b10d4167842e80231e0c182812d00220dbc198801286df0044363882b1a890d968868b4c866320ac363855b06ca280c19842b390563b1c7608ffe80231fec7b0801106de156c15985e30b9a21e2008c01106df01b491840118f0646141b792311982172c0088dfe86df1e0c1828365230a156c7b0806924623b4423f8cc10ab620ac2e5920f21de3b04969433189363ffa096c331105604b41a685611d821cb21b2c55b1056137c23885b2825b0cc43c1868b025a3ffc5069072825b1e0c345856910563d84096860f141a0cc619887830f021ee4787806c86630cc42ad806c86631e0c345882b2482183a192c027154d0c16918806d1ec204bc41587830ab6461430984df05eb325c69c42ef8fe60c4c0dd9034859f0a348e740c781b60d1401289ef139a031a159c0bb0c82161a0b8c89900a503ae05e83510bc6009444c8d231a8205c417782b301d63e6416784791eba458417d42b38ab20acc68642ef9a820d442f18d2302e2178471280ea85d702f46f442db81b62b6a16ac82d1aad0b0e03589fd1ff50afe18e87071a25069e2ac80db068a0b445bc81a71d9e2fea15bc829056e0ecc5ca8d89109d0ade42986531721069e18881150226412c05d81a685670d442eb90431efa1adc69142a598be0b82151cd291a6d0a863fe8b7084bf11444af425d8c36095e1cd8d7b18ae2742128c61908be1c5465d4199806e0662123c931126a23ac460804b047219a430e41e38e522dc48958f5f1511021e036881d10b6207c380855b017243b44e587191bce161430b808716d62ddc5b18b0b169a2dc43ac853b061226aa043c06d0ab6207c6f385850c2e162405c881d21da1c6444b89cb1be200940f1885b248e250c04380df198219845198d1b0306091c90c8c0e848f26cc4b6869d100238d2043c55b105e0fac4e780870971078e036855b103e379c2c29185017220740f18719112e0edc0f38ce3248d08c60c5872e83c701b487681e311161cba116c55b230a16142c3920108e61ee2111c0bd1ee908164038c8e83f3177c19641e380da176c7ed818a8363260460c875f20c6357c39b82cb0c2e131478c41ad8b9639b20c5c06d01721e5c0d481ad0e021ca403580b9178646a4926818b2596465480f8617106e26c44c781b116d62dc45b18cab161506c692687b3037e33843fe41ada00602e403681ad033233020d6c06d0bb6207a0d4c85b245e49942ed8bc306a601ac41041998b96395440f8353112d062e05c8c0e82cb297418f8ab482c324040f780510a9d05060f18a4f15160ca4555410b95ea2a9c6e28b8481ff20bc55d40ef88be16fc66140b9817201b206ec34f0b7102e605c863f056502e605c863f1b8203166b88cc0817318fc19280dd15ea17fc31f832501ba2bd4576803515de02e454788270186220442d855b006e172c80f8d7114e6042c900809b017604cc0d380c501fe2ba420c81cf115634ba06ec8270186220431f83250ab603745b580ef0bc616147559201017604cc0d38cc106de03fe06d80fe81df03745b580b90216172c96440dd817200d406e8b7101de042c2e5922a81df037401a8b71104e18fc2ad85e30b0a3aac058814102c23ffc22180ee82c3302c5a44141806a0374916410b8c7e156c413927c81df355c7f840dd81de172c5b980dc81df209c06188810c7e0c9405c855b0b0a3aac900812f02663abc0d380ef248e03fe41383451aae207c08a84bb14cd03be75580b90c7e209c2ad858524023abc07f80c3110203740998325025e069c9238d1b16e5037641380c310b602e431f855b154e39042c29201025e03145ac80dd151247541848b6281bb00dc50940c588f2308c8c640c3844601b452188530bc6462c4ad8a3c8157220425240a7839e16dc7b64083800e380c3fa8345010621240124085800e021405380250106491a053ce030fea0d5c424841e810b20240038e030fea02141ab899e810b001c012913d0107175c2ac8565068a3eba004c9911e1226ba003c009000e2d0c0048cf3000f037406280090ab2380c0d485610ac61fb43f8880f014e001c58f8b3f14d62c2c4fa8a27148e2dc40b58f53129a254c4588b9b1276020c42d922f16c6030c042811916b2408c61e8d3519da1da45b5875510e6121c428888515ba0e145d5811f04621d42042ce030ac61564062800716e2158400480dd014e020c42d8b63245e2c7c59f8a6b1ea6255c48b88c9129a02a40b58a47144e27d4585880f0fda2a2411e832b00763244048929101ee1a4c5b58309248e2144065833f139e1d5465c8adc810715640038b1f1c06158c2b080c5014e2cfc5358f5317ce259c5858b710a7605ac40780dd0d2e1a84332866901062d8c0c78b1f1ea6254c49d898f12ae2c2c5b8853b148e289c4fa81a901863e943e2825d01562a2408c8b59053a21cc4b08d350c8a12ac56e8487113603bc08f808481570a8c4618d8c8107001c53585610ab2) (q (ReplayFast.packedGroup 6 0x140455585e30b5e42440758a6f09a22a2c43190b88a03223473085008af3178c1a29299103e451c39380250af244ac89885af213e38a442d85e3068a207c38090b9019e2a022e4c67d0b91187633f8efc8c1f140c8264337866e3d722a5c04f0a96140c79f45e18b960d1419c8a328bbb172c40f8c63068a28ca2eac06b178517462e58d4e8b9b070c86845af9066371440085ae8b8b353c51945b98cfa19fc55145b38d062b622d7cb4f0ebe2d6a0a0c5cb235605022c8c6471ae10fc61f883f3154515e605e85e31c5222644458f7486670e9416583af06660fac4e7830f02ee0de414881b71aea31ba0bbc57902ee00522bcd2f702ee005a2b4c5d116f1159607190be8ac30e6c7d5455f8bce286a2a8c5db18290a9604d82a50386321a1d3c6f718fa079c0ef83a68a8f288405b45438bc642aa29fcca31981149e4458fde818f175c063451f838641ea28ec71f18b5146e121827b24720a2c16245178e322f2a287c1831a35142e0708ada858f11dc71982c718b61bf402887e087cb178c1f244f5a2164abc81684f18d9202da185c343222505062e5840d1cda136439381411d860c2a26ac5e916f5133e38c8bd0897345f48cf44b58bc6207a060c0c100ce146c97c42ab8b6e1c3c22f876b055642dc4c58cde895f1c3c3b581cd1cf512b670190d5091207f478544a58af2077c09c44a18cda41a2051c0a305c9126e3ac87a70a09123606085190cfa2faa244c5d11c9911ee09c87f688833adc2b742039f06080a047c403011d0c1e7ce830685b321f416c42898f6e0a2221fd055132d006e419801a885f21846b344278e564b3a212c1391719108e2ad85b288330c9c6ee42178e16085a1d3c139074d08c611892308233006408c441385a621221eac13112b10f3e70192d2873b0b341ce40dd859a03721e2ce031f9d0ef616888b287630b243f3438f8aba3a5a198caf1017104e62ae8138816f02dc7ff412b82563ffa098c1311ffd03860708ffe816302c47ff4135826a3ffa09cc55f1ffd02260448ffe8127024c7ff407d80fa3ffa00bc0170271005600a8138860f2a045308b0116ba31d457542d9865e1bfa107ca5714b63eac53441b594f6188453b419fa0f23eaa0cec4910baa16820aacca30105002e4b883fd0536002a0a4c64b1e0a05540a4419b967e2b0c58f8af50c420c6c15141959982045c0158721012a00443bf87770eaa0a5c0ca8f49033a303c92390f10b4a174c41b89af136226cc4a8898f12da083c059819b1f522e8c7a9912a8337066c59f40b3816629aa0cec85b1bc2489a0cdcb3b166e2ccc57d87a920ad065601585cf2109045e0158721012a3d843bb811719820a5c2e58a3321e22b6c0cc864b1e0a37ac8a9867f235d059e16c8324822f1c8464583d480573d84923802b022e192c0b383b10ab21d020b3c7771ec2491c0158117012a1e0c6608559074e065400a85db0c9615647828167181646bc4d181550a320e3a0cad24705a61b1c7b0802b022e192c6608167203e19fc33e86f315b6465c18381c0822f06543bb877f1ec200ac44b8116832b3d84923802b067e33040b3c5590b962814376881e822f0cc4660402b804e491c04a80110f063d843bf87770eaa045c42d922f24ca00ac5ec92ef033e0cfc2d285cf05820e14934885f1542299458c80a91619045e3bf8c0f004e02540a58027248e0254008877f0eaa1b1c08b90eb0e3e369c4008b3715020b3c530905f01520cac4d7884312a224442d2857301ce114478e86f915d6070c6fc41179b4e1ddc7ce8025004e491c3bf80111ec21d5408b8167100229840ce8d1b1b21059e3aa87770efe3d840089247004e00947ce8117012a1b1c05481951086200c0b341959f3a16942df8f1d160a2c0453a83c515bd059e53d8b210656020c16a83bc822f3d2441b89af136225444c7811701da02a41df8fa902ce2cea08bcf49106e26cc4b689b1131e02cc150811702cf2cdc1e78b328167295452e80b31cb5045e4d78951068a31a471388970336346c08b8e2f01363ea2013d2470efe004404a8f61027e1e0c3c087770eaa2ddc5b18aa7167e009c0b38b1f0c4206542d281b5106e26bc4a88fa9015229ac1a4c5d7142506d65448b3f154e2ddc42d8367245e4bbc19f819f14d60b04195918f036906565bb819510b62f641b34195967e2ddc3108b0b154e2d8c5b88837135e26cc4a8896d032a2d349318d011ea6020c3308e4d14d506565bb8837136a22bc4d8898f16e22d8c544870b148e289c3478f1d15ea0d241cd8f41064e0ab46ee850f0f5a06f40ca840e82cf2a9c0138b0b0efe2ddc544877716e200447b0875508261bb420c8a0501062cc42118bd924ca2bd40b38b850736192c4d7858d1222022a211cf610eaa1ddc3bf801116ee2a9c20c8a8916e2216c0b3888f0c962bd42c6839b064e026c66544198ad62dc42ed8c8f245e059a209c56b154e009c585877f0eee2dc400887550826206c40f885b0bb6059c6474413954e009c5858a890efe2ddc3bb8b7100220c641a2833f0aa229ac9328af5064a176c87b402780222cfc3bf8b770eee1d5438f84091396177c2a88026881343ac5358b77163e18841f7926515ea20dc1cd859487df1c7c875833f1232328c42d8d5b0c090f7605485bf1f510f3e76b8afa878b1ea47a043bf901e3d1458843bd952e) (ReplayFast.packedGroup 6 0x220479585db00862bd46228829154e32d491a43f38592104417c83f309b5119622f85bf0ad910e62ed8f808863006c6ca422386a2178c44c82228773170416c430988620c241dc44318f662dc21e7c27f0dc616221e0c33310610ee63d98b6285fb20ac168908305f90e2655f8b6085fb156c41582d51d822a1c09a83bd0c263d9c55188711a8d067616880db1c7e40d4177824d1b3e06748f785210ea5048e41288810245098e5758b5d04aa2a04156886907fe286c44085fb0e3e2a740a68b4f039e098c41280d902460e1497991b484c72d7443487b323aa2d6a092c5cb0ba620cc5b34003a206175c20b82a10b4a172c2e985d70b9e0c0c1e080030166114429d8125163e0a7422d845f004619841318969135e1a84692883b106e060c19f83850eaa488436386fb0dea2044096426395121c5c01d85cb163e14ec2eb85a512a223e449c8f531f5212a4553809b090a0b2419c924904d2120c17d8e030386168c83d80e115ea113c10183b90961008e72c896912ce254449c8c1911d220ec41b8d3104c6008a092c53b0cce3a844b4896712a224e460c88e9107620dc6988ecb04c61db4011c385004617d42f981430872049451b8466824b14ec7a98fa9013609a45178a6d009600ec38b8945095214442664003906619545828ba1161629d457b8a55000604944b4896712a230647a98fa910762a440a3c09b05f90496180869b024a064c71b400395ee2c146ac8002824b1a6c0c98adf0d2e14b451a89d31412114409289511ea63ea4548809b059209a417d8385074a46f40e18fab246a26a446685f3098a14243aa81470f4e32e20a3c1251aa20f3c38886d8824b25744d78d311d960f3a001c0b314122c145d089d3146a2c2c57b8a550ada25345f38951136e23344b389af028e17d42f98697094220ec41b8db50a1a1f0c13188b510b2238c4a08389099a000c09240b38166295c2188b190f1a29da059c56d12a62f9c49d8967016611945448ebb16e111963338e590541101e6928b0a879f199c2f98ea11cb21f9421c850d08ca2efc26643c18b9e46a2181c5cb0b9e004c88842fd870a09a217cc3bb025a0bda146ceaf1c950a0e14181e7185a162417c847118c10a0e17d828d05fd025e3e287cd04b60a0c4504001815a000404b42c788ee1c7c2ef84c3097e1464163429f8672318c3979251010d0a3e0e1895e84d30b24134428d8fe6379463042299b120f04114427f8d9613c2114c6531b12308c0f381ef05fa1fcc63084710df507be6c481e70ca6308c2c186fb145a13c20eec82f0705033e06788750f820e6c2018a830e16200420940cf842e033a014c1dd078e20c47b0851a8037156407e85cf005a0a3400d86a50c8e192c5e091af1e4e3c442c4401b805a03f480f8f05003610f423e804f21a64b9456d401b81fa00b4782809b203e3bcc1468881111e216c2ac85cf04fe167c1e7867d0cfe013c0268aa322a61e8423e904d003207bc014881f06860c0c89584170fee07f460786ab045229fc00d8b53055a20b4203923484530a84004c80100122a020fecb7715ea2d643208b708053026c42d803d10261cbc7d881fd045244ac20b923500520a7c147874d249a101c5bb8cfb15e9101e355838707b20ca41718c43080d0a362ac80fd0b9e122413f859f0cfe140414691530b2114062e78f6b1ca90f3e85590d3079d12b607e85cf203e3c1489b86c5240e1232244c5cf103a39542568f25091112b62ac85cf1e29122607e8deb0b9e00b407e8a32805b173c0168e55103a0d3c397428d8ab2173c13f859f0cfe075e8a992e108fa1622016c5cf0ab231e407e803d005a09fc2cf867d0cfe1a946aa8aa31e0a454c19c8c630e5e07f48ee828d045207840eb805308da0382016c5cf005a07ee6319246805b173c2ac80fd007a204c2448d550b0a4544923861d0e5e0b2496b927303fa07ec016448981fa3c4c21e864709fa07ac33e847e85272c2c1828a8883d7173c2ac8c791f022f0464e8f7a81fb173c0bc8c7706a2436407e85592086389405e86b70d4a191c4268f13235d03f60bc85cf0c9a0a4c09b9237004a03f4923835101b630ac86a897113b103f603685cf026e43643808c771102216c1a882a10596491c06d8c2b07ee4354356859d206a00540db87ed03d60e1460784130f6620045408aeb01fa2d6a209caf5151239ac5b1431596ee2d6414e8b3f0c4225da149c17921b20d443979247082612b20bcc62f02f2220435441798c8a02140bc92470b9e1874244867d020905e660792350c5e18dc326864522560d5c2e7800d24ca02141508657083e187406d85690912167482486610cfa08642aa906715460ac418a8d550fde0f445d9829321fe1d4c9518501135e26ec0bc865d8f66216232bc301248d19364478e608c8b18dc317872e8c830024544462f8c5e18de84592468c5f173c09b8025010a18a44098a230b3b31fc2ce4629a5de491a10bc759042d15e60848e528a0330644ba92751ade2b82268c62110ea30a2206cbd70d010dfe2e78f1c8483491c992929881db25d460c86d7106e114412040eb8b5e15e455b80eb01da2ae41bf870714dd03b67c98aab1586218c8a380ed06ae0d4453790b913cd03ae2bc8aad156e16bc55c87050a022aac268885b100e2ac420680eb14de42e454544d18af22adc5568ab90e0a))) (q (ReplayFast.packedGroup 6 0x2a2438b853b007617041848b6b16ee1d64670898d127212ac2288b1f05822d8c43688091662323c561855906721b8414f8d430782072a160cb6310da202459885dd1585088e04f8b1f03b6042c00281b116161b4c5358b6b16e22ddc3ac922f169a291c4fa8309154e0e841d188370c56012c49a8223151208e639081991425088e2e0853b0e2e00ec67092f5086d06c650e89cb112e0d2c1a9803f058d00160858a6b16d62dc404f81db16ee1d649178b4d163e291c4fa830916b21e5c7658d5f167e185c316862b0ab6062c544871103622c2c2ef858508a201ac36b897312ea25fc4c58bb5176e3b7c97e87c51b3222f4025853315ea24144a284cb000a08e41ad8b070696207a0d8c7110ab61d640e58ce1131a262c6a88d2f0dae2a9c228834b180606c2085cb6b16e2027c0ed8b770eb248bc5a68b1f0612088c544810b16161c5c670898d1aa20b045ac8ecb1abe34bc59f8617154e156c1e642c186122dc404f81db16ee2dac3ac82231512042c585871705820d541a88af51e822a9a160c09f163e178c5b58b7103b62ddc9178b4d010e140459f410b813e076c58f810b143a1c7c64988968217027c58f85e316d62dc40ed8b77245e2d345ac87971d96357c59f86170ab60f342c2810b00d63142111c09f03b648bc5bb8b4d163e2dc41ab822313962d640c58ecb167d088e5b58b6316e21d64585886d1b021c24598898b01da430c5ac41db963e2d8c16081db07722a220edcb6b16c60c2493185e316c62dc420d8af5251e10b40ed810d16b21d5c78b8809154e2b0c68682c91d11043638f8477182604348c141dba51e2bd41048b7104462a9c16381da885b15645b182090bc600944048ac305b6393c68d8a051ec90b065b18b4d163e2dc41848a6b07722a244038b310ab20b04585820303950b0658f8b6306122dc45b58a6b07722a241608807191e00fc2168aa704060b1c57a928f03b510b65b18b7115121c2c5a68b6b0612017c57a928f248e0cbc0c98c630e3e2d643ab87c722ee26341c28d511a5a338a1dcc03724c50b065b18b71055a2bd4403820396c6323c3fc8bae82e7220c1a583bb085a10d40b98b2d0349072e57a871716da13c44c9412d9caa365204fcb6b013e04b410181cb01ca216c9478919186503962b58b6301ca169c1dc8b5905822dac5b8875716c62a24385830915ea491c78b8aa70062071491a43b981ca15ac5a6816b1426169c5448b63169a15ac5b885d305822bd4156924718c643ac5538a6b250a395c3308957078a232445782d31eaa26e477a80cb070a0e1c1e88dbd246a06e418b40e596c615ac3219263019a0b040728bae85832f6c5d741cb969a2dc40e58b768407027c5a68b6b16e202e428481cba45e416a096c56b00da2dac04f80a316b22dc43ab8b4d0ad60c246788b77039604b461941cb8ad62d340b58b6b16e2028c5ac87570e522d8c3218a13161630f442d8ce4825b15ac5a6816b167e2d645b887570e022a241288b0b16c604b45538031067248d40e2888309aa0fca0e2c33915122d340b58b3f16e21d5c52389f5144e2bd49478d99131a26246a88cb90db2198433781c3117e4342096ca8916b22d34157897b12ea22b44c58e5714d6135457a928f0c15028e3808b4d0ad62dc4390871f16c62d9c0368a89161605ac509853b0b6e028c5538baf01ca220c730833f14d600ec1958e570152254c4ab84411276232448b8183095603dc948812d05821144065879505de1bea072cb4d02d62c2c5448b7115ea031c07240a38e3e01b45098b4d02d62c2c3908a8916ce2d8c5b8803110122b0c0518af509f603961dc80e481471c84101805e813f2dc4184852f0a122ddc59f88810aaa2bd404e8701013e02ac390871f038a2d8c9238b0b07fe072c5448a6b00760cbc2df82ad246a2a9c1c380a9100e4a345988913122a173c4c788ad11be1f2c2b780fb0a5a185c0c186c4813f1c045b58b7106122d643ab809f154e028c585845309d729ac251c3ff091303f46ca44538b7e1222051c30916e2155404f8aa716d61d5c57a8a4713ea289c3948b6315122ebc1578327039e0ffc4b9897d14d625fc48b80a92076028c26484c70ee5027e3808b6b013e2c2c202c5fb248d027e01892350eae22042b58a4713ea289c24e902308be16f44b9897b113a25fc4568bb7207615b4119823709d6132431188b51136027c10d8a6a838b2bd444080ab0e421c7c91a8b63248e2c2c1ff81c5039731142e79262838b2a24535803b065e16fc52389f5144e2a9c1c380a9251a244c486891511f622c445688df20f615bc2b880fb038a072c30f8453080a47da04ecb3f1faa111c25180ab246a15547ea844716622c2c57a888116e2206c2af83191b2a29ac52389f5144e455c67c8aa715120e1c4aa809d20da0ab438b928d0c46187c22989131d323f8a251cb31110215ac3ea84a30abe29ac4b780a922ae2a9a297c52f06ce15565b1880710122cc41bf8ac28a5f2dac5b887590ad620dc310806d167d143619f888f1035142605c8b768a031d646e144f1865e00ec38b81930b8214ec46f893d12da03ec6c68d170136336a258c345096912862ac85cb1ae2183c2c4448981523de2241c38519dd0aa638b82a90ede2922233c5db110220743248829163614bc021858d0af2462a088c5e3174e02c4088441187fe) (q (ReplayFast.packedGroup 6 0x48d4762875507da193c2f280a305ba0ffc021881d198203643f887f30d9e1b34064861d01c204ec04c41f58bca3c7461941db9e1a179442d8881111e222c5bb8af5000a1b1c013851d00da2c7c59f862118661c7c63190eb154e29ac1cd85951a6d04263a587510a46138206ccfd30e3e149c06c81db0bca19241f688570fda445c2c2815b096e3cfc08486c483c7180c04f40d981b2149c7e9871f03b744ac0fe86ab181e07161508009208903667e983190e3e1c0429385e51d7e48d49238c3f138a0a840bc8a27148e001457a8a8916c62a9c59f8b59163e29ac06c8825055a32c41c382a7134a073c427891312ba1da43b586171b0e2e6c47d826b12be08343a8845903ea131439d41798a4e491c2f2880104c504966fe87bc8147290c036409f979e0dea04ec09d0c2e41ac2ad8ed0813b0e6c18d82a505d900b68758df4801b003444182090ad6001401690eb018e0e52016cdf500090036002800d1002208a006c819000a17a42eb8394800b2dc45b58005135e35444a8809f154e049405c8b3f001a2c2c2d38a891a5e2d6438f8fd5169a076c0168f5310b63a94535400d96d600144d78d51013e2a9c5b8800d151234bc5ac8717093a04944d8898f12220c245b1880710122cc45618083013a2bd45b68b4d110202ac2e78179246a18745358387197e2c7c32484ac813b00345448b71000a26bc5b58b6310122b0c4038b311aa2027c5538d2f16b204945ed837f0146080a006c125001a1ed404e400d824a027c5538005135e35445b58b7116b20b7c3ab902303b6220411c85db0019027609280b90e420274947802c813b049405c809d1f8a2c7a0d8c88f1bc10496509809f024a03945b58005135e354448881b1154e2c2c00d855515ea2ddc1cd92650b9e2dc45b18709210a104a0d8cb770362078c60b41b196e22a9c5bb81c514d615642e7875915ea0e6c19481b104aa2b0c66290df0136070c2c48c8708a22d646ae8b6283632bd45bb81b116e1071678f915f15ea06c6544821716c504960728b6b16e22ddc3ac809f154e00144d78d5100da2cfc0d88b0b024a07145ac8409186507162e78b711a5e4304544412596e22ddc3ac8aa712a23544535812516b234bc5448da515ea0e6c1534125963e2ddc3108aa71e1a271c2048125111e0d620d8c06d167e2c7c5538951093a0b7c31783dd14d503965b58b7116ee00144d8898f169a03945858d8116c503960728a890e5206c40cc91ad1b2906c60728a89169a027c5538005135e254458f8365024a062c59f8f5322be29aa092d0770cf21812072c09f154e2dac5b88005135e35446978b5901420d9458f8b4d16ee039457a88971d063a1c53540e596e21d641f78c32814328740d88d27112d027e00289a9119a26c44c1898f135e354452389f5144e2dac5b88309013e2a240728b590eae2edc81d8711024a2ddc11190611b8e070c0e381cd09d2099c91a8235038a2d34917829325fa1f1429980a10ad60db4123846281432d345bb8757148e27d45138b1f06ca02840368b3f0cd232e20e2c4391f02179414e412596d603945ac8b710eae027c5448005135e354409281c51616408c58f801b082223120e2c405024b27d4018923506122dac00289b113062dc40728b59176e08cc05c8b3f2076132451384c7148e08dc08f809f15121c443ab89a9119a2d340ed82510c3215ac58585f50cde174c02f81c5248d039604f8a89000a26c44c78b6b16e20c240728b0b0e2e0494160821b169a028c4908b6c843704942b5830916d600144d789b1131e027c54480e516160b0447c8b711102155410d8af5248e29ac19c851f21a10b065b8871716ee1d64111855505270a4c5b8412596e2027c54480e516161c5c00289b1131e2dac1848b1f024a2ddc3ac822308720a4e5a6922f19c1088e5b88af524ca33d2092cb1f1952076c2528c230bb6220432491170dd62072072c71f16c6202456180c1a23e318a04fc09f0396039405c810b0182284a072c09f0396042c3df885b0e4200b4072410b8b9e284a072cb6b16e22ddc3ac8b3f013e1efc0e580051352291c4fa8a27061241ac44b8557246a03043378cb8818304945bb409f869e00144d78d5116d62dc41848b5903161d5c59f8cc107f22c2c3ea9023163e00dc00d8b770a0a2d32016c0e503b5001611180c1013e2c7c00285db1f02042c5b4802d1425042e0858b7715ea2dc40608b6b06ce2d643ab822320520b2c04f8b1f06122a243058711131603b479790628447042c5bb8b6b16e2027c58f82230009042e5b58b7101822d643ab809f163e00142ed888102162a9c2338239246a3c7c0068af517c22a2211cc5db110220643808649103a119c0218319246a1fb488b85850136114436b897d122e0b8c1728387039e2bd41a98a888217027c58f80050bb622046b540c1813e2c7c002810b1102287432485db1032491c1ff87f900861fb488b85850dda11e442b815b01823cfa085c09f163e00145b58b7116ee042c111caa70b8e2bd479592468217027c58f80050bb6042c0e5c34f1be1042e002809f163e176c1798b7116c62ddc7c0836715ea32a45b5875906122a24619892d100e318c19c82c9188a1b844c68b3121da23e407e855905261fdc64181c310620eb46714005813e2c7c5a681db245e042c53580050362088c11c8b0b16e2) (ReplayFast.packedGroup 6 0x2c2c5b8853b0e02001433085c10b1e2a2439780270d8e319c16a8697246a25a476d8939154e363414f84510d122e1c37d80690a42160205dcc330ab2172c2b58a89161629ac01d8029169a17042c784850176114421e8b6315b61c3406584a7126e24fc60c88c901922bd45ec833f2532220c42d8c13000a2ddc39782f518ce11e43789235229203e66958aa68193064c19780f8817715642e585890136407c30b8c3315122c2c535803b00522d342e08b630bba1784519870d103a0b2442d80bb16b21cbc01a80a316ee2bd40c9832f01f6236460c906318522dac91a882d0fa502ee2e585e1103a216c1648b0b15122d8c38685dd203e185c2ac8a050b12121401d8029169a170452389f5144e1c641e781ef20322dc4002829f16ee014c29d8027167e139425486fb127624e40ef896b131a10cc81a8e590d420aa42cc86690cca063c45b8ff904fa2e02051c5cb0b8901ce2ac85cb235e167c0bf81d6805300a45b8888b0176176c0518cc115122a9c0148b710176153438c8b59039e00d45bb8b630bb6222c0398b0b0ab2207418c80c914d628cc01d845118aa257c0fb897d17362b0c48b89b11e56278c57a854b246a0e6c82682d505d216bc04d883d0c2e42b2064c02916e2222c9778c32817702ec0148b7125c6222c03985170c5208f205dc02916e2222c97180a3988a30ca045c1c317e100a608587c1000a028c5ac80270116058c09d80190052223c3e0800501462d6406486c7017620b403682d7049a40cc3a581090a46180c34887bc8177058c3e0800501462d64064808b0052223c42d807316c601b40ac80fd24c5022e3e0800501462d640648b770052223c57a8163154e0e6c544832702760ab442d86c7004e022c0e189ad035e06cc05d8c33064a46d44098d3a817706cc41690330e96148c3de829b0d223d2c2a9408b827600643e0800501462d64363919f0df611e4045882d049a0422045c0a316b21f0400286c70df611e401486f71026467c09d8019111e30cc169808b0fda042412481b7061e0c4c0be83fc811704ec014888f01462d643e080050d8e1bdc0648c3305a6058c1e3923510262ddc57a8aa707362a24193885b00e62c2c38b87f70a36320c8a885870176022c5358913121e00ec47d892704223cf47154163827600a44478af510b61f0400280a316b20324363807316162a2438b816303be0b3437b86fb1026165c17b809b070a056c0b7857b08f202f42c18c8314d630cc121803b065e0e740f981ff042223f447d88df125613741e88c2b019603dc2da8b31091a48240f5416f8d8e1bec00c8eeb0e6240cc38d413b80521f0400280a316b21b1c09d8163030a01b40b74185827232a41d38c831026079c14186fb08e202da0b7cb3f0f8200140518b59019204ec5448029111e2bd41568b770d8e01cc5858717163e18840b78813030a29ac01d832f1426380c84e9235186613448689081135d06163e08073029105be58f816300521f0400280a316b21b1c0398b0b1512318c37a86f708a2070c2448a6b060a16fc85b88f682c71f0400280a3004e2d6209dc7c1000a028c5ac80270f8201cc09d814981fa330209dc7c1000a028c5ac80c916ee00a44478af5154e0e6c54483270d8e01cc5858a6b02761bec0e1816f21ce23da09dca6b0f8200140518b5901922ddc014888f15ea2a9c1cd885b00e62c2c09d813f027211c417a413f963e01b405485bf033e2cfa09dc4510f8200140518b5901922ddc014888f15ea2a9c1cd8a89064e216c0398b0b246a04ec58f873101523d3c2df8f37199a2cc459f861710564c3209dc07301462d6423892470237142c66040298052330206cc82d05aa0b4450c8139049a042403181e28053028c5ac80d90f82001403992471caa43b42ed881d0ab203243638f1d0bc2311416a861d08e211e428584ad02923b04014915081b31f0400280a316b203245bb8073163e03645358cc10b9e01b459f8621248e3c746228af524ca06f455340d98f8201cc07e92ef1b290326440860d0819028e3e0800500e62c2c54480a316ee22040918889019248d457a8aa7039e384448988fb20f613aa051c6d300e61f04051836714263e0c06c801b0da608f206cca890f82028c1b38a131f062a9c0e785cf0ece01cc5858717004a3c7c1aa8f1d163e06845618e7b013622aa051c07316162a2438b88330da6028c58f806d0629028e3e080730da6006c50940738146222c5b881db16b222045bb8767111e2bd442d8b6315121c1c24e868f13ea03645cd89751362262c11f807281b32d8c0ed80a31116220444781fd154e289c4fa8a4715121a3c24e8b5910b62ddc57a8b71000a1cd406c82cb105a1d9c38385e5186e269c36b81c308a2046c41c838505ee204c1a8902706de12fc00784992259046e1658a8916e22bd41568b770ece00145b18707148e27d451389b1136a263c45782230f9a08fc3d187ad09da14f44a38949118222dc0b1813f030a0e7c207840b06320cbc19083d105f629ac56190a50f3202f473a820100da005c1de40d9855a1d9c3839235071649d475c9001135e26c44d487ab1aa2263c4588c37134e1b5c3e681c709da14f44a3894911d6230445b823b07ae046c1b140a38bca028c6b58aa6819320940ea40a3a48e2d8c0ed8fd30e4a07d40fe8005104a2d645448af50246))))) (q (q (q (ReplayFast.packedGroup 6 0x35ec4d782a71cce29aa04ec03516ee2d3443b80b3013a2b0a059c9cb08ee28742ef803516ee0e6c43b871f21d646c453584bf1f2a130c04d852d0a8a1f6428e8d730fe21b2c24c81c31da20f1417486170cc224544b68df68073001c0148a8916b202ec55381cf16c61c1c080811315ea008c1938039006a1c945bb8c33096200fc08880b3246a2f247748cc11226185c5cd825f203d04465bb8b591b8a42e2059c72509622a9c57a803516ee0e6c2ef8327039e02242288d6912bd022641682d11f2a130c75785451c960ef41fb8aa28073044c57a80070202177c5ac8b63151202ec55381cf16e200140fe82ad016600e44be82af12be1d542288111246a2ebc41282d1011221542c28f51076a1fc409c824d1726018c0924089904a194c6c483b30111044605d8aa71512044c57a83270052008c00381010bbe2d8c5ac81cf169a0e1c7088cc11226243c47d89271ba638e40ac408985a2091450c809f19ee0e0403186cf0112162201cca8916b202ec5538b630202001c2ef811315ea00140fe8b71055a02cc41283270e0e073c0148b4d11fe245c4578dd3042638440f981f7007248d456182b705a228640a386531b12212c42382451baa027c67b838107a20fdc03186cf25ee3bd40888a6a828f177c0a3838523160ba4239809b0b19051e41282d1143221540c3878703e2051c3f8926b0271051e76080b50b0d02ce38381cf0c7e156c4f980b308a22b0c4af82fd12fa48d448b8e108227001c08085df187600140898e2316ed044e00380bb154e04042ef8c3b000a2dc45b18a8916b2073c0148b4d0b561d9c61b80fb17362cfc4d890c5246a30cc854863d05f904065ac8a8901762a9c0e7800700522d3458f81010046051c5bb8113245d051e9238a89000e02ec55381630052040442d806d169a05ac58f8b59187e1ba2080c02916b22a2405d8aa7000e04045bb814702c70c9c1958af509aa29aa0acc67714d5051e5448b5901762a9c58f806d0052001c0808b77006a2dc49238005104a2d340b58b630e0e073c37485e9068a135457a82ad198219dc0ce820d246a23dc4878e1082032d340368b3f16c6073c07d810116e103ee07d8eca82032c7c5a6806d02d6040457a81cf02273e4c535832b21d104060e78327054502ee05d80070052491c66083390592174c19680350062001427788250fa6156470190b3179a4294071800a81772d645b1800700522d34544834b1982174c8d9805f18822dc45bb922f248e0b2405d8b3f20d63b2c5cc89af08a2354461b81c305ee452420a8c2b07624c24071803f0ab2161485f84ff097903ee5dc89ae8177001c036855b223a02ec00240f79056185c31e89ab0f4627aa05dc82b0fa5008e05d8fc2800f33040128029000e175c0118b1f0ab230cc71484b105b60d1468a8d1b01b63934502904902ea0bbc2928f6508fe0fc41588689111a273c00c833d0fde108c002872f0f063e7a03dc85b00f6398405dc035251d02ce0fb831d039e0afc746402f82022b6a011c007005215ac011800706aa15ac730888d00522d345858b710a7600bc03d836516ee16dc012856b0bae01b459f80b31f52026c511811281672f9c4b1924680f7216c7308fc280bb01b40b5402f800e106c014856b0047031c9234007961600a45a68a8914d6170405d8b1f005e001c01a833111062dc4002816b081a1c5c29d8b59053a35dc5f48d8c800f491c05d802906ca2ddc0178b1f169a2c2c53585c115120cfc02e8451053a117c22d8e9f16e2001491786c7000e2a9c164806d24922cfc0018e030046207c16a86611c02434421990350b36136c0709049092601ec55183f1237a4294145842a800f2ddc53582dd065602a400382d5011748d41c88ccc80bb00bc19f80bb00520d945bb8b1f169a2c2c53585c1151201742d58e9f16b2326c34a8b1f154e01fe04590d080bb02ec014836516ee00bc58f8a89161629ac01d8b4d0b8242dc46c807f00ba2a9a03fc33f065602a407b8575019625444e789af1a5648d202ec02f067e02ec014836516ee2c7c5a68b0b14d61704544806d167e02cc2b68e9f12a62d645b190d117360a3a017c0bb163e00a45a68b0b14d617042c78a89148e27d45138af500ba00d45bb8fc306ca491c180807f16b2326c14e813b005d01fe0148a89065e2d340c98b1f161600ec2e087190276236406480fb019602a455383390592270c81a405d94d62bd41978b4d03262c7c585803b0b82291c4fa8a2716e2001438b853b00ba02445ac829d0daa363449b893f127225d45f388c911fe22bc4c684af1d22032407d8169042241ec77a8b6d00fe0a1c0e3851508ad01765a685c106ca0b645b1402f865e064c01d85c111b223dc493893712ce3a4406480fb0312129c6c6869b00fe00bc289853511a6235445b805d1f9a0a1c83a413b806a2ddc58f8be718323a0c553806d167e042e7d581471f5102ee5448b0b14d600ec0148b4d0b82291c4fa8a270b96156461980bb0b3e46bc065866102162bd40c9832f0192236446e88db12ea243c49d8969027600d45bb8fc31c921a6c5b1861720d618b4386901f1ae2114404d8fc702b21c646318aa707360ba48bc8e9882b311445bb924f1de6371c17e8b7c82772d345b8928f18d5042e8d785590b96167c071856b17b20cfc94c888310b6304c5bb8029169a) (q (ReplayFast.packedGroup 6 0xdfc923401f90c6007c02a86d300ae01646d44081903e161c18c8dc880b3015420180590da6243c16e835b10022b1202cc01f10c60d6c5b987270281015e201890f18320e442b58fa3197e3eac036890f18320e4441980af166603541074055983243ec41980550ad601b440082ce80ab306487d890f00aa0e44171809b0c2e20046608d711629015600f8c1921f6100c16e8319064e015402b8a77029a29fc2f18d4a80af306487d801f00aa0ca418d83190e4e015c5fd8cc080af293c52b8a5f21e2200c74e405586520c6c201890f18320e44419856b1f46015402b8a4f20ca29744458cf880af03540368f4880ab0c9c20182dd029a29fc53e85e70a2d007e60c90fb11c20f646368145176213cc1af886304b2100c022890f07220b7402a801f010222f445c88b511ea241446788e300ae0a844c8805905c20c641938329015a13447d18803018a06d4892814d1f7e29e2062c0c525ce365470c8a590bce43c2062c3031be201b459a40598356034487d814507b2218c15085c71c563c84492805b0f6226dc09385f11965015e60c8bb121f613cc47083d918da05144318259008a0e44487835f00aa026c30b80c480ab0b8c1738327004206ac15088bd132204a2024cfdd0e4e0d4c15e85e30bbe1802023c09b05ce070c8cf86fd0fd61b1c7dc404580b2015c02a8049008a011c52388011335004e0099246816311a485585888027001c009853700d9004e003801316b22dc40c5815f0e021ca40368b0b0c7e18d45bb8b4d245e1d9c29d80b10fe61cac26f80f68163004c003815f00da1ca40c5882b0ab628643fb80b102c7128466040b1800e0d0c009818b1056057c03691850ab63b040b18aa716e21ca45858635169a14ec31f922f16ee18f430b857f0162444c53590a90b822b7406f86611db5058e0f082c905f6286405b415f80da004c0038b7106862d6430b863f230a18d425891ad16ee2d3440d8b0b007a225c15c822f038632f2009d2470026057c8ff800719f243c43588163000a1b1c00886f50afa01b20b1c0071d3e05a4553816302df0a5c6604169868613d40364163800e0b7429b840082bf48c40acc0070e4248c20a3c06d23fd04ee2c1857d0505004e31c863f002647fa094c8f501a104964169283109d044e835883b16ed04462b3815f02b604a426f8098821302c42c440f981f22b72067c72b0fed02ce0678109112e02cc2e98d6a82131a3c067926500521274003806d0d56369c08882a1021220046078a81169e0ab4388876723c20402084cda70f4e0e243d787a90e9e2a0459b8b4f0e221d9c08083771362263c5bf84e70a7a251c4bb89410211044615080291b4e001c06786ab00da1a3c932849d181e04443a78a81166e28fc50b8b4f0e2219d43398767020226c44c78cf516fe1ec446089470a7a11845cc41119002001a005d0b300164292067ced3019d040642f88010ece1d3c41b40cf8052001c067870100da04049178da723523d240838c0f0542411403688010ece2a0459b89e5147e285c41b89af1352354446685f5208e25dc36c84590386071c0e68267023e48d2084c4590999041e45491a882030d2c1dd88830cc613540b981010fde0f0c3b2410187760be417b84db00ca473a067c34b1a1202ce5b98006813b217c1504029804e001c6fa833f0a7d009e006871f000e49947338029029a0274363802b00da303c01386f7105a070c91a8da702963ba4400874e813b00340148e6724ca001c03680b3181e05341508101013a2b840678b1482032bb40678b5a813b1aac067809d14c102ce5528a8f14da2a845498a97226a2a7c54e905f1b3a19c204ec0a91341009e36386f7004e1bd201ccb390c422c5a014c71f001a491c8ab827718c5009e4d6847508d60422006c71f000e009c036802d005220a401c8023013a02cc00680e790022a02006d0eb093a00346ed40b39b5200b44a180b30183254405dc80101cd02ce4b4880114c22cdc57585bb03b1027636381070efe26b437a82250ea100e638f8883123200e46ca40298e3e001c0148883123237d201cc71f181100a60139235005200b400380231c1d00b638f8fd4805300b400340278e3e03049234007951200a45a6800700721c7c04e8b71000a1b1c0598b1f004e1bd437b847508d602ec15a8883104a04048a2803103ce077c7e48f59007e29ac91a917d0cf625e40b5835d227e09a42e984c08203027400380390e3e001405d88250d8e009c37b86f508d611d401480b30e6601b431840bb8072001c38f809d000a1b1c01386f703861bd42358475005202cc5448b77245e0d9405d8aa7135a0404535832b1dd248d4036882d0211040600280b316ee48bc38f86c70dee070c875806d1a4e066a05dc007007202ec8758c32817700a40038039013a00140598b1f169a29ac2dd86c70e3e009c37a846b08ea1bdc0f3805303be25e45bb8365245e11442b68951135e20ec1c28269248d009e01c809d004e0012059c6c70e3e02843bf8c5a813b001c01c871f013a2a9c05985df08ee272c65490270f16130c6b985491f4102ce01480070072027455380b300462bd401a871f169a0d94036924721d60ce46318a6b194616940c9866f02763122059c71f17a5027601c8007013a2bd474f91b31189027601a8b770072001c0148b4d15120c9c1cd809d06ca) (ReplayFast.packedGroup 6 0x59c5ac401d800e004c2ed8057103e0d0c5618be5154e016c4478af511022ddc0678005003a26bc48890e10386189400980070bb6015c40f8343019e10c202bc013019e015c003405b8026033c2ed80071032015e39080c4808f3f6c003401d803a1b4c0628012803b2d6400e819500090076024801399822d8c00e805b000a2dc40238b4d000e06642ac80370e021c843948b77245e2d64585876700ae004c41585850586342c3d18a2480af016c5b88b4d000e00740cc8729161614ec3908b59006e2ddc3b3922f0e02001439a8047041227d45138a47167e41ac76580fb0a0a25dc07689a90f5a1eac22e845512ce262c4668a4900ba100c68b805680bb096c04b81d31212250446084cd023a19a42fb401d80b62dc40238b4d000e082458f806d02d601741ab8b63142604dc5ac870301a2169c5fb807b16160a7457a85b70a7635dc61e82ab0039034602d8b7116c6011c003805d142604dc5ac870306ae01b458f922f07f20c5202eca6b169a039402e80d081cb011c19a800681a3034402d8b71008e2d3400387210e522d64585806d05be2cfc4b489af080e3b2c1a98bf716ed03465a68b1f0b76016c5b88047000e2a9c1a78be51872072c036881d0e020a740b5885b062a15b45fb8be712ce101a02dc047169a001c01a8fdd019e2c7c0688b8f00b50346003872702dd033e0038537248d016e7368aa680af4454535404796c6011c2b58204808f447c1a4805716162c7c2d28b4d000e27d45138a4714d6011c3da8331006a220c5ac829d167e05ac5b880050faa35dc29d8735104a384c5b1894d12a6255c4a881d1187a3584243848b119a24ec48b8add17e21d543b4876b095638f44288aa7070a02a40e482e3023e03cc07888bb0bf2231c4fc4047807a001c02b8353163e2ddc02d8721008e36ac553807d885244ca02dcb7716162d340038b5900b627fc5b8405b86a6223415e872717fe35e411781af02c1015e58f85a5169a001c57a802300ae2a9c02d834f12d2259c4a88c19069217ac03e8b7706ca30a441d8add070a0b2c0368cef072e2cfa03ec007019a0a7402e8bf480af0d2457a8b0b163e2d3400385eb00ae25a416f80cd07b5016e58585a5248e0d245358aa700462c7c5a6800705922d8c036816b1a4a00d4393805b070a044c4d789511aee0bc49578b5880b7001c553834f1cbe33bc5ac405794d62c7c16e8b4d1ac62ddc01a806d02d6101a023c5a500ae3304561883306ca2c7c5a6804705ba1c8414b8a6b1ac602a418f84d9000a051c3638b3f02da3ea40e189510dee26bc3aa890680af20cc1b28b1f008e16945a682dd0e420d0c6608bfb02aa29ac054856f171e254474f89af000a03e436382d4808f011c42d8cf90e42120440c4047906601f2000d23100b6015c01c800118320e444198b59000e011c06790c502261d9c5b887270a99033e003885b10321c9c394922f018b006c660405b80ae00e40008c190722016c5ac8007167e2c7c3108fab107a216c3b38b710e4e0206801882080b7015c01c800117ce169459f8b1f00b618845a68e570ada29ac2f4829c80af00e40008b590026243c4ba839100da156c02385851a160202023c03900022d6460c88330bb6011c5b8922f25b1011e2b58c8f019e001a01cc001121e20cc01c80c5000e011c1818b3100da176c02b80e5019f14dc4b7405780da178c53580070e420e440ca86c71056467c37a805703862b0c18f82e0808f00040628007002600e44878c19072220cc1ad883d1a561d54036885b0e42176c2ef855b008e06a47e1858b057a11e42a740c5807200041c88c1917ce20cc0038b3f00b6044c03ec5ab09b23f0a02dc5db0b9e179c58f86210c09015e2388577019d00e6000890f18320e4441980571032207c42d8319218a20ec5e482e30eaa185c0e1809b0dee1fc4363858700da00e47a4875911162dc202bc00102b1007e1a98df08003007c355800100ae013e7958df48093176c28b400180ae007c4878391018a0004573888d009e2d0402482e100b629f4393904107ca059202dc32b063a29747148ab48093070c0e7804914f9013e062801f00022b9c44680570e323a7c0964001818a1f0400f800100431b4c02c400198320e44430883b0c2e4314279875507462f7406287c100ae007c02288e1121e16bc39a800115d22cd44f0888d0eea098412c82e707c6026c55b8f9100d62462000cc1910c243142d78735072220ec27983a317ba031402b801f008a3cec01089db15ca22f4453888d120a234400081c3039e012453d40018ad62384487839105c20b9c000831f06562acc8208a7a8043306443090c50b5e0e4441d86170eaa031402b890f06b6156c1b5882b00420b9c04d858b1ae2161c03585df08fa3bcc14492b7009e01448e38c4b1d6a14a4846824f16a100864158c1910c243143aa83911076185c1b580570ab63cec39a84f307462f7400f804511c2070c01081cf039222f4453890511ce0a1440280d11d8201f4093805b07ce08ec1af40d19556012453740c59832031405782a0818b250c8228df505420e44419922f18322f7441d8617218a1d5402b8dd110022cdc5ad855b06d61b1c159405780da015a057c85f25b102b61aa85e71039016640082a1248e2d3c74f8aea80af007c60c839110022c5459b8aeb1f5621845a180559982))) (q (ReplayFast.packedGroup 6 0x62c440803501de015c7e28043003619242ed87010fda20942c2881d0b0e114418c809b1c320b8c4898b9b10063c0c5944057800a48d41c38403031622043478057162641944878927194a29fc00281d50795015e0c5800500ee20049238b0114c22c545ad8057010101de91a8cc1000a21a41c382dd07b222042e7881d063201dc6ed83431752094c53b40779102173c40e8319031601dc801808e80ef22042e7881d0316001448a890f115a249c4028ca500ee0d0c1368a4e80ef01dc53a40ef981e00d415040ab981e05e40c58005006a00c476680ab08ce1d54091880501dd048e60788810156048c0188055080605e4002868f006a075c0ec81d315422a7c0b28a6d068620742e791be83b3220401a81230612119c05580310806001458c8869083a0d0c40e85cf1c35075e01a830908062c145818aff0c1230d453a8343103a200c64f41d3981e22040bc80ab00ae00d402a818b000a1a3c0e981d510062c94397844683ab0d0c40e88031941074e4408ecd0eaa048c002803508be114c5318a650b86292c1a18803103a173c52c4057806a1c04646834300ad030e41480c30756001a077cabd15162adc5278aad01de2aba02ac05503310696440899d0fda3f1432485db10ae1bb42c241998d5600120c5c035094505e62f28c0f248e1fe40bc800482cb1e9c54d8a8f10d230d207fc5df1ed101ae0dd8d4d040101862e5855b03160664185882b1d82074c285806b02ca11b47898c8900c2069407f90f283a7172c80f8a330c7a0b241a341cda1da1542067c5590b9631e419c8c8302d211c480c401f8e3e073461d801f019d07364478fd2819300ec064415d80a646f40ae8fea82a305440bb41c980da156c41590bc838f2dcc00241bd96862c9c3358004836b00140da866b0b2506d60c08b22827b124c6d040f58ca2362431f8829231604f407a41b38fe2161a0d7c34101a60c4a0d4cf83198102be3b388cb015d001e19f89cf07d6001c31941a18ece0ab47d9417b90c21dc20bac5df105a0b4450c8559084e3b0424883c501c21a2403283f702f5046680f81751ae1043e2ac85cb203e281432d407d8696328c3908297007a01f204ac72102320d3c0f281cb032a00f408790c719020bfc630913b0df209e423780950f39067e87585d721e2009400e80c6833b46c40b3419b9116009c38f85df08ee059c26186b5203d00ae363802b01b106560f28721069e08ac117828b1fea338c103418f8326347a0c4c0cd006a00b40134185900200120c0c803000905ee0bd910482ff43f400240f381e63a2c01a8b5c82fb3a3c7db874c82e7177c3f687eb0e3e4502023c0350672011c4418173043a0fca0baca3115b505c619c81e7205e0bda0b7c5db111631120b6c383052218ea0b5c1390b96051487881690d9211c46a18a3282d31cac070903482cf11dc25f84c30a3212647ad914082cb40c456d41618a063c4c039415f9ae2407c04d90f515b50566165824d08f505561a884b508e612ec0b841478c92176c4408fc5133a3e2c1f6410d8d12404a016c037006a00b4163810d007d05160a284710bc105162ac85e1180e142a0a1c5591a85050636480d305dd04fe02890b480231b1c00884b882674a7c914410d821a0b1a096c12d0e22277a096ca850e0e2d72037d0c306a6272c01e8de1085201ba094ca6d15221c5c55041119f42452207fc06906760fc46384067905e019c00c80ff026601940948111024e1962094c82f00ca04cc07f8111024e019c2ad8615089a1ffa093c55b0b6611148d7411180ce04cc032855b105e0d342d98615089a4a7207fc0670ab620bc11384df0d9a3ad48c282451b6609e47c240a58b5e20da033c13300ce20bc6ec8c971e8e0fdc396813300ce20bc6ec8c97014a3d1a033c067192e156c417818102fe13dc0888eb480cf325c09980670ab620bc07f818103ba426c1ea4111905e04cc1be8f4709ae154c0888052823f156c417847105ea4802052c3f707f63652025c8e918323d246988837107617d42f9876f0eda050c21d851100960292067c0a1005101160678045048d047602280cf0725044e0678045197101c606780708097011402540f781ee161207dd1510bb21e6a07cc5cf1ad503de2a5847c81e72d0c43d8b5e81e31d4c290826481cb0e9484440d183ce04ec37d40cf942e200451340a5928a133204bc0370b96444a040c75708a501ee052896880bb1c8c0f282f70fe63214630405b85a24622023c2c90776485a00ec5590bc6393c68d8175174d005e1658ce304d2429461581af040210cc97280690522027c1bc882f029e005a009c4690b09001e6ef8176800b00142d38006800b004c003804700b6222c00286c7003a2a9c04a913a803b011c009805b11160014363888f003a001c390885b00ba2ddc03d8a6b211601b40cd81951c8d01ee009805b111e2bd4023805d16ee0e6c00e885b027e2c2a02dc047000e33e400987210902016a02ec0070e42004c4408035056a001202bc8811035011e5ac8b0b00262d8c382886d1662173c0238b71000a015c40e801d163e2c2c0098007069e0d5c1a18aa714d6114c136876716ed016e0408006808f011c009405796b22c2c5b18705003a01b458f801310b6220418a401d8026016c4478af511022ddc067800516e2176c003805717ca207c553801d1322) (q (ReplayFast.packedGroup 6 0x14003885b1af20272003c0290006001c02b800f0fe601ec2f3835101fa207c03b804b0d9e1b3473a872f1902365410a81ae8097001402b87b30ad616bc03e806d000601ec2f3800706a2207c380802900ae03f4150800502fe188402589ab12ee127c1ca407d8006015c014807b01fa386203dc07700ae001c014800300f61c0464692e317c901ee0028077005206fc5d685bf0ad601b40bf92470c4201f44d7895100f6411203ec56b00da05fc0038339000a00a40df800f0fe63eac1c28c5d208901de419856b000600a4003805700fa003c36486cb248e0ce403b407d8362025203bc1691981003e00380030352003a025c6210b5a417c3b3922a801f15ac040802900ae000c02580fd00ee001400789af12a2411401480050c4201ee5d68465037d003e31080070052015c001804b01fa01dc7d580a504420e1484e800f19b2380a025c07700ae001c0148d95067206045958b2515f2012c3b3870f08be05fc82f8621135e35444a88e7b17be15ca03bd2470052015c001814900ae0a8400286ab0ad601b40bf8621000e0ce4924802900f6306403b8d3109a216a491a8e0305aa2c0c2df8a6280f7001c2b58339106600a402b809521a2070c00288f710020c1a03bc00717ce30640854057800e000c44580f91981001e0148077248e015c00180050ad620cc036817f175a06fc8958621015216fc42190590b5e25444d78d2b21f63eac91a86ab070a20b4447800680ef491c0148003000a4bbc44580fd16e501d6445819080af491c66080570e421c64025817f0052000c2b58833010a0dfc07e814d00ee01f403a8a5305a202a469c807a80fb1c6431080290ac226bc4a8807d14ca27dc582407d8ac226d445789b1131e26bc488839b0e421c6438086210052001403e82d11a720c247e580e708320ab47a083df07c24bf43e5840f0eda2c0c5318531031a197a03ec005246a068c6528a4a80af012c0bf86210052000c00288330a1a015c2e780851d863134878831900fa29b45478aa102520ab403f86c705aa48d498892eb07b240da03fcaa1000a1ecc54f923d1b3a4bf203dcadf15de01ec576407d80063b0c2868833189a0c6484586210052001440082a114c202a40458ccd05a234e41cd8aed15be01ee3ac85bf1085015e001850d2116012c002805700f617fc1948c1c80f705fc310800510063ab452c839b1b59012e2b5806c805315ac04088330006179403d801f0a2e15ac03e802904aa0a84002925522be1c7c2f7862100fe048404d9311106e34c43aa837100960bd204dc003000a20cc2b5807b0bca145c014801f04aa01f48af889f135e24444028aab149e0e6c1e4407f9c3e307431080a91236158417689af1b162ac203dc07b198101f661c80b280f701ec293800280f720cc2b5800300f601b40bf86210bca001403e8da522561aac87d839b135e244412a8323083e432c20b407d906615ac001807b000a44ac923837f038a1aaa03dc5e51872459c059404b8c0e380a001d1a90c4e15ac0028861248e000c400804b00f601f40368b7315d62cdc54e8a810cce3dc412b8a61033e2d3a03ec07b2352189c00292470006012c4308727100215ac0368b7315d62cdc54e82970cce1e2203dd1a90c4e001492380030096200443088330ad60b2419c806d16e62bac59b866700f61c9c73683f9052e16945308d0703260e5c2418d1e80f746a400288010ad6491c001806d166e199c313804b15d62dcc19c82c910c22a0403e8719033e328c816880f14c22c0481a8d0703260cbc01d80cb00f501f68d48005100215ac923800300da2cdc333862700962bac5b98339059221844198b4f00fa318c5fd8d090b4a29841cb8d0680fb0ce42b587010e4a2c0406385b708be01fa025c8010ad64a644c3833f1d3e223426c85a50e021c945a78a8116022dcc22f804b1d022fc42e68a9c80971c540534003800a2dcc92391a9000a2184419856b0c4e012c19c806d02fe199c00183f90d3233e403e8094800701b419c82c9106602cc001802518c6311439788970842492437090d11c061fdc0f386ef0de20f04047c33902d2380c2198c630dc20b2469c813d07e21a24852859b209205f2025c04b136625b44d789511aa2023c92391a9000a21842b5862700da05fc15086671a0202ec002834517f61c044008a81153a208c5a787671a1d012e04792472352001443088330c4e20ec0258e81112e3f0480e404ba35200144308627106615ac41d8385248e01b40bf8667009600a48958417014a40746bd8f53105a1aac4a68633119a3462025c56b00da05fc8d4800510c2012c0608b04811f491c8d4800510c2189c1a183f9011e026c0df80c1a35200142b5806d02fe199c4308627054202ae68080c112d1026e419856b000a0a842eb806d020204dc822408f800a15ac4d9896d054201b40df81071a010206036817e80ab250c002404b8c42311c3e08f9d0ad60efc2f788330cce20045308b01150214ec680803b12d2259c49c804b0951010e607804300aa01de0a5800480af387c0024055a48e22049718c44808702ac02a8c0f02f200d402182a10806062c02b8cc1000a21a491a838707b203346d3880114c22a0465f8c431c55015e16e818b1102051c32485db034a1fb42c2838f1f2e161c0ad90d30235010e02a80ab246a0e1c0028c0f02f2) (ReplayFast.packedGroup 6 0x97454e40338056005c419804b05a220b450c805900c60364367808d0c0600cc2398ef309fa142c3428497010a0dec1be824b25ee453a042c3f707ea029a019c08d00960164419806301b21b3c3f8882d05a2286400b8089006604242c28049146613fc27c83f707ea1a1424b80a6806720cc00b805901120234301804b00c6036436787f1105a0b4450c802b0b96178c3428497007a00cc2c58eaf051a0ef41c083f715461d1c3a280848067012c2f185cb00a220b41688a1909fe13e42bf8033013202b41a18817102a1a9a056c2d1206a0c448208727212e0dd43e8874c80673f6401983bd014f065c2958aa2811b012c02c883300c60364367808d1981022602581f90bbe1c941a291b101110236025882d05a2286400b883302ea142c08740638056012c41682d1143220cc00b877b198205d47fd810e80b300ac00b883300960ce40fc806300b21dec8178df280c7012c41682d11432005c3f886cf0a8e1f4c250826f0d0a125c8178063006604140cb84d3010b1504295406385a230ac1b4809880b320b402582d108f61fdc0ac80631b3e0214615402b9066012c1688059105a045c36380d908f600ac0ef878480b320cc00b80052206012c02c80a1112e33e47ce8943030a2d745ad849b1601016641980170096023402c8054811b1c6423b89cb0bbe46c40b38e730a92043a02cc0052206199c30d804b0e3212c43e086d31066005c7788cc10b96318c400805914c22c0454e839b0b82063a045c5c1019101fe4019038802f012c79580050052005c0a5804b0bb643c4002833918c61b840459151084a165c05f8c830fda200c03f408b85a201440b8407f8096050c2c9402b80960b44416811702b211ec03d839c802f005c8228004802f012c2ed86d3002e46b4015401780fe012c7958029000a005c0b7814a802f012c79580290fda1b4c2ed80052256200c63191950e5e187407d85c9075a2a8c1fa801680ff330403f86d3009615646ab808d00360a848d6812d0115023679585db02de222c29392ef1466152c826408b8ab2001443186d31e561f043b3801b01da46b44c580e70012366489587d3061101fe0258f2b0331012e0038cc1013e20cc021804b033e00c401a806d000a06240ab407995c229dc58c8b1115ee0b6452b404b813e00c401a807900da440c03f8309000a0274025861080ff029c2e98833008620a4018803500f201b4056807f21461b7436683c501c2109c248808b00ca0fdc0989104811720cc021868880ff20a401a808b1c0602346cf807f0f7902b64148787172a07c405687f11c06158c126807d10de367c18684910b422e1c07840ad972a2e2c41482d121461b74366873d02560e02053c0791066010c04f80c7006a20cc021809f006201b40c281e880f301b41a18079000e20cc01a80311052027c02181d1014e04940568811198203341fc8297007a02cc0c38855009a09cc84b40b387663fd484b40ad800e01b405382550107330441480310106428c36e86cd01c24c0421340a9830a2c52003c80d0136001c60740a7800a36a40029103013a027c018804b9002000c60780350612010c5a18aeb153a2d6c33386191ee22984025800300862d0c30c8f7114c2303c01a8b5d169e17b48ea915f1501027e44180c2813b20cc021885b0186008a00cc0190aba11ec22185850a86162a04dc00516e9004e6c48012812b0b2418990b32069023636790ba8117380c126806280ef194c07a40138272004c03b408585a2027c0a8838281030fac60283af066605dc072407f85a20a5414c83bd06f6054418b407d85ae49aa03dc7510e9628a42918fb480ef04e42c2858708e602d40294075807e1c7c4e581730bbe11dc00f8167097e0d642ac848f23f209fc77040579066010c01a82c70bbe11dc11484a50b09012e5b9819f1be90026004804280930a342c385890a06196c0a98b9e8053001400486aa8043176c87889cb143a46c40cd4009800a37d40108185169e003c2ed800500520954004852716b900a60c28021169e001400785db05ba00a44018b2700363b0c44590410e0220745628a810bc2244c0e7845117361b6a014c00f0042176c014802b9fb60312014c00f004200a40158185169e001443182dd10662a0400482bb21722d743aa80490fe20362024c82d05a22864015888b25de176c16a80f70c8e192c8a8904d0efa09142c48eaf07060e041fb8271032e0232015c63517863c3c2ad82fd1de62102014c0051002001401085af176226bc5a7802900122a045ae8f430a4e0aea014c021001e176c16e8029111603548208074805300144018805232a107c8d6801a8043003c2ed9085000a2004923800f0092001443185db05ba20cc5ae8a81055a00e491a80290042185c01590fb0f662d6c4d88759131e3d043e487011f3a3b7429684772362130a014c005001e01245ae8a81007248d492382dd106600a417e802a807300e4074402995020c9c5ae839b0f662d6c3ac85c71e8226bc3808f9d12223e32010c5db0c6a2f0c417855b023e0e3c2718134801f0014003cda900070014003886310be008400780030352001c00288630d55003e0018005000e218c42d800f015a1aaa007c0050052003c4008102801f400c0078003000a001c42d80291066012c35c87271042200c2e78b2e8097001404e8006801f)))) (q (q (ReplayFast.packedGroup 6 0xe6201dc00900a900e6004809680672d0c018c801013500b60099235101a3bd41ec809a8053006c0128009002648d45758b4315022d749238029005a2a744e68a611dea0f645b1402d80123a2c5408b4315d6004c91a8387064e38e41b0850f14c100a6923800900362d747458b431f3a004c91a8929124e24ac488898f071a0c240148a9d158a00040cf8091181d00a647c88db248e2c04540800916862bac00d8025139a0ce45308307065e064c2e0803b20e1006e0098035181e006c38c8185000a4bcc9238003162a172c0048ad5002648d40cf8c63153a00869118001124d006e01a8c0f000600940048013246a006c5708b1119ba29dc0368af71626373c61489af11b624447088a93248e273419c809514ae032c045401b806a303c0128009101a006c86e818515d62d0c5408a611602170404d8193065e004c91a8ea7085e24a430b88db02bd006e8958015006a303c0128009002648d48988001124e00141ec88011bea007491140158046002602180030012216c0168ae10bb600a440e9321151d00260078009002a05bc92340098012060400a85db16d2072c00d9194801300cc2ed80090042440c87681fa801344c41508031001229b2018c013246a010c8988005006600e40a540218bde00cc0109247198203f42ac85db008620cc0098c790592318c19c8c830dc201443fb848d006220c2019c02100363ab415080330042006c0099235008600141ec838b100629e40d08b24806700842ed831917f100862ed804310660014009801500421aac073832f248e105c16482eb066e02f48b2827502aa1632010c021002648d402180050d560a841c583d901ce06848224015802a010a010c5db00860bcc0148021200900c62e7855918f2320c0f386c70c3a0ce41648c631a86380438e80cf01a2090c0e086bd03fe16e2017c5cb0ab2161c80f802f023100b602188630009003e007804280570efc6078f49000601e458a400d806a003200bc5cb0ab2005c2c4847d087a01ca00cc5070081005e2e5910e802b00a48954013a48e0b440258013105e156c0338005002a28647608135077a2a8c6128b72802b004c05c82d1105e012c2ad87f7005600b400b833f068a0ce400a828d02c5005600b8339002602e4607802d00560d1419f801505a220bc025855b0fee001403383d107ea2a8c018812f1d5e3c3c2508fc3036a00cc2c380191f22205440b845108fa1b9c02884fd0d4e0aec4de865c8067156c30b863d014a41344d9858912da169403f40318172303c2d78005024e3d9c30b86351f8602944d792c71006386454a8af90e2a3d0a016c013009620bc0158017028a071a015c01723620d1419f8339002602e4168882f0096156c3fb85df045a0134058802b0d963b8438f8135051a059c1fa81268057004c05c8c0f002e0cfc0258339068a20bc2ef822d009a00ac8698f0f05a2156c3fb81b30c2e0054002894301ce20045758b4f04ae2a72015c01706720d1402585df0026156c417822d009a02c416886d10fed005e00a801301720b44417804b0ab61fdc00b89cb0bbe207c116872500a21e5c2ea81f907d6016c8c7806a802f00541688013105e012c2ad87f71982172c6098c1114ce407c2c48a05230a005c015844920ce14940b482311d2a1f74869402b8096004c03390f3235e0fd463d40178d9605040b54015809646b41a1801307d21c8439382308027012c992804b002600540198c0e802700546078043002e00ac009804b006a1cbc25880831052012c168847b00621b442218a331981004e414804b05a211ec09c809f006200d48d685df03da004c026802d0da202c40d38cc0805b0ecc4148787048a09ec09982c480570054607804b006200ac01689cb0bbe1c7c0ce402b802a303c02580171052027c0218cc1033e05aa00bc015181e20a402582d10056005c5d2402b80960054607802b006700dc660402b8056012c1688015181e01dc04e809f00620014019818515d62d3c0228a80806700cc7a881f1009a061a022cc0f006a2d741848c3516b500ce367807c80570054607804b05a206ec8d180178ab2330200ac04b00560cfc1f5805b139e020401989cb002e06dc0228cc10b96038c5198479231e0de400a814f02a635c2022cfc11981005e015833f009600cc4e584cf002e273c02d804500b201243f687eb010220cc100806900ca018c2f18fc101a61254238838f089e13e45034063800a2dcc2e5810d146501669928df080930cfc4e7805b07d6012c168804908f61b2497b816c809306dc0dc838324260ea400a404580960b4441681170d8e11ec126807a806700ac02582410056020419f89cf002e440c002804b0ad616ac08391a92256186c6608c130e0200cc2d78309014a0a848228063135620044d789b1135214144bb898b137614cc29c8cd313ca2d6c6a88983119a118c3e3865d1dee1d8c830828103560112019c55905a220b450c86dd01c100ae0028b7300960b4400b802b1066001401981072352225c7148059105a28642ac85cb1caa109c36e830b188a1cbc24883c500920fdc34440599982172c02c40338056005c002910300960c0401980eb1982172c4a1866700b300144008b4f00b22d6a031cc191b850166881861b10660c2c0028ef11abe26cc4b680e710022bac53081930d36170458081f90672) (q (ReplayFast.packedGroup 5 0x1c048d4922f0036001400980ed137600745cd89b11d96440c06f81c90cc2197200ec0090696304c380801b06e600fc2ef8c410db21b5c0e184512292338c77784ff082a12f42b28c2a802b006c004911d0bbe0054004801f002d006e004835301fd005e8958c0f000a00240099235054237d440080e7067e2d3c76e80ae802b002400285df0ff237d2006c5cb0ab200241a58283017e304c1e78087105634ca005c1bf00090026923800d0016004c91a8cc10012000c6078015002e174c12a800503120a844008a9d15d62d3c54092f3070e0c9c1568ee4802f33044068017006200a200bc0090006303c66080cd068600340154009830a2c540c28cc1001a0024009800500464bcc00d84b1033e0d1400b80390e5d006e0058a9d001a00240099235244624a449389110002303c01b803f00520b1c562401799820024258801d09663452006c00d002e00149238b73068600e200bc009004600140068035181e002c0099235002e200492392f3153a12c40104017800a1c9400d8b72801b00d4003400b808a002c006834f1982009c00b802b8072012a013ccc1001a00d40d68006802f00341a7800b007a1c848168194801b002c002880100522dca005c00b004e005c19c89cb00da0034024402780161c7c1a78b6921b601740f2806d1246012200bc00b004e00d403a806d002d009e01f800b0056015c013402b80120284013400ba48e002c0c28b5b14c22d3c4f28aeb007600240099235067200ac5b4900b07f201b458a885b037a440c02486191a0e00d44b2830916ba1d5c089402b86722d3c004802b181e000c0fc8b1480572a040058b5b15d600ec004803501e60c245ae8d491a7a00b2005c00b248d005e60780410006087a005c013246a005c0369103008a00ec004800b101e00ac01a8c0f1e92000c66e8ae114ae0e2c0c98d1f0cce0012015c00b002e00ac025c06d220600ec0028059009500ae00582c90672005c036804500121b1c924844b012a10cc0158091180244e404940598c3236a2025c03b00da440c00286670012008c34c8da880173304022801700da0ce402488250592004c1fc8ca3012a1f4c071800b13ad01260048013246a303c7a4800319ba2b841c58c29136a22bc02483f91a121c9421f40498012000c66e8013246a2b8461489b312da00ec52b8193244a06d434d401799821564923801700922da400483390fa620940fc40498bbe1c7c5ce4017808a012401a8825198200dc2ac809114421cbc3e9801718264a8405b4049998201242e58d6a8093002444b9321198200e400d40459982004c002800909de37d2020cc0f00060024009923507a6) (ReplayFast.packedGroup 4 0x10e40da400f8e4201ba003c0090002000c2e88cc08007000c004820b000d000e000800f001202a40018c0f1242011c923400180020044660806d00122234710800b093a172c0518c111caa4a646f38161005d00460008013003620ac660801501be005c00885fd1b71005e00d801d19820004009800500da005406f85b30b960024198800b093a005c6fa806101b63e1a00ec00100da002c24e8009039a3c7c2ed89d480373304000806d0016127400485cb002a08c40438de706aa28ca00ac001000a00240368c13067e37d2000c0151b4e203404d8b7300361a3c881800b093a002400992350b9600143339247067e1fe45ec92991826303c42d861b030a2a745ae80010a76259c72c869d14c2060c06d8d151c9e0454292802504320fc406b8688803720340198015001200140c2804f16290056001804300aa440c30c80090006303c441804300160014333801510ce02ac7308b72802b000c077400b8016005466080051bea174c00487f9000d00560c0800b000a46544008015248e006c00485df00be447421c80a1235248bc00289e516ba2d3c540801f002648d41f380090bbe017c60787670696304c38080ed003a262c5cd89b102f63be4758811d0f5e01c200fc009223a2d742ef801500be303c21c80a1169e1d9c923834b1826))) (q (ReplayFast.packedGroup 3 0x126c5ad8015002638940878a61003239644b38c191d9649145a7800f079e1bec0ef808e802b002400080030b96017c1a58c130ab2001c21c800b093a014402683b7027e410c08c811122421cba009c1850012000400185cb00be303c0038b5d08722d0c00580050696304c380849b16b6156424e8013002a04ec2c185030e5e3bcc250815d01ba1b948a640158012000400185cb00be303c21c81851686186c0038b5d0696304442d85590022002c8218d7114c202fc72c805312ce11e460c8ecb169d0046001800900020d2c0098661002a004460980050cce037c881401580060004004843900a9004600480010006) (q (ReplayFast.packedGroup 1 0x304c02f80050b6200343978061248d00160c2800716ba0024000800308722d0c2e5805f181e00141a58c130e02304442d85590022002c24e91030c36) (ReplayFast.packedGroup 0 0x48c40c28d93000e0024000800308720d2c005849d0b96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1866862 : (runProg 6 (evenMask 217) (s1866862,get4 s1866862 0) p1866862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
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
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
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
  intro h58 h59 h115 h122 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866862 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u59 (R u57 Z3010 57) 59),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z947 u115 115),Z3947,(R Z947 u115 115),(R Z947 u115 115)⟩,(R Z1586 u127 127),Z2306⟩,⟨⟨(R u1 Z373 1),Z3302,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1118 7),(R Z4042 u115 115),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1744,Z2419⟩,⟨⟨Z556,Z3517,Z556,Z556⟩,⟨Z1322,(R Z4107 u115 115),Z1322,Z1322⟩,(R u70 Z1947 70),Z2647⟩,⟨⟨(R u71 Z732 71),Z3803,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1479,Z2158,Z2785⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3103 u123 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z992,Z3972,Z992,Z992⟩,Z1623,Z2335⟩,⟨⟨Z428,Z3320,Z428,Z428⟩,⟨Z1168,Z4059,Z1168,Z1168⟩,Z1812,Z2461⟩,⟨⟨Z596,Z3608,Z596,Z596⟩,⟨Z1380,Z4123,Z1380,Z1380⟩,(R u71 Z1999 71),Z2688⟩,⟨⟨Z784,Z3863,Z784,Z784⟩,Z1499,(R Z2221 u123 123),Z2805⟩⟩,⟨⟨⟨Z189,Z3187,Z189,Z189⟩,⟨Z1035,(R Z4004 u115 115),Z1035,Z1035⟩,(R u65 Z1675 65),Z2362⟩,⟨⟨Z468,Z3382,Z468,Z468⟩,⟨Z1212,Z4075,Z1212,Z1212⟩,Z1850,Z2485⟩,⟨⟨(R u6 Z635 6),Z3661,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1409,Z4140,Z1409,Z1409⟩,Z2040,Z2736⟩,⟨⟨Z840,Z3903,Z840,Z840⟩,Z1525,Z2241,Z2859⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3267,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1076 6),(R Z4026 u115 115),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1710,Z2382⟩,⟨⟨Z516,Z3439,Z516,Z516⟩,⟨(R (R Z1291 u25 25) u58 58),Z4091,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R Z1900 u69 69),Z2568⟩,⟨⟨Z682,Z3749,Z682,Z682⟩,⟨(R (R Z1451 u25 25) u61 61),(R Z4156 u115 115),(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,(R u121 Z2102 121),Z2759⟩,⟨⟨Z882,Z3925,Z882,Z882⟩,Z1544,Z2264,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u59 (R u57 Z3014 57) 59),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z951,Z3955,Z951,Z951⟩,Z1610,Z2318⟩,⟨⟨(R u65 Z399 65),Z3306,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1139 71),(R Z4047 u127 127),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1751,(R Z2432 u127 127)⟩,⟨⟨Z565,Z3545,Z565,Z565⟩,⟨Z1360,Z4111,Z1360,Z1360⟩,Z1952,Z2653⟩,⟨⟨Z746,Z3826,Z746,Z746⟩,Z1483,(R Z2167 u122 122),Z2790⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 Z3138 121),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z998,(R Z3978 u127 127),Z998,Z998⟩,Z1628,Z2342⟩,⟨⟨Z437,Z3333,Z437,Z437⟩,⟨Z1176,Z4063,Z1176,Z1176⟩,Z1824,Z2466⟩,⟨⟨Z610,Z3616,Z610,Z610⟩,⟨Z1387,Z4127,Z1387,Z1387⟩,(R u71 Z2004 71),Z2693⟩,⟨⟨Z792,Z3873,Z792,Z792⟩,Z1510,Z2225,Z2811⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3199,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1043,(R Z4014 u127 127),Z1043,Z1043⟩,(R u65 Z1682 65),Z2367⟩,⟨⟨Z473,Z3401,Z473,Z473⟩,⟨(R u121 Z1246 121),Z4079,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1869,(R u121 Z2522 121)⟩,⟨⟨(R u6 Z651 6),Z3690,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1413,Z4144,Z1413,Z1413⟩,Z2049,Z2747⟩,⟨⟨Z854,Z3907,Z854,Z854⟩,Z1530,Z2251,Z2883⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3273,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1089 70),Z4030,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1721,Z2386⟩,⟨⟨Z525,Z3454,Z525,Z525⟩,⟨(R Z1295 u58 58),Z4095,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1912 6),Z2574⟩,⟨⟨(R u7 Z695 7),Z3760,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1457,Z4160,Z1457,Z1457⟩,(R u121 Z2109 121),Z2765⟩,⟨⟨Z892,Z3929,Z892,Z892⟩,Z1559,Z2269,Z2911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3095,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z976,Z3961,Z976,Z976⟩,Z1615,Z2326⟩,⟨⟨(R u65 Z408 65),Z3310,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1148 71),Z4051,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1777,Z2444⟩,⟨⟨Z575,Z3566,Z575,Z575⟩,⟨(R Z1371 u123 123),Z4115,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u7 Z1971 7),Z2660⟩,⟨⟨Z755,Z3830,Z755,Z755⟩,Z1488,Z2200,Z2794⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3155 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1004,Z3984,Z1004,Z1004⟩,Z1637,Z2351⟩,⟨⟨Z451,Z3341,Z451,Z451⟩,⟨Z1190,Z4067,Z1190,Z1190⟩,Z1833,Z2473⟩,⟨⟨Z618,Z3632,Z618,Z618⟩,⟨Z1394,(R Z4131 u127 127),Z1394,Z1394⟩,Z2017,(R Z2698 u115 115)⟩,⟨⟨(R u65 Z824 65),Z3877,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1514,Z2229,Z2815⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3206 u122 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1053 u69 69),Z4018,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1693,Z2372⟩,⟨⟨Z500,Z3417,Z500,Z500⟩,⟨(R u121 Z1255 121),Z4083,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1880,(R Z2537 u115 115)⟩,⟨⟨(R u70 Z667 70),Z3710,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1417,Z4148,Z1417,Z1417⟩,Z2060,Z2751⟩,⟨⟨Z863,Z3914,Z863,Z863⟩,Z1534,Z2256,Z2894⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3277,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1097 70),Z4034,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1727,Z2395⟩,⟨⟨Z535,Z3477,Z535,Z535⟩,⟨Z1307,Z4099,Z1307,Z1307⟩,(R u6 Z1923 6),Z2583⟩,⟨⟨(R u71 Z717 71),Z3764,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1465,(R Z4164 u127 127),Z1465,Z1465⟩,(R (R Z2141 u41 41) u58 58),Z2770⟩,⟨⟨Z897,Z3934,Z897,Z897⟩,Z1565,Z2280,(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3099 u122 122) u123 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z987,(R Z3968 u115 115),Z987,Z987⟩,Z1619,Z2330⟩,⟨⟨Z417,(R Z3315 u127 127),Z417,Z417⟩,⟨(R u71 Z1155 71),Z4055,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1797 u115 115),Z2457⟩,⟨⟨Z580,Z3589,Z580,Z580⟩,⟨Z1375,Z4119,Z1375,Z1375⟩,(R u71 Z1991 71),Z2684⟩,⟨⟨Z775,Z3859,Z775,Z775⟩,Z1493,Z2214,Z2801⟩⟩,⟨⟨⟨Z141,(R (R Z3180 u58 58) u61 61),Z141,Z141⟩,⟨(R Z1025 u5 5),Z3997,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1647 1),Z2358⟩,⟨⟨Z459,Z3375,Z459,Z459⟩,⟨Z1200,(R Z4071 u115 115),Z1200,Z1200⟩,Z1839,Z2479⟩,⟨⟨(R Z628 u69 69),Z3654,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1405,Z4135,Z1405,Z1405⟩,Z2025,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u65 Z832 65),Z3881,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1519,Z2235,(R (R Z2853 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3235 u61 61),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1067 6),Z4022,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1701,Z2378⟩,⟨⟨Z507,Z3433,Z507,Z507⟩,⟨(R u121 Z1261 121),Z4087,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1889,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R u70 Z674 70),Z3733,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1422,(R Z4152 u127 127),Z1422,Z1422⟩,(R u121 Z2093 121),Z2755⟩,⟨⟨Z875,Z3920,Z875,Z875⟩,Z1538,Z2260,Z2899⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3281,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1103 70),Z4038,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1736,Z2410⟩,⟨⟨Z552,Z3510,Z552,Z552⟩,⟨(R Z1318 u122 122),Z4103,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1940 70),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z726 71),Z3780,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1475,Z2150,Z2781⟩,⟨⟨Z925,Z3939,Z925,Z925⟩,(R Z1582 u127 127),(R (R Z2301 u41 41) u61 61),(R u59 (R u57 Z3000 57) 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u59 (R u57 Z3011 57) 59),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z948 u115 115),Z3948,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1587,Z2315⟩,⟨⟨(R u1 Z379 1),Z3303,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1120 7),Z4043,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1745,Z2421⟩,⟨⟨Z557,Z3519,Z557,Z557⟩,⟨Z1351,Z4108,Z1351,Z1351⟩,(R u70 Z1949 70),Z2648⟩,⟨⟨Z739,Z3806,Z739,Z739⟩,Z1480,Z2161,Z2786⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3104 u122 122),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z993,Z3974,Z993,Z993⟩,Z1624,Z2336⟩,⟨⟨Z431,Z3321,Z431,Z431⟩,⟨Z1170,Z4060,Z1170,Z1170⟩,Z1818,Z2462⟩,⟨⟨Z599,Z3613,Z599,Z599⟩,⟨Z1381,Z4124,Z1381,Z1381⟩,(R u71 Z2000 71),Z2689⟩,⟨⟨Z786,Z3864,Z786,Z786⟩,Z1500,(R Z2222 u123 123),Z2806⟩⟩,⟨⟨⟨Z190,Z3192,Z190,Z190⟩,⟨Z1037,Z4005,Z1037,Z1037⟩,(R u65 Z1676 65),Z2363⟩,⟨⟨Z469,Z3384,Z469,Z469⟩,⟨Z1213,(R Z4076 u127 127),Z1213,Z1213⟩,Z1851,Z2486⟩,⟨⟨(R u6 Z641 6),Z3663,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1410,(R Z4141 u115 115),Z1410,Z1410⟩,Z2042,Z2738⟩,⟨⟨Z845,Z3904,Z845,Z845⟩,Z1526,Z2242,Z2862⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3268,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1077 6),Z4027,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1715,Z2383⟩,⟨⟨Z519,Z3441,Z519,Z519⟩,⟨(R (R Z1292 u25 25) u58 58),Z4092,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R Z1901 u69 69),Z2570⟩,⟨⟨Z686,Z3756,Z686,Z686⟩,⟨(R Z1452 u61 61),(R (R Z4157 u115 115) u127 127),(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u121 Z2104 121),Z2760⟩,⟨⟨Z884,Z3926,Z884,Z884⟩,Z1547,Z2265,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u59 (R u57 Z3015 57) 59),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z961,Z3956,Z961,Z961⟩,Z1611,Z2323⟩,⟨⟨(R u65 Z402 65),Z3307,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1142 71),Z4048,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1752,(R Z2433 u127 127)⟩,⟨⟨Z566,Z3546,Z566,Z566⟩,⟨Z1362,(R Z4112 u127 127),Z1362,Z1362⟩,Z1958,Z2654⟩,⟨⟨Z749,Z3827,Z749,Z749⟩,Z1485,(R Z2168 u122 122),Z2791⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z3148 121),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1001,Z3979,Z1001,Z1001⟩,Z1634,Z2343⟩,⟨⟨Z440,Z3335,Z440,Z440⟩,⟨Z1178,Z4064,Z1178,Z1178⟩,Z1825,Z2467⟩,⟨⟨Z612,Z3617,Z612,Z612⟩,⟨Z1389,Z4128,Z1389,Z1389⟩,Z2005,(R Z2694 u115 115)⟩,⟨⟨(R u1 Z798 1),Z3874,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1511,Z2226,Z2812⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3200,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1045,Z4015,Z1045,Z1045⟩,(R u65 Z1684 65),Z2368⟩,⟨⟨Z474,Z3408,Z474,Z474⟩,⟨(R u121 Z1249 121),Z4080,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1874 u5 5),(R u121 Z2523 121)⟩,⟨⟨Z656,Z3696,Z656,Z656⟩,⟨Z1414,Z4145,Z1414,Z1414⟩,Z2051,Z2748⟩,⟨⟨Z856,Z3908,Z856,Z856⟩,Z1531,Z2252,Z2884⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3274,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1091 70),(R Z4031 u127 127),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1722,Z2388⟩,⟨⟨Z526,Z3456,Z526,Z526⟩,⟨Z1297,(R Z4096 u115 115),Z1297,Z1297⟩,(R u6 Z1914 6),Z2577⟩,⟨⟨(R u7 Z704 7),Z3761,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1459,(R Z4161 u127 127),Z1459,Z1459⟩,Z2117,Z2766⟩,⟨⟨Z894,Z3930,Z894,Z894⟩,Z1561,Z2271,(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3096,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z977,Z3964,Z977,Z977⟩,Z1616,Z2327⟩,⟨⟨(R u65 Z409 65),(R Z3312 u127 127),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1150 71),Z4052,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1783,Z2445⟩,⟨⟨Z577,Z3568,Z577,Z577⟩,⟨(R Z1372 u123 123),Z4116,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u7 Z1976 7),Z2661⟩,⟨⟨Z758,Z3831,Z758,Z758⟩,Z1490,Z2203,Z2796⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3158,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1013,Z3986,Z1013,Z1013⟩,Z1638,Z2354⟩,⟨⟨Z453,Z3353,Z453,Z453⟩,⟨Z1191,Z4068,Z1191,Z1191⟩,Z1835,Z2474⟩,⟨⟨Z622,Z3635,Z622,Z622⟩,⟨Z1402,Z4132,Z1402,Z1402⟩,Z2019,Z2699⟩,⟨⟨(R u65 Z826 65),Z3878,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1516,Z2230,Z2817⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3207 u122 122),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1054 u69 69),Z4019,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1695,Z2374⟩,⟨⟨Z503,Z3424,Z503,Z503⟩,⟨(R u121 Z1257 121),(R Z4084 u115 115),(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1881,Z2541⟩,⟨⟨(R u70 Z668 70),Z3712,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1419,Z4149,Z1419,Z1419⟩,Z2061,Z2752⟩,⟨⟨Z868,Z3915,Z868,Z868⟩,Z1535,Z2257,Z2896⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3278,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1099 70),Z4035,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1730,Z2396⟩,⟨⟨Z544,Z3491,Z544,Z544⟩,⟨Z1309,Z4100,Z1309,Z1309⟩,(R u6 Z1925 6),Z2586⟩,⟨⟨(R u71 Z720 71),Z3775,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1466,Z4165,Z1466,Z1466⟩,(R (R Z2142 u41 41) u58 58),Z2771⟩,⟨⟨Z898,Z3936,Z898,Z898⟩,Z1566,(R (R Z2297 u41 41) u61 61),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3100 u122 122) u123 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z988,Z3969,Z988,Z988⟩,Z1620,Z2332⟩,⟨⟨Z421,Z3317,Z421,Z421⟩,⟨(R u71 Z1156 71),Z4056,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1798 u115 115),Z2458⟩,⟨⟨Z583,Z3591,Z583,Z583⟩,⟨Z1376,Z4120,Z1376,Z1376⟩,(R u71 Z1993 71),Z2685⟩,⟨⟨Z777,Z3860,Z777,Z777⟩,Z1494,(R Z2217 u123 123),Z2802⟩⟩,⟨⟨⟨Z161,(R (R Z3181 u58 58) u61 61),Z161,Z161⟩,⟨(R Z1027 u5 5),Z3999,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1653 1),Z2359⟩,⟨⟨Z460,Z3376,Z460,Z460⟩,⟨Z1204,Z4072,Z1204,Z1204⟩,Z1841,Z2482⟩,⟨⟨(R Z630 u69 69),Z3656,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1406,Z4136,Z1406,Z1406⟩,Z2028,Z2730⟩,⟨⟨(R u65 Z834 65),Z3882,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1520,Z2236,(R (R Z2854 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3264,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1069 6),Z4023,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1704,Z2379⟩,⟨⟨Z510,Z3434,Z510,Z510⟩,⟨Z1263,Z4088,Z1263,Z1263⟩,Z1890,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R u70 Z676 70),Z3735,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1428,(R Z4153 u115 115),Z1428,Z1428⟩,(R u121 Z2096 121),Z2756⟩,⟨⟨Z876,Z3921,Z876,Z876⟩,Z1539,Z2261,Z2902⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3283,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1105,Z4039,Z1105,Z1105⟩,Z1741,Z2412⟩,⟨⟨Z553,Z3512,Z553,Z553⟩,⟨(R Z1319 u122 122),Z4104,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1941 70),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z727 71),Z3782,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1476,Z2152,Z2782⟩,⟨⟨Z926,Z3943,Z926,Z926⟩,(R Z1583 u127 127),Z2303,(R u59 (R u57 Z3001 57) 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u59 (R u57 Z3012 57) 59),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z949 u115 115),Z3950,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1597,Z2316⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3304,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u7 Z1124 7),Z4044,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1746,(R Z2429 u127 127)⟩,⟨⟨Z559,Z3524,Z559,Z559⟩,⟨Z1354,Z4109,Z1354,Z1354⟩,(R u70 Z1950 70),Z2650⟩,⟨⟨Z742,Z3817,Z742,Z742⟩,Z1481,(R Z2164 u122 122),Z2787⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 Z3136 121),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z994,Z3976,Z994,Z994⟩,Z1625,Z2340⟩,⟨⟨Z433,Z3323,Z433,Z433⟩,⟨Z1172,Z4061,Z1172,Z1172⟩,Z1820,Z2464⟩,⟨⟨(R Z601 u5 5),Z3614,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1383,Z4125,Z1383,Z1383⟩,(R u71 Z2002 71),Z2690⟩,⟨⟨Z787,Z3866,Z787,Z787⟩,Z1508,Z2223,Z2807⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3193,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1039,Z4007,Z1039,Z1039⟩,(R u65 Z1679 65),Z2365⟩,⟨⟨Z471,Z3385,Z471,Z471⟩,⟨Z1214,Z4077,Z1214,Z1214⟩,Z1852,Z2487⟩,⟨⟨(R u6 Z642 6),Z3670,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1411,Z4142,Z1411,Z1411⟩,Z2043,Z2739⟩,⟨⟨Z847,Z3905,Z847,Z847⟩,Z1528,Z2243,Z2880⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3271,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1079,Z4028,Z1079,Z1079⟩,Z1716,Z2384⟩,⟨⟨Z521,Z3445,Z521,Z521⟩,⟨(R (R Z1293 u25 25) u58 58),Z4093,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1905,Z2571⟩,⟨⟨(R u7 Z691 7),Z3758,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4158,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,(R u121 Z2106 121),Z2762⟩,⟨⟨Z886,(R Z3927 u115 115),Z886,Z886⟩,Z1549,Z2266,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3052,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z973,Z3958,Z973,Z973⟩,Z1612,Z2324⟩,⟨⟨(R u65 Z403 65),Z3308,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1144 71),Z4049,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1754,(R Z2434 u127 127)⟩,⟨⟨Z567,Z3563,Z567,Z567⟩,⟨Z1365,Z4113,Z1365,Z1365⟩,(R u7 Z1962 7),Z2657⟩,⟨⟨Z751,Z3828,Z751,Z751⟩,Z1486,(R Z2169 u122 122),Z2792⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z3149 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1002,Z3980,Z1002,Z1002⟩,Z1635,Z2345⟩,⟨⟨Z443,Z3337,Z443,Z443⟩,⟨Z1181,Z4065,Z1181,Z1181⟩,Z1828,Z2471⟩,⟨⟨Z613,Z3619,Z613,Z613⟩,⟨Z1391,Z4129,Z1391,Z1391⟩,Z2011,(R Z2695 u115 115)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3875,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1512,Z2227,Z2813⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3204,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1048,Z4016,Z1048,Z1048⟩,(R u65 Z1685 65),Z2369⟩,⟨⟨Z478,Z3410,Z478,Z478⟩,⟨(R u121 Z1251 121),Z4081,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1875 u5 5),(R u121 Z2531 121)⟩,⟨⟨(R u70 Z661 70),Z3707,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1415,(R Z4146 u127 127),Z1415,Z1415⟩,Z2054,Z2749⟩,⟨⟨Z858,Z3910,Z858,Z858⟩,Z1532,Z2253,Z2885⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3275,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1093 70),Z4032,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1724,Z2392⟩,⟨⟨Z527,Z3462,Z527,Z527⟩,⟨Z1298,Z4097,Z1298,Z1298⟩,(R u6 Z1918 6),Z2579⟩,⟨⟨Z709,Z3762,Z709,Z709⟩,⟨Z1460,Z4162,Z1460,Z1460⟩,(R (R Z2138 u41 41) u58 58),Z2767⟩,⟨⟨Z895,Z3931,Z895,Z895⟩,Z1562,Z2275,(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3097,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z981,Z3966,Z981,Z981⟩,Z1617,Z2328⟩,⟨⟨(R u65 Z411 65),(R Z3313 u127 127),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1152 71),Z4053,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1795 u115 115),Z2450⟩,⟨⟨Z578,Z3569,Z578,Z578⟩,⟨(R Z1373 u123 123),(R Z4117 u115 115),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1978 7),Z2663⟩,⟨⟨Z761,Z3832,Z761,Z761⟩,Z1491,Z2205,Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3178,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1019,Z3991,Z1019,Z1019⟩,Z1639,Z2356⟩,⟨⟨Z454,Z3372,Z454,Z454⟩,⟨Z1194,Z4069,Z1194,Z1194⟩,Z1836,Z2475⟩,⟨⟨Z625,Z3641,Z625,Z625⟩,⟨Z1403,Z4133,Z1403,Z1403⟩,Z2022,Z2700⟩,⟨⟨(R u65 Z828 65),Z3879,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1517,Z2232,Z2835⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3209 u122 122),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1060 6),Z4020,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1696,Z2376⟩,⟨⟨Z504,Z3427,Z504,Z504⟩,⟨(R u121 Z1258 121),Z4085,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1883,Z2560⟩,⟨⟨(R u70 Z670 70),Z3713,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1420,Z4150,Z1420,Z1420⟩,Z2062,Z2753⟩,⟨⟨Z872,Z3916,Z872,Z872⟩,Z1536,Z2258,Z2897⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3279,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1100 70),Z4036,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1731,Z2398⟩,⟨⟨Z550,Z3495,Z550,Z550⟩,⟨Z1312,(R Z4101 u127 127),Z1312,Z1312⟩,(R u70 Z1935 70),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z721 71),Z3776,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1468,(R Z4166 u127 127),Z1468,Z1468⟩,(R Z2143 u58 58),Z2776⟩,⟨⟨Z902,(R Z3937 u127 127),Z902,Z902⟩,Z1571,(R (R Z2299 u41 41) u61 61),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3101 u122 122) u123 123),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z990,Z3970,Z990,Z990⟩,Z1621,Z2333⟩,⟨⟨Z424,Z3318,Z424,Z424⟩,⟨Z1158,(R Z4057 u115 115),Z1158,Z1158⟩,Z1799,Z2459⟩,⟨⟨Z584,Z3593,Z584,Z584⟩,⟨Z1377,Z4121,Z1377,Z1377⟩,(R u71 Z1994 71),Z2686⟩,⟨⟨Z778,Z3861,Z778,Z778⟩,Z1496,(R Z2219 u123 123),Z2803⟩⟩,⟨⟨⟨Z162,(R (R Z3183 u58 58) u61 61),Z162,Z162⟩,⟨Z1032,Z4000,Z1032,Z1032⟩,(R u65 Z1670 65),Z2360⟩,⟨⟨Z463,Z3378,Z463,Z463⟩,⟨Z1207,Z4073,Z1207,Z1207⟩,Z1847,Z2483⟩,⟨⟨(R Z631 u69 69),Z3658,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1407,Z4138,Z1407,Z1407⟩,Z2033,Z2733⟩,⟨⟨(R u65 Z835 65),Z3883,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1522,Z2237,(R (R Z2857 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3265,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1073 6),Z4024,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1705,Z2380⟩,⟨⟨Z512,Z3436,Z512,Z512⟩,⟨Z1269,(R Z4089 u127 127),Z1269,Z1269⟩,Z1892,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u70 Z677 70),Z3737,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1431,(R Z4154 u115 115),Z1431,Z1431⟩,(R u121 Z2098 121),Z2757⟩,⟨⟨Z878,Z3923,Z878,Z878⟩,Z1541,Z2262,Z2903⟩⟩,⟨⟨⟨Z368,Z3284,Z368,Z368⟩,⟨Z1110,Z4040,Z1110,Z1110⟩,Z1742,Z2413⟩,⟨⟨Z554,Z3514,Z554,Z554⟩,⟨(R Z1320 u122 122),Z4105,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1944 70),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z729 71),Z3783,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1477,Z2154,Z2783⟩,⟨⟨Z929,Z3944,Z929,Z929⟩,(R Z1584 u127 127),Z2304,(R u59 (R u57 Z3002 57) 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u59 (R u57 Z3013 57) 59),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z950 u115 115),Z3954,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1609,Z2317⟩,⟨⟨(R u65 Z396 65),Z3305,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1127 7),Z4046,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1749,(R Z2431 u127 127)⟩,⟨⟨Z561,Z3531,Z561,Z561⟩,⟨Z1356,Z4110,Z1356,Z1356⟩,(R u70 Z1951 70),Z2651⟩,⟨⟨Z745,Z3823,Z745,Z745⟩,Z1482,(R Z2166 u122 122),Z2788⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z3137 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z995,(R Z3977 u127 127),Z995,Z995⟩,Z1627,Z2341⟩,⟨⟨Z434,Z3327,Z434,Z434⟩,⟨Z1174,(R Z4062 u127 127),Z1174,Z1174⟩,Z1823,Z2465⟩,⟨⟨(R Z602 u5 5),Z3615,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1386,(R Z4126 u115 115),Z1386,Z1386⟩,(R u71 Z2003 71),Z2691⟩,⟨⟨Z789,Z3868,Z789,Z789⟩,Z1509,Z2224,Z2808⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3198,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1041,(R Z4013 u127 127),Z1041,Z1041⟩,(R u65 Z1681 65),Z2366⟩,⟨⟨Z472,Z3386,Z472,Z472⟩,⟨Z1215,Z4078,Z1215,Z1215⟩,Z1860,(R u121 Z2519 121)⟩,⟨⟨(R u6 Z647 6),Z3689,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1412,Z4143,Z1412,Z1412⟩,Z2045,Z2745⟩,⟨⟨Z849,Z3906,Z849,Z849⟩,Z1529,Z2250,Z2881⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3272,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1086 70),Z4029,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1718,Z2385⟩,⟨⟨Z522,Z3446,Z522,Z522⟩,⟨(R (R Z1294 u25 25) u58 58),Z4094,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u6 Z1909 6),Z2573⟩,⟨⟨(R u7 Z694 7),Z3759,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1456,Z4159,Z1456,Z1456⟩,(R u121 Z2107 121),Z2764⟩,⟨⟨Z889,(R Z3928 u115 115),Z889,Z889⟩,Z1550,Z2268,Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3078 u58 58),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z975,Z3960,Z975,Z975⟩,Z1613,Z2325⟩,⟨⟨(R u65 Z405 65),Z3309,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1146 71),Z4050,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1774,Z2435⟩,⟨⟨Z568,Z3564,Z568,Z568⟩,⟨(R Z1370 u123 123),Z4114,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u7 Z1968 7),Z2659⟩,⟨⟨Z752,Z3829,Z752,Z752⟩,Z1487,Z2170,Z2793⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z3150 121),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1003,Z3983,Z1003,Z1003⟩,Z1636,Z2346⟩,⟨⟨Z450,Z3339,Z450,Z450⟩,⟨Z1184,Z4066,Z1184,Z1184⟩,Z1829,Z2472⟩,⟨⟨Z616,Z3620,Z616,Z616⟩,⟨Z1392,Z4130,Z1392,Z1392⟩,Z2016,(R Z2696 u115 115)⟩,⟨⟨(R u65 Z821 65),Z3876,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1513,Z2228,Z2814⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3205 u122 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1051 u69 69),Z4017,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1687,Z2371⟩,⟨⟨Z481,Z3415,Z481,Z481⟩,⟨(R u121 Z1252 121),Z4082,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1879,(R u121 Z2532 121)⟩,⟨⟨(R u70 Z664 70),Z3708,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1416,(R Z4147 u115 115),Z1416,Z1416⟩,Z2059,Z2750⟩,⟨⟨Z860,Z3913,Z860,Z860⟩,Z1533,Z2255,Z2892⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3276,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1095 70),Z4033,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1725,Z2394⟩,⟨⟨Z532,Z3472,Z532,Z532⟩,⟨Z1301,Z4098,Z1301,Z1301⟩,(R u6 Z1920 6),Z2580⟩,⟨⟨(R u71 Z714 71),Z3763,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1462,Z4163,Z1462,Z1462⟩,(R (R Z2140 u41 41) u58 58),Z2768⟩,⟨⟨Z896,Z3932,Z896,Z896⟩,Z1563,Z2276,(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3098,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,(R Z3967 u115 115),Z986,Z986⟩,Z1618,Z2329⟩,⟨⟨(R u65 Z412 65),(R Z3314 u127 127),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1153 71),Z4054,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1796 u115 115),Z2456⟩,⟨⟨Z579,Z3570,Z579,Z579⟩,⟨(R Z1374 u123 123),Z4118,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u71 Z1988 71),Z2666⟩,⟨⟨Z772,Z3854,Z772,Z772⟩,Z1492,Z2209,Z2800⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3179 u58 58) u61 61),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1022,Z3993,Z1022,Z1022⟩,(R u1 Z1644 1),Z2357⟩,⟨⟨Z457,Z3373,Z457,Z457⟩,⟨Z1198,Z4070,Z1198,Z1198⟩,Z1837,Z2477⟩,⟨⟨(R Z627 u69 69),Z3653,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1404,(R Z4134 u115 115),Z1404,Z1404⟩,Z2023,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u65 Z830 65),Z3880,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1518,Z2234,Z2836⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3210 u122 122),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1063 6),Z4021,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1698,Z2377⟩,⟨⟨Z506,Z3432,Z506,Z506⟩,⟨(R u121 Z1260 121),Z4086,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1886,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R u70 Z673 70),Z3715,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1421,Z4151,Z1421,Z1421⟩,Z2063,Z2754⟩,⟨⟨Z873,Z3918,Z873,Z873⟩,Z1537,Z2259,Z2898⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3280,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1102 70),Z4037,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1733,Z2409⟩,⟨⟨Z551,Z3509,Z551,Z551⟩,⟨(R Z1317 u122 122),Z4102,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1938 70),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z723 71),Z3778,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1471,(R Z4167 u127 127),Z1471,Z1471⟩,Z2145,Z2780⟩,⟨⟨Z907,(R Z3938 u127 127),Z907,Z907⟩,Z1572,(R Z2300 u61 61),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3102 u122 122) u123 123),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z991,Z3971,Z991,Z991⟩,Z1622,Z2334⟩,⟨⟨Z425,Z3319,Z425,Z425⟩,⟨Z1163,Z4058,Z1163,Z1163⟩,Z1810,Z2460⟩,⟨⟨Z590,Z3596,Z590,Z590⟩,⟨Z1378,(R Z4122 u127 127),Z1378,Z1378⟩,(R u71 Z1997 71),Z2687⟩,⟨⟨Z781,Z3862,Z781,Z781⟩,Z1497,(R Z2220 u123 123),Z2804⟩⟩,⟨⟨⟨Z188,Z3186,Z188,Z188⟩,⟨Z1034,(R Z4003 u115 115),Z1034,Z1034⟩,(R u65 Z1673 65),Z2361⟩,⟨⟨Z466,Z3380,Z466,Z466⟩,⟨Z1210,Z4074,Z1210,Z1210⟩,Z1849,Z2484⟩,⟨⟨Z633,Z3660,Z633,Z633⟩,⟨Z1408,(R Z4139 u127 127),Z1408,Z1408⟩,Z2039,Z2734⟩,⟨⟨(R u65 Z837 65),Z3886,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1523,Z2238,(R (R Z2858 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3266,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1074 6),Z4025,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1707,Z2381⟩,⟨⟨Z513,Z3437,Z513,Z513⟩,⟨Z1286,Z4090,Z1286,Z1286⟩,Z1895,(R Z2567 u58 58)⟩,⟨⟨(R u70 Z679 70),Z3746,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R Z1450 u25 25) u61 61),(R Z4155 u115 115),(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,(R u121 Z2100 121),Z2758⟩,⟨⟨Z880,Z3924,Z880,Z880⟩,Z1543,Z2263,Z2904⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3301,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1113 7),Z4041,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1743,Z2415⟩,⟨⟨Z555,Z3515,Z555,Z555⟩,⟨(R Z1321 u122 122),Z4106,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1946 70),Z2613⟩,⟨⟨(R u71 Z730 71),Z3801,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1478,Z2156,Z2784⟩,⟨⟨Z935,Z3946,Z935,Z935⟩,(R Z1585 u127 127),Z2305,(R u59 (R u57 Z3003 57) 59)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1866862 ok1866862)
