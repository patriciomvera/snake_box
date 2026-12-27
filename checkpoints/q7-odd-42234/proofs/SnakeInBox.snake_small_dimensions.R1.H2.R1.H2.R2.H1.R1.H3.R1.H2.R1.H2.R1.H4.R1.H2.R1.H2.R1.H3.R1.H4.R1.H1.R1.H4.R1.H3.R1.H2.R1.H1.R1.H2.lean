import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s2193173 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 8523800663) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8560118009301034107016) (lf 17046683655) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 118210990497987) (lf 120960776274080)) (node (node (lf 3422740499) (lf 8389599297) (lf 3422740499) (lf 3422740499)) (node (lf 1482931) (lf 139650057355316) (lf 1482931) (lf 1482931)) (lf 16040730831) (lf 1044962122311188646)) (node (node (lf 119309428007063) (lf 3490121) (lf 119309428007063) (lf 119309428007063)) (node (lf 66524816023577) (lf 131956831289446) (lf 66524816023577) (lf 66524816023577)) (lf 103367511432038939215151126) (lf 68727060930667)) (node (node (lf 8338730055520019054755) (lf 3383707) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200686117047) (lf 122610245066955) (lf 111225344864161882050265136))) (node (node (node (lf 1122437) (lf 136905573990584) (lf 1122437) (lf 1122437)) (node (lf 11611234469) (lf 16107315312) (lf 11611234469) (lf 11611234469)) (lf 48933166948361) (lf 15772442819)) (node (node (lf 46732801187861) (lf 3383707) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363716797751741415444) (lf 119859653066816) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 1080978823360086160) (lf 62129454227497)) (node (node (lf 981871590655615122) (lf 3473751) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614280857) (lf 972895731106496662) (lf 139104396091621)) (node (node (lf 125905692598437) (lf 12885991488) (lf 125905692598437) (lf 125905692598437)) (lf 11806208975238511067168) (lf 12839492372788972978204) (lf 958547))) (node (node (node (lf 110512261243017) (lf 2089211) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819243183) (lf 126454038577176) (lf 12819243183) (lf 12819243183)) (lf 8560226109437932765320) (lf 130307497681093)) (node (node (lf 30238650343447) (lf 3178789) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407757334) (lf 138551887888456) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14430134467) (lf 136904835915945)) (node (node (lf 12819112095) (lf 3457383) (lf 12819112095) (lf 12819112095)) (lf 12013887643) (lf 136903762043093) (lf 61030076833839)) (node (node (lf 100616656707747) (lf 1105937) (lf 100616656707747) (lf 100616656707747)) (lf 13624729795) (lf 69825364418639) (lf 2056403))) (node (node (node (lf 1433735) (lf 69826438225983) (lf 1433735) (lf 1433735)) (node (lf 132503030849705) (lf 131952670539816) (lf 132503030849705) (lf 132503030849705)) (lf 5167996997) (lf 108203214782563847118798918)) (node (node (lf 6715326495144419672198) (lf 3359031) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772813337) (lf 138552827412566) (lf 31339772813337) (lf 31339772813337)) (lf 121510599237829) (lf 1925227)) (node (node (lf 10805813401) (lf 3252619) (lf 10805813401) (lf 10805813401)) (lf 16980025517) (lf 16711884953) (lf 140203773485231)) (node (node (lf 89464347826477860678582308) (lf 14362001415) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 125907571876035) (lf 140202699579599) (lf 7852433461)))) (node (node (node (node (lf 1204359) (lf 7986667575) (lf 1204359) (lf 1204359)) (node (lf 129204361732267) (lf 12080783412) (lf 129204361732267) (lf 129204361732267)) (lf 127008023060679) (lf 6778806339)) (node (node (lf 10403111059) (lf 3162371) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 117659958689846) (lf 12282388643) (lf 12282388643)) (lf 14966972615) (lf 62129454243941)) (node (node (lf 7969714099905612644488) (lf 3178833) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101717107974297) (lf 131957099724906) (lf 101717107974297) (lf 101717107974297)) (lf 122610110882003) (lf 68727060930661)) (node (node (lf 55528894275619) (lf 1089543) (lf 55528894275619) (lf 55528894275619)) (lf 12819292319) (lf 8191345281055680184474) (lf 132507192074449))) (node (node (node (lf 1105927) (lf 8523849851) (lf 1105927) (lf 1105927)) (node (lf 1450157) (lf 16912621692) (lf 1450157) (lf 1450157)) (lf 99135754527523827993837576) (lf 59930162520133)) (node (node (lf 117110136283283) (lf 3211535) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416622757) (lf 131954281152576) (lf 12416622757) (lf 12416622757)) (lf 5704933443) (lf 66528037642313)) (node (node (lf 1286299) (lf 3391835) (lf 1286299) (lf 1286299)) (lf 136901614182553) (lf 48934106603593) (lf 1135039063399416036)) (node (node (lf 8412490009117514285188) (lf 14630821978) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12953526433) (lf 139103053766869) (lf 974899))) (node (node (node (lf 9887797121271134814212) (lf 2072701) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 16040452267) (lf 138548666662936) (lf 16040452267) (lf 16040452267)) (lf 1663051) (lf 134705812644037)) (node (node (lf 47832447049751) (lf 3408169) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091735) (lf 125358553464916) (lf 105015777091735) (lf 105015777091735)) (lf 8043744303020015894674) (lf 132506789388457)) (node (node (lf 14966579355) (lf 3391851) (lf 14966579355) (lf 14966579355)) (lf 1581213) (lf 14564384921) (lf 140203907735787)) (node (node (lf 127005875314855) (lf 11274616839) (lf 127005875314855) (lf 127005875314855)) (lf 15235375299) (lf 17114587355) (lf 1728691))) (node (node (node (lf 1695919) (lf 140204511707358) (lf 1695919) (lf 1695919)) (node (lf 132504104607917) (lf 100067638165556) (lf 132504104607917) (lf 132504104607917)) (lf 7315628109) (lf 108203214782563847118569510)) (node (node (lf 7896026205551422750854) (lf 3506487) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 66524816023607) (lf 128657491050586) (lf 66524816023607) (lf 66524816023607)) (lf 134705007206597) (lf 131407546245323)) (node (node (lf 1335331) (lf 3449251) (lf 1335331) (lf 1335331)) (lf 35738356211759) (lf 52233044189259) (lf 9372026984762366017710)) (node (node (lf 101716168335525) (lf 15301640199) (lf 101716168335525) (lf 101716168335525)) (lf 1026930679425286276) (lf 14967087313) (lf 16712114357)))) (node (node (node (node (lf 1597587) (lf 8121147449) (lf 1597587) (lf 1597587)) (node (lf 11745452195) (lf 13422960712) (lf 11745452195) (lf 11745452195)) (lf 127008023109831) (lf 6913024035)) (node (node (lf 7748434236364146507923) (lf 3260675) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 128655075131446) (lf 1482805) (lf 1482805)) (lf 1712209) (lf 66528037642343)) (node (node (lf 7969822190145161560200) (lf 3391829) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 136902151184567) (lf 136355548954736) (lf 136902151184567) (lf 136902151184567)) (lf 122610110881943) (lf 68726792429645)) (node (node (lf 55528894341157) (lf 1187973) (lf 55528894341157) (lf 55528894341157)) (lf 140200551833775) (lf 9224371956382669815962) (lf 1085498367919587536))) (node (node (node (lf 581639) (lf 8523833435) (lf 581639) (lf 581639)) (node (lf 1941677) (lf 98966247473176) (lf 1941677) (lf 1941677)) (lf 128106595147973) (lf 107598678076773038304280644)) (node (node (lf 6641530511650192507012) (lf 3227927) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148056213) (lf 116561655005256) (lf 12148056213) (lf 12148056213)) (lf 5839151123) (lf 132506789404901)) (node (node (lf 14832378013) (lf 3391845) (lf 14832378013) (lf 14832378013)) (lf 1564851) (lf 48934106505241) (lf 1135039063399366828)) (node (node (lf 30239321546787) (lf 16107044869) (lf 30239321546787) (lf 30239321546787)) (lf 4765294659) (lf 14832803997) (lf 811059))) (node (node (node (lf 1417349) (lf 16980549869) (lf 1417349) (lf 1417349)) (node (lf 8781505959783715651750) (lf 105564391079976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12175256455500821782594) (lf 9003074085041039229092)) (node (node (lf 118207768879251) (lf 3195179) (lf 118207768879251) (lf 118207768879251)) (node (lf 855785096552530086) (lf 136353669906516) (lf 855785096552530086) (lf 855785096552530086)) (lf 102762974726248130400632900) (lf 136905372803273)) (node (node (lf 8191210140627843104918) (lf 3441009) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 2072757) (lf 14564368585) (lf 132507192058063)) (node (node (lf 127005875364007) (lf 12214255623) (lf 127005875364007) (lf 127005875364007)) (lf 55530236715075) (lf 14967038111) (lf 8121131109))) (node (node (node (lf 270353) (lf 1148555359906676926) (lf 270353) (lf 270353)) (node (lf 8855301943827497320592) (lf 117659824472116) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6376005711) (lf 131407277777095)) (node (node (lf 84628054252200188107210772) (lf 3522881) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35737953542185) (lf 139652607492186) (lf 35737953542185) (lf 35737953542185)) (lf 8117540287063797563540) (lf 9224444023324234498250)) (node (node (lf 3422871587) (lf 3219847) (lf 3422871587) (lf 3422871587)) (lf 69823216672799) (lf 104576584825608357357961242) (lf 9372022478413690945710)) (node (node (lf 128105521160357) (lf 15704342535) (lf 128105521160357) (lf 128105521160357)) (lf 1630279) (lf 14966988961) (lf 16443547861)))) (node (node (node (node (lf 73733) (lf 136905641107641) (lf 73733) (lf 73733)) (node (lf 1053937981860438178) (lf 15302008932) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8486466157489704943750) (lf 15369789603)) (node (node (lf 46732801122323) (lf 3449251) (lf 46732801122323) (lf 46732801122323)) (node (lf 11363716797751741530148) (lf 139650191573046) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 12396716465226540220432) (lf 66527500754985)) (node (node (lf 14698127515) (lf 3539285) (lf 14698127515) (lf 14698127515)) (node (lf 106115288703145) (lf 139654620758136) (lf 106115288703145) (lf 106115288703145)) (lf 118211661586583) (lf 132507057873069)) (node (node (lf 125905424130211) (lf 12080685108) (lf 125905424130211) (lf 125905424130211)) (lf 35738356162593) (lf 51133398294557) (lf 1085498367650955440))) (node (node (node (lf 1630343) (lf 16980599003) (lf 1630343) (lf 1630343)) (node (lf 3154468903) (lf 116558433779736) (lf 3154468903) (lf 3154468903)) (lf 128107668906181) (lf 107598678076771388835266596)) (node (node (lf 7822230220957885309060) (lf 3473689) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 30239992635415) (lf 126457259802696) (lf 30239992635415) (lf 30239992635415)) (lf 14698586323) (lf 136905372803303)) (node (node (lf 4228128799) (lf 3539301) (lf 4228128799) (lf 4228128799)) (lf 1466523) (lf 66526426865689) (lf 69826572574823)) (node (node (lf 56628540137507) (lf 16912523388) (lf 56628540137507) (lf 56628540137507)) (lf 13356277955) (lf 1826911) (lf 2007267))) (node (node (node (lf 1302673) (lf 2089087) (lf 1302673) (lf 1302673)) (node (lf 91882494649641645491191824) (lf 119858042454056) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 129207314768067) (lf 9003074085041038983332)) (node (node (lf 100615985488019) (lf 3424565) (lf 100615985488019) (lf 100615985488019)) (node (lf 855784546461073558) (lf 125358687682646) (lf 855784546461073558) (lf 855784546461073558)) (lf 102762974726246480931749908) (lf 9150666052579048063144)) (node (node (lf 10625612834976808796176) (lf 3424627) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 12953493661) (lf 119311307448473) (lf 140203773485287)) (node (node (lf 8486322024707362447494) (lf 13422362631) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 55531042054213) (lf 140202699612375) (lf 8389566549))) (node (node (node (lf 1319057) (lf 8523817073) (lf 1319057) (lf 1319057)) (node (lf 3557187603) (lf 128654940913716) (lf 3557187603) (lf 3557187603)) (lf 7449862223) (lf 127008828350631)) (node (node (lf 101715094462613) (lf 3375433) (lf 101715094462613) (lf 101715094462613)) (node (lf 66524279119913) (lf 136354743648356) (lf 66524279119913) (lf 66524279119913)) (lf 9003002018649834291348) (lf 9224435015574619766954)) (node (node (lf 12013838499) (lf 3441021) (lf 12013838499) (lf 12013838499)) (lf 12953575583) (lf 122610379350171) (lf 7584211025)) (node (node (lf 8560118009301034123428) (lf 16643981319) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630151028807) (lf 999920078052524192) (lf 8121147495))))) (node (node (node (node (node (lf 1204357) (lf 8523800631) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 17046757502) (lf 1400875) (lf 1400875)) (lf 127007083520195) (lf 1859683)) (node (node (lf 10134659219) (lf 8389533761) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 105565330604086) (lf 12148170915) (lf 12148170915)) (lf 13893198023) (lf 1071984270166769830)) (node (node (lf 101715631349909) (lf 3539273) (lf 101715631349909) (lf 101715631349909)) (node (lf 66524279021593) (lf 136354877866086) (lf 66524279021593) (lf 66524279021593)) (lf 103367511405016791359471638) (lf 68726792478821)) (node (node (lf 1351717) (lf 3441023) (lf 1351717) (lf 1351717)) (lf 140200686117039) (lf 122610245066907) (lf 132507192107241))) (node (node (node (lf 1220741) (lf 1121530463204868280) (lf 1220741) (lf 1220741)) (node (lf 1417387) (lf 16643981329) (lf 1417387) (lf 1417387)) (lf 48933703852041) (lf 15772442787)) (node (node (lf 99516071190675) (lf 3211529) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622771) (lf 125357211287616) (lf 12416622771) (lf 12416622771)) (lf 1728595) (lf 66527500738633)) (node (node (lf 2214830107) (lf 3490135) (lf 2214830107) (lf 2214830107)) (lf 106115288604825) (lf 999917878962077846) (lf 132507057823917)) (node (node (lf 125906229469349) (lf 13422862408) (lf 125906229469349) (lf 125906229469349)) (lf 12953575609) (lf 14832853205) (lf 958515))) (node (node (node (lf 6198790635083801870468) (lf 16846250203) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040468655) (lf 128653061865496) (lf 16040468655) (lf 16040468655)) (lf 8560262138234951729288) (lf 134706081112293)) (node (node (lf 47830836387863) (lf 3227941) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015777091763) (lf 139651399532616) (lf 105015777091763) (lf 105015777091763)) (lf 14430134419) (lf 128108608430249)) (node (node (lf 14966595743) (lf 3506535) (lf 14966595743) (lf 14966595743)) (lf 1126004372394033306) (lf 119311441764505) (lf 69826438291535)) (node (node (lf 127004935774371) (lf 1187975) (lf 127004935774371) (lf 127004935774371)) (lf 14161600707) (lf 69825364418591) (lf 2056371))) (node (node (node (lf 1695879) (lf 115457101795695841518534718) (lf 1695879) (lf 1695879)) (node (lf 132504104607919) (lf 136350717116456) (lf 132504104607919) (lf 132504104607919)) (lf 5436448837) (lf 108203214782563847118798886)) (node (node (lf 7895918115861830975622) (lf 3408183) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 66524279136309) (lf 139652339056726) (lf 66524279136309) (lf 66524279136309)) (lf 134705007239381) (lf 109412288176133265261609034)) (node (node (lf 12953329821) (lf 3375481) (lf 12953329821) (lf 12953329821)) (lf 16980025501) (lf 136903761928345) (lf 140203773452495)) (node (node (lf 89464347826474012186542088) (lf 14362402902) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 125908377182403) (lf 140202699579551) (lf 16980582645)))) (node (node (node (node (lf 1335431) (lf 2039929) (lf 1335431) (lf 1335431)) (node (lf 11611234467) (lf 12215001142) (lf 11611234467) (lf 11611234467)) (lf 118211393151171) (lf 6778806307)) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 119858981978166) (lf 12282388627) (lf 12282388627)) (lf 16040714439) (lf 66527500755045)) (node (node (lf 7969822190145161576596) (lf 3211601) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 136901614297269) (lf 136355146301546) (lf 136901614297269) (lf 136901614297269)) (lf 119311441748167) (lf 62129722662989)) (node (node (lf 29140078370853) (lf 1106053) (lf 29140078370853) (lf 29140078370853)) (lf 17114325175) (lf 9224371956933029675162) (lf 132507191877809))) (node (node (node (lf 73735) (lf 8389615723) (lf 73735) (lf 73735)) (node (lf 15906250925) (lf 17046683665) (lf 15906250925) (lf 15906250925)) (lf 99135754527527676485877768) (lf 59930162520101)) (node (node (lf 117108525703317) (lf 3244303) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416622741) (lf 136352327729216) (lf 12416622741) (lf 12416622741)) (lf 5704933395) (lf 66528037642281)) (node (node (lf 14832345243) (lf 3277149) (lf 14832345243) (lf 14832345243)) (lf 7084382990303170461848) (lf 66526426882133) (lf 1080994218402152620)) (node (node (lf 8412526040113556504708) (lf 15301910628) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115288670369) (lf 121510733455517) (lf 1007715))) (node (node (node (lf 1286289) (lf 8389501021) (lf 1286289) (lf 1286289)) (node (lf 12819226791) (lf 139648178307096) (lf 12819226791) (lf 12819226791)) (lf 58829979623499) (lf 128108474179749)) (node (node (lf 84022336846697872777953286) (lf 3457321) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107859607) (lf 126458065109076) (lf 101717107859607) (lf 101717107859607)) (lf 1744981) (lf 136904835899593)) (node (node (lf 12819095703) (lf 3441003) (lf 12819095703) (lf 12819095703)) (lf 2072769) (lf 136903762043081) (lf 132507192090831)) (node (node (lf 100617059360931) (lf 11275395112) (lf 100617059360931) (lf 100617059360931)) (lf 8338874188302428700867) (lf 14967070879) (lf 1126034062429536434))) (node (node (node (lf 927837191354318982) (lf 140204511707326) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 132504104607913) (lf 105565196386356) (lf 132504104607913) (lf 132504104607913)) (lf 1695823) (lf 108203214782563297027211302)) (node (node (lf 1253401) (lf 3522871) (lf 1253401) (lf 1253401)) (node (lf 31339772715033) (lf 131956025983066) (lf 31339772715033) (lf 31339772715033)) (lf 121510330671253) (lf 131407546245291)) (node (node (lf 2617548835) (lf 3473785) (lf 2617548835) (lf 2617548835)) (lf 35738356211743) (lf 51133398212635) (lf 8855513644349823500462)) (node (node (lf 101716705222823) (lf 15301927012) (lf 101716705222823) (lf 101716705222823)) (lf 8412670170696942895236) (lf 14967087265) (lf 16980549861)))) (node (node (node (node (lf 1597603) (lf 113643491687329514818043960) (lf 1597603) (lf 1597603)) (node (lf 129204361715875) (lf 14228267092) (lf 129204361715875) (lf 129204361715875)) (lf 7896134315035445444742) (lf 15504023779)) (node (node (lf 1220629) (lf 3326211) (lf 1220629) (lf 1220629)) (node (lf 31339638579237) (lf 131953610063926) (lf 31339638579237) (lf 31339638579237)) (lf 62127843434569) (lf 62129454243913)) (node (node (lf 1269787) (lf 3424597) (lf 1269787) (lf 1269787)) (node (lf 101717107875993) (lf 138554572243056) (lf 101717107875993) (lf 101717107875993)) (lf 119311441649815) (lf 68726792429613)) (node (node (lf 88253503491431971867082756) (lf 10201636888) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551833759) (lf 1810525) (lf 1085498367919587504))) (node (node (node (lf 1122439) (lf 8255266907) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 100065759117336) (lf 1433647) (lf 1433647)) (lf 114912455614601) (lf 107598678076773038304280612)) (node (node (lf 7822122132367603810436) (lf 3277079) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002839869819446395028) (lf 117661166649416) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6107586627) (lf 136904835916005)) (node (node (lf 1286293) (lf 3424613) (lf 1286293) (lf 1286293)) (lf 1564843) (lf 66526426882073) (lf 1957999)) (node (node (lf 56627600613411) (lf 16107217008) (lf 56627600613411) (lf 56627600613411)) (lf 5033730115) (lf 16980353181) (lf 679987))) (node (node (node (lf 1417373) (lf 16980549853) (lf 1417373) (lf 1417373)) (node (lf 1450033) (lf 109962437656616) (lf 1450033) (lf 1450033)) (lf 12175328513094859710530) (lf 8707908163813707907236)) (node (node (lf 100615985504407) (lf 3211569) (lf 100615985504407) (lf 100615985504407)) (node (lf 855785096552530070) (lf 138552693194836) (lf 855785096552530070) (lf 855785096552530070)) (lf 102762089264516544363790356) (lf 136905372803241)) (node (node (lf 1318945) (lf 3482023) (lf 1318945) (lf 1318945)) (lf 2072749) (lf 16711885013) (lf 132507192058031)) (node (node (lf 6715398561535624495238) (lf 12214919222) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 55531042021443) (lf 17114587343) (lf 8121131093))) (node (node (node (lf 401425) (lf 8523849849) (lf 401425) (lf 401425)) (node (lf 1466419) (lf 119858847760436) (lf 1466419) (lf 1466419)) (lf 5302214727) (lf 128108608413863)) (node (node (lf 84628054252196339615170568) (lf 3547567) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35737953542169) (lf 126459138850916) (lf 35737953542169) (lf 35737953542169)) (lf 9003002018649834406036) (lf 9224444023324234498218)) (node (node (lf 6644097059) (lf 3375485) (lf 6644097059) (lf 6644097059)) (lf 11732417495893667069982) (lf 122610379350227) (lf 1974385)) (node (node (lf 101716705222793) (lf 15704580202) (lf 101716705222793) (lf 101716705222793)) (lf 47833655337027) (lf 14832836817) (lf 16443547829)))) (node (node (node (node (lf 172037) (lf 136904835801273) (lf 172037) (lf 172037)) (node (lf 3288703019) (lf 15436226662) (lf 3288703019) (lf 3288703019)) (lf 1646665) (lf 15772475619)) (node (node (lf 29139004497941) (lf 3482023) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363716797751741530132) (lf 109964048269376) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 14027448521) (lf 57731273269289)) (node (node (lf 10671579283) (lf 3359063) (lf 10671579283) (lf 10671579283)) (node (lf 136902151184565) (lf 139654889193596) (lf 136902151184565) (lf 136902151184565)) (lf 122609976533143) (lf 139104127639781)) (node (node (lf 125905692565667) (lf 12214255621) (lf 125905692565667) (lf 125905692565667)) (lf 4362592305) (lf 68725718605901) (lf 1085497268139327664))) (node (node (node (lf 1122313) (lf 2072827) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 117657945423896) (lf 7449468967) (lf 7449468967)) (lf 119310502109321) (lf 107598678076773038304034852)) (node (node (lf 1237015) (lf 3490073) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 128656283091016) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 14295916739) (lf 132506789404873)) (node (node (lf 4228112407) (lf 3359079) (lf 4228112407) (lf 4228112407)) (lf 12819259563) (lf 66526426767385) (lf 62129856897103)) (node (node (lf 56628540203047) (lf 17046683653) (lf 56628540203047) (lf 56628540203047)) (lf 13624713411) (lf 52232909938767) (lf 2007251))) (node (node (node (lf 1433745) (lf 8523735135) (lf 1433745) (lf 1433745)) (node (lf 106114751783085) (lf 125355600674856) (lf 106114751783085) (lf 106114751783085)) (lf 119860593516738) (lf 1892455)) (node (node (lf 118208171532435) (lf 3473717) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515577) (lf 126458199326806) (lf 1515577) (lf 1515577)) (lf 102762974726248130400518164) (lf 8855486620552901755048)) (node (node (lf 106113677910169) (lf 3473779) (lf 106113677910169) (lf 106113677910169)) (lf 16980123829) (lf 136903762026649) (lf 131407411994831)) (node (node (lf 8486322024707295297670) (lf 13422878792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 55531042086981) (lf 122610245099679) (lf 8389566517))) (node (node (node (lf 1450129) (lf 8523817025) (lf 1450129) (lf 1450129)) (node (lf 3691405347) (lf 131953475846196) (lf 3691405347) (lf 3691405347)) (lf 14027448523) (lf 131407143297191)) (node (node (lf 101715631349911) (lf 3408201) (lf 101715631349911) (lf 101715631349911)) (node (lf 66524279119897) (lf 138553766936676) (lf 66524279119897) (lf 66524279119897)) (lf 1761367) (lf 9224444022773874507946)) (node (node (lf 11476983971) (lf 3473789) (lf 11476983971) (lf 11476983971)) (lf 17114341567) (lf 121510733439179) (lf 7584210993)) (node (node (lf 8560081976655523119240) (lf 16644104312) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630687899719) (lf 122060556402848) (lf 8121147479))))) (node (node (node (node (node (lf 1335429) (lf 7986798679) (lf 1335429) (lf 1335429)) (node (lf 1342097980676988962) (lf 10201735192) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 118211393167559) (lf 6913040483)) (node (node (lf 10403094675) (lf 8121098305) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 109963377180726) (lf 12148170899) (lf 12148170899)) (lf 14966972619) (lf 1071983720075411622)) (node (node (lf 101715631349897) (lf 3162443) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115288719541) (lf 138553901154406) (lf 106115288719541) (lf 106115288719541)) (lf 103367511432038939215052822) (lf 59930565189709)) (node (node (lf 29139809902627) (lf 3211649) (lf 29139809902627) (lf 29139809902627)) (lf 140200686117023) (lf 122610245001371) (lf 132507192107217))) (node (node (node (lf 1351813) (lf 136904768684216) (lf 1351813) (lf 1351813)) (node (lf 15906218155) (lf 16644186232) (lf 15906218155) (lf 15906218155)) (lf 99135754527527676485877828) (lf 8634112179769926238370)) (node (node (lf 117108257235091) (lf 3178765) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973740197) (lf 126456722931776) (lf 101716973740197) (lf 101716973740197)) (lf 5839167571) (lf 66527500738601)) (node (node (lf 10805813403) (lf 3539287) (lf 10805813403) (lf 10805813403)) (lf 136902151184553) (lf 999917328870719638) (lf 139104396091565)) (node (node (lf 125906229502117) (lf 14228168788) (lf 125906229502117) (lf 125906229502117)) (lf 106115691389089) (lf 16980353243) (lf 974947))) (node (node (node (lf 7379382255801213173892) (lf 2056427) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745452199) (lf 131951596797976) (lf 11745452199) (lf 11745452199)) (lf 8560262142083443769480) (lf 130307766132933)) (node (node (lf 47832447000599) (lf 3211559) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107957927) (lf 117661971955796) (lf 101717107957927) (lf 101717107957927)) (lf 14698569923) (lf 136905372803301)) (node (node (lf 10671579287) (lf 3539303) (lf 10671579287) (lf 10671579287)) (lf 1581237) (lf 14564384969) (lf 69826438291503)) (node (node (lf 100617059377319) (lf 10200743943) (lf 100617059377319) (lf 100617059377319)) (lf 15235342531) (lf 14967070935) (lf 1859795))) (node (node (node (lf 1433759) (lf 140204578824415) (lf 1433759) (lf 1433759)) (node (lf 106114751766697) (lf 138549740404776) (lf 106114751766697) (lf 106114751766697)) (lf 7315529805) (lf 108202919607636519910162470)) (node (node (lf 7896026202252887867526) (lf 3424567) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953558569) (lf 125358956118106) (lf 35737953558569) (lf 35737953558569)) (lf 121510599237781) (lf 109412288176133265261609002)) (node (node (lf 12953329817) (lf 3408249) (lf 12953329817) (lf 12953329817)) (lf 1135012671294636188) (lf 9150562459341049888920) (lf 140203773452463)) (node (node (lf 89464347826477860678582280) (lf 14630469639) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 125908377215173) (lf 9371950412022486253726) (lf 16712114405)))) (node (node (node (node (lf 1597575) (lf 8121147497) (lf 1597575) (lf 1597575)) (node (lf 129204227498147) (lf 12885426193) (lf 129204227498147) (lf 129204227498147)) (lf 127007486173379) (lf 7181492323)) (node (node (lf 14161207443) (lf 3195139) (lf 14161207443) (lf 14161207443)) (node (lf 1466531) (lf 125356540198966) (lf 1466531) (lf 1466531)) (lf 16040845519) (lf 57731273498697)) (node (node (lf 7969822186296669536392) (lf 3342673) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288719529) (lf 138554169589866) (lf 106115288719529) (lf 106115288719529)) (lf 119311441748119) (lf 62129722662957)) (node (node (lf 55528357437477) (lf 1187845) (lf 55528357437477) (lf 55528357437477)) (lf 17114325167) (lf 9224371956933029609626) (lf 132507057856721))) (node (node (node (lf 188423) (lf 8389615707) (lf 188423) (lf 188423)) (node (lf 1417381) (lf 17046839422) (lf 1417381) (lf 1417381)) (lf 99135754527527676485861384) (lf 57731139018789)) (node (node (lf 117110136316053) (lf 3260687) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973625493) (lf 138551351017536) (lf 101716973625493) (lf 101716973625493)) (lf 6107619411) (lf 62129453998121)) (node (node (lf 10805813397) (lf 3514795) (lf 10805813397) (lf 10805813397)) (lf 9150449853405433594008) (lf 48934106603545) (lf 1135039063399415980)) (node (node (lf 8412526040113757855876) (lf 15436128358) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 869299194036617376) (lf 139103053766813) (lf 1007699))) (node (node (node (lf 1417361) (lf 14020088513050675347548) (lf 1417361) (lf 1417361)) (node (lf 16040452263) (lf 98967321215016) (lf 16040452263) (lf 16040452263)) (lf 58829979639883) (lf 130307497435301)) (node (node (lf 84023517438318590189256710) (lf 3522857) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642841239) (lf 128657088397396) (lf 105015642841239) (lf 105015642841239)) (lf 46734814781461) (lf 136904835899561)) (node (node (lf 14966579351) (lf 3457387) (lf 14966579351) (lf 14966579351)) (lf 1482925) (lf 119311441666201) (lf 132507192090799)) (node (node (lf 127005338427555) (lf 12080021511) (lf 127005338427555) (lf 127005338427555)) (lf 1613893) (lf 14967038159) (lf 2007157))) (node (node (node (lf 1187857) (lf 140204511576254) (lf 1187857) (lf 1187857)) (node (lf 7084346957107568115856) (lf 109963242962996) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 5436465227) (lf 131407277777123)) (node (node (lf 13745439023113) (lf 3277119) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524279136297) (lf 136354072559706) (lf 66524279136297) (lf 66524279136297)) (lf 134704470204565) (lf 131407411962027)) (node (node (lf 3422855203) (lf 3506553) (lf 3422855203) (lf 3422855203)) (lf 69823350956087) (lf 52232909905995) (lf 9372026984762365821102)) (node (node (lf 128105521160359) (lf 15435874311) (lf 128105521160359) (lf 128105521160359)) (lf 1026937276495052932) (lf 14967054545) (lf 16980549845)))) (node (node (node (node (lf 873787397950718084) (lf 136905641238745) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15772016811) (lf 14362484822) (lf 15772016811) (lf 15772016811)) (lf 8486430125394151096454) (lf 15772459235)) (node (node (lf 29138736029715) (lf 3350935) (lf 29138736029715) (lf 29138736029715)) (node (lf 31339638464533) (lf 136351656640566) (lf 31339638464533) (lf 31339638464533)) (lf 62127843418185) (lf 62129454243881)) (node (node (lf 120407194837147) (lf 3473749) (lf 120407194837147) (lf 120407194837147)) (node (lf 136901614297257) (lf 139654083887216) (lf 136901614297257) (lf 136901614297257)) (lf 122609976631495) (lf 132507057873125)) (node (node (lf 88255274378863047984037892) (lf 11275378728) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9371810785588483047582) (lf 51133398294605) (lf 8892402629997261095088))) (node (node (node (lf 1237127) (lf 17114833147) (lf 1237127) (lf 1237127)) (node (lf 3288719403) (lf 105563317338136) (lf 3288719403) (lf 3288719403)) (lf 119310502125705) (lf 107598382910851810972958756)) (node (node (lf 7822230218758660702340) (lf 3375385) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1499191) (lf 119860189937736) (lf 1499191) (lf 1499191)) (lf 6107586579) (lf 128108608659657)) (node (node (lf 14832345237) (lf 3457381) (lf 14832345237) (lf 14832345237)) (lf 1564827) (lf 66526426865737) (lf 62129856929895)) (node (node (lf 56628003282983) (lf 16644087928) (lf 56628003282983) (lf 56628003282983)) (lf 5570601027) (lf 139103053717661) (lf 111830139851395718072385586))) (node (node (node (lf 94568470151300) (lf 16980484317) (lf 94568470151300) (lf 94568470151300)) (node (lf 62126769446953) (lf 116559507521576) (lf 62126769446953) (lf 62126769446953)) (lf 120410416439491) (lf 9003056068993060733092)) (node (node (lf 118208171548823) (lf 3375413) (lf 118208171548823) (lf 118208171548823)) (node (lf 828762948696850582) (lf 139652204838996) (lf 828762948696850582) (lf 828762948696850582)) (lf 102762974726248130400632852) (lf 132506789159081)) (node (node (lf 35736342749209) (lf 3359091) (lf 35736342749209) (lf 35736342749209)) (lf 2072733) (lf 14564368537) (lf 140203907735759)) (node (node (lf 8486285992611741450374) (lf 12885426183) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 46734412161093) (lf 17114587295) (lf 8121131061))) (node (node (node (lf 663569) (lf 8523849841) (lf 663569) (lf 663569)) (node (lf 3691421747) (lf 125356405981236) (lf 3691421747) (lf 3691421747)) (lf 6375989323) (lf 131407143526599)) (node (node (lf 84628054252200188107210760) (lf 3178821) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 66524816023605) (lf 128658162139236) (lf 66524816023605) (lf 66524816023605)) (lf 9002984002601856041108) (lf 8781713157805590528170)) (node (node (lf 11208532131) (lf 3391869) (lf 11208532131) (lf 11208532131)) (lf 12953575607) (lf 122610379350219) (lf 7584211053)) (node (node (lf 128104984289417) (lf 16107044871) (lf 128104984289417) (lf 128104984289417)) (lf 56629748359235) (lf 14832836769) (lf 16443416757)))) (node (node (node (node (lf 303109) (lf 136905574121688) (lf 303109) (lf 303109)) (node (lf 7315234853) (lf 15704662122) (lf 7315234853) (lf 7315234853)) (lf 44535120453701) (lf 15504007363)) (node (node (lf 46731190542357) (lf 3514795) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568007182266614972436) (lf 116561118134336) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 16174948559) (lf 66528037642341)) (node (node (lf 14698143899) (lf 3408215) (lf 14698143899) (lf 14698143899)) (lf 101716973658265) (lf 999917878962176198) (lf 130307900350637)) (node (node (lf 125906229436579) (lf 12214902838) (lf 125906229436579) (lf 125906229436579)) (lf 4362592289) (lf 68725718605853) (lf 974965))) (node (node (node (lf 40134926082057) (lf 17114816747) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702699) (lf 119856968712216) (lf 11879702699) (lf 11879702699)) (lf 8560262142083443769540) (lf 130307766132963)) (node (node (lf 30238247673875) (lf 3522841) (lf 30238247673875) (lf 30238247673875)) (node (lf 93696104730989123407855638) (lf 131954818023496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 14295916691) (lf 132506789404841)) (node (node (lf 10805829787) (lf 3408231) (lf 10805829787) (lf 10805829787)) (lf 12819259547) (lf 14564384981) (lf 69826438324327)) (node (node (lf 88859811120685952352403462) (lf 17046741118) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14161584323) (lf 69825364451415) (lf 2007219))) (node (node (node (lf 1695889) (lf 8523735103) (lf 1695889) (lf 1695889)) (node (lf 132503030849709) (lf 126455112319016) (lf 132503030849709) (lf 132503030849709)) (lf 128656686538946) (lf 61029942616103)) (node (node (lf 118209782145171) (lf 3506485) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953558581) (lf 128657222615126) (lf 35737953558581) (lf 35737953558581)) (lf 121510330785989) (lf 9150666052579047833768)) (node (node (lf 10805829785) (lf 3506547) (lf 10805829785) (lf 10805829785)) (lf 16980123821) (lf 16711885001) (lf 131407411994799)) (node (node (lf 1384489) (lf 14227767303) (lf 1384489) (lf 1384489)) (lf 97926681079912863791333380) (lf 140202699612367) (lf 7852564565))) (node (node (node (lf 1712273) (lf 8523751489) (lf 1712273) (lf 1712273)) (node (lf 3691405331) (lf 136351522422836) (lf 3691405331) (lf 3691405331)) (lf 14027448519) (lf 1071984270166999238)) (node (node (lf 101715094462601) (lf 3424585) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953443865) (lf 139653278580836) (lf 35737953443865) (lf 35737953443865)) (lf 65426780905495) (lf 1941613)) (node (node (lf 12013854883) (lf 3506557) (lf 12013854883) (lf 12013854883)) (lf 106115691372719) (lf 121510733439131) (lf 7584194609)) (node (node (lf 8560118005452542083208) (lf 16912449543) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630687883331) (lf 122060556337312) (lf 8121147447))))) (node (node (node (node (node (lf 1597573) (lf 7986798647) (lf 1597573) (lf 1597573)) (node (lf 11745468587) (lf 11275477032) (lf 11745468587) (lf 11745468587)) (lf 127007486189767) (lf 7181475939)) (node (node (lf 14161191059) (lf 1729451534465237056) (lf 14161191059) (lf 14161191059)) (node (lf 1499315) (lf 116560447045686) (lf 1499315) (lf 1499315)) (lf 16040714443) (lf 1908841)) (node (node (lf 6789122479188201341064) (lf 3244363) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101717107974313) (lf 139653412798566) (lf 101717107974313) (lf 101717107974313)) (lf 103367511432038389123694614) (lf 59930565189677)) (node (node (lf 55528088969251) (lf 1105925) (lf 55528088969251) (lf 55528088969251)) (lf 12819292335) (lf 9224371956933029675210) (lf 132507192107185))) (node (node (node (lf 1613957) (lf 2056315) (lf 1613957) (lf 1613957)) (node (lf 11879686309) (lf 16912449553) (lf 11879686309) (lf 11879686309)) (lf 99135754491495030974873608) (lf 1876069)) (node (node (lf 117108525670547) (lf 3244301) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170901) (lf 128655746220096) (lf 12148170901) (lf 12148170901)) (lf 6107603027) (lf 57731139051561)) (node (node (lf 10537361557) (lf 3359067) (lf 10537361557) (lf 10537361557)) (lf 136902151184537) (lf 1777753) (lf 139104127590573)) (node (node (lf 6641602578041397330052) (lf 14362386518) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691323553) (lf 14832853149) (lf 974931))) (node (node (node (lf 7379454313395251101828) (lf 2056411) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12819226795) (lf 136349643374616) (lf 12819226795) (lf 12819226795)) (lf 8560262142083443753096) (lf 130307766132901)) (node (node (lf 47832446984211) (lf 3375401) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015777091751) (lf 119860995244116) (lf 105015777091751) (lf 105015777091751)) (lf 14698569875) (lf 132506789388489)) (node (node (lf 12819095707) (lf 3359083) (lf 12819095707) (lf 12819095707)) (lf 1581229) (lf 16711885015) (lf 132507192090855)) (node (node (lf 127005338443943) (lf 10201653272) (lf 127005338443943) (lf 127005338443943)) (lf 14161633475) (lf 14967070927) (lf 1859763))) (node (node (node (lf 1695903) (lf 140203773386943) (lf 1695903) (lf 1695903)) (node (lf 132503030833321) (lf 139649252048936) (lf 132503030833321) (lf 132503030833321)) (lf 6241755205) (lf 108203214755541699262988326)) (node (node (lf 7896026205551489900678) (lf 3473719) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953558553) (lf 126458467762266) (lf 35737953558553) (lf 35737953558553)) (lf 119311307415701) (lf 131407546245347)) (node (node (lf 7084274890716363292816) (lf 3424633) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1564735) (lf 1794139) (lf 9372026984762366017742)) (node (node (lf 89464347826477860678565896) (lf 14630838362) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 954873085387358340) (lf 14967087321) (lf 16712114389)))) (node (node (node (node (lf 1335443) (lf 8121147481) (lf 1335443) (lf 1335443)) (node (lf 15772000427) (lf 12886089792) (lf 15772000427) (lf 15772000427)) (lf 127008023044291) (lf 6913024067)) (node (node (lf 14161240211) (lf 3227907) (lf 14161240211) (lf 14161240211)) (node (lf 1466515) (lf 126456051843126) (lf 1466515) (lf 1466515)) (lf 8781650092566125297862) (lf 57731273498665)) (node (node (lf 7969822190145161576584) (lf 3375445) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115288719513) (lf 139653681234026) (lf 106115288719513) (lf 106115288719513)) (lf 122610110881991) (lf 68727060930605)) (node (node (lf 55528894308389) (lf 1089553) (lf 55528894308389) (lf 55528894308389)) (lf 17114325151) (lf 9224362949183415074970) (lf 132506789224625))) (node (node (node (lf 319495) (lf 8523833451) (lf 319495) (lf 319495)) (node (lf 15906218149) (lf 92369177608216) (lf 15906218149) (lf 15906218149)) (lf 119310502125765) (lf 59930162274341)) (node (node (lf 117110136348821) (lf 3326223) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702591025317) (lf 139650862661696) (lf 134702591025317) (lf 134702591025317)) (lf 5839151171) (lf 66527500509225)) (node (node (lf 1319069) (lf 3375461) (lf 1319069) (lf 1319069)) (lf 9150449853405299277976) (lf 66526426882121) (lf 1135037413930598572)) (node (node (lf 1368103) (lf 15704563818) (lf 1368103) (lf 1368103)) (lf 1597507) (lf 16980353237) (lf 811091))) (node (node (node (lf 1286277) (lf 16980599005) (lf 1286277) (lf 1286277)) (node (lf 16040583343) (lf 100066832859176) (lf 16040583343) (lf 16040583343)) (lf 58829979607107) (lf 9003074085041039229124)) (node (node (lf 100615582834835) (lf 3162411) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642742935) (lf 131955623329876) (lf 105015642742935) (lf 105015642742935)) (lf 48933972254741) (lf 128108474212521)) (node (node (lf 14966841503) (lf 3285391) (lf 14966841503) (lf 14966841503)) (lf 1482909) (lf 136903762043033) (lf 140203907735783)) (node (node (lf 127005875298467) (lf 12080701492) (lf 127005875298467) (lf 127005875298467)) (lf 46734143692867) (lf 17114587351) (lf 8389599349))) (node (node (node (lf 139273) (lf 140203706269886) (lf 139273) (lf 139273)) (node (lf 8855234388183685070992) (lf 116560312827956) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 5436465223) (lf 128108608643271)) (node (node (lf 84626873552489231146975240) (lf 3350935) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 66524279136281) (lf 138553095848026) (lf 66524279136281) (lf 66524279136281)) (lf 9003002018649834406084) (lf 129207851638955)) (node (node (lf 2886000675) (lf 3187075) (lf 2886000675) (lf 2886000675)) (lf 69823350956063) (lf 104576584825608357357961290) (lf 9372026984762097385646)) (node (node (lf 101716705222821) (lf 15436144742) (lf 101716705222821) (lf 101716705222821)) (lf 1026937276696404100) (lf 14967054497) (lf 16980549813)))) (node (node (node (node (lf 1089541) (lf 136905641238713) (lf 1089541) (lf 1089541)) (node (lf 15771984035) (lf 14630920282) (lf 15771984035) (lf 15771984035)) (lf 8486466157489772093574) (lf 15369789635)) (node (node (lf 46730922074131) (lf 3416479) (lf 46730922074131) (lf 46730922074131)) (node (lf 11363446580124630417428) (lf 138550679928886) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 12396576851988690042896) (lf 66527500755017)) (node (node (lf 10537361555) (lf 3490133) (lf 10537361555) (lf 10537361555)) (node (lf 136901614297241) (lf 138555109113976) (lf 136901614297241) (lf 136901614297241)) (lf 122609976631447) (lf 139104396091627)) (node (node (lf 99517145063587) (lf 12080021509) (lf 99517145063587) (lf 99517145063587)) (lf 1581121) (lf 68725718605909) (lf 1085498367919390896))) (node (node (node (lf 1368199) (lf 16980599019) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 109961363914776) (lf 4228259887) (lf 4228259887)) (lf 128107132035269) (lf 107598678058756990325784612)) (node (node (lf 7822230220957683957892) (lf 3408153) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638307680279) (lf 125357748158536) (lf 34638307680279) (lf 34638307680279)) (lf 14430150867) (lf 128108608659625)) (node (node (lf 1810589) (lf 3506533) (lf 1810589) (lf 1810589)) (lf 1466539) (lf 48933972287513) (lf 69826572574827)) (node (node (lf 56628540153895) (lf 16912449541) (lf 56628540153895) (lf 56628540153895)) (lf 6644392003) (lf 1135028616763703452) (lf 2056437))) (node (node (node (lf 9961593105864873607174) (lf 1139548161054703836) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 91882494582086001678942224) (lf 117659019165736) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 129207314800843) (lf 9003074083391570215076)) (node (node (lf 118209782161559) (lf 3391797) (lf 118209782161559) (lf 118209782161559)) (node (lf 855785096552431766) (lf 119861129461846) (lf 855785096552431766) (lf 855785096552431766)) (lf 102762974708232082422267924) (lf 136904835670185)) (node (node (lf 35736342732825) (lf 3391859) (lf 35736342732825) (lf 35736342732825)) (lf 12953493677) (lf 136903762026697) (lf 140203907735727)) (node (node (lf 8486322021408760414342) (lf 12886007872) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 55530505183301) (lf 122610245099727) (lf 8389566565))) (node (node (node (lf 1187977) (lf 8523849793) (lf 1187977) (lf 1187977)) (node (lf 3557187619) (lf 126455917625396) (lf 3557187619) (lf 3557187619)) (lf 7449731147) (lf 131407143526567)) (node (node (lf 84628054252200188107194376) (lf 3342661) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 31339638497305) (lf 131956697071716) (lf 31339638497305) (lf 31339638497305)) (lf 9003002017000365523092) (lf 9224444023324234301610)) (node (node (lf 11476967587) (lf 3416479) (lf 11476967587) (lf 11476967587)) (lf 12953575599) (lf 138003676373211) (lf 62129856946257)) (node (node (lf 6789194545579406164104) (lf 16107233392) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 47834058006599) (lf 122060556402896) (lf 8523817079)))) (node (node (node (node (lf 565253) (lf 136905574121656) (lf 565253) (lf 565253)) (node (lf 11879686315) (lf 16107044881) (lf 11879686315) (lf 11879686315)) (lf 40136939708425) (lf 15504007331)) (node (node (lf 46732801155093) (lf 3547567) (lf 46732801155093) (lf 46732801155093)) (node (lf 11363716796102272647188) (lf 117660629778496) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 16174948553) (lf 62129454227529)) (node (node (lf 14698111123) (lf 3424599) (lf 14698111123) (lf 14698111123)) (lf 136901614280873) (lf 999917878962176150) (lf 139104127639725)) (node (node (lf 99517413531813) (lf 12885426181) (lf 99517413531813) (lf 99517413531813)) (lf 4362477601) (lf 68725718556749) (lf 958563))) (node (node (node (lf 79791760533807327459983364) (lf 17114816731) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879702695) (lf 125354526933016) (lf 11879702695) (lf 11879702695)) (lf 7969930299079227113608) (lf 128108474425541)) (node (node (lf 47830433718291) (lf 3178785) (lf 47830433718291) (lf 47830433718291)) (node (lf 93696104703966975552176150) (lf 136352864600136) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 14698602707) (lf 136904835915977)) (node (node (lf 10805829783) (lf 3424615) (lf 10805829783) (lf 10805829783)) (lf 12819194011) (lf 119311441764553) (lf 61030076833871)) (node (node (lf 96218610196643) (lf 1187847) (lf 96218610196643) (lf 96218610196643)) (lf 15235326147) (lf 52232909938719) (lf 2056419))) (node (node (node (lf 1302663) (lf 8523604031) (lf 1302663) (lf 1302663)) (node (lf 106114751783081) (lf 128654135607336) (lf 106114751783081) (lf 106114751783081)) (lf 128657491869899) (lf 57731273252903)) (node (node (lf 118209782210711) (lf 3522869) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772813353) (lf 131955757547606) (lf 31339772813353) (lf 31339772813353)) (lf 117112149942421) (lf 9150666052578913616040)) (node (node (lf 12953329823) (lf 3539315) (lf 12953329823) (lf 12953329823)) (lf 16980123805) (lf 14564270233) (lf 140203773485263)) (node (node (lf 89462576903014139050622984) (lf 14228185172) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 117111478853827) (lf 140202699612319) (lf 7852564533))) (node (node (node (lf 1812111379) (lf 8389599345) (lf 1812111379) (lf 1812111379)) (node (lf 12282405043) (lf 138550545711156) (lf 12282405043) (lf 12282405043)) (lf 14966989007) (lf 1071984270166999206)) (node (node (lf 119307280507017) (lf 3457353) (lf 119307280507017) (lf 119307280507017)) (node (lf 66524816023593) (lf 128658296356966) (lf 66524816023593) (lf 66524816023593)) (lf 103367511432038939215151174) (lf 62129722712165)) (node (node (lf 15235080355) (lf 3359103) (lf 15235080355) (lf 15235080355)) (lf 106115691372703) (lf 121510733373595) (lf 62129722499121)) (node (node (lf 8560118009301034123400) (lf 16912539772) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630687948871) (lf 122060287901856) (lf 8523800679))))))
set_option maxRecDepth 524288 in
private def p2193173 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x326c2528cbe99ab1f3429387e50fe62894504884d12ea25e444b889912ca244c66987a70ff6135450a809f0a922812669c07b00f22e7c16d82f505c621cc668ca0f199f282c5168ccd87020eb2321ca1d00fa01ec37e870114421e6c3e687b70a4e287403e807b00ba016c40a8a25198e286435887f30c861b2450d8a090f2e281c3fc860d0e661dc417c886d173e258c450893b0cc606dc665c38b1415332604f829a998f20ac303870307b218c44998cc59132330e4bc884c998311045084cbf89c6284c3e68527143a01ec2c987e3102a1f945148a19192a157438186071442284434f8cbd87b218c45e784d09807210c25f8c028b3b1f2c1e3845b0af6215a2cdc59b0b3a012265dc7a50f3a063c65b8cb9978e18ca65bc7a90f3a027c0c782f7053932d61dd83ec996712e42c54cb181160382657c30d195b07240ff4cab897e12dc2db4ca98ea6073433f4ca58e4e3292653c1630b6617ea652c85706bb16cc1ae4c69882231a2651c0550b661cba650c54715b1327e34d86950d1e2bdc24f8ab69917322c64f8a530d422ada64fc6ad0d3e296a64ec7530f31326e03c807d142a151c2ff4c998e9e286a64bc035007214944f14c95809a01f4397879a99272b0c3538afc9917322c57b4c918d0e009401389a30d361a9c4d689ab191f184c32a4c8d85ee00f407b4c8b957a1a9c5304c89990e2ae43538a5c990f1a343478a52990b16b402a4c83890e11ec3cc4c81870631fe3ab886e98fb0e0463dc83510d931e61918c7782ca043a63ac55f0bfd31ce203867c98e3150c5f74c6f85020aca636c79b04861e42635c1c105a923fe4a988fe98d31d4433e4c67839e0b52632cbcb12c9318e44e896c98c308b402a4c5f8fd20c844104c5d8fd20c8440f4c5b84ea0a7a62cc74910d1315e5e3829698ab2604497491f92d2247a629cb5309fd31464c0891a989f09540f348ed973224ba1b9c05706e622b44a788ec989b12442fe4c4b8ff618343488c4987f61982457c84110d9225602b8895115d311e49d898111f1306e25f8c1a988b1ecc26b4c4387721052620c30b104530fe08f8342919b227c4664b7796ee199a61ecbd1172930ee1c08be498730c446064c378e7230d630286608c77181433346358c6a1e7c31d4c0d86ea3032619c1c90cfd30c660b88c8985f1784616c76310d130ae204867c97b321ac5ec886c9853092c0354c278d722072612c7e111e9308e18587e9104130861a4834700a9307e3f4831b104130764bb88d69837171428f4c1991f6305e4bb89308e4b1c9402a4c15966e231a609c96d117724b445d4c118da220724b3c73d0cd51e8644c896689b71b5c5e444d389a61e8426d4c0f84d60eb2606c28705a5302e25284d6981309fc18582d2980f236c0f188cb9136232a602c7b511aa26044aa4c038bae115c2c847278e4e0152600c6c1064a207a5ffc74f10d52ff6207852497f70d7c1ae4bf992ee25d25fbc54710392fd62a0882097e72dd44bf4bf18a822fbe25b852097db152c40e4beb966e23525f4c8390b152f9e44b893c97cb09fc18282d297c7127c2ff4be18b9e147a5efc36106c601525eec4b917b92ef618a8bbc97bb168c2c548df913e237a5edc32504d607fa5ecc5e30eae01aa5ebc7210f350d761ae805497ab09fc18382d497a7227448b4bd189ae2f3e49a895312292f3648b892d11b92f2e4bb891097931fa418f8822978f2d6c46d4bc5930225fa5e1c5d90a492f061fc8660977f181431b4bbd850e0b525ddc28b05120052150c311103d0a5e14b87a305412ee61888820976f10245d34bb58d8e0f942234bb38d662072480c89d12012ec62ab881c88f30ffc27f84790cc12ebe18d881e975b17442ff4bab88121a025d4c805095a16ec1ff84fe974f12dc29f8520974b1d3c3cc4ba384fe0c2c16a4ba188121afc2a586810f8a14825cfc7d510252e7613a82df036e0a743338b9b91aa2e664c0893a972f13cc09b8054972b1f741ec863692df181431949058ac2208247ac833094e1ed2230c4b70a82147a228c23504090ece1d9846108a20f74482896f11e92e4e3288b918e4601525c7c3e70ca92dfe2458b7e971b1d94245806a9717085c37d4b898c0e1bfc3724b8783861b043404b858e8e1bea5c1c7e90f952e0630387030dc5251e4c0894696ff093c0354b7d8c3e00525bdc21106852de60f08b7792762dd64c088c696e70cd42c64b718f920ce42c54b6f871e0e340354b6d8fd62dae30c87ca96d31d5443440c9926225dc4b240c78192031c0dd4b678576198c5b2c8e716c7254c4a041bb837206ec454c8a900012d860c1865696bf0e3c2f188708b6b16d402a4b5d823e162a5adc89b12692d6606282bc96af06dc15d4b558a0213545a9cb4d12352d4630d87ca969f225c48884d4969b22844874b3b8002064459d4b4b898e131400a4b3386aa2cca5a4c3550e3d2d1e379823100a92d1639a8662968722240004b418c42116437c4b3f8132028459ec00116770124444896f11492ce64b78888966f260447048cf919e25bc4844b3591420fec49d866096670d4c02a471f8e3e0152598c7d505312cbe3e38b22965b102428e4b2b900a1982454c057111a25c44544b29877e0eec3784b278982130c00a4b2581ae1482591c1c90d012c8614387ca963f02a427a4197832e0aca58ec0ad0565) (q (ReplayFast.packedGroup 6 0x287430384790a4e01f403d807700ba016c60580bd0dfa1c0c38387050c5e1e5c3cd8a290e661dc436986d5106a289442b87f9096a07dc0d78663127622844b18b3102fa2294504835b141e0ba41808a0b140a1d042a488c19426129450a48a580f601e417a82e319c6283a0bec59312ae24440c184d1142616a40be8a170e8220cc50482930f6912d651287f9142220d44888c0b03ba255c46b86070a4e0b6c0f68b3112c6228449d86630cc205ac1fd83f5142a33c42d48543142e281441984b50f6a33f4288c27304ea282c1c582d90a2221b225ac9bf131a01b43d984b50002222444588a5118201240c98cf581360a6a678c5930a4e284c26884a70b4a285a605c1830a4e01ec03b86870d161a343168201144a284418f85570a96158c5048a13142a2814332c09f181502f632d893103062874303847900f601dc31883cd19e228441ec8a130cca289405e82db03ee05f43a08a0905f61554502474185b601ec03c827f056602b45028301141e0eb41ad838119ae28a20bec2db00b6270c50581db05c60bbc0be8740963b283c1ad8a088e83282458e8a04817b28743038183079a33c450883d91426199451287f90a4e01ec03b8b3112c6228449d80bd03ee06bc67a8666817b149c50e860703060f346788a1107b2284c3328a251662258c450893b11c21fe41e8862700fa01ec0268cf70e661cf43a0873f0f2e28b43978835017a199c1fd8a150a862814435836719960cb64df898d00da0aec160816d04fa030445440bd8e7a28b441a873f0e6628943fc8cfb141633fc1b3832d06320c8c5048a0504ea02f415e4cff8e7a28b441a87ac865b0d9c1968cfd86a22822196ca0b144a1fe44df898d00da0a4413a832d057a150c0638a1499f70e2c4354cf78ff2198467ac3fb0a7a285205ec9bf131a01b405e80c10375199603e807b00ee15042ad86d3142a28143cc81fb04020fec4028733035e0b6c18a831f0cca282c504894104ea031444d88e7057d33c632d852700fa01ec03b805d00b6270c36a879903f611041008733035e0fc416d8665127622844b18b31144a0c542a58ba583b6004c20c4b318ff2204a429c1830dfa25ba3d6c73310d5138e03e807b174911e627187e3144a33c45078479095721ec51644798f7a1f3427187e3144a1fbc50487eb14321fb45098cf1141e0bd4293885119da33d44b2889711ae33dc4b188a112aa24ec48d88e110a6287430387bb0f721edc4df898d00da270c4c88cfb143633f41b38333066a0e2c5058275057a0aec255829b166223d405d81af0f5a024c0c18a17012206042c580150bb20ebc50a8479018d33f667d8a1b0f7a1f3427187e3144a1fbc50487eb14321fb45098cf1141e0bd4293885119da33d44b2889711ae33dc4b188a11276287430387b700fa01ec02e805b10da21ac399876b0cc619843cd81af19fa284436a8a07031e06dc14b8a0b013e0b4416c8101140933f61fd85cf142933ee27187e3144a1fbc5048cf1141e1edc67d827514160e2c435874f110a288267dc7bd0f9a138c3f18a250fde28243f58a190fda284c6788a0f05ea149c4288ced19ea259444b88d719ee258c450895510a6287430387bb0f6e23d450b8cf9066a17242c54cf98b9221b267bc7a90fee1fe43fd87fd05362cc45168a1b142a282c04f818f0716281450380d703920b6267ac2f500fa01ec5cf887b110a1fe45168a21143633ce3a7879699e30d2c27144ab8c0e204c4b189651142225c4aa88d712621ed414d8b31095612a426680a103120644000863111121c144458cef914a0122676c07d00f61a1c34e8cde99c316e42fe4cdd894a027c26a4cd58d860c0c5034cd38d4632fe1ec863089c728a43e68527143a01ec2718a250fce1fa440a87e50a8e15742b08a131412325450c8a151422281451086070e060f64252869f12fb027c2cdcbd10c61138e271807d00f217f4514859b142a173c66b459b8b3633743f88a131452129466b859b19ba1fc4509868709c601f403c85fd1452149c03d85c9142e165c4be8a050abe2844354869714422e9450d459b89c601f403c85fd0b722874514882b0f9a149c4df898d00da32fc50987f10a7a1fd42aa8551143228545048a051422181c38187fb05f62e7c4b189651142225c48d893112ea18c4319884d07a206240c88873145a172450b84ad0b36140445280bf1687222c5a14cbf89c601f403c85fd143a28a465f8597142e172466b4cbf8b721f342938cbf142a173c2e285450a9228b450b8a11140a1fdc2538cc719c228643f98a08997f20ac3e6852700fa01ec25287fb197e28142af8a11198e28643f98cd514121bf43808cd31442258c3cd88a10d62246c50d8ceb87f613fa65fc7fb094a20ac3e68cea89c72874514882b0f9a149c2c984e31426179c65f8a250c8628442a2855f142a281425287fb12fa33ae6708a090fe628643818cd119d32594673c89719cb25d44264cd180f601e4409888110e60b6c1778cd099c733345054cc5998a244a670ccd3013e336666c896c92fb2874514882b0f9a01f403d868719ba1fcc504897d0dfa1c0466fc79b14413376343807b1432325466dc69d144125f6426809f12fa33665e984d48c8701f403d86430d0e1aa434b8a2114361e643a78cd790e628b2321ca1d10561f343218cc719aa286265fc4e31426) (ReplayFast.packedGroup 6 0x213227ec7d106b6283c1808d1910250a9e03d80770d0e1a941008a0682fb346c075862708f2287403e807b0096264427e817d0dfa1bfc510879b0ada1ae4272884f017202cc153800f0022021c31287ca82fb024c05e8a1d0c0e154c0be87dd142523c63ef8cfc913f227c4784b4d87f625f639e866089fb024c05e8a1d0c0e28a43eb870302f912561bd83ac82fb149c2ae85531422284c25283d917a218e205eca1d0c0e11e40c180bd112e22dc49e817d144a12544be8a0f169a13f4503818f14120a04159809306a2151c5148a150ac2281417e8ba50176031450582d3071621dc5164b4d82fa289450e80bd112e238c24a897d141e2d346848a08999f21044354ba58a4e03cc01e8d04969b206c16d81830c0e149c03d80770fbe063c5038315065207ec5058a05035e09d415f82bb018a0d9c1b68a15145a15046818841142621b404f85d9142e129c61284d7169a25524bec17d144a25f4192831b140e063c504497d892a05f451280bd112e24f40c18a1d0c0e13f4503818f0c5b0d1450444fd80f601dc0fb8201035e1a1c36986c114422d1450d449582fa28940c1807b00f201dc24a8a0f09fa28240c78a07064a080436083ad14361ffc4038a2d0702282a27ec31b1a3601ec03c88091002333a24ac62d02fa289405e889711f622dc0c18a1d0c0e347451086ff09fa25f450384951a0925f63d3879d0a4e01ec03b8201174a0c7c1948a0b141228144048a150a82340c4be8a1289fb13f45088495140e1b0450d88051a3512560c68187092913f62a586bf142a201450d44958a4e151c2a98561142a284c50283d9007a10a42168d0d09fa125446082fd01e534760be8a251116346e2a38a14974b01ec03b8315040118b60be8a25030601ec03b86870c5a28844458a150a962844353868d140e286c10084e3062a28b44018a0a8c5b1a1c03d80770d421a7c5038a110402152c18a8ba5142905f605e889712ca24f4293817d141e18b44408a288c5b149c05e8897127a25940be8a0f0fa2060c50e860700f601dc68c862d14361a2c40982db06020bfc5028a0703ee15242af81af142a28441fd86668c5b1f4468d881305b60ba417f862d1415346e343869d1442138c2554d198fee1fe43fd8a2d1436285441a8d168c5b18b45034d17910a28843a78d158b9e21a2316c07b00ee07240fb417d869605f2254c73d0cc505f60c18a1d0c0e189c03d8079009a28a439784a9140e063c0be8a090fee1ff45168a0b07020c141d644a980f601dc25487f90ffa286c50581c9061a07da254c7d119da01f403d807710260b6c43f81f7040228840d786bd0f2e286c399866282fb1f4403d80790d4a204c16d82ed10e6333a05ec0bd140e063c504862d017a281c2548a25031e2824440817c9a1f0f5c3184d0d87a20fcc2144c6f90721792605c62700fa01ec03c804d14521cbc440887310fe283c5168a210bfa0eb443387968e0b06dc33344a9817a281c0c78a09030e063449889110306287430384790a4e302c6868c6f142a152c2a785411422281450986a70fba18c437e87030e0a1bfc5148a210ada164c26984d109522302637c4790a4e343c509855714221a9c63787d702f9344e35c881e9a2323844c088b498df287430384790c621bf438186ff145228842b684e518dd343e3ee84a50502135c04982b299bf01f403d86fd0dfe337a686c31b141e342640d8d089a17286c2718a209a13189c03d835114523254683c8831441302e6058d058aba28425d2c809141523064df898d00da025c04e8b3c911720044028a2d1436222635c84e28c5b0d14507456d80fa01ec02e805b10ae1e6c3cb88350d721dc21dac83910ad05f61a88a28817b255c0c18a1d0c0e189c23c8527137e263403d807700da013405e8a1b02fa289436081fb040206bc0e482db064a0c7c1948a0b141e282450287df0312064413a856d14421cac37f862d1a062854062880911820afc1da84a50962238450980011142155c44488b51422222c5d283d719dd340e2a5854114220f6450948c190121ed4413882b106628a450b862f8b4a215a316c7df1262244429386310d3e28442ab854b1426199450a456d92ae252450e86070c4e01f403d84e3192a1e643cd8a2d0e661bf4417880306da1b8c3da82bb0892128c47288991306218c2dc856d142e169441c858682fb02f450d89571262060c50e860700f601dc3e8817d0c5a07ec0e48a0b0ffa18bc1008a2109c628b4417887b141e0c646808a090c6209d435187b5142215142a888c09a0301f403d86fd0f3533fe18c8a088c5f1f4430386ff0d3a18c2316c6070d0e1af431886ff144105f605e8a1b03060f34316862f02f933de281841f01e52e960ab809b01e1231600088c5111b25c4446417d8fa224c450e86070a4e01f403d807719ee288435e879903f6080427181af039219ec16d8a2d141611043fb887b1422204c5078cd312c60c641918a1311422824502853d11c209d450a80c5057d02f64988183143a181c32d80bd14421bfc3448ba50c6205f45128cf790fe22145148cf18696283a0bec3cd02fa2844605c3d90e812e963e887dd144a1d062a98a12896b311c212417d80fa01ec03b805d00b6270c2a586d703f608042208315174902f60c180bd00f601dc3e887df144a2824369831f040102f632d89110306))) (q (ReplayFast.packedGroup 6 0x1644e1804b0116281407380e30a5a027c1458d01121e228448d8501100220145168a1b0b9216dc41a87e3103a1f2c410866d059221aa045ca0900f201dc02589910116033c18b80b70221022e05d8a13142a129403e807900ee01644e18991141603a44048275001e004404180890116044416d8329064e281c5078d2f11d2227449185010a0e14a41f88a11088a1b2c1f6843e9a5f016c02682bf057a06dc1b3836d143628b44208ccf06861d6410c4cd580f201dc02c89c31a7233545128c2301ce0c840884cd581762854252807d00f201dc02c89c30fa61fec295850112362284487896309a20f3466a80e702220b6c18e8d3e99ab0f3450a852b0ff61f4c69d82850022033c5028d4119aa28441ec8a190fe60acc0d18a07060634ba66aca150ff601f403b805d1386111c21f8687083233544094d4180fa01dc16d83071a7f204c50386870d5e111c5084d3b80f201dc02c89c301c603a418481109a7302ec50a80591386024c04180e9184628942958b55894a1f4c3fd8b549a6731444b14d2f8d5e204a631c799144115ce2b98d410096179c2db805900ba179469787c90f8a1f043dd8a13142a12942dc859300f601e442a8d3918c628142968d331a7620841d68d3f144a283c48d87d30ff60c04450890f12c6134440983cd0d0e33b43278a189a7714b469d891b1142243c1a88a091a8b1f8466e4d3b90d634ec67e4d438ff62024512830b141534ee29684a50fc2027c6808bcd1a75350602c804b011e048269fc82105a6289450587fb1a7b03142804d3b80fa01dc02d89c3009a0b6c14d87a904ea13fc50583f105b20d0c10c8759143607541fd81ed088a2842699c059138602340714c638f8a1eec5098a15094a01f403c807700b2270c02689911a66282469d8109022202ec04680e905b60054189831707860ef40d38a25087e195c3fd852b1422286428086a31246318c5cf4d33942a01e403b80591386317c51287d30ff614ac69981090222023418480e89a67129403c8077012634ca69cca13142a12942dc807900ee34e45028d3f144a1f4c3fd852b1a7a024c69d8d339a020aac487810f114202ec6994d3d80f201dc02c89c3021204441648d3c9a7f1eec03c807700b2270c4108351062e34ec0848d3d811a03a269dc04b1322021c05b4d398a5a0d4450487e1013e0e2c6808a0b1a6f243c69ac809018a2284699c91b0a0134c629687d30ff62214507838106b6282c50482ef018a09d404f85011a47348c14d4d2f8026003c2b985cf0991337e03e807b0e921c5c3cb488b943a181c05e874119be18cc49788a112760adc158862708f201f403d80771322222c2718799192a286c39988350cc20fc41fd8a110aae158c2208a13140a0fb41de809f077e282414087ca9a5b149c03e80790aba17f450885931a570f6426842b78e820ac405e8a1d0c0e149c03e8079145a20bc40085610aba154c5028a111426027c25283d9172a282449789351142226c48d895512fe24543da84d10b260adc510873719c23306400850110c602ec062836719810ade400807d00f601e43cc85fd0e6616e4431850106ce0adc05d8cc19812282a3a0ccc10e8228b440084fb017a2874303862708f2149c03e807900ba0164026855d0aa6284450984a507b22e5449789351142226c49d8915169a1344395859310ae31bc2fe4cc18e8228b450e80bd0c0e28a43818633125e228449d8cc11a0b21d451047419a0a287430380bd0e8228a43818633126a226c48a852700fa01e42a98a13094a0f642688d1d8b26165c50b8d198b9217f2660c6d1198228423a0c0bd143a181c68c86330dfe28843688a11172a1d0268cc527125e2284695888b0da21ae45088a1b1a32128c25284ad1426347450b4d2b926a226c48a88350c4e11e4293804d0e56215c2c9855d0aa6284450983d91a53129426842b18aba0ac2693c7330cc1349603d8077062a32b2691cc5111a934861f88440856302f450e85270562284268ec83f0ab62814508817d017a189c23c8527143a01344c88d1d0e5e16a427b83e907760efc2c78d1f86721f2a68ec60700fa01ec3cd87970da61ae43998a07143600f41fd86611276228447c892f085218cc1e6870309ee16a45144d1b943a149c05e82b185621d0268cc3fb11162874303891b127613fc66086610b7220d43998868987b0c4450542b18c0e0ac20bec0bd143a181c293809302fa28142aa8a130fba30f42a78563142a2844158c4a507b2135c48a889b126a18e41588b94987b287405e817d140a155450987dd0126181c2938a250a92157c50a8a11094a1a8c1ec8c3c9a1b0d6c5074d09863e207a680c4a509a9330602686270e5e2874303807d00f632543cb888b0d721ccc605cc4914352d3634386b9169a286a5d2c1cf0d0924c60e78680913301f403b86870d4e330227ecbcf09a513963438440854f11742c8417d943a0a9c3818a2906a22874153870314521bf40be8a250fa203ac04980bd08f2149c0258991141202e417d84e5052e235c44b896509fa204c3fb8a2d109f20d442b44fd943a0ac637f8a210d0e3402153c17d144a1f440758093017a28743038527009626441538a0901720bec14b88db113624d431986a30aa22842153c7d1143a181c15882ab054e18cc4988933112e22644b2897909fa302c51485931056) (q (ReplayFast.packedGroup 6 0x3d42b787b5057e0af404a809b02720edc0b98159117f000459c88be96eb09d434386b90da21b1450d8a11143218140db803d031e1ed40f18b7512a935865bb808b00ba01642d185e496ef022c25b85cf145a35ac5148d6f1ae6282c439887510ee28945108a0f0aa61f9c40e86d30d721b4460f88210d0e1b145038a1b1422282416d8327143206dc302818f140a358401e852103c60fc45bb4bf58fce2fd26bccb9912e535de46f82989aeb02b40884d738b9e28b46b58a291aa6022c3f38541104235ac026804b06220c2c1b24d7180fa01ec40e86870d721e5c3628a1b0dfa238450c4d6f8b9e35ac5148a2d01161fdc4018a2514161f9c2a08821062221dc5074d6d862e043a6b5c5af011535a603d80791999359e39a8d658c1a19826b1c2750535358602c89c313220384008808307d213d26afc36710d531560498c549abb09d414c4c55879a13d2470c7df031e25ba196cc5511c1022e04585cf0659356e0c786368ddb1bb41a14d598a9e317a6abc07d00f6350e35c879899ab1acc3b74b278dfa18c249fc4d11732243a336c09f053913f60db8662865b28b4336808b142616e42c985e70b8a285c25388311aae28943f18821103a13f450d832d141224fc5938a070da60c946ac8a20964f286c50c86050fc21ffc343818f164e28843688a1107b22e5449789351142226c4aa89150f6a136413a809f14160c5c5024b279436286430287e10ffe1a1c39c8b2714162fce13a8be7836e1ed43318be712ad24fe362893f14412c9e1888d58927f21f467848e5930611de4b488e4865b1ffc16d88311846317c60f831f141628145078a0706da0cb450c86cb0d8a2844510803d0e7233545f98862865b06dc1b687ff0d0e20c425387dd0c0a21f451086d114220f6429b803d09a2243c4888981112e2384493893b119215bc331866703c611dc3a283f5065918ae4c1859d92d224fa27ec7e3103a1a1c410805d1386264435f86b90d821acc5088a21140e286427e86fd0dfe287441b861b0c5609cc3e5859d164e235e10b86f88c571f8c410881d0d0e1afc50886b914421b0450386b3143213f43ee82db0c561df46ad8a088efb1f740c78299178e2e52315c7e3103a1a1c41082db0c56356c504829911ae225c464887d0efa079c507803d1a85356e60f8d5889fb13f46acc87d141d13f61ec831b064e2824502818f013e14dc27e86349aaf28b43368d5590f633c2267c29d099e18da627c7f700fa01ec4098687189d2f5e5eb8a18989f21e46274d0d81ae0c3c0874cd98fa614e404f8cd910250ba61748d0c8cdb022c02585c50b6d022e02e8059011628b42f285e70b4a19b45148d5390e62892045c04b011617242db4d5185b622926a7ca1916a6286a0bcc04d132205e40d34d4d924624b4474449580f601e424a4d4b801e00443124d4986f621aa6a3c91d12ee255a6a1c327140934f604f8b7d861628223a0c6870e812d4e40284a507f60f6427f8b5309a10ac634386890d1e207c5108a0719be0ca418f82b1140a027c50445739386264430e8b7c8117351c2b98a13142a12942dc859300fa01e403b85e7011619b469e8a25141e1f4c3fd852b1a8635044b189651142225c48d891109fe340426883f101260f34084843f140a2844695809f07f60f645058a091436286413f87ef0c261f2a6a3c05d00b2012c2bb85b7106a17926a0c87b110228b46a08a289a8701e403b82db0602043c5024d418ff601f403d88130d0e22145108d3f8f321e6c3a7872114361a2c50c4d3d8cda28940258d3d0b920d2c2db4d3d80ba016451685e50b4a34ee4398a2899c714ac3e984a500f601e44b189651142225c48d89111a563404505809f14120c141ba83ac85df01ec03c82db05de338a627ca21177f21543cd466d942a284c03b808b00f219b40878a050a5a12942dc8593009620843e687e90fc6282451485b7013e17246808a2d121e228448d8d2b141621dc6068a0e8cdb022c50a8a130b72164c03c80770096264416d866d14122efc5028109062e0ca404980b71416281c008880904ea34ec40e8a130fc201f403b89910fca313c1f688dd088e227450889170a52340269dca130fc2285403e807700ba270c4c88d3914320fb40c7829d11ba227448b8d010a52284435f8419087d34e625286cb0d66284450d852907f634be6298d00977f19b450487e105b61294296809f1a02243c4888915122e228444b889b113a246c464893511ba34ac5058311062a283c5038c4f103a2efc27f8805196e286c3598a18989f1f9450c818f052d2efe3438bbf14361afc35986b914222864510803d031e313a5dfc68707e201f403b83fb14221b2c21f8a19079a063c5df4d2b901234f2336c2db094a308c3f48d4306420c7c18d8a0b140a281c50780c50a5a140448d89211142226c463890f128220743368a11007a335450c87dd1a55335634386b30d8a286c51081b716ab09540f2466d8d0e01f403b86cb0d7e286450d87dd0c0a06dc2688667079a0fc421f44ab922e227446e829a811702ec5098a15094a16e42c9807d00f601e403b8cd514121f840458a250ff614ac2808b551236024c04f88a1140a243c4b1811109a20b6c1e68b9f0d0e111c50886af0d521a5c5038a2114360c8c3cc8a0f0e9e12aa045ca130b2616e466a8a090fc202ec2b98a15094a) (ReplayFast.packedGroup 6 0x21143e54cc1906a21a2627c72100fa01ec362879a986b0fc44bfc4b70a3916ee50b808b009616ec50a8c9b0a7a28942db85930a7a284c2a28a110a9228146b0808b094e2c744bf8a19186a151450886a90a92281458e853d1426149c1a88a09013e336426a87a9095530d62538a2d186a21e45104c358fee2c7403e807b0e421e6c3438cd919f925fe29386a307b21344488891512ee254c4b289351662204c50d87f7145a20d448dcd4f10d116ee2938a170116012c2c984ad0b7628942a985610aba284c2db8a051422313c50c87dd07b2134448789151302254c48d8927127625fc49a8c35145a20c42de856f16a6112450d84951aae288434f82b70c36215441b86f0892b149c6958a0b10021f7403d80790e66218c66083671412027c68d8747144221f424a8a0e986b1f743f1883510d21ccc6a78a1b100a0fec1588c349a9f1d3c3ac8a21143a02f434f8d3f8dfe341a627c5bb144a012c2a985b71426313c3f08cfc9a7303141738d2b06da353415e4c4f8b76289402585530b6e1f8c2ae8a110ac228145098a17095a149c2c98c4f145a20c42de8cfd1a63200404f8d011a72243c488898112ee246c4bf88b71a5613fc50583f107f6286c40f86131a4a0c4433e8a07141e1ccc646839d10c5313e2dd8a250ac2281402585530b6e284c293808b0b2620d44368367189e226c505835b14120b845df4c4f809616ec51285530b6e20d4045886d06ce15845028a130a4e164c507838b14160b9c5df8cfc9817003c00984c8977f0314404809f04ea340415e8b37121d16ee50b808b0096164c6b08bbf0b7a16ec2df8a2d189e302c2db4d078c0e18ca605c835181621a2671cd0b0d222882452c2bd018e0aea174c2db114a0ba45044c0b94261fec256852700f201dc671855f14221aa469882db114a28241748a0b1ad2283c4428a210e9e302c50d893d12820fec4bb8953122224846808d070a0534c650886a9106a1fec409896b12a625046058a21110a349c50748ab9156015a671c73314261fec40584ad09f6149c4df807d00ee01b44c68a050aca2c7469f8a0f110a3504510896512d6337c685874f113a25dc4a98a1d143624444ab89411a02134447a86610cc6025c1e683b107e205c40008441111e1b544b08a07115606d402b4c4f942e2efc2de8a2d1ac2149c045807d00f615442d78a11145235c443f88811442283c6278c998d0e3262627c7fb102625ac4a9894106f621bc605c7330e9e22746054bd787f6140a5dfca17095a2f5c5168d311ac21fec293859310f221ec4398a21141e28a42d78a13189e157c5028bbf0d0e338c4094bbf80fa01ec5df4c4f94261fec29385931422313c4b2896312ee2604488891b09a213fc1e683d907f6286450d86130fd61c84358864e9a632f5c5168d610a4e01f403d85931a7616bc5098b1d140a157c508887910f62884507885506b61e6c50482f9140e1b2435e8d4e963b0c0417d8b1c9a0f024c05d810697af285c256807d00f6012c5eb8d070d0e34c451485b710fe15445108a1119331e6434b8c989a63022c2d788350d52342c5098a111442157c5028d3110d92f5e50b84ad0a4e022c16d88a5141235c441a82e9141635a44348a0f060222145028a210abe2f5c5084d71809628a42db88810aaa283c1778a049a0f35843fd8a17095a149c045804b1026258c4c0891b09fe341c51485b710fe22042a885551442283c5088a0507f634ac50d8a0b1adf1d3c1c0886e9a0f12b429387fb1ac2204c4b189811236022c41a8d071422157c5028d2b141635ae1c5886c9a0f20d4256852710d221b45eb8a21110a341a6b0c7cf0fa628a42d78a1297af1ccc03e807b0e9e227450d880507f613fc490895312821984343868d17ad34fe41a8d2786f621b2685c07d00f61a1c69f4d0786f6283a166c05913860b3465846a98d0e1a5c3548d0a96ef12dc5964b758022047c15348a1866e1be244dc07b00f20e0424ac311075905ce50e87490f2d022e6b58a291ac22ddc50a808b0b72164c0b98a250ff6220443f8a0f1442168c50b84ad105a12545ba88a11236249c2b881131136282c1878381140a14cc28080bb19d3016c0268841050e333c1a1874905b22ce60bd8218913720b425687cf0ff6226c59c4b7585b61f3c3fd807d00f6258c4b9884d0dfa1e6c3cb86870e92204c50e852f0e0628443638a18967325543da82750c59226e44d889d8e9e1d2450d860d1439226e16d87cf0ff601f403d87990f2e1a1c37e8897142214bc6748812912f1aec3638a1b0c0a28620b9c08b0fce05cc196c553104105ce6b58a290116154c04587e7103a2ddc50a8173101220145058a1b06221ae46838a0e82e7022c3f3881d0d0e2ddc50a85b90b26168c50b84ad02e6282c6118311062e0c545048a0f140a281c4418a210d721b443628a1b142228641fd85310c0a13fc48d89211142226c49789411a4e35c20b9c82d095a1a1c0b98a0f1106288436986b90da21b145038a1b142228640db83fb0fae1814333893d1282225c44d895712421ed42838275018a282462f8a0482e720b4256868705b60e5c1928c1f064e281c5048a050fb609d40628b75144205cc50886bf0d96286c50c81b70e120afc19688e082e7031413a84ad137e26340368531007a140448d891d1246228444b889d116a24a44ab88e901e6)))) (q (q (ReplayFast.packedGroup 6 0x181465e451197b214441a889ce96df09cc3e549578da634224a0c9570f69245e60c84288ae7201c0db89410cc114466c98511106a13ec2b985d9097e21b464b8b6e8ae730943f189170ae62f644f58c298d8a2fda5eccd930a2220d45ec8d930a222dba612cd930a221f8c41a874f1afa309c35c886b0bc6143c3418bf1806e30a248bcd930a2220d438b874910d60ccc5b786f7001a116a2b9cd930fc6362c28888351a7615cc2a0881d0d0e1b4c1a58d951af62fc46ad45739a761f7c6c987e31b16144441a85730dfa215c2c9834b1b2a35ec6ad89ef13b6279c4f989df190e0f6425386d3103e207418a852713a613444038917184a24b44ae45739b261f8c6c58511106a36546ad8d03006a00dc1c585729b2b1d5c1c6886a9a071f7c6bd8d031ab5364e41a8d918bc22da2681cd3b13de276c4f389f313be274c3468d029b1f09843ab87989b1b008c01384f49b17152c6084c87990e2fc601a803913ae276c5f889ca9b0b1b1432c4d7b84e609d46bd4bf185e21df45f889de9a07201c2b648f5896e1504279456d87b223d43188b5b12b514463f184fb059a213c37e8c4f1432337c50e860706960d445078a090fbe15b43c1881f103a0b6c2a0854f0a96340c05e8a13140a284431c809f0a22339649c88df053515b66278a190fbe01f403d883510d6355c3cc838b14361a1c3698a0b140e09d416e8d528a231f8c41a82750f521ec413987e10e661d3c3a487550eae35ec166856d189e144450d86fd143206bc1ec868d19ca198a6bdcd5b006a00dc63189d29ab701ac5b78d5a9ae30e4c6adc5e310d9354e0c78d3111c1353e4fd806a9a8f052c29243c78b1616341e3845c9a7718143038afe986330c40f14d31978e0a62696c3bb08b934163308ce591da18c2459c7b51a8e13fa456c023004e13da065cd8314520a9451285bb0116286c0658a2d107e21fc434874f1441032e6c18a29054a354a02bc057019622b44a788b299a30b6c1748d691415332e2688bcf0c6d331e05d850298c70e2c16c4bbf8b222cd619e87ca92eb20146bd494196ca0aea49dcd2b199524d60838a04854b16ec2d285bb0b460a9248dc83f1a4d244e3eb87db14322824488c6c5175d1c3e13a8b5886831a2431842a594520d0416682a5143620142dd808b00fa01e42c98a13094a1f642ff85270ac215745028a1107f6244c50c891b14421a4c49a893b0cc21eac30786110c1a2874421870f12ee24742818875145a2504436470f8fb224444ba84d109aa0f54460870f109925060628cca92771ccc39a8739143a28b44218868926b129450d880500b6270c49e894112ee254c488892109aa140c049809f017603145048a0b174609fc185881f05661b340ce81d49237286c40284a507f6244c50c807d00f61b143cd87990dfa1c543998a1d0c1a207c48d8977123a24f42818661018a1a6c5058315140d246e41587d919c9244e3ec807d00f618141ec868d09a2243c4888915130225dc4a9893b11f624d433084291b0e1ccc01e8a21140e1b4c3cc4573850e0b621a0c2cd054a286c0458593068228b43f28a190c0a1fa450487e714261f34402807d00f601e42ff8527102a15842ae8a051422027c1fd868d1a02243c4c0893b0cc230dc3998c6286831f9450c86050fce284c25287b70f9a201403e80790bfe21a423c855d1a5a1ccc3a48a11121e288434f8b34854b022c03e8079054a28442ae85fe854b0b3404582a50b76210c3a08a2d0b4a28a42b984fb00fa01ec02689c300ba106c1a087471a09217e4b489128683186c421867d0826131422c86fb0de216441a087cb0fca1e6439847418eb221a22b9c5bb054a210c166808b00fa01e42c986b30d721afc50c8a211422360c51487d70b46284c252852907b2134448a8953126a21d42ff891b14590a961528d7089c31f8c40e42a580ba022c2dd82a50f8a1efc2b942a5859a360c51482a50d6628643eb8740854b360c51484790b76022c026881f10be1cb45df883f10d20a943eb87d91432284c270864e854b16ec41f82cd011601344c889c30aa6284c252855d198e2864327865107ce0a9400983b9034e07a43404cc78aba28446a78bcf1a5924ce4b48932977f01346c1872d144228a402d805d0eda19f423c82cd09f616ec4e1805d0b4615745098a1108261f641dc864f14321a7c15b485f88f2207c50e8a291056149c16685bb00fa01ec2c98c950f321d3c51685a30ac215745098a051422331c3ec82db10ee217c50783110636282c5df8a08998f1f642528d31141221dc5a5c31b141d0a96152819d16961f2a64dc09f19f92eee2128c190c610b361668a250116326a5bbc6050d1e356a47ec97912d223f2166ca15059a28b46c18d3a91d714fc5bb457396ea15ca321c8f311d50b362dd85a514521f3c2dd883f1b0a288425f808b00fa01e402c89c300ba164c2d18a130bfe21b443485270a8a1524399874f113a1d245088a051436287432187f90d2e331c6688a1912d6254c4a0866107e214946c582cd01c21f2c30b8991138600545dd8b6a9b17004404482a69b130b6c08346ef8dde0d0a5ddc99113862eea6c3c6050e1232fa6c2cd8310fe28a26c1c5a50b75360627581089aff063c14e4d7d8e9e33026bdc4ff0cc235ce5b18920987b30f41d645bb8b7635c60458d6180fa01e42ff4d1b8c2a) (q (ReplayFast.packedGroup 6 0x385632182ba9c270c9c4104e11862e207a458c83710ae0d7c38f48ab916222aa707c28903a93836229888f120d382e70582ed05f229a2705ca4d05c6293a104c2090ded38262f085e30019381e23f8489088938166fa83c50a41380e10b8d9e9c0303142824dff95221c0c5464dfd829204826fdc303007a079a6fcc249049a06026fbc1cd0d0937d601c80350a4137ce0a680e69be314c46954def891210626f6c82d10562ba2254c60d0ffe12a26f5c067091203842904de59bca37a6587870315f9379e39a86e29bcb2c3c6ee8afc82fb05f450c4de39a76378638186309bbf25c44ad8ddd8c0e18c26c3cd8716121c0c57b4c25804a30926edcafd14ce2c1c54c8605100e1c126ecc02500460aca6ebc4bb0c421f2a6eac14d01c536e61ef843e9b4f05340744da38d421aac57c404780ee011a6c3c7010e122bd26a9c9b5144a015261bca3d018a2a2a5ecc45b0df52dd627a813509dd2d4e06e82d2843f087c3794a038776371a054c7f5001e0a140544221807200dc342417782ee08824ffca31062e29a24fdca8d062e28fa054c0a913ef0acc11681a893e712e422c857513df0fa427749eb831e0a624f3c4590795278e3f3855713bf1b2c41142258de2089437d42218442069a4edc18d12dd15b63ee856c93af1a3c6a949d38fba2f624e7c7d91b0d272e4238b74938f14a45a949c38d1230da4b3c7ff12cd00564d980149383269c4e749b9934a272a4d4c9a1138d262e4ce89c2930f26e44e04981936a261a4bbc9bd130125c64d7897692d3268c4b84961933225a24afc99312c125764d6895e92b726ac4ae4955932a256a4a7c9a912a901ae4c8806a928326444a748ef931e2502019c021006500a64c4802880df005c47740478042011a021c021008501160108044803301bc015801880d7262c035400d801a01aa005c00b00d50026004806a802b27dc00a49cf93c600524e5c9df0029271e4eb80149387274c00a49c193fe00524c3c9fb00292606501801492ef27cc00a497193b600524b4c9cf002925864e3801492bf27bc00a495d93d600524adc9cb002925564f38014929f270c00a494193820052030c0610029017e02f8014807300e400a4037806e0052019c033002900a6014801491df261c00a406380c6005201ac0350029000647780009123253c448488f92c2223a461c961118522c64b088b091a325c4468492d92d22552494c9771281249e4bb8928914f260445348f39302249a45ec8f31179248e49689228f6b257c3da495992ba1ed24aac9590f69229e4aa87b49127256c3da4049914e0122000c893000122464488000911f223c0004b8b8c4621145c54495894a1252452c80711490ac63f182b08adb181c2b64b4d90022d325cec8071739367e4228da29b2720146d34d39901234e23bec6a70ef9354e3ef8d5299971f746654d058c0a34125ecc68d17b1031e01680c6837700bc0dd4ce9871633a26c3c6931b0d244e3e6891299b30bec66c4b75898e2dd25a9c7dd16a533d63ed8cf49a0720246814c378ffe30da669c7dd19a5325603d8c9498971cd462549678c1a259a6c2c3291b7132f63448d9e995300e465e49538d9a254a643c2891b252e363f28d84970b0c3c64348e18d1e23823a0c83d0e81255e3f48956892f187c654425980722e32066c02d019901ce039825884af186c5c2415980e6095a038c07102b1064e00e8192832b00740ca41bd805e06f21eec01f07b90ece00f83b280eb01d424b4b87906a2da201fc61f170d006600c803e893301d424c4b718f862dc25c0c82b1701374e41e8c5891eb1f9c47a4c438072310a692c6c11a4932c601a8cb0883300e420c44138072104a20bc039082d105601c841487d7009c1f540478066011a5afc84116bd128603e84a08163008c05840b5804602d2059c023016502de01180b684df01ec137426d80f609b20b3c07902cd010e0198042808b00cc0224451843611425bfc03916fd038601a80e081c700d407140e7806a039a072c03501c9076601b81d883a700dc0e940e9806a03a21f3c02707cd02e601180b884e301ec13841ad804a06b20ebc03703ad076e01b81da83ab00dc0ea4b4190862d021f6c02707d90fa601383e887df009c1f741ab804a06aa0d4c0250351069e01281a6996b009c65a4db18d9a36c26e8c2871b39373e020810e9b9b10443424dcb891a11fc3cc4dc98f2612043cd4dc78df61bc410787309b571d3c6674953864a36aa4a6c953129923664b488d8929325dc4a44251840e09426e2c71900a9370e2e7886c9acb0fec6b24dc18b7a12b427f4dbf8f5e18c26dec2751012031417082bf1a9a14126ddc0bb057d228e451888d911a0002652c7eb194936e636b8db78ac6209232ccbeb057d194e32987b90cb136d63e0851e9b671b5c2a588249b631f944114daf893e1e6a6d3cda70cc136b63f286cd103d36ae3f2881e9b5312b45634da78f5e140a6d2c49f0f31308650989a51841368e1a18129168d368642186f29b3f18143ff87390cc535e66bc86629b3b07241684d9b9b36200c4048ae29b372a244008a989b331fec3fe8a889b2f2c1c4008ada9b27073c16c4d7b80a61caa6adc23102520152498c61f1261340e06285310a0532f61c48b7e8b6716cc02a4c97856604cc0594c8786fe034c1694b8f971e3096013865497b3) (ReplayFast.packedGroup 6 0x26f27c6c2db134a12943e182730f7a1f1c0138007000a000c0128ed50caa1b2c35986cd0d8a1c6c34389a312ba255400a89af0a520fec306873512ea16e42de89bd10da0d9c1618573133921564d385af134a000c00380050b4a253c2c987bd0f8e009441085610aba179c4af89a31f1a26ac42a8ed49f1b1ef44108527103e1dfc2de8f7113791dfe25287dd07b2134448a88ff11962d6c4878c510d0e001c0028003138e34ac4d6898b0d821ae413f8955002a258401e8e5705ee063c729877f03cd3e2e003800500061a1c35986b90d8226ac00a8f4112a93e261a589a89f03149c0038005000634ac67584ff131626b41f88f809f0f1c6c76a4f8587b2063c6654f83983a0a627c0c7c7058a206c3404f718f863dc26afcd5f05793dfe143898a9c7b199c0618e3c9efb1c2400a4f7b8dae208a7bccbcd09a13dde003800500061ae436986d112ba255474989a29eeb18344ba4f73890a163a7b8c33110d93dbe14089989edb1f243de85411b193dae0b385ef028221b2675c80519d52cae39a8b2a9a1b14f46864f698e3a01527b3c0530e5d3d9640285031ec735cc3334f61900a0fec34d803d0cce311e623842a873306dc062880507f61a6c01e8d031242249446588bd0c86079407a839905813d7e36884469ebb0fec298803d1a063b3c2154c6190ae194409b8c609eb712942968ee09eb312942968f57813e12ac26b4f55893e11127a9c3b908313d4624f86009e9f238c41689289e9b24f43314f4b983a0a6a7a4c22306853d1e4418aae9e8b13d456a4f4384ea275a11cc7e709f105be11c816f04093cfe3eb82f1031e3cfa7a0c7df0c0e3bf469f4f3f9266236479ec6331e771ec414c49f3908612e478285a3024e162c4f9858e9e1b16bc3f3885704623c3402a4f398286059a786c12f02663c3279bc7dd07b2129c79acefd0c612cee0c48b3a9c9f186c7274f3386160b42798c29b179a1352797c5e10ec621c2796c14501c13cae30e861f12e10fce25783f30a053ca60e4831503f93c9e17988d912661f5c14b8299013602543d882770c6618dc388871307a22cf25a2c60d16893c96005800d00693c8e0b28110976b1b1c3f88bb507ca008427c86530b622e42790c7470cfd3c7e011802709f13c76290848918853a9e2a98ea69e3716bc2d285bb134a2fec54e4f198b7a2b6278bc165061e044278ac4a70ae12ed624f8bb49827304c07848fd91fa395a722c165061e3912789c4d71e232f4c4ac4f0f82ca17ea664c2f319913c363f185af09f218042fd847f103a10dc2504f0b894a2952784c4f51e0f10c41dc83e89e0b12e42d184f29e071a8469fc18f1a7d3c065e684d69dff17442e68e5a9dfb2d6c4494efb8a7a12dc6538ef10a3e03740584ef9805600bc4f48ef7831e078a166c07900fa0b342fe435f8fd60d7c779c6150e36009401386569ac33bcc6b04ef58046009c4d285af09f13bce03c807d01161802778c7ed0b5e343625b84f2916305942a48d0c86bb0d744584eef8f761472776c031005a140a775c60d12513ba62d28ee78b8a17ea772c3db0e16394a1afc83706be329275cc6131d713b8e17c82f115553b8604f84d6965b15145964edf8cc21ebc27f4edd8d72208a75dc2891d753b6e1f287f10c9d06ce30881b30cc53b661dd83e89daf3b3c21249df8ac6277a76ac7e50ca2195c36583e69da70bdc6644ed18126128c27a4ecf98a223e2766c71319dd277e3f289de9d97129427f4d6d81ae153c6b64ec98a962cb275ecebd0b0d3b1e38a864e9d8b05dc37c4ec385123b0631187ca9d7f00f42144ebd8292163a75dc1cb05a1049e093808501613ae635a8c2a9d6f2d8c3344eb58e26276a759ca090012003400589609d6312dc27a4e1b8fce386a757c6050d1e18da756c00b12a93aae00589809d531f9436282a09d4f0c44752c7e710413a8e4ea89dd1c2e2712750c3e50ca53a7e06b810c9d3b237445d80f2830b061459e4e9b87c613ba74cc4bf0a9e38fa74bccbd1d2b2d8c4494e938c0a1df2748c7130e222cf2747ca790e6e29ea746c09d01ed3a2e1ec84289d131aec6154e878c1618244464e858fca184c711840f171d39a62b18e689d0712945714e818956340273fc8a7125e18ca73ec54f1c3139ee144828b12ed39e606b854d8a9a10242904e77839e104472d4e758f5e2e52739c3d90c6939c62a588f69cdf26ac38d8721135e1cdc4d94e6d95ee1cdc57a4e6b87b2134a734c6cb1039399e2a789929ccb269c4c98e63864e3932730ca350a9e387272fc56311ed397625285009cb7003400480369cb3185438e86569caf00f42164e558c261ac43284e53831e18d26adc83910ae356c2c54e51890a34b2727c7470cf939362a78820899b0a743d784cd0c6d392e5e3829c9c931acc6474e4795461acc5524e4581ae042a721c7e70a82207262acc17183a18dc62a829c9c8312dc2a18e3f81ae147a259c4b3125138f60da81b3115138ee24887969c731954327822f034d38de39087909c6b035c1694e33836e12a2718c48708b538be24884249c5b074c715c01302ea2e3a714c3fb12e9389e24584129c4b0c9c0214e238c261acc33e4e2189760f8c1e54e1f8c26193a70ec82106220c5c51a4e1b8ab6386618b88209c2f1f9c2ad8e1291ef1afc40e43dd942e0034004800b129d00061ee800111ed))) (q (ReplayFast.packedGroup 6 0x124c4554f4b800e00140018ce513561b344aa86c5002a1ef416184fb1cca1acc4ae8741130e1f1c0128f6d1daa1c6c4d787350c1a1a1c4d287e104e63dfc0db88070cc63d2c49e4e65800e001400182f105ee39944d44ce599ca3c060018005000e1d04733c34b130d37ae1ec87e1172a0a743d78f0096ef001c00280030d721b4c4ae8b7712a933961618f6d134a09cc4d08deb19ca3e6c4d94deb85861ef416d82f31cce2082672c8ad13460b0c7b689a507b21a1c0018005000e1d044c387e10f8609cc3de8deb0d8225743028f9712be027c29b8ce50c621bf442b85931f3312ac2694ce58fc209cc6724f978f7a153c7bbc329104137ae3b988ad13460b0c7b689a50c4e1a1c0018005000e1d044c387e104e6255436d818f1a620f643f087c30f7a1f1c00380050006394c69f86fd12e2215c19b86f30df21d6c2d2845a915b1a1c0018005000e1d044c382c31eda26943f082730f7a152c36586d70d7e1b4441089ab12aa257400a82db031e0a1c14c899d0696236c0db89a1119609540f0474184e6001c00280030e8222b46f589690d961b5c35f86d1135625544ae80150e12275a6f5cf9d0f7a20841618f6d134a37ac4d583d9115a1d0434387e104e6001c00280031eee00543848f970d8225540c78d311ca53e5e0038005000600541618f6d134a37ac4d583d908361d044ae86db139e0ca449b895f17a6027c7cb4deb88363e743a08007000a000c35986c5002a3e6416187c90f7a001c5dc8e631bd6147c28e8cb100ce10526f5c7c9000e000c6f585d1082a32c42904f9d8a8e0b0a7cac9cf12b93e3e3de88209d3f008c0108e9e984b21d400a474185861ef400380050006309416d88230a9e1d044af4c258f7a0b0c5f68c249da717142c58f2d183530963de87c7184a26ac1618f6d134a268c1ec8ed311b623745ad8bd31f1e3e544ca8f970a8e208a7cbc2c31eda26943e187c9000e00140018329062a257c29b84d30b26165c4a785c50b16151c796851e9f2b1ef43e38c2513560b0c7b689a513460f643f087c3000e001400181dd031e32447298eaf0c6e1bf43848703135a1ebc4d9897109ae1d1c29386f30cfe208c12282c503a53e3e3de82c31eda269404f89930a9e2072769c7bd0f8e30944d582c31eda26943f08273000e00140018ed3013e264c2a78823065227ac4aa4ed385863db44d287e104e60a6a161c2730f7a001c0028003134e0b0c4c38f8f1f2a26943ec828112c23e5c4af8ed313563e744d98fa1103a15744d183d91eb13e8604f8007000a000c35c86d10da625744d18955031e3e8414e4ed3800a000c003828112c23e544d28f9712be269c16189870fb209cc3de87c7004e009432a86cb0d661b344d1895d12aa3b4c7d0c3fb007a1a1c04f852d094a236c46a88dd11fe31445e988bb085633ac26a8c8d092216e42c981530bf93e760028003000e0a044b08f95134a3e5c4af82c3130e1f647c789a704e61ef47ce8f5907b225a47cfc55d10393e760018005000e0b0c4c38709050225847ca89a51f2e257c4d387d91f1e09cc7ce4e9d9d3a0a727cec007000a000c7ac83d912d21b5c35f895513ae25727cbc0050006001c14089611f2a26947c782730f7a158440e8f9b1f2e00527cdc6c51eee26aa7cbcf97000a000c00382c3130e0c9c7ccc88313413e5e2b0800300460084088810d02ba0a1c0744f958f921ef42a98d8c9f2724bc3184f919246340a7c7cf6f115b0b6c3de88ad120a264a456c003000a001c3a0c2e11efd0b0e4d387bd000e001400182c30e8220842b0895f115a3dfa7c6c3fb1ee3183459548ad9ede0d2c4d082e70f7a1f2445689a504e6001c00280031a4616e45b88f71129e16f44de47418f7a1f0c16188570dfa1f2445689a5134e09cc003800500060b6c15189610fc20a1c4ce87410b723e3c4a78f8d1356348c4c98561065220744aa8687031e275c14c89ad11b623dc5ad89a307b2394a691c7e1094a14b404f8d231a553e3e3a087bd0f860b0c001800506720d2c4d087c9000e215c2e4858f0b8e26f422e87170efd3a5e2968d388e83000c00282c3050e001c3a08b71129d1d0616d80050006001c3de87c305860a8c4b082730f9222b44d289a71f1a26ac3a0895510ae1bf44eb89ad06960cac4d08f710ac226f442acc270eff21f400a4741894a09cc003800500060c541948325133a257c4d08f710a5a26f42de8d388587269c3de8007000a000c2d785a5134a253c42a8f8d13560b0c4b4855d103a23dc36886d712ba00544aa8741004e008400385e91bde10fa3a0c7dd094a0a1c302880504e626740db8f71137a20c474b42c38b5e26944d38003000e00142d2894f10aa3e344d587dd05b612942c987c304e61ef429483d909a2243c59b8c510e8220742b085e712be1dfc2de89bd10da0d9c161899d1f0320245ac477f8f86001c00280031f0234ac400898b137a0b0c4364741934e16bc4d285290006001c00285a5129e21547c689ab0b26008c010881b0e8216e42f5877f13260c5c6d381088e83215440d86870b26269c2d789a5094a14a40018007000a16944a78f8d13560f643de8f8f135a309c360801512aa3e4430389710e8226f42de877f13260c9c43e89a09f23332c0c782a313313e3e25285290fba0f64268890f1732201430283fb138e19842de87331982) (q (ReplayFast.packedGroup 6 0x268c1ec85371f3101c60038005000601c473340c1894e1f842968cdd0b7a34da03fc18f19720a72038c0050006001c1b889b5068a25844ce841d137a32444dc87e70fb620a413a8803072e26240138023000e001400b80031f9a154c7e984f51e3e3c144af84a3096e164c4a78821103a269c2de8325018a25547d189a30a6200f4695891d124a30744938929117a190c67a85710ade03cc07a80c1057e0edc03f8071036222fa648c371136a10744de8c910a4e3a444d3852d19553a460038003000a3a444b48fa31fba30927d1c007000a000c7a6c6d118493a46293853719573f4c4c94c91800a000c0038371136a0d144b087db083a26f44148849133a09d44018e9113563e8c4af82e1013e3f844d18fe70b72324436686b312aa257401e81b71a2202ec06289c10a8e013c003851f0a4632ac20a847d0bed34460798d11057d32467f087e50996200c0138007000a000c0128c8f171e2fdc4ae86030c2a269c4a989af094a255439e8929192206dc7a64fe79fc2268c3f28027000e0014001802512a625547f38c8f17ee25744d381b707f636f27f3c007000a000c3628c249fc31f943658f9e9f470dc47f189b49d230014001800706e226d41a289610fb610744de899d04ea3a4449c88df1f46255416f89ea9f47001c0028003064a3f92748c0050006001c1b889b5068a258420e89bd133a3e8c4c983271fc2268c74889951fcb3f7c6124fe38ac23f4a748c3d904ea263c4c4801705be063c3538b951bd6394c3058609014202647484fe1864e001c00280030ac630947ecc6d110493e8e4ce80050006001c1b889b5068a258413a841d137a0b8404f8fd9135a3f844aa8deb12d21afc013802110ea26cc2ae8fa29bd7063c3538dea9fc3001c0028003064a1b046728c249fb321d44d98fd9132a0c947efc6d319c93f66302809f05c21f6c13a8803031e06dc347829d11b623545b18b370cc6217415d4fbf804e009434386991f7d0dc620e89bd10e63f62060c80306e2030415e4fdd804e008424f8545088d3f6e01380250d92194a7ecc007000a000c7334ef58006001c00289b90fda155477a4fd7896e36327eac6070c1a26ac5d989ac9fa70c9c7914fd18fc6001c00280031372154c77a4fcf9e3e1eec2784beb97d60a6a791c02300423c8a7e6c02300420b6c17082e3132626d47e5c5611e4510761bd841c9f931edc435441d883a333a7e3c643057d312e013802318953e467c888e89f8b0e942fd4fc3864e24127e0c7c110d13efe64789ac9f7b177c436441d883a21047ddc3851f693ee61fd8d029f6b17544364f418d423d027cbc7c10f6e3eea78dc38510d910764ce8007000a000c7da875707061d843b28841083a3ee478d87f1134a12946e189c09e3721b425180270046001c00280031f5e26e4625cd8d0bce13da20ec99d1f6a1d5c1c18765048609340038761135e001442086251f8201443958c4b1f2e1ccc20e4c4b800e00140018f1a883b26ac0038003000a257400a899d1f7e1eec7de89b9096e269c0748c4b136a10742a987d71dea261a7dec689100e18340108007000a000c01287dd083a2f9c4948981132a25947de81f710260c8c7e14fbf800e001400180151356257434488070c1a033401080250f961f3420e8be7125226044ca89651f7e07dc3f682db064626944098fc38a72257a7e0c0070006001406684a30f9621b47d789b90fce1fb47df89809f5f001c0028003094e12947d74fbf800e00140018fab9f5600527ddc53d1b193ee60038005000600544ae89af00a23e5c7dc834b0e592d9e40381b71f762d9a7dec0cd05b60b8c6ec4fbb819a0b6c16f8dd99bb226627dcc027000e001400180250ca6399c3438807019a008c003800500060094415887f136a1f944a9895517ce1f6c4cc831b0565107637f8689100e1834010802517ce24b44948f35132a254449e83250cc207f436b81f71346094c20e87809f6b01ac2468fad86f622ba78dc82b1ccd312e3e88689100e18341cb8007000a000c494887f127a261c625885712d20d6c78d85931f6a258466c895e9f2f09d41a28998819b3eb40028007000603344c08f97002a22147c44be78e6a18345f34fb7800e001400185930b4a253c25384d49f6b008c01081650abe04227d9c7d31a013ec600380050006181c30289710eb226b27d7c9c10bb2253a7d6c007000a000c7cb8015019a26047d5c87f130d3ea63e1837b19f13e9e10a86f29f4b0db415d4f979f4a26840038005000603344c08f9710f626f27cbc3311f2d3e967d289bd1f4e1d5c3aa806b070a3e5a7d3c7c31a913e960038005000603347d289808c532f2c494862909a13e964398e6699cb00840128ce49f47127c2234fa18ba62e1a7cec023004205740a581069f2f1f0c7bfc86b10da3dbe3ab87551edb17540354f4b8e8221a2780c87b1301399674f89c099cb09ac10048ad8e2a195a455c9a50b2e253a3a0c7570eaa01aa066c0cd1edd124e2a38c1e86d319f4340875303a50b0e304860b1685033616187bd17ee3d2c0038005000633944d586cd12aa1b1400a8f01134209543de82c309f63994359895d0e82261c3e380251eda3b5438d89af0e6a183437e88ad13461a1c4d28273131e262404f80991326153c70c899d036e201c33189450b3a190c4a882bf05761e0409d80cd06d2) (ReplayFast.packedGroup 6 0x39227cec071019a008c012830b056501460288027004a194c32a86150e593e6e3df8071019a0014435886d0e821d5c0a68f9583aa0b625dac38b00e126464c88023000e001400180250a4e3e544d3852f0a5625a45da89b89f2b149c0388fd7134a14e44c9830f1d3d376606682db05f237627c3c071061a1b246724f6d8e423f6a78fc09f12bd05ae0b8816b05313c063588c8e88df11bc24c4ce19d2221ba456c027004a22b24ccc3511106261a0d8c15319c101c60d8899900e22684003800500060d444c3888310ee26cc4de88411b2a3a44434886d071e1d02774c82b1dd53a462e98f6c9c2b20d42d285c90bf621b40a081669bfb20d44c88007000a000c25184a7094a3ebc4a789c10a3a33044368ee9183604fc5bf4da78a5a34aa67ac007000a000c29c852b132627042e08cb98b9e1d04660499d894e165c26a485583160a62382c215068506c6028804f052201c40d883648b831524011802102ba035408441b190aa26f40018007000a17044e087050b8a253c41881b113263bd42538071134226741b688030fc2152413a82dd10f621f44da89b30fc620841948c2719ea25544ae87b5036e3852382c83b00e226844ce8855137a0db440181b11326000c00380050b8227042a4827505ba32e405d82bd11ce2d8c6d3851d07e237f44ae8f01019a001c00280030fc62084194881d0f96255434386030e0937f6066887b136a1f8c40e866f0f95369e4ce827510aa26f4401807113420b741b68cb901760af447181b113263bd43f08003000e00142e089c10a921eec25184bf129e20c44948cf5800e0014001887b10fa26d44d9881d184e1b1478f4cb990aa26f40d889931dea000c00380050b8227042a4899d04ea01c44d082dd0a3e1eec43d887d136a26cc7cd881c9923085437d4b67849e0e5242ac1b11326000c00380050b8227042a480231de2267413a85cf106a33044368cb9049e21544c08b67192203ec06a8cf50bfd32462a4899100460084084852302ba2dfa5b3c1b11326000c003800500e226847ce8741110a005242ac007000a000c01287e3120a0ca45b389548b8306c44c9899d04ea001c0028003004a13ec7ca8e910ac23f3419489550b8226f464887e3106a32e442a8cc116cf2d9c3018fb11faa26ac7c3897090ab267413a81b113263a440038005000613ec2b08fcd065225542e089bd192237f43f1881d106a3e544d284a5101201c44d082dd019a009c01180210b92369c264810910aa1f2c2f585f11bde215c21f8f9b0c7a1b6a65cc0cd009e000c1b3886d10d6174c2ea85c9197137f641a87ab1bfa21b41b38b669bfb03340278007000a000c2e985d50b9237f4035894f106625c47c5c215071a0d0a5b3c5610fc620743438835198221b4399824f16ce26b4613876311ee01ac737c4a102ba17fa5a8c5930bf51706038829100a2013c1b28071134226741b68007000a000c0d889931d2213ec2b08fcd065225547ca89a5094a1f84404827505ba00942e0894f099220c42de885512ba06dc15d88e308ee24a44c186030c0a218c4d58e6f1da921563f180cd000e0014001881d1f1625c441b8b508b833a443f18071134226741b68007000a000c0d8899309f615847e6832912aa3e544d287e1101209d416e85c1057606dc42a89ac8b831f8c41c85a510ae001c002800311c6307414c818f13561c843bf4185831606121fbc5c107ee13fa748c071000e00140018e909a6f34dc4de4f958362264c03889a1000e001400184cb0aaa3bd44c38eb10b46253c41684ad1f2a36343f3888113013e560d8899309f63f34758859300e226843ed899d101209d416e8027000e001400180250f8a1eec44089b51f2a0a641948955031e26ac32a86c51f9f220c00a4fcd804600840018fa3821a04447ccc13f01d13e560138007000a000c01288d511b2229c4bc884d11061bf44d98657184e3c7e4d5860512b93b4e36088229d63009c0118fce836301c40038005000606c4748c981134239ae00380050006221443d8881136626f44c38d37906a3e846ca806b071e3ed267bc8330c1a256267ac48100d532e66fe806b04920d0a45fc541117d06c64ce827500e2268416e8007000a000c0d889a7101203146488fd10fc2027c2968d2306e20a6c65585b90b2623744b488bb0aba03c40a985fa99571294296809f0fc23d6414d88d511ba314445d8cf6992301c4028804f05220d92255c6d306550dc604f852d095633720d8c0eb000e00140018547117e26940d8859306e21edc3dd87e3130e165c769894e86e3151c45f89a5013e1f84075899d04ea01c44d082dd05220a6c1b889ab076b208440e86cd06550dc62a388bf134a06c42c9809f0fc203ac1488007000a000c46d8b5b076a0dc44c343b591ba2f4c46d8b5b01d601c400380050006208440e832b0d0e1b0436b895d1346181429b83d909ae18c425386fd076a253a45fc02700461f9c75841b180e226840018005000e06c44c387db0a8e03ac4ce827505ba027c14d88db11ba2d6c5e988bf13561f941b848bf800e001400183b712d2220c4d9841d8da23f721dbc5371cd50dc603889a1133a09d416e8291000e00140018821103a0cac7cd86cd0dae1b0400a89ab1f2a268a0d8c54701d6267413a807113420b7414887e31fa2208440e87e1013e0cac36686d71356))))) (q (q (q (ReplayFast.packedGroup 6 0x8401281f7038a134c03585cd1fbe26044d68ce50d0e22c44af89a706b63bec4b089a505f62e7c04f8c1289a701c4066837f01be0b4a20ec0070006001401080710b8226a4458895f134e01444d581dd083a26043e886a50606134c4de88730fee26bc4c388130a7a15141ad8965134a268c4b08c17013e37aa269c005000e000c2e089a900e2173c1c084d31f2a1d0443749af800e000c002802100e226a4458895f060601444d586a50fa2269c01188730fee261c409835b1de225944b089a5183a3fca269c005000e000c2e089a900e2173c6b7441d800e000c002802100e217044d488b112be269c2a3841d0622124c412896105ee134a2e0c07100a226ac0038005000617044c3888110ee26d44de88bf0a8e10742e789a51846268c6e98961135e181c67a895505e22ddc04f8993062e3efa67ac071062a32e6369882496ef269c02889ab1fee1ecc3be45c180e201444d58007000a000c2e0895f197226f443d89b50a8e10743f18fd11846268c410881d0fba25841ec82db062a027c5bb8955031e315a65cc8351b863e8462645c180e2008c0108007000a000c06b85490b82043418b898110f632e44de49a780e2001c00280030a4e269c4c98e6513023c8c4e08e9f061e2684440888510f6261c4d989bd19ea3bd2791c007000a000c7328981134e264c29589b91dea261c4408fdd135139964d389930a4e01c4003800500060c5c70c8f9b104a1f8c4d289871cca25a479186d11f9e26824d3c52700e2001c002800301d6269c4d2852d0a6e14e44e08969136a3fd420e80151f2e26a45dc87b70fc6261c43a89909f2f001c0028003002a0e5c441887d130e26f441a85cf1b8633047e6875f1899269e2938071000e00140018fff130e3e5c4da88bf0fce3a9c4d3881d134214c444189690da226ca7cbc003000a001c7ff898700e214cc4408873138226a44de8f97115940067df89bc9ccb149c0388007000a000c29b85291cca264a7eec071000e00140018ea7130214cc4c9830f1fb93ffe29385af1d613e9e422861b0eba3e9a7fec75910d53fee0a280e29ff31e142fe4ff78fbe1a9c1ec8bd11bd53fd635f8027004210242a584429b1b154c3f38d8c9fe7063c7f54fef80a2009c0108fee9d7f1a3c1fd83d91d7d3ede02780270042001c21f84191bde019c7db4ff1893e3d7a7f7c43f0886127c36c4fd3807a3f4a7f6cfed12bd3e5603880cd000a019406f8f949fdb26947f5c09f052d3fa604d82969fcf1b546724fe5800e00140018fe49edb01c4066838118fa3db40a682d29edb01c4066838118fa20d4168886b049a3db27eec5551e453f562568fd489a701444d580050006001c78089610fbe268c0388fe312be3a9c4d283d9013e3f7449b893917a6237c26984d70b26128c3d984a7094a0a744a789c1031e17142a389950a3a17dc779847d08293f760038003000a3f8c4af8f0112c201c475389a5013e01444d583d90fbe1a1c5bb80151bd62654779895d139e399a6f5c18f1bd61ec45ca4fdb87a2182431b4c4d989a01c27ebc1af03f93f562de85009fa70fd42144fbf80e203341c58841199e0b44436824d1d210cb63f3832c82d705ac4474f9b9c3601c27c3c3fb1ec93db6246806a9e971f8c40f4f298f6e21b2780c0cd004600943f482b29de701c401080251c931b0479449ad80e203343fc87f7135a26f41c08d9c989712942814051800e001400180510fd61f944c38981189637f643f80149bb3161c24686f084e309041384c4b800e001400180510fca26043f589870f6e01c44408873135226f41c08f7e932326f4456c3811b8522ae06b8549183501460138007000a000c0128051130237f44c3887f13663c040038005000601444c08dfd130e21fc4d9888113523e1c4aa8dd91f7e01c443989bd070226443e78027004a25747cd8b310cae195445689650dfa1e0c4d78bf910d621bc41587c1107e312c455884c9bfb001c002800300a22604013802501ee26cc7b687210cae39547c480f7136601c443d89bd1f423e6c626c391072601aa07bc071019a001c0028003110a21e44d489bd106a31f41c08e910baa173c435824d05a20b6418780e280a301c40278007000a000c7ce8e4912c225747a5801500a23bcc4d7860d0e6a03dc18b83150622257c4aa89a10d2a21f44de8fe11fa220d44d187e10a6e027c01e8dfd0a8e3dac4d383fb094a31326fec007000600144af8fd10a6e00544ae89af0e6a18346fe8fcd0b72173c71489a69f9b20d4038804f198221b4127876b072612047dbc1670bfd03de003800500063d2c00a8e4912ba014477989af0e6a18347ce8961009e207c6d688210d0e1b2c4aa8527134603dc4d0887d137a3f442a38561106a1f844d3895f1ed60fec252803d013e31365958975127a250c2dc8bcb12023edc626842a81ef26bc0038005000600544ae85270e6a1834003800500063f8c7e8854712be1f8404f89a705ee00f41fd84a5165625d449e89430b722f2c45d89011f6e03dc215815318990146003800500063d2c00a8e4900e203344c38051110621d436689a9137a0c445dc89050702151c16882d303aa01940714f4b9c9201c40138007000a000c0128ea9171a1b144d087210caa207c4c387bf062a21dc4de8f9b07220e4c7488f4a9f6335cc2814faf84960752724c027004a) (q (ReplayFast.packedGroup 6 0x356a4c7c0031ced26260018e5a92db000c70140618006018202fc00300bd00d6001803480c7000c0314037800600da495c0031be900e600180388443000c11048bf800638122dac0030b6922460018b908b67000c2d947ab8006367a3bac0031b891d060018c968e4b000c651471f80061c92355c00319491aa60018c848d4b000c5c9405580060152314c003168d119e001871e8763000c5a440019ac225b445d896318a225945e584a50a5635443fd87d500fa01e403b805b00b201742af8a05013e337426b8593079a13942fe802707ba16e405f84ff000234820c5cbcb1a02129426b846707620f342c98c1d07f60f6450d8a190316285c272c07d00f234620c5c613137e01b44c6899d0b3228a43f5829b052e09e413b8183111e195402486b70316281a025c4cb009a012c6a9842f00ba016402d83dd095a16e46a885270ff61f5427d807d00ee1594502809f09ca13fc6958501141602fc0008441079a135c5e58965102635043558a0f140e0c346b44001813e106c2568d510ff61f54343881319b225942ca85991796307426b83b1137e01b44c6829b052e09dc028800089cb01f403b891d12462f2c4b684d710260f34272442f80ba016402d83dd095a16e46a885270ff61f5403d807707e213fc48e8923183a25b44098d410d0e1aa4348869d0d56283c5088a1b1432281c2a8855f085e32bc3f58a13140a323c505809f0306316a2d0c527009a012c2a8855f0aba284c5028d530b2e027c7d9446985be3d0a20ec3e909ed0d760018bfa8363000c59940f780062f7a066c70912dd01c630d868480d7000c1ae405187b60f4c59d402192de276c01040278a0206c40784023831a00860c38b3c802f000c01b803504e609d4631898a800f0e04002c30d05ad000e0018005000e01c40138017004226f4066898101ee21ec4d989a900460c347f34023800a000c0038027004226f4066898110f626a41ad8961002e03dc4d9849f00a226ac011895d0d161f44302806b100213ec4d3895505f22cc44b5896316c6314420e8fef07e237bc33085f710b616bc2d284ff134a129c4a7441d800a000c0038027004226f4066898110f626a41ad896100a226ac011895d0d16269c3e882f9166225940c78c1d002e15442af8fec819b005c0138071000e001400187e3019a26a42ae8bb8819b009c3f18021137a005c43e89b301931b447cf4023802e009c0648021137a009c0038005000621ec7c440218046005c0138021019326d43f1804f8aba23da011c027106a01c400b806b09f60144066804f000e00140018021136a1f8c7e8855d099638645dc8e151f6e132424d87cb189a1894435886d0ec23a42010c027106a01c40038005000603dc73589b3135231f41c08020802f009c00b8023134239ac7e889b4804b1ccc67d40238696009a00bc9a300a226ac0038005000610744c086a300d61fec1ec84a50fba009c4d38071002e0b6c40989651796135c73589a906b60c3c78f8960802f009c0038005000610744c080f71366005c4d0887b1a6d00867b7886a802f001c0028003083a260402889ab0d4601ac3fd83d9094a1f7401389a706b63db44b089bd002e257c17d809f173e319426b4017800a000c003802706b6258420e898101ee26cc02889ab0d4601ac3fd89a7004600840b28107017600944aa82f9002e03245cf402580e20084012826b03ee0b3c1d6401780a226ac0038005000610744c086a300d61fec1ec84a50fba009c42489a71312005c0c782f91ca63f6c5ca8ff7173e1eac3d8860b013202844b28963112218a4628892b08d23f542d0441d804e01c43f1841d1326134e2b08e18883b00140018007004e1f8c7ce896100a226ac1ec806b094a1f744d3809f09ae10744aa82f71fed107648a8b5b121e2e6401387e300e201444d583d90fba01ac003800500063bcc18a895d103e18141fd88050d1a1b4c31886610eea0052013c007000a000c4c3841d134222044da80270aa615744d286a51345009e02889ab000a000c0038987083a268444089b500e2134c1858961062a25540c7831712be21dc4de888313661f5c4c789890046005c01389a30d4e3c9c4bc86a513723ac43f38d8d1e0a164c3e0894f105a213438189710e922ed443546a5800e00140018071130e10744d08881136a134c18a89550616258418b895f05b601ac4d38051135612942e0c09f1fed009e0018005000e261c20e89a1110226d444189b3004e00847f844d3800a000c0038987083a268443b9000883b000c0028007130e01ac4d38051135601c420e89bd10e621d44da89b31d4e0c447f28fe3134a3c044aa895f094a258417b809f1fee25a42ae8fd8883b01c400380050006134c00a841d136a0c447df44d380e20e044208f7e80d7001c0028003138201c40038005000601ac00a841d136a134c3db87e3130e220c43a89911351134e0028003000e01c40358015083a26d42a38c2312c222fc4d289a700a226ac4108e7d103a2ee416d831512be1a1c4d08955013e3e5c0c78c5711ee37ac4d1441d800e0014001887f01ee261a035c071000e001400185c113520dd40028007000617044d48071083a265418684d30042009413581f7038a3f7c4c0806b130e21cc4de874119c101ae0028007000617044d48071083a2654186826b075a054c06682d30176) (ReplayFast.packedGroup 6 0x1f403c8d830bfa16e46b08527011601dc02d805900ba213c27282cd0f9a1fb43f587ef08f20f743fd84ad142628647598cdf19da35445cf8a2112ca258c000804b085e3144508850109fe33ac0c580bb1436024c3ac81070d0a19f40f686de91e30acc0418740878b0f1420a48998e0618ca445c05b00b201742cb85c907b91b9e2978e288c7b0bdc14b45a1877e0fb220ec7dd0d3e328a0bec11f0b1d05ce03e807b0dfa1c0c0b9408b9ac205f430a8a190b4228a43df87b90116289415288570e2e288430d8a1b0d121b9c37e8603083a21a42dc84e38a4e154c2ae82cd1426284440284a50fba0fec44c441d94420a9403e8079145a1ce42a985470aba15842fe8a13142a284450285b9094a32920bec5a114521efc3dc808b144a0a9442b860300fa01e40268a1d02fa288439586130c7a286c40e8735083a284c2a3855d0ac217f450a8a11140a16e42528693194910760458a250f72168451487bf054a215c026817d0e5618f4158c553103905f62d08a290f7e1ee40458a25054a215c3e28c4f083a28b42718783103a05f41588a130aae18b427b42b19112286c2888a15189e28643ee82b11115138e2718d6091330f6427f86778c6219d660b891c8c5b0efc1f444e3811628942d08a29083a28b42888a1500f601f43cc8687189e2864478888a883b1684514808b144a313c50c87b9054a2164271861d0c3e309c6ab817d0cee19d420e8a1307da1f743168a0711320adc1808a148c5b01344ab81ab03ed10763e287b90aae1072271c5a11452022c5128a1d10b2313c50c87bf0f720a9442b86fd0c0601f403d805b00ba286c3b887990da61b445038a11060228545a6893d182e238467e43018a8e3582045c08b145a21ec2718a0e81171684514808b1442032e4428cf08117168451487bf0f72017466f80cb0c2e1864390894110ae022c4e585ba8197032c50d87f90b4228a46858cdf0f7e1ee403e807900ee016c02c805d1432360c3e888570dfa138c5078d610a4e05f405e896f09ca0b342fe892f16b60f742dc8c5112d612b42808b3101760b6c180893489c716841a58a288197168451487bf0196285468b8cf0819701ec03e874f0f2e1bf430e86130b4228a466f84e30d760fa46be85b90cb6032c6858d61142214bc3fd84fb14321f4440587c50f72180c03c807702fa02f427b8633142615944978b5b18a225ac72e8813017636222d0c07d00f601344248913145a168430d86130e5e18b4512887f19e62882316c5a10cb6184c0658a190c36244c51688490f72180c02d805900ba36345108883141e30046b085530aba0b342728527017a284c5088c8b07ba12941ec8597199516864898a2d0f72180c03e807900b6016402e8a1b0b422884441887f141e289444d82a51ac2154c7e1855d059a282c27285fd0a4e284c5028a11018a0f742dc84a507f61a4c7b28597138e06dc50c8953140d168650d8913145a1efc61e8a251102283c6b082cd0b4228142aa855f1426284434b8d27059a0fec2528d610a4e180c03e807b00b6016402e85b90b9225d41ee87330b2e1e643cb89c70c7a2862166ca150b9e0b322d0cd610a4e1fe43e787bf00f601e402d805900ba34045088551142612942d08a0b07020eb44368305061a17247598a0707ba1a642cb8cd88b4335843df8d270aa2284c252852700b6016402e85b90b9234ac1ee891d179616843164d0185de1fe43df86030d2e0fec409896b12c62d8c62886610e6621a443585b9070238045054c3d9436244c51687c70f8a1ee403e807900b6016402e82a51ac213942fe85530a8e15742b0852707ba16e45098a15142228144168597095a33ac3ec89c7123a28645e589270c2e18643628cdd1a023c544a0881f1412024c089830b1be60242489c8490c0601f403d807900b6016402e882910e621d443b8a251442283c48982a51ac217f42a985270a8e15742b085b9142628545088a05094a20046cf8eb31b1a286c1fd88b304ea371461e4d8d8c36184c6c64dc584ea0dd45054d9f894a1ee418d8957103e281c36286b91432286c6758ecf1d7d363635c8c949adf0444087808301d135a63fa80ad09e5356e2228f53088d354e13587929a8b1b4c6a0c315103d34de41e8ffc9a431bfc3714d1985aa3ebc16948d7908a235a67dccfb05650d3e1a6834f00a9343e3f982830c320acc3288cfb826633d6118805499cb0a34147898a99c31b045e444af9732314467084ff0a0a1d0c3d784af096238f2670cb9918a23b7a66dc52d1a8932962988e2899471bfc65f4c978fca186432b4c85826e0152630cc5b06a616ca62dc83b10ae0d5438f4c57926623644d98636989b127c2a885f698271af40e3c1c70cfd2fee3eb87111a1d2f7e3eb8eb4976b20d46178b971722178c78d4b97906a2e4e3b2838310d52e46505800b001200344c54b7796922ab443d8b1a969321cc4408aae968f007c00e8634967719fc33e8403039e00e2599c4b91ee632ca046c08d1ba9285e502800b001a00244af49bd84ea0b7415d49b5826602c24d9c79f1e7526be5368a7b14e21a4c1fd89750e6a29e24d6c86d1baa0b624d5c43907cd021e15980870e8107de03d807703f6206c0fb49a79a16336a001c0031dfd26960018f248e4f000c39349a380063da24d0c00318c126560018b969327000c78649918006))) (q (ReplayFast.packedGroup 6 0x1f6403e807b00f21e6c3cc86fd0e661d3c3a4889d143628741fd8697105625d433085b9127a17f45fc8593109901b62658001145201ec06584fb1ac201b4512856510fe21cc5108a2d0116286c35d874f1b49022e5028001145201b45128873145a220450782ef10fe288406587fb0996358427d85650a5a1f6402d805900ba022c34386c7112e1b544098a19140e25940b98c17179625bc31889db030e0f4c1ed88c1133a3ecc1ee859309c9022e5028001145201b45128873145a220450782ef10fe28842658d61019613ec2b2841b0ff6129429687d900fa01ec03c80771b4a1e6c3998749113a1bf450e8c951056189c04585fd0b2616ec2b3883f054a282c06282a9056e238c48e89650a062cc41f886990cbe110450382bf0c9a09d467f8200856f2f2c4a484d10dc611d41d942a9905634ac673891c854b0e04436408b800228a40368a2510fe28844398a2d00f6132c6b080cb09f615946d28749143a20ac03e879b0dfa1fec2528a050a5a1f6402d805900ba16e42e4888b07ba21344bc8973123e23cc69585011e2a282c05d811319d101b66b080cb094a2814296800114521f6403e807b00f2016c02e82a50aba17f450885b9011628b443a88771442283c036879b0f321bf41548a1b0ee233ac38a891d1432305c302868d197d0aa603d807d0f321e6c252852d00b6016402e8747056e11e47548953103e282c50382db06360314695803d1d66249404f82a3917a03ca045c5b9094a14b43ec888b05460aa45058d2b123a24845e58b6309a233741e683d9141228643f4808b143622243598a21103e220c5a5408b87f6022c34386c50d9a288450381b71eba0ba63bc866881171fa40458655103e068c16d831b140e0e6450742a9894a14b43ec889b141e220c51088891436271c6758a19123a1f943628bcb103e33745be42a380fa01ec40288091436282c44d8a0f110628843a78d4283ef1acc40f406d8d0e032c4008a050a5a26fc036898d0aba1b1436986b9142228645038a1b1d7e0fec25788f883db13143e540bd85ce1f6404f827517d602f20c5c30d1b3905e6263811f108e162a065ca1501960c0451240cb800228a41668cd6817b0db45ac404b88b2161a000c179144a07b4166805900b601746c184e507ba12b441a807d00f217f42e78179144a062c37e8d6101162144000804b017a0b6c1748b1d19a235445058a05141e28242aa82ff04fe281c3e581c91b3a2f5443380cf0d0a0f0c26440bd9432269c3e887fb0b72149c409896512c6305c59b8c5109fe0fc40658a1d017a341a065cd370eb201c40d7838b06ce016c02c805d14160d4415d82751d65021e35b8b228097062c3908a2102f2032c512400183162144166805900b601746c184e507ba12b40bc8a2500fa01e42fe85b91ac2286c671800114321c8438d8a21143a183439a86e7142215442af8a13009633f2000c179144a286c67182cd00b2016c02e8d8309ca0f74256807d00f217f42dc8d610a4e1f4400085550aa228145088b1d19d634cc598400194361814166805900b601746c184e507ba12b40bc8a2503161bf403e80790bfa16e46b08527142600042af8a1119d619d466940019426286c3028179144a1f443138ce3059a016402d805d1b0613941ee84ad0ff620d403e80790bfa173c0c586fd0b723584293808b00ee28142b28b1d166225944b18001182e3144504863112de34ac27f83cd030602f450583f119be09fc22086d90f960c1c043417983161bf403e80791b0617f42dc8d610a4e151c2a9855d0ac228545098a11140a129421784e503ee05e450d8ceb12422d8c1518a190d1a138a151c3fb189e1c6c5108a1d0d262caa0bcc835111228841a88a13142a129450886fd00b6016402e8eb30fc2027c0bc8a1907b21a7c2cd41799426017402d80591d661f8450a87e301161acc40f82db02f219545c783cd077a2dbc7ac41798d66284c02e805b00b23acc04f8a15094a1f8c0c1864d02f20a5c69288d51a6a282a0fbc835140a28445098a150fc61bf4045805b00b201743cf87b103ee286438d8a1d0c1a286c359881f05b60a8c7598f591a460f345058c8f1a4a05e60458e3902f2302c5b642a385520a8c32a8b8f077a1f2a0fbca13094a281429383d90c0e181450e8a1b19be34dc3ac8a210d3e07dc4978c51127507de5028635030607dc5038e5319f907de293808b00b6016402e86c11a4a07dc33e8a0b06a206bc1f88dbd1d6510be6b085531426151c50a84a50ac228142ae8a1103161bf403e80791b0617f42dc852700f601dc02c805d145a17942178a190fba0f6415b871714421a7c24a872b0c6218d430286390306286c50386c104011cae252893717a6326c26b463980b6016402e87b106a23acc17b8f58892b1f7425282db092a18c43d88f5914120d6c1858a0f1a72282a24ac4a5125e24dc6288bd31a56135c69e8a0a856f28641ec87dd145a1bf403e807b009a287439580bd056e20bc30386390d0e1a34497879914362f146288494885f20e45168a11142a1f8c045805b00ba313c38d8a210eda287439b8913085e286c711867f0826207c26283b90f96195415181e902f110be349842e92271a1c3598a1b085f1834652418b80fa01e46c185fd1ac2016402e818b144a1f8c2a38857109e31ba0c5c18b03db3554516418b9016) (q (ReplayFast.packedGroup 6 0x2f9e02081fe97bf09344d34bd581be147a4d6c8070fce1f943f187e90f7a1edc435886d17aa2b645448ac515c229c44d6824d17ce269c0a682d3062a0c5c52b8bdf1475269e00089a697cf1c0c3848add0e922b7a4d6c0010fd22f5453887e315c21f9c562880715121f9456c87b710da21ac3de82d105b20c5418b814d14ae26b451d868f001232ec3b087571b0d2f7e3478cba97ab1edc6e14bc384b21edc6e18ada942323cc78a8113068509663db886b100a28443db886d04b22c043ab85d512b909663db880504b228444048a8f10da1ef42ea895d049a0b441888bb391062a925cbc695172d0e66298839896b309d45ac4b4d8d662d325a5c6e116951c3e170870e819b1a240664b538fbe3c0a4bec7ff12f91da61458b528ecf1d9c0348768975f1f7c62a4b97900e2f9a011c6a71bd5007600e802280a30074028439985ca0e6224ac7dd09292df62968ebe86e31f841b84b6f8fc23d625b6c5311ec12d661708d22969b3ae47424059877e01625a5c7d71bc52cc63038d208cdb1f843364b2b90063e92387c8090e1d0fde40083f6819b1f5c066485585e22152350c6a11dc9276e34789da96471abc6fd497d8c1a25f245fc7c5117d24463f48910963b1fa45d74b038d1e2f7a55fc6931f191076303841c952b1d4c6094a63908a3e2a4cec7d91339291e4008fd4945b1f947344a298c3e37da512c8411b29235e31188d694431d640384a1d8fca2eca50dc53d1de1286630b8e2080f3120c03c46418c8218b250ac0891e59284e30d8f2a942328243db8a11091a21b2508cfc9141320144048a0907162a3a4aec00100160024006895c941320241c58a090ec61d941c78b9094131fa4404838b14d21f9c54387e5151a1ee4504838f0f521e9450789bf070619fc54186c10d7e293c54282f10ef928263db85d310d1280e3db87b910d21ae4244867c931300040058009001a26a212cc80510121fec503825914061f8c582838b00021f8c3f48a7f0fce2b4c3f28afb0f7a0b4c1688d9d03a2073c5328fc90ec61d643a78989161a2c4c06986ff0d4232ec5244a0598e6283a501c7fb1012281c1c587fb1012281c12c880516062c5c50187ef14fa1ef41688a051dc62822505c0891ff5280e00087bd0f6e2e5c1c08c7d05a60b44435814d039e1d8c4c442598ff620245038a0b162e1fac3f687ef15f22b4453e825914062afa12cc2db04b20e2c504c7fb0fd61fbc53e880516062be40c787b70f521e744358d370e9e2c2c5888da31a6234fa12cc0010ff6201458187b914c6281436186810cfe09641c98a0894070b6c3fd84fb0f521e943ce83d90efa3d645018a46941f0004004800d00160882505c00105b61fec4048a070f7220143d3879d0fca1f9c3f1830b062a206440b831715f62b4c5828a7f14ca2924021852d196e027c46e8ff717a62b0426b83cd088628241c982c704b219fa504c0010f7a1edc436886b04b219ec0a682d8940f2a5c3f18a94940b298c0e48b0294070c5c1898a570ff6298a4dfc00117e1269e0058988931b22f448c496f8616207a4b5c7db12c70b746ae4941851a1f2a49dc9010849193606b864c926b0a3c3e5450b8a162072489c03d05fa079a217c287085d23c613f80d706120b52460c7e1007a301c336489d84fe1d04478800f1a31226e3f58856912f027c170829a91131b343f88888857b0d9c15e488b815a0c7618e82b29113156c194882290a30db44de472b9f8e251238bc6b310451b9e362881c8cbf1f8c42b464d87160b4a31cc55909e516ee25f8bc2892b2f2c60b84948acb003c05b44e58e1211a2271c6d3103912566df84d088f3004c1f6447584ea0afa217c38b05a10f6e3f3881c87871f9c11c84f309760fa21d9c2bf182a078a180c011097a27ba17fc01101610bbe5dc8e6301c10bb62ab87e711ed0b367af844507720fb215bcf5f1ea61112154c6050cc505ce13f8f32820f20ec590407d897e2c8203dc70d19dd01e61e0841480db1c5c42b405d8fb6358a02dc4ad0b7a33aa02cc3e3140501361fd8d928003041c0268a13000228a403e807900b6016402e8d610a4e154c2aa853d0aa228945028a1514221f3c43988810ff621fc5168a0f14420bbc036881312c6314427285fd07ba16e4256807a820f013450985a30b7501ee6958ceb1416286c1c08daa80db01f403d8c98809b0004514806d009a28b44398d610ac22892065c7d90b3e0f54268408b862e208a03bc2d31c1e0b5a026c06d000228a46b08561144a013443f8a20809b041c166806d1ac2158451287fb0abe2844293800114521f6403e807b009a022c343807714361d3c35886bd0f2e28643978a0707b234dc6948bcb11022594507881307020bb450540778116041c0368d610abe28442b08a25059a12942938001145201f403d80770f2e1bf44e980cb1432183438a8a1c820f0004514807d00f23472065c07b00fa1e5c37e83fb0d0e1fec25287d913a6286438a86c9143a281c065891d127a25946758667166216e40db82ff10de282c1c08a0e819720ac3ec8ce680ef01b46b0855f14220b341fd808b0d0e158451287fb094a149c0008a290fb201f403c80770e6622744ba86610b7224f44a18b630bfa2f2c491896b0b26140c59884d501760b6c049810681170b340368d610ac228943fd855f1422129429380011452) (ReplayFast.packedGroup 6 0x1f8c53f803b07fa29b4166855d0b7213ec5378a750f7a1f3427f8733091a2f7c759824f194629dc302880516fa2a042e487570ec229cc53d8d871bda165c4418a6b19ae209416886d714d229340db8d791099335e40284a506220c9c1928a69146229340db852d1a5635cc3314b7d8002157443b887514d629ec368849f1fb20c9c1928043056d0b36000855d0baa2df4540887710ea29ac53d86d1093e3f6419382cc89ff00043f483fd14da157401d87e314fe1f9c53787e514ea13fc53b860519ce17545be8cd715020fc443b887514d629ec368849f1fb238942224ce78fd21f8c53f87b719ce2a042e9886b1d6609041c18a6b110629ec3688da499cf00042ae887710ea29ac53d86d11fb23694193832504c6010c7038eb299af157425285d516fa2a04526887710ea29ac53d8fd906220c9c5348a31036e14b40628f6489ff00042ae87e90fc629fc3f387e50f7233a435f8489080619fc41284ff0baa2df4540887710ea29ac53d8327093e010c1f68f5e89ff1fa43f18a7f0f6e3acc4df823f10d62a0443a8da514f50ff601d85b90fce1fa453784a509f61f8c53f87e514ea1edc3e687b9083614a41ec83fd19ae338c53b8ce719d20fc4244841309fe0f0448e8bcb092a1344303859714f229cc37d85cb042a3aca674c7e90fc629fc3db87b90cfa1a1435c8a7b10ea2a042e985d5137e21aa673c7e90f6e20045408a0910d5338e1ec8529094a181467584951239335e1ec85290b7212943998cd714ee18147144cd7891a328c75985d50b962a0453988750b2e29ec6948747122a29e45ad86071bc1328e3a9876518ef29ec607c87515012df62ea814f02862a0443b887514d62df453d43fd80761fa43f18a7f0fca29d43dc86a70d1a1a7c5268a7714f62a541fe848d0e9e3acc540814f028621dc5358b7d864a303a1fec7e90fca29d434f8a7b0d1a29dc3dc86a7149a2a5434387e714de0f6429485b9094a1f8c53f87cd186619f453483f10912202427f8eb3123a172c5e58a730b2e134201dc0010fd21f8c53f87e714de1f9453a87cd0f72328c540887710ea29ac53d8cdf14da0ff43c58a770d7219fc01d86a7149a354c192826b038620942b080450402216e11881aa80771fa43e687e514ea1f9c53787e314fe328c540887714d621d453d8cdf14da1e2c53b87b907fa1ae433e83f107b214a440084a509f61eec3db803b1796125426886070b26165c53c8a730b0e115c22c8412807723ec48e8429084a140c01d849101761e641358a4d007a28c42b0832718ed1e2e1ec85291002129430283fb0d1a125448e893d19d6216c3304495982e2f2c318884b09a10ff63f287e914ea1f9c5378cdf14da0f6429487e314fe20043e6873319ae33a45be84910f16125453b860507f61a341fe44958fca1fa453a87e714de337c53683d90fc629fc3a3875314f23acc381815f075a206419383250bf628c452685930d4e395c24a88fa96fb000440087e90fc629fc4148cd70fca29d43f38a6f19be29b41ec85290f9a338c40a8561103228c40228ce702be17f41d6859304d634a4526891510be23fc4bc8b7d109a29dc381874714f1339e5368ce90e663acc5ef87530e9a090c0ff8a7714f232241fd8ce699d31ccc3a8874b14ee29e41fd868d19cf1c0c6824ce387b214a42ff85f702be164c694890f1732339c75987510e96338a673c7530e9a338e53b8a7907f61a344be4cdf80021b4424f855d1fb20c9c19282cd80860b3266bc7e90fc629fc3f38a6f0fca29d43e6824f19ae0de47594cd78e661d44240874b14ee29e43818cd714da33761ec83fb19b31a346824cd78aba3f641d285fe99a7129429489d299a31b446684ca38fd21f8c53f87b710da21a46518a7b11060dec5354cd18aba10f2651c24f0fd2328a65fc7e90f6e21a4436875719471d541c78eb299370b741788a4e993300044368c0710d1325624183c108b5322e0008009134931ce0c78962868318141a04c6f9066315674a8d66989f071416847ab80021ef43dc82150f553056099836497d70c541a1817b03a92f0e0a68bde914b0e4423544d58bc212d63af886888d71d8443543fd896a19821e9c24f0ed5031e3f18b050fca2bec3f48a7f0fce2b4c12c87b70f9a302c57080c706ce0f4c4348733049e0e3c61e846b0ebe1d542408b0d16262f0c3448605144e27f44db8275004e29242b085ff02ca2ab416e84d5125e2e6459b866107fa229226acb53083a29946c28ac0804f09d425280c5013e14b41708f8111c623a45e588bb124613542c9802687ff2fac7c043d38fc6174c0a7838d1879031e3f387e315a6302c57084a5160a1f9457d8605144e26dc3f48a7f04b21edc3e6880b10d621b439985b90ba617542e48bdf15de30545038275187a1d5c3b08b13161a1a2437f88330ada3cd4449892915820f4c5ad8b63123a198447082a914ca0ffc0638d850a0214b45244c3d8002002c0068009130d305600085b90fce1f8c5698ae1094a2c143f28afb0c0a1ef416882d9062a206440b831714ca010c5248dd50d1e32940088ac10832304e1f6844298171edc6058dc297870e2c54b425984b22f0c605c0010f761edc2a385cf0a3e21a47778c0782962dfa5f8c5470a3d2f0e12c8a0915b6201c1c58a8884b31edc12c8f29091a21aa4d6c5e110d9096612c89ad1785)))) (q (q (ReplayFast.packedGroup 6 0x150c27a4bd78a5e2f5a0dec7f90ffa06f244cc6071131357611681aa89cf020c07180350a3a0f2c27383ee9aaf0d0c09481209aab00040068eaa9aa31f6c04a829a9a9f210c3784d43800217742ef8d4e9a7f21ac5ef82d89a7b12842ff4d398002173c4208dc310d20e3c5bf851d0a46130c070434f80020d3a220c0010d7e110421e85630085119e00084670de534d60008054836300040d84d31800200347564c0780020b543408c070cfd349643f88811551348e04180e09a430d145564c3198623aba68ec2df0d1e18143ef818f1a2f34c431b4d0b849a074a683ced70a052f862a38be09a0300042d8805499ff33f458d882d15e133f6414883115dd33d65898829162903de00080f699e72ddc58b4ced80021c844d04ce98dae2092673c00107ca193c32a8b75045e015266bc03b197f0c944104cb9836e1a6c3334ca3864a32e263bc3fb0a62201455f8d730a09045600080550b4e04542c54bab8d862eaa632c0dd05b1303e0cc8df897cf019403484130022038a5f1c76510e12eee096816696fb1cf453c4a118daa2f9a4b0c1650bfd1c962e98b6887fb1b543cd435d98ca204a166c00106b900ee3dd87cd0f721fa43f287e70fc629d45378a7f007629e41fe8c0f14f6374c54087250e8e1ae4727867f07e206bc43b82cd14d629c42a38cdf12c2147c4128a6d01760b6c19382cb064a0f645188a69149a200c353803d085223ec47c8b37057e1ec43d9849481b7036c02f4a03829602424e3c6fd09221e424b0c7e9181e29ec01d8a790e4a1d1c3dc8e8914da1ae4727840f18d219fc1fe87e714de1eec29385370a3e28c406880d51256073475947258fd21c9465142b7856e253600081f300851c9600087e9007629e41fe8c0f14f6374c54087e314fe1f9c3f2887714d6151c66f87250eea058c09b85fa927705140a583428e4b1fa453b87e514ea29b434687e714de0f6401d8a7907fa303c53d8dd315021ffc30287e314fe1eec3db87b90a8e147c77783f100f21bc439987250e961984759894301aa04fc4808a310bfe14dc71748fd871e21b21fec7e9007629e43f18a7f07fa33f4392c7610e9a31da33bc87715010ff63f487e314fe1f9453a87250e1229ec37e83fd007629e43dc87b70de6335c540887714d633f411e86770f26205e40b83ac8e4b1fa43f18a7f19ae2a044148b7d007629e443b887514d629ec6748cfd19ce098c536867706ee1f943f48a750fce29bc1ec87e314fe1f341d68817064a0c9c3cc8a4d1462213424886a70a6e23f233bc0010be2058c3ba879687fb053c3f4803b14f21edc3dc86f10de612141238eb2840721d453d403b8fd219dc5be87e314fe1f9453a870310561f341fe884d0fd219dc01d848d181e29ec3ab8eb30bbe29cc43387330fc629fc3f28a750e06181c415897b12e6253450882030dc90ff63f4893b14e200ec33b8c0f14f61edc435814f0e4a00043f4803b0cee1f9c5378b7d0b72303c53d86e10fc61f9453a87cd08fe280c53b89c707fa29b4368879104563d9c02a493b8fd200ec33b8c0f14f617842f18725944a3aca33bc7e9181e29ec65f803b8fd21c94538867700751c9649d87250cee1fa46078a7b0f76152c28f8eef080a3acc09f8be2927719dc3f48a810fc629fc3f28a750e061f9c53787bb0f9a29b449d8a770e7a1ffc4b0493b8fca1fa453a87e714de29b41ec87250cee2a046078a7b0fc629fc38186070f761f343dc86b910ee0b345358a7118d2151c759851f1dde20940af80d507e20c942ff8a31149a124429b86a717751c9633b87e91502303c53d87e314fe1f9453a87030fce29bc3dd87cd12761ccc121875314ee1ffc3928a6d12c325841f883fb14e233662a3851c8e4b00043f48c0f14f619dc37087e50da2127c2ae85f70f3608c4392493b8fd2303c53d867715021f8c53f87e514ea1c0c37087e714de1eec3e68cf3059a29c42a3851d0a3e0fc449d8a770e7a2584536849f0bee1b4400087990f220974392496187b2336249dc3f10fd2303c53d87e314fe1f9453a87030c0e1f9c53787cd0f721ae454a8e89081e19fc24b8a4d14da258411f83d90d4e034464e86311462124449b8537127519de00087e91502303c53d86e10fc61f943dc8ced0cee1cf453b86b90cfe33f411f87931ece33d233bc67719fb1fa41668ce914e21734759467799da2df42dc87e9181e29ec3f18a7f0fca29d4381860710561f9c53787cd00ca33cc43b8a6b04c60b346738a7114da17141ec8a73094e19dc53b868d13a618c429b892f14622f14193816510c60d9c1d646778fca1fa453a87e714de0f646078a7b0fc629fc38186070f9a1ee454a86b9149a19fc33b86a7048a28447c94cf38fd21ee43ff880314ee29a435c8cf183a219fa676c48d16fa1fa43f18a7f0fca29d4381882b0f9a0b346748a711d661714124824f14e628444b9884c94231f9c3f48a6f16fa16e43f18a7f10561ef43db8a1096fb1fa43f18a7f0fce2df45374ce98fd20b342e88a70981f1fa43f18a7f181e335e3f48c0b19470b345384b7d8b2e0b3453985c514e119de0a787b90cfe19f427fc489137d0ff630284a50f321e5c34386d10dfa29b429483d90cee33aa166c4fb0fd21f8c53f87e514ea1f9c01d83fd14da0b3427f8ce7091a3acc6518a7716fa1a24540875714f513fe3f487e50fce) (q (ReplayFast.packedGroup 6 0x25dc36f8c6497cb06a43fb87f9160e1fec571830508f6187461d814d17ca17346454be5960e09fc0e88be498771fdc3fc81a9160e1fec57182ad060a11ec5a8c27f0fdf0b6436fc1d100050c163fb81a90ff62b8c23d814f060a143e2e689be860b1fdc0d4847b055a139c3fc8b070ff62b8c13f86850c3a25dc06e82d5060a30ea273c14f091a093c184c009001a25da156c47b0fee1fe40d48b070ff62b8c0e7861f055a39a475f851b055f1abc34242ad8fee1fe40d48b070c3e073c23d87fb15c60c24525827f1016299c27387ef158614ec01e86df07e21044287851b0a2a0b6416a814f0016091c0c08183033a0abc1568afd16a224dc4808429079a0f647a24b518f4a1e7431b8b95079a3d1236fc61f039e09fc4988685091a1abc643814d191622e46fc819d0dbd1fbe3fb81a90ff62b8c3fc8b070c3e073c23d827f081224c434286bb162a1abc1688305110a2aba357c48d029e093c00544e78d0e1abc49884091585055e0ab8e8c88f71fec0d487f715c61fe4583847b01ee09fc58d8b7710fe0c141bf837d162a139c208800b1d69139e273852505aa130c26081cf12ed139e06e82cf11721d04342447b8fee1fe40d48b070ff62b8c13f847b09ce2d4406e87411b061f2c3f7835916ed360e06e874101be09fc2608977039e2f961688685060a22e42894b51990e149433cc4c3098225da273c27f081e139c5f282d9190e19e44bb84c30f961fbc5bb44e7882209fc06f80dd191614643a081d10f960b443f7830516ed11ee3fb81a90ff22c1c3fd8ae309ce11ea33dc75d0eb6322a273cd830f8219ec29284e711731d443a98c8a8cf709fc208867b05b20b4464583050ea6144e5578885162911ee3fb81a90612292c3fd8ae30ff22c1c3df8ebf14ce0c0c13f847b05b20b44342867f01760c141f8851308121a1c5578ac30a7600f45bb8885162a1ac457e88b915aa0aac50d48b98f4e1e741ec842911f6240c5e588bd09a22d4407a447b8f82292c6c189a503a2322c3df898f039e0b2c0d787b71d7e299c181827f08f6139e58a888510fe2abc1ad8b1a88f71474293867d0d0e02ec5338a4b1d121ac456189f7007a024c27380f308f622e446581e503c6094c0c18cfb0f2d360e06f8be5187703dc5bb4b5f8f321e44115826c835309fc3fc81a90726365406f8c3b05b23b5c5528d8316bd3b5e0d483931b2a178c76b8ede9dc7230c0244d838bc6037c1c98065190e19ec6c185250986017a76fc885110221b441a8b129daf06a46ca85e307261fe463d888110de1d3c5824d958ff6367c3fd88811b293b3e3a7886e9d7f09fc1838d9c83530e2c0d44eb5881e104400480389d6304bc0b34e85801a002400589c09cd309fc1838e268cdf358c507866f0f8a1492732c8691f821efc2928411141d06a60d48c3b04fe1fe43fd82d91cd22b6c5528e0511022c124d2c1d1131e14920d4ce8501ba173c0d48e650eae1d544d2446f885211bc21641a98ff206a45808e850ff23ac41c0888515493ac63fc8e0510fe2c120d4ce8501ba39dc0d487410d0a146c7324ead825e04dc25085f88e83187c30e803483533a1406e82cf03a226944208f2e81671d04059805303513a167568e8507223ac2742c7fb1d0a2a7c3fc8adb1cee3ad44408ae09d6b20d44354e859d5a1fec3fc8adb04fe0c147428eb18ba6322a756c7fb0ff22b6c73b8e649d5711f42094e9f8aaa2652748c7f3033a0aca742c1d107220b4273bc7630eca322a735c13709ed360e6c184c10a4923c6202852286130c2413f87f90fee1fec7358ae3160e38d447880d703a2073c1c4898f1d0a25dc2608e769d0b23c4184827f1c6a0e240e8898f01ae130c73bc5490a4139ae184827f071610bc1698e3501a62b6c734c1d1134e1d8c6674e658716210443841158b960452673c7f119cd397634582e3102509be11f826e9cb70c3c6064e3d870a21aa717ca2510d61d546454e2783920b521acc35906ae34d2712c8f51c4304cc69a4e158b16046469a4b5182a62d42707c317062a010a704c54112fd381641a8dc29c071fe43fe8a8e9c03180479c85f69bf7155c6084df786360cb26fac1990ca937be33f8e270d01084e109800a9b571f047e0886b029e174c1c1800a9b271d944354d8d896e364c56f888510fe36326c9c4b71b262b8c25e84bb13821f043dd8def1b562b826f7ca2511022a7c1bd8ccf10da1d542ea800a9bd70d246f1c3471a69378642b8dc586aa1c9a6dfc2310e6136ae62d83530b69368e0d88ae09b3f0d445704d95868a2a7a6c9c4b710e621ec6c6cae1059a2a7a6c4c3531a6932163eb87db14e918e60528638800300046424cfb800233ea630c00118c1316e0008c5a9a1f0004687406b800201aa001c0010005269600089a48e4f000439349a38002268a1afc00106bd268600089a0932b00044ca49938002264a4c8c0011321263e000898e92db00044b6400b8002002a004c00100110036000800c9b07000470445b5800216d2448c001112132a60008ca88b6700042d9477580021dd238fc0010e3d1aae00086aa8d53000435446a580021a92021c00100850116000804496ff00045bf4629800218a21d8c001076135e66bc8afb0fc62be26bcc7eb0fca2c5a6b3c6bb0ea2101c3414d638002269c004800d001600e43414055800216ac02a4d61896e) (ReplayFast.packedGroup 6 0xe4c4ae42af8ff21fec56d85cf000506a63ab886a816313d45ba80b0820f1b0c2018b2e81e32c1442088ad11022a92002c40f0071000e3fc87f70ff62b8c58380030f9219e40e7800505b203c428a80b481e31fdc3fc8b070ff62b8c0018679039e1f2400282d90f8a1a14043852301e2152452540f18ff61fdc57180030cf212dc2608107101603ac3fd87f715c600143fc8b07000619e40e787c905b206a416a8375065d00163fb87f9160e1fec57180030cf2073c25b8ad50f8a06a454080d701be146452586810d0a0014343867b162a2c3c0788ac317561ad453382af15f903c63fb87f9160e1fec57180df000619e40e78519000a2c543e281a9150212dc56a80d7149614e4342850d0a2e1f040788afd110a21fc5578b1b194e1aaa182c28705a10c061c3800a816b10446548387071219ba043c6af09cd01fe5ef868080e3184c04340058c3e1a143a887530015000e3fb87f9160e1fec57181a900e2000c0028b15110a2abc03f80b5016e035c73c854902ca04d428f86010b9a1282002c00300e21fdc3fc8b070ff62b8c0d4800516ee01fc156c133016d01fe0b4828b01ba39e418788b11c4e011a002c7f700062b5403880931022203c0d48a810ff22c1c3fd8ae30f521e9c3ce800514ce04cc14d80b70172236c46e800f1cf22d6c5e98ac30046135c57e83cd0c261ac43f58e38800b1fdc0018ad500e21fe458387fb15c606a40e48005020e01fc1898169826602e2001c7f700062abc5bb88850fda318458a40038fee1fe458387fb15c6000c06b8e7918e20c3c458840f008e39ec71340038ff61fdc571853d00e21fe458381a902d2000c0e4830d055a0c0473d807f03160b54007814b06fa02c4005812d026a17342fd43018022103c058851d0d0204b409a85cd0d7a1284300407f9cf601fa156c7c70c3e187403fc2d501ba25da001c1a90ff61fdc57187f9160e01c40b4853d012620444068a8114ce000c3dc861f0c361874309897700fe2c6c2d7830080071fdc52581a90ff62b8c3fc8b0700e205a45618a67007a14f40498811101e203454087a90f4a1e7415680030d622bf40c7829d0be21b7c46d80bb119223ec5ad8521164618cc1f8867104a61bf471d842a8007299c0b48ac3149614f40498a8118d2000c340867f07e20d2c3a38b1b060a01fc3f884ef1c7219540cd8d0080ff1ea43d2879d15fa37a403f43058e8e00f404987a90f3a0f3427684eb085223ec4818c17183a22f46f2829d191a060c0a98e550f0a1802001c1d1039e269c0018bd4855b1fdc58a887f060905a65db80dd136901c63fb87f9160e1fec571807114ce07240b482ad06fe2c6c43f8b150a7a1af41358caf1c8a01145d58bb7073f03743a0437f859a0ab650d8b7682d31fdc3fc8b0700e2299c0e487fb15c62b540028e7b020e25dc06e809118ca389c0a3830d155e2ddc4428b1502d206f63dc8c6082d31af454a8c690011041e3fb8e7b15aa1fe458381c90ff62b8c30f8bab020e2bf435b8199126230cc5c784111bf21fac0058b7706fe062a083c7f70ff22c1c3fd8ae30392187c5d58ac31022203c0d48a810f521e9c3ce83d902d2035c08341698fee1fe45838811101e06a454087a90f4e1e747138313020f3d5c52540058fee1fe458381c9101e06a454087fb15c6004c30e840f17561a143408ac30d6e1af457e8b15110a2abc078852509ce0012078c3d90f4e1e7406b80df0cf6292c587809f17a21072038c811101e20340d487f715021fe458387fb15c6077415680bb01ae037c06e87411496010c03881af059e0b2c0e881cf134e263c4bb80f115fa05a456a809f037a0f2c08384870fd619f458d86b1054721fc58a41bd8f4e1e741e683e109ae2b0c48c803d0545041e0ee87f703521fe45838e390d622c5443f8107163505a61f187f10a7a13d2078c7a90f3a063c7c188b71192078c0f0803d04a62b0c0b48ad5013e03c40a9839f075a2aba0b4c8eb0a7e11fc6dc40718fee1fec57182ad01ae292c06e87f9160e1d0406f80bb1022203c4068a0103522a044dd8071162a22e4342867f1d120fc4208840f0d622b0c645897715fa00f41198169031e17c404a86df119223ec0f18429037a0f4446246df8f521e747c145f18f521e7474e40718fee1fec57182ad01ae292c06e87f9160e1d0406f8811101e20340d48a810f4e21fc58d8a1b15aa027c2f88afd1fee0abc5618b0f081219ec03845f18fd6041a157c6ff19750ab614381dd0fee1fe458387fb15c606a440582ad0be20abc19782d503a2073c0018bfd12ed0abe3fb87f9160e1fec57186df039e187c643837f06fa002c20882af0a491b7e3fb82ad0ff22c1c3fd8ae312ee103c29287ef0ff61fdc571837f06fa173400645f18fee1fe458387fb15c639e40238e5b155e2ddc4428b150a92147c29081090b9a174420781610be225dc38f8c8700161abc23dc2410f2d0ab63fb87f9160e1fec571800f01220ab42a4851f0a42052475a81d1070e3192156c00f03ba1fdc3fc8b070ff62b8c0d482ad08f60dd4632447b8fee1fec57187f9160e11ec08d89a488f707440078002860b0b3458d42ad90160cbc16982d5028e074400189a483531fe43fb87fb03522b8c583847b055a0c1436f814f070e3ad236fc51b16a10c163fb81a90ff62b8c156847b0ff22c1c13f830517ca))) (q (q (ReplayFast.packedGroup 6 0x2cd47868ed50d8e0a8a21bc0870c7e19241f5843710ce33546d0858108730cec68d4437871e0dec1f58843010e18fc640864b08f2012c2f88b3500c6261c7868ed50d8e34946aa4333869e3aca043c1b108720ccc6cb8e45086e350c1f584790d0e021c1ef8977130e3d343f740879b2e350c2dc84b910860d9c76c8cd50b1e1ccc2468087067e003461e88290df225a43f786030c3625743ff8863130616746248ef31d0910e62e48e44886f0ccc25c83eb108611e41278377190231f466a87b91db210e421b863909e6029c7004b5196a22c52722c33307d6329e421833519650cce1f58843196a329c19986f899ab210c6a786ab0f8a0cfc2c74c7d849e2ca40304b359086161c2c487c5067e1be23fcc6c519a916360a3805f098e162a1f5c1b107d6211c31f86490b1a12e459a80f08b1b11e41f58c7d0b1a1fe436286cb1e1a05f47228e89098a00342e38ede9c8b05f4423837b1c8a3c964c4800d1bbf3f3c61e47f988f231f42c687f90fde211c2f88ddf1dbf211c2f88edf0b0d1fe61bd87f898fb211c0348e3d1a5a31f26a1c009090a05f642384c702f901f6423807c8ff316341c687f90bba350c4c4888118791fe642385f11dbe1fe2791cb0d152e2c147198a649e3f3c7c56987e114fd3c7e3ed87d914dd1fbe2e38309001a00243f78c3c9e371db4507480d9e022b52151c2a310193a3e7478a809e1b0eec1f34f0391d633cc7a34f01958614a45714d99959a2b145438ab1159628e46cc8ace9dff2a7c54d8aa5157e2aa22c6c0671a5a1632702cb1b0ffe2c121f5ce0507d53bee1848c3d1deb21dc4c44ef38a8224aa76fcd2d0776018a72bcc851dbd306660c8e5696fb2df453b48e5961a2a5c53f8ae1160a292439e870f11ca218a778ca9905c62a02772c3fb1a093b7e57d87df14fd3b5e553873d1549365e0338d969d6b0ee42094e8d961a1cf45824e5b94f6220c53543eb996a396c1f54e65894a25d272dc84710ae1eec63e43eb9cb632d42c6847907d639947468eb507d93b3e00480149d6b171c0064e8d908e32d42f88587098a3a264c38c2512ed399623c8e5b1cca39e636883ee9ccb0fac65a858d1cca171c1848009187a21cc6aa4e65908e32d42f885871bbf13144c389770fdf21cc4c043eb8ffa211c65a858d0fde0f34343838b06f639145c88989001a00246458c3d07d625c44ad85bb0e063a146ef8809125e2e644408d550da21afc36b80151a6225745a2c1b71689396e4238cb508f238f463e4e458bba161c71dc4c5098e018a151c2a31c762c6271ec4c5098e018271dc875162135f621b83ee8fdf10c41dc83ea88f31fbc23c8d970016211c6be84791c0b211c19a80f09c072c6c589887d155911a657e8a811532299c5838de908d1379663d8a99100e2c1a6dccac1161a2c145708b131492366454b42a390e60a8a6ccc0c518ed365e0a78147196616244218d2c9b2b1f7c31b4d838fa218da657cd87195e2bea44cc7d7113135f63118c8088f31fbc009884708f218643258d1d1afa002c08e814f0b1234b410b83e70de61ad4363876e9afb0a341258d3b8422060268ec38d071e002a679c87511d532be58686ff1625329e42387c518fb0cd42c747f78fee31f2640c24f048e1bca568c7cf0fb22b4263ecb87163531ee3ff8803151d1ff63fe8afb0fba2b4a2c6c14f028e16262c487c10b1931d61c983910015315653b8a7114f22afc5364c3b821a043c09680b697fb18343314be5959e129456f4bd1897e14725dbc439086214725dac83f0bba16325d5c98f190a26d25a5caf515b22bcc55b83fb12f926d631b8b4b14f2063c52f480f901e26d45714b87905220bc586450d8a1a33ca5bbcaf50e7a2bca5b9cafb160a299454b8a7f16bb09d468e4b5194ce2bf45838a8109ca2a62597c61f0f952c8e39e8f7494372c041fd8abc936b1ffc6cb498f9a762bd43068af291d72c54462c87715511fde414882b161d1fbe42387f70b8e1fbc456c439102310dc2fb480f900a365a406cb13163621e458b47fd8fae1f6456447fb8ff620244038ada8ff72a244028a8e8ff3211c5b947f7866a2cca3f7c01307cd1e1625c83ec8def092c1ca46f58dfe181c79a46df960a165c573442587f61294212890112b11aae37b87bf0de919e60c782f103c519be14783428097210c262804a8be3131c5ae459b8ba21734184c00b061114fe3068c5486fb0df41d645398fba166a078c4b9166634b42c7400380061ff407845158e961d34645450d96922aac43b8b1889db34a426884a715ad139e24f8c7481e303c45498d990fee2a6470184e701e22a4c4428a8289cf2ed443f8a9687c3091437d437f8c261adc33f40f18fee1ff40018a991b32380c3a780f115060dfc3df8c2f10d638f41c18b9086ff1ff40018d990fee2a6470180f115061d3c1bf8ecf19023f041c28b911cca104463486850a3a1af40e9800f0a9203821bfc7fd000636643fb8a990bc617845128b9081e31fdc3fe80031532380c0788d98865f187c30e898a81e3220454b85cf1af9000e3fd800301e20cbc1bf83e084330d0c111821887c30f843b187651d0a0e4c7da43e190d621a41c883930ba63a121bfc84100050cbe00188410b9e35aa187c03705b10abe144805e81e30abc3fc87fb15b6000c0788e0518fa0e44552830f110a2c02187cc7b170e) (ReplayFast.packedGroup 6 0x3da2095c847010e3e7409583ed098a075c3778cb50b220474325857518fe00325fec067102f04fc69e476794ae2b6c56e8a89036e2ff2095c1d7010e211c436812a8afb211c3e4857d1e91192e6f5843882571d9c423864b0c7e3e740eb8437102e1b2c76a8f0d098a16440958d3506a63da240bc4370d520a8c3b3c84703ae021c362886d108e3e740eb84370d8e3c341f384c50b2204ac69a83530ddd192652a81b7150d16865878877154d15de3028c488aeb1d54437425b807200d429141d79bc63e740eb86b31f2d075e0eb808719f1075e21b8de31f3a39e404385a50b4e17ac3e98d350aea16841f783ed0dae3e640eb825b102d15d66f184371f3a39e404386490c7e192c3668ed503af004c2ba85770b4a179c2d385c71f321f4c69a8f3b0ece075a73cc6c51cf1094658987d715ed075e12d8bb903ae09426f1c4370d52378a7d0cf3f12f13e762d18436966b083c0004839851a082c1a14437966a20e421b4f9b891a1db27ccc5c70b96003277fceff154d3e5e35f83ee886f10dc0438cf91ed13e565678adf15262d645224f939086160a21bcb350d8a1b441f7843707761314423858f077e2cd43f388471a3d20e641c865e9f1b21dc5518a9d153e2a946718a9a9f173dfc559853714753dfe294852d146d362655b8ac90a6e28fa59ac437098a3624009804b1dbd144e59a85129ccb0fec2948e649b1310dc42383bb098a163c08c8d891bc53c9e06284749bb312946754583898a3af46ec8f27001910de0438cf9108e160c32f84371ed337ac3e948718c9218fc3e547ef95222b745ac8a42886f10dc2c1c583108e1fbc7b48e151efe0d1c21c47ef8fde160c42380871ed238547bf834710e214327b4c1b11bc737ac2e4850c8ddf37ac28645858f8e211c2c286ee977f0a347b448718e9221c23f7c1b1108e160c3f78e510b1e04645df8de30a191fbe3f788ad07d1051e3ab8146977f160c04385c9108e2efa3f7c6490c7e1fbc2c1828d108e1f2a3f7c583108e3b7c728817d1d7a01842e4889b0fdd3e2608e83429eff160c42383531c293dd6244848d0d091e16146861f1a76073400545838b061e127b9c27515262d4c52745838f8a160c25c864b1da93dbe58a8a6715322e5e13a8b969edb2c0443a8b068a7f09d429f45838972160c1f6433f867e29925bdc2751e8126ae030806300be3c6a2c1c4b91356160a408cb130e6e2c6a2c1c4b907ce06c436384c70b063eac4c045838f92211c04388110b8e172c2c18b7b00153da610b83429ec32a8c3818aa69eb304742e585889a7734ec0054f578b9217da79dcd4f0edf3c9c3b74e039e76038a67cc83f19f134966928e029ea712fc2e285869e9b269c64582d69e8f122420a4f45898e3b8a7a1c08900693cee0a68f3a8447088c0c04f3b828a1622741ce8315a9376642184571bb10bd654082f5155d3ce642184570b8e161a799cadb1a562902771c7c905b2269c77180369e5f2af45228a931436340a796c74910dd3cae5428ceb151d3b8e3e481cb05b1064e77181929453283c51482209e53020c01a4f278de2092437c4c25801230f40058c25061108263b082088ccb2b845698a7f0cca2922779c0650edd0abe14582ae89d313a41f64bbf90e22efc2c34e458b8a25fa705c8751525335643a8aa884bf097c1d64bbf890e34b2315c15f1ea117a6311820d0df1123e5708b0519d62b021aec62b10c502a608880a91f32043219fc18f14fd051e1318796810f021c423835d19aa13141dd83bf067e051c24786490d8a2c842f48aab177e382a700ce010e721cdc57f4e0196021cf45844bbf86ee0d4c3e9448f810e168c24745e9898a211c7008bbe891f211c66a833f098a051c1dc83bb06ba021c1f78d7d0da21afc2f480010ece0d4c3e98377001a171c2474e0b868e0e5266ac35d1c16192431f864b1daa12e466a4e0b810e2ca62d183ec886f1b1436883e886bb021c354835d108e131419f8147077610dc15185e9898a211c7008d42886f211c1ae84c5067e051c1dd80870bd2382a19fc3bf0776131442386f919022ca419f8591029e10da705c4c5108e350a701cb13110a2ab2700c38d0bba00326cbc20f0df1350e19a859099ab18fc4238c7c828f053c0a34ca78f960a3c146892a87d71f1c31183ea98fb0cc43e544318bb210c45bf886886bb021c2d1835c97a32b8453f8a970e1e2922218c5d917a10d7604383ed07ce1b1c1ae85a505450d7604383ed07ce1b1c36786b50d0e10c42c983cd0b4a0e2c3fd837b069e11e45698ae1162e14ac705835c8d530d4c35444318bb210c262ac6f9044634d2218c3e7135610c45e845e98b8e17a419d800c966b21ec43c8aa89557169c69a47f995a6129457047d39e06380a31cc5291a51160662a8a7a88f72c345608ae1160a2afc589435d8fa60d746944439887211e66928b1111062aaa21ccaad162e22145894437891a00321f5c09100bd0cee127847a828f019c0a38d2d0b21021e23c83eb1086021c324863f190206c421b83e30972365c19d8ca71a86018c3f786c50d661dbc21c8da0867712e4421858110ce368419d87ca8b0312e44218cb3067a346a21bc3eb1086021c31f8c8108f210dc2c0814f0c721b2c3f746398b02053c1f58843010e18fc640843708f23c3466a848d0ff21fba2c0c43707d6021c31f864b0096)) (q (ReplayFast.packedGroup 6 0x3a02772c8051dc91d9e3fd87669fdb014c7f646659e3e1992671c7d719c5230617b88c098631a3c61843b58fca0ed24c9c55313250ffe3f083fe96cb0bc45b24c25801a3092717c8411c5d3a5e2528e969cbb201c72e4ced8fd633b23c5c7d90f15315e3ef8c56817b202405e4fd38d363f4a7aec69b1eb926863f589a099931f846644cdd8fba3372805c83d20153df60068f7c9a4b21048094385870a34926b2c8051ac915de402857689fb201c27e4fd18d1e3f42095c84702552d164038b448b1b053c2c64431907e10c21f5c7c507d53d162628f449a770a3469d45c18a6e1702624c805189138564228e149973201c65c4d5184f235425ebc00317ad26563f889949bb314a46ec50078ec2401a81cc8411ad53e7632d90389f271edc7ce4e458c423e4a6cbc8451b2d2da641f8b688a7b14f47224209907a0822712c2311c4901b641b806c974b187c5d24c0f8c32303a26ac83d09a9119e41b846699a3127c6684b9f80062e7a409c003102541861cb9060a0bf171482f50378b923302748c7e7206d2efe4228bbe99e72164679459b8b9e166a6fdc2831d211c5e3f38dfa8a2f1f9438b408d8a2e0232837c3bb08b5000611880009e673ccc547506d8a9e208a81dd03b150141ae835869b0d262982835cabd0d2a294a687c19d1a1d0ffe04f82e107fd41a62b090629fe32a9454e8a9f150628d454d8ff114a1419e0d1831f1a1e08040fe826103b541960c18962824b17f409285889d8b210c30a87150c9e19447868ec4a0c70ca44125061938e0b9c5184f9190ee292a5cec68f17393a5624f8f911049139e29484a5100a181474a42b78aba209427382b6a0bf12fc2a3851f19b220fc64c505d8ac20c9c412496f8fd225ba7c8c4e70bfe17dc098813f02cd2ca62ae8561156e28fc1fd8f911f01139e24f84e70bee04147af844507722ca215bc49f0bfe17dc0988aab02ce019c03282b70f361e6438c877091271294302892911c624f47c088931509170617b85c0a0b709ac0ff820102ea357282cc605146e28ec2528e959d2a224a7ebc1831fad271e16e82e11469224e252860511262d6c1ec868d0aee10943188733138d415e3478898a0ab2a6c51a809f076d40f6302868f2079414e30283d91e21414634d8a5a885b23fc216504f94ee29bc53a8a7119a629b2820d04116012e6e5cd8962a09b29d437f8a789e233c442684f8595022b0c5338e831f09412e16f82f71465402e434875f2015412664580091875411e2b08165064e34f40338d6ea08b3a5462450438012256a66ec80519b9410656f8acf15ee334c55e503f96261ce458d4ef380ce3bca81ec18f013e2e7281dcad515c60dc452550399c021cd458750378972168c2a984ee9fe30fec25281b71fe13b3e0058ece988f311c330503581ce0242819c3d91585276e00489da815302b4190855b01513fc668180c505d63fc4492503192462562817c2f70ef93c2e7858a56a05b21dc5514bab87b22eaa815c01101c140a6571873d15b92df65be8a80a0332aec39e8ac29bfb2ddc57e4991959a1cf456a438587060e1480c800b001200346fe45a9897216a43f68990a04f031417582bea04b2f2c66d405181420142811ca9d14d619b451a502194ea181453b501f8916121c1e58062a03b019c032876a9bcf18346f3500b90da093c805501b8282052c0874f7d8012002c7be895aa0330e0c1c28c3ca02f2b4c5708cdb14fd405641f838f1fca017a2bcc5791e91353e3ba8d4ea0270a1c1c58e2f1a7d276e005800d12b51c1e38389daa0231ccc3ab895d001600240068e8512d215dc4ad500f95962b142bb8ab0a01b0e44435500b872630f2804c3230759401e1c6896d00c1160e31084590b0536866d087c70685176641f85d910d1279e26289e6a00b0e3c68e800d001226e2801c0d10069014604c8050a0031ecc3364fff8176043a7fec11f00c53fee1a28a7a9feb188c0c04ff395be21d45704f3b8f723cea2acc5591ad1088e1468222905f18dc5e38962899b09d44178605031e0b7c71984cd12793fc632182c09a97238c15d44cd982e30742668928926b352c49a4fef97f61ebc06542258c4211641124fed955604bc2fe4a03826a34d22f8c28f0be2280c0044fe79086188422c8d4f1ed204aa601c1190b2115ee42187c50af6365a2edc843023e0a3c2f88c030686176c10a800892db188c146896c9fcb0a3c2f84fe3859a2942698c0091a613f7e114826c9fbb0d3c5354fd5869e29fa4f3c62113cd3f460da874505513f3e018802f0ccd2c9e34383cd164e021a7e6c13d024b04940b34fc984ea24a27dfc18f11313ede52d84fd15192d8603385cb078d24360678034912b1bf45b04463912a2434214842b08c612627dac645010d3ece17b80f29f5f11740be4b698bba2da27d5cac107f62b82180c38906011bbe0d886ee96cb06dc719827516ca2caa7d2c4c51c2917c608f85f11e922aaa7cec7bb0f7a162c7a480009aab00246aa4f99801600340048e850a5e25a27cbc7c9068533961438ce49ed31d3410a8da09e77320476ac74d0f55353e22b874b1a9d38a62948e289bc70d3c54046a98e7a25d22bac22d1a69115622a800c886f08b41b2420b897e164408f820b040e00e4205812a83af185c30c803482571314006811d0b21021e21b86a9010e33e47ce812b1cf2) (ReplayFast.packedGroup 6 0x43a43d890ef04ea43c643b8a6aa1df2a245478a851522376439e86e312922472876c5b920d243ac63080bd04c220742f6879904920d0c1398f90a1d72b545718a9915022d645254f9191ca3e44874c87715393e467b48f9121cf21dc54f4f919f2228d45ac8a6a9f233a5c7c84f6990ee2a0a472caad152e0db447243c78e2a18547b443bfa1b61b141df83c7093a2e3484185a7155622441148dc8a1073ac42fe43c7a1b60efc0eb8c61078e0d3c841420782f208441038f9d00c1420e5c68fe78d8a3b16195881e971b1b14352c56110390f1e35286c5108e41a40228d0f017a2c8c2d38119078d2c8e13086c5112234d446181a117be07ea05ec989187a3a147e883091722285c05e8eb28d4b423c38a8fe707cd0efe362806700ca20741df90cf0ee2169c2f988910f210efe847900707cd075e86d86c509a642cc4b7881d1d8a149c1df85b90b8e172c2f38471070e075c2e1c08d1e89075e4238b2103ae185c7d744719fa2170c18443bfa1b642cc26986c5127611c4034849d16be121c09285a7155622443cd8227171a1a941df83e688e3436c630893b0d8a207429390b312de3b14269877316460e1c184880f20ee11c2591c8471eb6075c0718f448b870034004800b1d0a41c44ae8d3112e212941fd869b164511c65708ad3160a289c4fe8ac1161a3a3461e8a65149212941fd860d04661a6c01e897d188e25d44a184710b8624042314f4d864e059484145ef97720dd418885ef075a0c1411f8f4ca1cb15847bb86db1039438e1438315177a26fc16950e187fe292a86fc8d512c543761f3864e82170c9c0b2856102153dbe5878f6f1501225e13a8896a1b737ac86cc1b10fa5435e5558e14861f2c1c5718ac319ba2bf20ebc941050e2c8430b81d7061d43567058a988beb17d45b050d395c22c145608a4914ca0e6454b50d1a00e04747ad8bbf00bd401e0328067200d433e08e884716c1380e1948db0927704740328847050e0e245f583431e923d6c0698aab1c0642145b042039502080c53f47ab80a61cc22edc9911595149601c80350a4910062a58847097e147428f84050802176c1468623042e3b0449d87e90fca30941bb87ab068e06b46fc45db897e096c79485db06ee17c2866ca7f152e09d453f8a971492432e170866ca1930c94369881e9ef7152c7bd509981ae0c5c84c8e34838b09840e281fea14f2c1457d8605214d431e36990baa10f421c58d49418c322502843d087061118be1c38ed484db1e6c3c8824304d916b63178c5b0b5a1c7a862c7b30b81430e5698afb15820f645b942ad81a20ab2860c70314f142fe06f8c8aa14f1a345ca5055a0aa2a8a760c28d1d8123b657d8ac1161a1a345ca88ed0951285625f851d0a3e429c2028a14a17b12fc28e851f00f2429285dc32920d942e63f4832120d9343e366831f1a1d30265d189bf181142de18a8f7aa16b41ac5808a5d0d5a2ae2859c3151b59285650a82a6a1630c546d950af88860efc6094c4f850e0e1c62750ad954a29ac52884cd154d42ae16e82e5149941368268a7aa153027c68850a7897e147428f83c1214b28542c850a3897e147403c8586a143046484fc23106c931ae06b8c6aa13b08b40d6509b876218ba84cc9bf05a9425e01a803705a9175e2a784bf1d32035c03e85d7078a148284ac311085d424e5128b691d0a177e42385de9a5f1294697472d80a61cb2848c17d12ed339632b80870ca1318e4d3800d19162e446728c629f7b211c5128b6921123ef44c4508f8fca1b1476345df8bbe23f2846c2751259192652a82f1150e192413a8b2aa117211c5128b691a9e3ef47e85015806200b40178f648c5f211c3175005871e4052531d005051e047c5315015823a2efc80a5043871a34741c7800d2085405603285df200e4052844c38d071e2622803c459025540164238761042a401c31084590df5353e1c6900497d70a1c1698beb05b107b631081ec9807211c22b8c031a9d421e5578a9905ba09d457e8b0714ce11a44eb86fd1e75421622c821700bd382e7058a96a10715846b74d0f8346343c10081fd047e076a763c6151d8d420649e8cb887230e440d44ce9864a33a283fc6d320c541f62ae8f50a0f72b8c43a8adea0b70c9482d5079955e332452550779dea0c22636c6d1093e31b2461c261118511ae1c1846aa0eb0c9c2b18fd8a0e7336c5254d2b949634ac54c4fd1801200347e85071801200340058968a08b0ca46d64fd1801626e26a0c6d71a813b9654284e715192e1e36885631039230e3698792912f1f8444b41958fc233bc0248b431186026414d829f05e20652010c68f004123965c388e4884b201421244cd8fc213322f8c8470be1009e3f080269cbb1a347724ce38d1a338a1ffc27507fd1f463e88e5c99db1b1c6764f3b8f6e3cea2bbc68d0aed3e963ff8fd09f3b211c7d24f5b908e3f925a2c69516890fae31083ea9c8b1f847ad4e258ee63e7269bc4591c8931960008e24914b20f44524a0f851631922ecc7590bb2186c41e8d37185e21a42f18a0e968f1d6441e88690b92186c2e9886b029e283e4df8685141e091c64a86fa895f20142574021968e008263ec84118f923963fd88e4884b14a421244e78fba139a809c8052089133640384cc8be3047c2f84c6f8c1a31ba013c809004d12563eb8494905f1f7c4174e818fc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a46308847050e134c2e189351baa0b64122823f068642843cb433b908e085419d8e791b42047c2bd425d8f321e4411e825d0e5e0cee423877507de0464337857a861f0a1c26982d9040f282c1a140e382fe039486d8c6103ae1ff4103868701c60e1c12390c31d260c3c3c681510c72124442386f30c0643a44148f97205a0f6443b8aa5153e1094535430f870e3a4c19d8fe71125038e103868702fe01a420b80e521b631840eb8f5b061e35f42bd80e321863a4c449d0e90ee340b443b8aa514a229ac55384cd1505038e86d8c610fee075c4c78f5b02fe019403480e50ffa211c14384d316e2038c7a282d91642072c31283c90b0e164c1f5857d95aa3c042be43eb901e3e5c2d089790b3a0fac5a58acb1322403a2d0c5a1109a1c0c81643eb926616745d58b4a861f01947f68aab04ba3dfa103c17f00d2105c07290db18c2075c18790c31d260fbc103824104961e4c0a883eb0c7318e487443eb8eea1c641f585a7098e385231cd02d191221dc85643eb80ca01a44f3871900c206b43118d3a840f0fac63082070be62072103c207023234d412e81148af725b44f3806087d701943cc825d15563fb2187c06518c2211c14384d3070e3d6c07182d9048a08fc1a190a10f2505fe1a790db18c23b14187884702fe0fac3c487830c720e5403381410ee217f42ff90070b4e2aac2b080b90af63b042f8805e8c73436c63081d701ca3b1418783eb0f121a1c269893b16e238f4243874b024a263c2c985a702ce17fc2938b6515aa15f67c28afc87d705fc1b390db18c2075c0728ec51f22430c1ca81410c7203940eb90db18c23b141878f9121863a4c0bf83950282052c08e806706ce011c423880f0f1a224c2d38aab0be60fac4e580b7021215f21f5d0c3041e1bcc1f5882101260b6c8748f97205a21dc54f8a5114d612942948ff69127047442381791eb22d842c590850f8a1bca31cce93101e17fc2b0857d90ee3fc20bfd0db18c2075c0728ec5061e1a1c3fe88471eb63e74399878911263fb42c98aab0afa05fc8618e9320ee1d2c7cb90e9205a0f645d5892f126e2e645e986390ecd05fe14384d31642038c16c817f03a93e7686d8c6103ae0394762830f0d0e3e447498f9d1fbe41620dfc1bf1d653a4e5838ad515862abc57e8a991502299c85582751d25416686187fd10524164248849d13b63a148388fd112ba2e44759860507b2109613a8424a0b33b143cb8fe720473d9c84f4feda10615842fb41bf9a622624006895d037e2e427f3cfed0ee93e7607281d721b631847628f91218643442348c6116ca430a7cbc87715353e46269893b1fbe38f424e90831eff00043cb4ec58b8e172c77d430f869e03943528ec521b631840eb80e50d4a2dc449d8e3d093a2d7c399874b16ca0c3c56a4b7195c22b4c57d8ac114fe29945b88a489ed32a745528a9f153633745514ee595c22b4c5828afb19ba2b0271eca171a62276c74290711fa23acc5b8c4a50b812d9643b8aa5153e2a6c551878b1539224e03390d10ee106fe5b2897081cb436c63086d320d2011407285c70b963bec13081bf063e20940ff85ed049a1e620dfd0db18c23514369906901ca16e42e385cb1df6098402281d7101e06fc1b38b670f3212448758e3d089305441df90e71efe1294449882910ee2a9454d84e7154506fe13085cb0b8e1b4c630881d0bda1e643cd8bdf03de07ec146885a81cb436c3699069008a3514072806504c2112418f81ff04021bdc0df819f1eb60184591caab1f39112686d80e504c201943699069008a35140eb8c61101e11241b38b670dee230c3cc81fb03fe12440c1822f05b62aac3978e15094620745918b0715aa2b0c5578afd15322a041ec868d0c0a20ba224d0db01ca1b4c83480451a8a075c630881d103e0b6c5b88119213e098403280690da641a4022880f11861ccc3a68bdf03de1fdc0fd82730306112456a8b1b061f37a41874449931e2e342248e3d953a21dc5694b8d953e21dc5704449971a1ff425288a711aa4334811836d08912e365448ee5151d2dc65b88001040f211c1038f970b152dc613086d311861e6c0f785f316e107be0328069108e09245ef834303f6046421b40e5869e436c36990691a8a318407280bd093a420c2d38aab04ce427c6e440e5a1b6019c07287710da6318486785a71556099c08ad09f0f25039686d80e502820d9c36990691a8a075c6308847101e07bc38c8775155604547f685fb0946124440f82db171907be86d80e5200e436c36990691a8a075c6308847103a207c16d8e3d04ce07bc0f58aab022a05e47ac858d0f8a1f2484281809c7b0d9c08e8847101e1e6c24885f30b16128c5c6cb2316532b545718a9921c22a02591c7fd02a20efc87490e70a4e1124449c275146229b453b8a75018a0fec1ec868d1a0d112641484490beb21dc55244498a4e2ca44499058877f2b845698a7f07fe29220a8cf69152d039608e86d320d235144238f5b21a203940a885f51039075e86d81d7077e11241a78fe691cb09043cc4449971a436a1e3c0131c710efe86d8c6103ae0efc2e585c70d8a41a40228d0f017a0f1c3fb8261164604642d385b9108e43ac47290ed16ce1bdc46181fb0dfa06647c88e3d0b1e112487750eda1b631840eb83bf0d8a41a40228d0f0b96171c05e83c71646046442390eca1df) (q (ReplayFast.packedGroup 6 0x2dfc69381b1024a157440e88210d961b440bf849b0ebe17dc2ff87290b4e021c0b38105087d049603e85c9036220fc434873319f20e3c1c6905f039604948458b691ba6424c8388d1d001a276c004895d187a25c43818cdc824b01f42e481b1039620fc67c8d2720be43941a7883f0b9221a4399838f03de1d7c2438481195e04947b48ee50b26220c82041cb80fa33e482f834f03962da436286a503dd07ce1908904839701f42e481b119f20e3c41f8d2710d2417c0e5856103de1d7c2438481024a2aac0f984c51c760f9c0cd85c3192d07ce2c8811f067a18e43e541ef871e0e341b38eb31a9e318c74283ff142d072e2e481b119f20e2c1c6883f1a4e21a440e86cd1f6a07640bf84810bee2aac0e587c51c76066c11141cb890e25042c8811f0c72407a0bfc38f022b0e3468e9089001a00246ef407d9bd601f205ec47d0bfd01f603e80bd0b8a1eec2a3851f0fca04542eb86d11d29045605e807d0f76171466c83f10a8e147c3f287e90fc61edc3e690a300f2164c2d38aab0b22082c08e8115217a1f4c5b0851521861fdc23485a102fe25e423b8424822b01f43db80bd0b8a1eec66c80790b2204742a390a31556082c2d3859307e2147c3f287e900761f8c3e68e9902ce175c28a85ff0fee263c248849d04ba039408a81cb153a21dc56a41cb931e05fc5618aaf15fa299c52582f1218a1df20bfc0e5131e16844bc89330b3a072c5d58ab907d605fa0e5c98f15e637f40bfc7ff0cc104567028ac1160a2c6c5698e8d14ca292401e8537188d02f66f5807d0fca1fa43f187bd0f6e175c0e585c70b9605fc05e855d0da2127c4128d5b11260454195810520fa15e455541158f1a07ca05ec17f0396172c2e385b90bae01f43f287e900761f8c3e680bd01ca430c7c69086817b05fc0e585cb0b8e175c03e87e50fd21f8c3698b61008a02f413082b7022a1bdc5b381fb118608bc397411584c21b4c3f287e90fc61ef40f781151ece230a15bc80f1daa0d9c44983bf1652124422490e882ff072c2e385d702fe1574368849f104a383c6ad417f80fa072c2e385cb04ba16e42eb87e50fc63b14072862f131e05fc15b8b0715aa2b8c5618ce315f90ade3f187e501ca263c0bf87cd1f1909764c889e68397175c03e87e50fd21f8c20c82b7039609740e5807d0fca175c15b87e308321fdc3f4803b10161b4c5b080450afa17d41b38a148beb2d8436987e90fc61ef47c9811d02323f3408a80bd093a3fb42ff8aab1032099c100822f1b91045613081ef022915f66bc8a0715822b845828ad304ea139a1f5d0191571072e2eb807d0fca0adc0e5849d169603943968419131e1fa47f685930afa01f42eb87e5056e072c5a5880b0fc61fa420c898f01ca1cb424e8fed0b2617d43fb87cd07d517d66bc8ac115c22b4c19f83d9094a15fe2948cca856f1b4415b41cb80fa1f8c3de87e50e5a3bec1c38f5b1f261eec3dc84170bea2d047e68a0b103217ec16c857f03960fbc1e580368beb2d2c03e87e501ca1f8c3de84190e5a3bec1c3898f062e3aec68c8305017606bc2fa8b0715aa2b8c7418f011f0e2b0a2fac07d0fca1f8c3f4880b11da3e5c87480e5131e203c5b28bab125e2e642fa863b0cc60fec8144b6595b22bcc25285291f0d23b64c78d79160a2b4c19f88ec969701f439685d70fca1eec3dc86d313222d8415b89e7093a2d2c08f8fcd141617f45de8aab03820fbc133901f0f312d2e3dd87b70b161644555826719052d063de8f9314160b4a4f3cc8b21c510662eb807d0fca1fa43f187bb0f72300c4f390d7041e1c646cb8b411e7632d420c8cd116962d848618b651d252d8636990689697300c05e90d106ce0efc50acb651651279e3f287e90f7a18bc396800d1916269c20c83ed21c60b5466883171c79264618a8c4e92772c545578883163524d602083291875175e03e84018fc61f4a03ec0e30b8a151c0d8884700fa398c5dc8bf7217a1b5c6c58401142901f607190d9108e171425f85470a3e33646c5882100f2164403e90bd01f617fc24e83c51a3d01f642385c5097e33646c580790b22151c03e85d7078a3f3424e85fe8a2b14543ba86aa874f211c1d340e39bd6038c2ae8c1121b123960a085fe83e71b440f990230f35224e5b388e507291e363688d8503e602f43a687988ee3183437243bf96362a5c556836d077d1cb62e5893a8cdf2a7c5418a350c9312946d346398c2e186403145c38e5a427a2bdc5cb21a10e9e1478c3e84d312742e3879904d20e9c55585fc81cb32240728ab6875709d4809433b84d22aac2fe83ab103d038e6f580e2861f171c2e58e3c83af1b4c82d90690089038e1a780e282ff2b845698b0516362b047468e6481cb414457940e382fe039486d8c6103ae211c071874d0492093c126830f04bb430c74990e90ee2322481640e382fe039486d8c6103ae1ff407185b904ba0e1c12090c31d260cec3438f8c884b2b2c54e864914dd0cee63090c30b721ff43cc88771f1a2a9464f8a5084bb038c2dc817f00d2105c07290db18c2075c3fe825d092217b440e8687067615ec0eb898f0b7205fc032806901ca436c63087fd108e0a1c2698b710b8624d46ea82d9035e3e345838ae31586299c5b68a4a84bb038c2dc817f00d2105c07290db18c2075c3fe825d0d0e0cec212857ba1863e34749442580ca) (ReplayFast.packedGroup 6 0x3b6432086fa839712e441f85890bba21b40e588688b43156c7bb458b884a1ecc1cc4589897220fc2d18e910b9234b42c3457b8aae125e36b881c889320fc2ee8c2c88831f9c3658bb0887b168c2a985c919f23f141964437884a0fec3d78d0280ef0e041888076884b0fec40281b705d603143958cb882d31ae40b441c78eba071a1d3c41307d50cbe3f48d08861f0f9c23b423d8fd23102115c1c9062a301c6ce40b3816627da0bec66f153900de01c803700c216b4341861b0ed902e604885df012201f405c86b9144a2da40b4c74f1ac502e605c809106f633e2095c38d1b2504561c68be281730244423807d0b9233e461681b102290246423807d017208ac30e861f0c36024408e814f084902460b4807d01221ae411586130c3a1ee405c85c50b8e384412e896f02560c3c209875303a21a0a07ec6130f8a1ee4204854b215e148441180fd008505a66f5807d0172024435c822b0f7209a42e3889302d200241d3823d193905a6048807d0456110430f861d12ee26a443b89868123436403e822b0f8e1f143dc80b90b7217142e385ef180205f435f80471e9a039c197811f01220d140b4432f8c26187c30e8a13065e00544e089b912d2256c4af84a51b4e19d420e417d80fa08ac30d861f0c3a02e42e285c70256104c0be89bf0bea1a0a0bec17d1ac61a0c0308245074d05f67cd8249074e0182095c07d017208ac3dc82690256171c309861b0c3e18742ae817d1f5e00e20bec445087a00cc65a817c884b019402f828f0431106624b800a854f3a0c2bc422b9bd602e403e90d90d720b1c11584970b96002a115c07d0172436435c82c704561d1c72785cb054d0cee556836d152d0a9e31782a71ac508ae03e80b921b2172c42386b90c72175c16384410c5e0cec2d6800904560e9a19dc6b9058e0fac00683b9152a1d4c11f847720461e4a163c489091a19f215bcb1515fa1a7c56142a7908e1d7410a86fb074e116401c423f848608fc33f42698bda2072115c245049219fa095c5e7103902e603e812b0f72187430f861b0c2602e435c881d0a8e15742b0822b21922c7413489cb00c2017c71e4269908e018c3a882691fc908ae3dc86b9103e06c430d861f0c3a08ac4e5806100be41dc4c3422b8d72211c033806900c61d4424e8fe516be0e5416382c9177902e60d8807d0256186c309861f0c3a1f1c3e287b921b2300405c89cb1d1102e6423807d00ce0de4031811f1fca05e41ba85a707da0d141538047208e02e481a412b908e01f409590db0d721d4424e82b70f321e441158aab0b0e17f42fb85890f76158419d8fcc880f2b3c5f283bf95ee291453085c115790e8e2248ace86f3104466c42a78936101a0f7d05d0aba11146748042835b2b548398ae28257211c03e81ad0d720de4095800f00260a3424b800b023a0a9c3dd84bf103e20742ae856103de104c340893102f60d0c1d1833c825737ac03e81ad0d7218e41bc89cb0b16164c2d68b230af606c442385d71e3e1fdc11480010f261e6c3a9849f0be60034095881d143a04741e0803b1f261a041b3838903a62d841df8b290b4225e443b885f20aa2a721bcc6b9108e1d1c727822121ae2c8c3dd84bf0849088610787190de506b603e82210be2004c0d687bb097e436460084370d661afc20983790f0a0d1484e4379851a004c007806506f21db420c44378906109640e855d082506b62f8828d00260884423807d0bae2cbc3f282a7023a1e140d686c1213906b64238013054e047400581cd0f0a0a3459787e50bae06c4241862f084a090c21b822d20ba06b419281ff104a10d402244378026211c22e85870b22169c08e84368be3088403e89cb135643641a38b228af7001466c45159cda2bf223bc7e51c71088603e8221001e004c2bd86bf0be212fc209847700161d74514447780fa08840d8851508ed17c635f8477051a211c86b8b2f102a34f40a0800b0f0a08bc7d3457b80fa06c4110857b08ef434423b457b8c5e14561bc87d2844306c411084c5098e00544c384c5098e220c6f589a8844301f428a86bf0d661b040d8884721ae175c25080530af61a9405b82210be21d74338867b19b2042c71e46a582f200240008fa68be308843ae8f248443088422c8dc68af7435c02988470bae0194803857b00be17c40a080b90ac217fa28ac1b100fa18e486b85150af60de486c4515908e18bc7ad85150b5a1c7422c800d0eba371a31cc4c5098e16b2317c3eb137e2dfc33f45f5849e1db22d6c03700721a022c5c8470b0e162c08e83eb078200e2220c7e30b59101e20384408baf0a045c145c395f62c4c54b8a6516f629fa292c00d0016149221bc4370f0915f653a8275151915e656a8ac31502299c52585c115f914567ad90d11f4e0034005803900fd120e340867d049a1db223bc96d0eba002a03fc07f1451112639b8acc884b211c33f81cd02f63e246b14419908e1a14514817b1f110ffe18a8dd087d71a045ef867c83df1b04209803f03dd0cf61a7832a856f121c241867c844719fc245868083df104c01b868080fb01f482f85c919f220fc693838d071e049401d87e90fca031c1058fbd16d2374c68e8c63001a276c004895d03de25c413a82dd16c21c0c4eb8d30841701f409287e30f76172467c883f10d2349c0bf81cb890e350a092c07d0b9233e41c7883f10d2))) (q (ReplayFast.packedGroup 6 0x2082226c44d0e7e1b8a505c55d19d127de00081370c420eec62a49eb89761fc41f184f70002195a4f3c7f11d35160e2c1909093973ed474841e99c46103c75c86130d662d340ba81e9061d27062a98f049357129c4d4c0b915dd0da630e83b906d123c674181cb11d9104e2098eab00d223c2476c8ed0b762b124c8cdff152d26166f48b1a92ef218c2de8b8c92e32b94577870315d125a661b8ad692cb267426b895f95820f6457d491b87b214e2478c75116bd23b62dd8da891872ab42cb8a9c847f08fc64e45258a4a1d4433a48ab8ba22fc2454c6d31791224e7a48c148f4312dc290851d029a1e82443c541096e3c74230484b80ce05346218e088f43038400883e88e1712dc3f384f50162020c00886a388c23d1c29045a194960b8413a87df11b227ac53344318ab61f9c25e85a085f7156c75242f595fa1f7c148841b0f42217c4998a2b140226ec56a81d308622c64351853510263bc417d8a4b1096135c17a8295014202646c18e73058601ee385807a90972b5474184a711562bc217ac5350f421f7c351881305ea0e5c42f8933140226ec26b84d1052a02646c18e731d0e212c4c2888691172b54253885781722bc2218c4310836074c56a8afd052224cc454888b155e2c1c0eb86b914ce41740c78c931cea15e2218c4310836074c56a8afd0fbe217c4998a2b140226ec58a82b710ae2c6c7f787090c6218d43d7860b0c12064459f84d690af24cc56a8afd083a2c3c41b87e30862106c0e987df11b2217c0358aaf1126134c2b08a99103a230c4b18ae3031e34a453385930d82215c58386fd068110c620d893311da23c415b8431163523c656a85371496106c406852715fa236446148ed95aa14dc525841b03a62bf4454888b155e2c1c35c905c88632b5429b8a4b0a4e106c0e98afd162a273c3848b071ca610c453348c38fbe1f8c2698e631eee2a645578c7314cd0bd614886a30a6a0bd45cf48a98836074c56a8afd0fbe0e5c46c893311262d8453382f1031e324c4d98b949127236442f8a4b20f2027c29b8c4491172b543ef885f1266196c302868d00fa2e54578818f094e299c5b08a4b107f027c29b84d69033035c61d47d1836e11d23e1c55309c11e360ba8dee8f0b1afc3658b0715fa063c066476d87ea0fe445440ed84ea24bc49c8b37119a237c23a81e301da0a72287c7bb0f7a38fc16a82d30ba2143a3acc5cd11e11cbe41d872e8e7720ec3f1872f90ae1c661a985b28d871ef43dc86388c97186c31cc6c1045507fe0ff81fd04ca06aa2efc7c70f920f2a2e4c1cb0ddd16ee25384a515ad16963e187bf1b3a0724603459195fa3a0c56a81d31e0214e22a4c481091a17fa057c0af0642156c09781108a870b940db8b7909f911e62538af088631b04270905d0fa50ede048831f15022b543f08315153209d41948a4b013e0c9455782db15e2129c2708b1b19fe165c664903b11aa23741db87d317a6229c1da84d91bca0f340e9840919a10ede5e48a81062a2a6413a8ad50652292c04f8325155e0ed440e8afd0f761f8c302860716362c1c5878597038e33242cd88dd165a2f4c1db8ac2809b1a4c02643718a862c92171c2f30b2e0dc2117c75f0eb210520e9cad520662bf20e5c1cb0172074a112ca9d11062b3a0e9c1d3044a0b8c0e982250b92074c218822f03a620fc2e481b118b210e2117c22f06f63cb2117c5c9045e40141c2421f8e32087c3c9443183a606c453185df0c71089622b875f0b9220fc5c58e3b21ae16441128ffc870b003476741d3870a074c2188b69162111267748d4a88631dcc0e983850b4a2c5c6f58478870b074c171c6c30bbe35520e9c6c30b9220fc2ef8d6b05c612fc6e1886903a62dfc21884870b76152485242e38b9220fc17184491a4e2a9a171c5c9107e349c361864b03962b4422482e316d211e2171c87f070a177c00181cb107e25747428fd118c60034004800b13121294295801506f63ea410c8119068a3acc00b82e31dd2259440987d10d0e1a6434b89db1a6241c4448826b1b5d1126440864a870b21242e4883f089221a4436874f07091cb60068009001625c2325c1b10d86177c61e8b690c951bde1a589888b4b172441f886d0b4a40dc243833517691b0e41f85c9071a21b2358cdc3049e21a20adc15b201116a62d48ade8d4b1b0419745258c261ac433e41d3801214920bdc17b03a50dfe0e4837e8cf700c40168c4b13c119d6359861307d519be1a28eb28c830ad463141c78c361b040e345a990122a4a2c3c1b1162512c6139827505b22a3a22ec7f5111511563678df487e70c8c6e74383961a181c57d436b8d8607e2117c3830ec221ba0e5c5c9045e20fc62c85c90b52072c3254267835e18ea117c5c9123617242d481cb045e10e20ddc5551e1d01361fd80c51a060fcc02687af0f6612c439d86671f020dac0dd422f907e2f7408e84b90b46161c117849d08ba11541c68c7e845f20fc5ee85a31eae17f42aa8fcc8403099c100822f0f2917d63f8861307c625042fa87ca8c7321fc61e45f5851e16b22f8cb0b15f21c0c58b45ef851a2cba2f6c6c1103d17761448b2e8b4f0a245b545a1814a13d226dc55709b515ee3f385a0887b1f9c2bd41cb83961f9c84d85a7087a33e441f85dd0b9221a22eec75f02fd175e2ad832a8b133b642c486aa8b4f072c2e48dd28b13) (q (ReplayFast.packedGroup 6 0x10dc238443d934e003400580090066110c69881bf17220ccc0b4895d036e072c1ee807f0d0e1b44362907112b6181421e8e8507f612b47b280c508e33d3450b443d866605a44ae800d00160024362895b0c0a1b4483881bf1722201c0e583dd00fe14441c28c3d13721ff441684a70b2e0f6478880170cdd0cce4d3800d001600240198443087a0cca221c6d317b510f6148830900fe002c0068009007210f404883dd099a110c74285bd09ca276c29286c508e2185418744e58016003400481bf052200cc3138f4d1c79110e266907100160034004843d137202441ee84a71a620a440198c8b0886256c2e08a17064e153c61d44cd8016003400480390066096a21bc1b705be09d406284371a9a11d221ec7e71a6206fc5c88275001a002c00483851c2e3a1450b871720e2154c40e8c270d8a25744ad8605084906fe6458c39131206fc3f38d250612318443b8c3c870b150429d41bf8016003400489b90dee0c5464589a717463acc0df8a17013e2624179803900660e14742843d00fa096c005800d001226e41ee84a71a62322c4d38ba31d6601fc8388ff713b6110e3f28c28887b002c00680090072322c4d386b90a8e22fa1c2c00b001a002469286f7062a06fc50b8c8b134e2e8c7598039006613ec1c2852504b638f21c2c4fb0612002c00680091372257403e83dd0b7a10f42cb83850fc6261a21ec801013e1f8403f800b001a002401c80331a5e0fec210c25b20e10e1603e83dd0016003400489b900fe00e401985930b2e261c036847104b7157426641bf862e1bda03fc00d00160024221871f142e01fc18b84e480ff1c7c50b843d070a0024005800d0a4e110c12d853b1d0a1f9c03f8b91101222b44c481bf061205a438b881d1eee317c4ae90710d8a34c475981b707f6256c31d87df031e181449e8945182e233431b84210cf122b638f8a170012002c00685270886096c29d80331e9906fe22188ad0e3e285c190832913120024005800d0a4e096c21e83850fce01fc61381bf10ee261c2d7806c915b262438f8a17087a0e14221825b0fce01fc293800d001600240198c8b1dba04340568877130e16bc5b0806d037d1c7e21e83850012002c00685270886096c29d8e85007200cc29884cd20e11bde006800b001213961439096887b00340058009087a2c2a267c8331e8110f612d8443087a41c4004800b001a149c29d8e850a62285c70b86f6887b133c221825b0fce149c006800b0012110421e88f712b634c44ae81b1187a1bdc2218527183e0c4427246f791062622272cb9109ca3aca35dc18f0a85133e221825b0fce149c410425b8886149c005800d001200cc4dc825b1d0a14b450b84cf20921a763f481f2899f002c004800d006600e429384431372096c742852920e2133400a852d142e01fc16d8327062e0c84194898917223acc69887e104ea095434e86cb0d7e256c4ae818f036e18140f088c9182e3074267469d8886002c00680091372096c74280330072149c29490711fc2304a266c6d11ea9096e221800d0a4e0024005892b0f76208440e825b00fe322c4d3859b0b9e1a7483886d117421b2c36b801512ba256c6128d3110fa262460f831100d63acc5c884cd0e591a76004800b0a4e003412d85cf0b36110c49587bb104214dc50b8327131241dc43e898718c20e1229ac0ab02c20422221c00b0012003422180151aaa21fc44286f7130d13ae07b8eb289bf1fb42d784f288873554293800b001a002401c80330886137c4dc853520e21b1c1f684ea89bf3554293800b001a002401c8c8b09be2fbc35d44df888635542e485270016003400480390066137c2758f990a7712dc49544eb893e10fa26fc5270016003400484df142e14cc7428d8d1255137e4ae8527001a002c0048033191613ac29d87bb096e137c7cc810902ca05844c48c4d0bca22044c3871f109d13ae293800b001a00240198c8b0b5e13ac61e810902ca22044c4453b879a149c006800b001235a475987d50a763e6436386d512b634c417c818f1d5e24e446f88ad0bca005c14c453b801600340048039191631c2221cd550016003400480391916110c8388f990a6a14ec4dc8c71142d11162f58d808887149c005800d001200e40198f5480ff149c005800d001200e4019868700fe25742218d550d2e1a44591444380fe257434385270016003400480390066322c34e80150d121a4c34a89db20e225543f28443088a42dc1f28d0f137224d450b852d1d0a09a412d469d8d3a41c4293800b001a002401c80330d0e3d5239fc7e510391a7603f895d0d0e149c006800b001200cc34d868d12aa276c39f90670a4e1cfc6518e03076901fe34385270016003400480390d3a260403f87b910391a7600489a70016322c00680390a4e1a1c45f8e8500663e6435d852b088600544dc869d07ca276a45fc8bf0d012c8e1c28f5520e11aee005800d001200e40198f99093e1aec2224b1786362092585c1b1130d123e2dc85cf091d106609b85b6806b0354068841900690fae28d814d07d52be62a584090d7e39c477787b90f762b4616383eb029a1482531cc1908390e7e360827f1cd20e7c11546b78c26388c68586808b5b01c420781c90d6e184c111837f141e16b41448c87181e42fa514cd5b00ce381c50ac5f70bfe284e09881668e7f0c546d846e38fc6) (ReplayFast.packedGroup 6 0xc6c7e18df7016500e603b8989066600dc184800b001a002401c89a7163a1a0475987b905ae30044aa407782d23a141998809001a002c00480a9002a00dc1848883130e01dc27085530aba26e48388399002e13aa03bc35b05b600dc184800b001a002405480151106261c41a87e302d23a14199880903960f742568039134e2884396867512b601fc36086bf103634c483882d71d6607cc50b8993018a00f44dc8077126e10721adc00b001a002405480151106261c3f181691d0a0ccc404803706120cb44828821103e15740594333806e318c18440378016003400480390cea02a400a885910fa21d419980371312261c36087e300d63c6c3e287c706b6262c188909686b734c4006800b0012256c1ad8eb3015200543f1806b0e5a2d4c49c88df0fbe063c0b48033056a09d416f8f4d053a38f4049855309bd0d06005800d001226e43f0907102d23a1425680a9002a201434983fb18de1cb41a0895b07b22dba1a0c71b0e75054e83881691d0a12b40058009001a02a400a80391a6238f4356867512ba20141fd8c6f0e5a185438d88a10f9503d60b48e85191630245c880c51012002c004800d0152005403f8033065e1a94687868712ba256c30283fb0fba0f646818d07123a248460b8b6306821ddc62440ed8fc21f6c4dc8987106a264a03bc8bb124603d428081530b7234f2003cc1f07f23acc0b48e8512ba201400387e50d961b345dc8fc320e234c45c88437142d001e0b48e8512ba201460f83f90d0e3acc0058009001a02a400a80331916256c3ef8007141634c403b818f17223d3416f81b7142e03b40668b53130e031c035872c800f0034005800912b6257460f83f902d23a140e583dd095a3acc05480331916269c83886db07f631e41928007142e0cb45c88d03137224741ec8bcb1c890fe60b4800b001a002401c803320ba209440e83250fca1f9c6098e3c8167072c1ee868720e2002c0068009137205a405480150072269c51086750d821cb44ad8e3d0dfe02cc139856c8733072c1ee800b0012003405480150072269c51086750d021cb44ad86030dfe20cc34f8f36870b063c5d743338d7e00da16bc27502d23a14404800d0016002401c867512b602a400a89a7039628841ee872d095a133a0b4c54702d106fe188838105ad05a6005800d001200e464585230b9e0034004800b01520054184816902db262443a8e6682d30034004800b06121dfc054c00b001a002401c80330152108207bc58b0f5e0e62054c16d0fce00340058009015231844c340a981520c241998ef4815305b41998989037e2e44006800b0012072c0b483dd070a257474287fb095a0fec0548987106a03dc75982dd04ea0f9c4ad868d0c0a1f7c1fc8a170af634c465c818f17350fe620d8d03018a24844928b630c8640446af43e78fce0f9a054c16d0fce02a44ed83e78d8a0ac2054c1cb07ba20b40b4895d0012002c006816d070a3a141fd84ad037e1fec5c886270c0a1f5c05489550af6255c50b8eb305cb340c13a9030815305a44ae8009001600340b683851d0a0fec0e583dd095a06fc3fd833313122e4401981dd0b1632e450b893d015224a400b8eb282db06fc5c8807f001a002c004806f005226e41f3895b07b21f7417286870d721b4c4ae807d1a62201c30283dd094e10f4221882d0b2e274c66584d120a61c0c388816d121e09f43968b9911e6374c65c85b907f20fd4706856e88870034005800907ce256c17286b912ba1b4c69889b907b206fc5c8898716ba13aa21ec00b001a0024199907708790b96005800d001226e41f3895b0fba0f640df8b9100fe0b9405c83dd094e110c4ae88070c0a139418489571d6609d42738e850a2230f441685971e21139e4dc84e7105a261c0638c6089cb0b9427289571d65139617280b907ba20c4006800b00120f9c4ad89b907b21f74221895d037e2e44199898904ea21dc27389871d0a11c63f18bf68887129c0df8b9100fe002c00680090072269c0b486810612255c30187b9100620c4759881f04ea0ca44538a17121e3b82172c00d0016002417280b9129d0b96005800d00120b9421ec9870fc63182172c00b001a00244dc84a707ce256c69886a7066626240df8b9105ca1f741ec807f0b2e134448a891916b6237c1a78eb3031e26cc6ca43e780160034004841b066626240df8b91007200cc29287e50d8a257421e8eb320ce34c41f3908f0e5a183462e8a170b162fdc74243e7801a0f9a21ec00b001a002401c852500fa0f743f289b9087a164c2cb8c5b130d10f6005800d001226e401c852500fa0f7425381bf1722257440386c50fca0ccc4c4807f087a261c390844308e220cc39683e7211d11c63f082750f6a3c4446f83cd20ca194a221c721001a180c86e443d8016003400489b90fc200e4292807d07ba129c0df8b9112ba201c36287e50666262403f882d087a180c3068b8f0e5a060c8478963079a3de221ec33313121f840df8b9104ea1ed446f8cc9103a158450b4333837e2e4403f800b001a002401c80330666072c0b483dd12ba201c21e8b1d1d6609d42218e851c8614444dc8c3d1e3e129c2cb882d08e241c482989db099b1f945fb44719c86362c2a587e51825110e005800d001200e4019842109f60ccc21e8b1d1d6606fc5c8816912ba201c4d3800d0016002401984431a62)))) (q (q (ReplayFast.packedGroup 6 0xd8c39385b3109d03662e980d884c3184c23b881f0656397c35b830f081a3ad210cc8351b86151c2e783931042330416481fb96fe148a0e2c367199d06f60d8834f1e3d03662ea800881130a3c02f406183921af40308e7b037a0b641ee834f038a0c541868313060e1d0406c88b90d060374044861f0f7e08647a4826117ce06ac0fd843319390c1e73d82d90cfe0d6c34480df028a053406c8def00be143424f85fd107620e42d941bd83921af40de8681195219fa100c387001106f61a780611cf6071418a8b19061a2d240de8b1a838b072435e8d9d1c4e052c60388b90e82187c34180dd019e07147558045040206ac0fe41c583921af43418d67001209840e2836b0866216c3ca406183921af430e8061060e09fc6038ebe80c31af40e4861d0cfe0d6c009806107122abc35e81c90c3a1a0433f835b152a004c1ee83ff0e0a2c62030c1c9061a35740304705872e2d2458d883b050e32a416c814504311bde009861f1bdd0ac63f382b08beb17d471c43c784461a046f78eb5078d1b8e3c48601028617da358c74b0e9a0022354c7ed18c11a563f184d28d13050409f82d8806f019c01b466f90ee2a822efc54b0c1e147a21dc74d0e9619bc0044435865207ec02284350876177a337c141029e00047fc44878f821f1437984870df119063ad8dcc8c531f1426084bf17b1183e26184c100bd16b6434886b144a053c00445ab908a0e1c3824591815604dc279458b8ab60c84056810c8ad70c9c371455f8fc63e7a2acc4fb0ff62bdc55b8af3147e2bd454683fb157e03147d8453b962a2bf458786ff0b21149655e8875158114467bd804489f330bc27c838f071a002227ccc2f10da364c2f1800889d728f45198a4109d6290a278caeb15262c0458484eb84ea201c67b44e78dae2fb2272c5ab00f9137e2a98d3509e6279c053c0a700bd133e13a90ca810711845db84f5010602c20bcc04b02f2017a264cfd90fa512ce30784b2898f1f0439244c58e02379c2b5884c88ab12f425d805f0f761f141f28454896b1874207844395a2147221ec7f507d22c7c02f43eb8a420fac28e43f98c3632541fc44218eba0022031c0050d0a018c4df41f9898e131402f4063829e351a030c6bd04d607e202fc05f00c6018400443f98dd219f21f9c1650abe0fca1eec1c90d7a0cca1e4cad514ce292c540857905ee40021d2c09f0a6e063c16f82750cda2f1c0114399864e153c41243958fba414a1bfc561184d0d6e3a9875100110d562de8aee868313c43dd84f88667186c79043099476295c5598ac50b822b6207fc0ff00890b5e16383ea855f284c2fb41bf80aa1562038c37f0b5a07240388b7f02960b5420782ae82db178c2f0800882d300b4017847513a1054e2e782910f821edc2a3837919b220744108d3d0ce21b0419583a510dd03d600480ed8ba612d2066c4a70b7a38a2054c7eb00ff3714397406f8b7a1aa2028c6150e3620dc4d0404d957a29146c28a6080731aac31487970792127422d403780d20e52019c3d9146d00a6548841d151900362e786b0801720cc7754009801600340048b0b1bd6262400388811aa9005e13586d51b49001e006800b001202a400a8007061221f40b64007806e05a40058009001a02a400a8c8b134e072c1ee800700663acc00b8029131606fc4c48883130e031c270855d0aa6158441a845b103e132418a80ed02a500ce003803712ba002c004800d0152005419780390d2a34c2014c2b5000e05a4742803712ba201414880290fca207440f80331a6201341938a17086e0cca026c561065500ce00387e5103e0b6c40e800d0016002400b81cb07ba00dc4ae80a9002a254c8228989142e220c4c3855d01e900a6006800b0012005c0b48e8503960f74256803712ba2014054801500fe23bc014895b0c0a1a243ef803312aa0b5c4948959114e238c48e893d17a624bc02687e7018e26e47be80cd133a014479a404d800e05a4742803712ba20140058009001a02a400a807f11de01bc40e881f05b60c941948989142e0134199c55d20e10b5e0e583dd00160024006882d1066261c396807787621cea019c00d001600244ad87df0152005401b895d0d12005c0b48e85100a06dc16f8032800f05a4742803712ba20140058009001a02a400a8c8b134e1a1c01c8eb3002e01dc0df8b91000e41c436b86cb1a62256c0db82df0fbe00ce0c78f83119224f40f0877b0551001e4d38c8b00ee06fc5c8868700723acc0b48e8503960f74256803712ba002c004800d00660fec16b8c3d1e9a001c50b85531a0626e448e859720490b5e01b895d02d23a141fd868703960f74256800b00120034054801500fe20d416b872d0ed61cd430688690b7225d216bc7e300d601de320807681eb154c1a040778016003400480a9002a262444189870d0e00e4759801703962e4416e80768167248c28040778d0e05a474283dd095a00dc4ae800b0012003405480150e761bf41aa83b10e4e1cb44ad898f0e6a20cc3ef89d72026255436b90708073002c004800d0152005401c8999131100e66458c0917221fa40b48e8503960f74256803712ba20140058009001a02a400a807f183e3f0c6fb855d142e26e483880c501ea0fec6988503036e3d7449087791d6d00de0b48e85006e0c24199880900ee262401c86c10d7e34c416b8eb30076) (q (ReplayFast.packedGroup 6 0xbcc54144d594d60db454044c781721b041ed44c38fce156c1948ed286fb0df461544bf8d820c5436185a51ef6177402283779c9232b411381aa83d719fc0f5879885df0c543618ed284972c540de82b715fa074c37a402980522a12117c7a7100619c45464213961e2a0458a8afd1e82299a108c61d0c3e017a0cbc31f032d058e0b181cb03621fda0b1c1b102c504564368c2d022a07661c7800882c737b42f08b0c81ab092c0ec407f811a1eec731808d0a9e1eec7bb81b1016a058c403807f011a153c25b81bd09821f0425187bb01aa29ec5548b1314c209d416e8877036e2c542e789051b8621a41b3822f08922c2206ac65b02a602342a787bb17ee1b14410821101aa299c532887714a1035625f865b042233fc40384b7037a128c06a8a9d153629ac551827507b218140c788a7125e3aba06ac65b0422035433b8a7e81ab12fc32d821119fe0b6c25b84a304ea0bbc06a86b10f1205745d640d5894612dc16d865b042212fc67f827505de13041bb8415042603542e8852286ef128c25b82db0cb6084425f8cff04ea0bbc307803712d90bbe0db88070cb606f44c7892911c62cac23490c2842313043e084c70b9e003420a800901aa148a0b1c07f02a602342a780eb0f7606c45418a8514d22a4c8638a4f193612dc54384bf15162a5c2cb882d037a1eec5fb86870d8a20844fd83d9031e315c4bc8877109a2a644c885cf1ba5054e046860f0f920c5c1088c6b008d01fe0a987bb0ee602d432d808d00fe43920a9c0b50ee6196c046854f09821f043dd882102a6173c4368869045e0f4c2a4848b02c508be2e784d5045e34f40b1c0fb0a45054e3b987d2816b02342a787bb1eee06c404680b50f76054c53b8a7f06fe396a0a9c08d0f76058c52e837f02a5058e046804704220ddc17784c302c61f4a261caa5081b220c5824377896e1f043dd8bf706fe1a1c3628acb154a2ae45828af3151e0f640c78877105e2c1c4c787491a290bbe5548b011626058c164c877162908462a784b709860c5c40c41638f760dfc2a787c1103a173c4828363185e103205ac08d0f76398a046c4bf0986130430787c90f821eec2a3808d17ee08440d886b902c6105416485d101690b260d887bb0a8e12dc25f84c30a460bbc09f84190bf5058e25b84bf0b9a12742ff85f702c616da108c547011a0ea43dd8821177212fc261860f0f921f041bb8211098612fc30787c90f820b2405a450994922b4c3d08ac08753019c0af85d11a790dde26184c101c20ddc291841508fa0ea42ff4377897e130c30787c90f8208462e680b5801208441bb8d56811b02d42e685d1011a151c26184c10c1e1eec284850b095514260d885088a170c0477140b58a8e1eec05a850b0f2e146405a85470986130436986290a462ff407045098a121f4a3cbc5470f7620723caccd5155914663dd8bf7016a1b042a387bb0a170cac41042c980ce142a05ac5470c1e1eec3ca80b50a320c0420882c88a331ae43078547190e146406f8ba50f2e0abe2a48481055d1fae3cb87e1828234f205ac7950c1e24c428c80b5190d18e63e487c50c711f760ab8599169e22da3cac547098218a429180df0f291e8653f8a650b822bea3cbcd3d1d5a059a3cac5470f2a3ac42fd4795896e12fc09b81b10b6d18a620a847d00ce2852284c60f0f821eec28485470b9e21a469c8c7509160b2629182c91041178e51e8a371e6e28fa255c81d095620822f0c83315dd14263e089ad0f8221b42f081fb0c1e1f243e087bb0f8a14242f1800910d620744108df903e20caa109c60f0f82084c31445e1898613043ca85e30bc2023477147958f8221b23bfc75f0ec20022285c41101c2148a01fc60f0f761b04285803e83f7130c30787c10f763eec6e185470b9e36ac17781fa8ef741844e38a6a8a231b3485d8d0f063e14423bbc83b1bc11dae41d84f88eb721146534753955e200454f475187f63d8c675474b884a29c2396ca2f07b220fa38fcaf30e3e2ae2392cd6b062e0a1c1c582d3029a38ba38fca7714ba1704520470595ca129c56446bd8a421e840a68d2309e91ade3d987af095a2ad452c8a3d151610945734689951212b4545468395c612b457846818fbe239c5b188cb11c6305c30281b71972063c33c841f1d5d19c65348a4f150e28cc2e08a848bb32a2c5728ab514b229cc51e83a5158d0c261848a708b6728d453585c1153911e6435814f198110ce23c8ad487d73c64572437d8a961afc2048ec9091a0faa1bcc8411a9108160c6818704090d8e5f085cf1f8219c4291415394c22be42a38a1d06f22994441887514a2299c2498c0b0b9e17647318a4d103a2ee40a98c2d06c621a21bcca610a8e1f8c1be8067082217341bc85230f82130c61682ef14ce21f4528437d94c20df4533887d1fc50df62a384e1143a296c2e785d906fa33021b1ca6114b60df42e78a6710fa21d41b18a5086fb19c435f837d145e153c2918eef1042103607d8d3c86fb297c35f868714a6382452a853701d60f6453086ff0c0e33642a384a3098634f42918539027e027c0708c2314990dae52f870314b50d8e1668a64863b098c1be42a5854a3eec1b141718c2224a40b88666806700cc51c40a381460c721b1c5d300110d8626a88a51ae20022197c54710410c4e27e8a82860f1b34197428385060a1402f428f86c2) (ReplayFast.packedGroup 6 0x2be05683210ab61f9c02380af1aea162c09f8d5901d20a142ba82b281072114590404d800a0744575820b009a386c549404d829e0744575800504161f9c19389e315ee06fc53d8b010972158c20d80eb01060134108c2750c0a0b7c34783848107053c0e88aeb000a082c0df8a7b04ea072c19389e315ee2c54041841b160203ac471893d009a06dc16f868f042106fe25c8357037d08060db82df0d1e3bda0e8c1d11526080413a814f064e020c20d8005160203ac02689df05be2bdc3ef8605031e08643f187e716262b3c41684a71aee1ed210cc14f064e158c41042118576217415442019ff6053a0fbc32710420e043db87bd05a221b44358b85091a2f7a0e8c563029e361419381651f1e0dd416883ad068e09ba0a7cd851552158c530814f1526187c0e88a2d15ee0014580868f0c0a0d9c1cd8c5f199e29ec39986ba83a3161c53080051602053c54981b71552020c1a78a7b0fb626f44718c1d12c6063c5168af682e70b242c3414f8b0e0c5c78180d1908210bc1c5886d199e17542e98bde816b214c0c0409190760d4c1d885b50cbd0016068800515be053c18b8e1b016202d40de8acf17ca2bdc55e852907b206c4589817309a2165c048417381a22c540d88b13118a053c18b80b115ee05cc53d8e1b037a2b3c05a8abd09a61b0c530818f0ac22094343891516b62e543d8891911be011c7e58093053d05ce0a785611845053e2c38a93029e0344475414f800a2b7c1938e1701622b3c5f28af7016a2af42948561183e417453d86c114c2011c16f8fcb01263fda07ec275031e229c86f40d181a2161a06fc275031e39fa067c6b31c22033a068c00515be072c57584ad109220b406f85a91526034455480cf0ac22d1c57b825118be2c246578a7b0c0e09d406988a712f2235442689630b2e063c56784c314c1034600280d081bf072c575882d1092001418b8e1b01622b3c2cb8b47195e034418b80b115ee386c0de8aa90ac2134c412803b0d861a1c5308fa11099034e2d4908d152503462b083271f8641740b287b70d7e1b045c98fbb008e0a946b740cf943a41143f286b30c2628b42ad8c5d04c238ac1e340b58ac61afc41240b18fca07da002c005016a02c442084f8816b1afc2a6837d01a21d02058c54f18be153c30f83270162011c70b81651f960ab408740b18d824172002c0050642196c57c80b4800b1eec726400380062c4458a87ff1002200c5808adf15260014031c31701ae018c3e48c670c1d018e18b854f1c7e2c9420880b1029e018c3e3909881631da410040638a9e2c942088e3f029e42645bf82890516018a002cb1510062a4c4008adf0ffe2c040418003162202c4067808d000a184c35983890c5e088c16382cf1349033e58a88031526200456f80031622151c61140b1962a200456f80031622151c0588b1510062a4c4008adf0ffe2c0404180031622308c04680050a3a148430986b305ad02c658a880315261ffc5808003162202c4067823d0ce605ca067c0b1162a033c002c00316222c544008adf0106023453d8005159e200c54987ff16021e9c25f83be819f1ffc5808003143a2c42058cb1510022b7c00185471621001658a88031526200456f87ff1602000c58887e70a8212dc06786b301a6037c7208e090ce600140b98f07016100160678b150ffe2c040018b1110022b7c06f8e0910062a4c069800508220c0206fcb150ffe2c0406780d30422000c588880115be12dc2a087e710062a4c06f8f7508221484165882081bf2c5406780d300062c443ff8b010d66200456f84b70a82200c549808301fa080429080df162a200c549880115be12dc3ff8b01019e034c0018b1101061b0435980fd04020dc4522854115ee298434387e70f521e943ce800903a205cc53d818f01620bdc1e68d168403001428d8c8681fb084425b85410fce053c4df8009049e1a14031840f0a360a24604909907d202c2069c00316221ffc580880115be12dc2a08803152603742308521091219cc507814f0401033e58a880115be000c7218b108107000c5888083162a1ffc400880316022b7c54986bf0a96102407e8ba7096e0374108837c8107033c580880515be08640018b11019e2c044028adf0a96201c5498259096e173c5fb84d31846020a067c00316222be406780031622034c6a085a881a7000c58886bf0f721eec361837d0b51033e0018b110d7e072c5758a6106c21ee43dd87bd0fc61f943f3803b06fa2c4c57b8acf15be16a42cb8a09019e291465b8bcd19b5033e35f831705a6033c0698e7716750d860018b110aba000c47b8b1081fb000c58887ff100603f45808a930d8642da10cc6f500062c442a58af916020964403881d15261b2c10c8caf107a0d8237ac0031622152c57c8259103a139c34386cb14c22bdc56781dd01fa2c540018b110dea2b7c2d4880516021afc4b78a7b1976291418b8db68deb000c588854b15f22c0412c880710422a4c185831714f632ec52240fd80062c443ff880110062c0456f8a930d7e102407e89310c1e0df233bc3290c531b04412409181222baa30fcb15155221dc2c345e18dae2c54101878514cd146605c85530a321b4c1ed452395fa1f5c58d451983621ca405c81cb0aa63a4404387d3064a20920ffc6f703fd0dde360831506ed131e26385530171142e3bd8a3314d2))) (q (ReplayFast.packedGroup 6 0x1c2115c3111049041e36086c30456041c708828904fe01141bb44318ac21382217c7e70aa6309a083c1070c95102626581bd081102fe26581bd017e025c204c4d7131a03ca1dec7e50dcd0e063ef868f0c0a305c5fd8fdb07010e1629883fb095a201447d891d0a062ea406184628703305c60e8b031fd2354459e43718ac615aa0c6c69f0e1a063473942a58f7a1edc18882a50702403412682d086d30364436436198162fda1abc4a108fa17344bf433b822e1f2a165c60505950cbe4068f8481fb1f7c07e40df8fbe037a180c09d0fb90b5e4038448859f1f5c4da4119822e0462074c4fb01d10b2e402875080df183403742c98396160a163c6a70d010af608b84de8577004c1b442b989921432156c2f31fd50a7e306844c852b201c5ab428d900e10da145c1f91dbd0a1626084b484df16bc62640e38396038a130c2870b55094625d89e6820f041c05b41178976094205bc289016d017e08b805e8237046c02f40dd81ba017a052c0a500bd047e08f805e811f023c02f4251897a017a042c08500bd02de145805e8023004405b412180220482007c00f0241038600780e0847b006c25284cb037a007c26b423991862a82111c0010bf9086605585b107ca0d02106ca7f15a62b8454b80271491082e5758aef10ea2bc20fac005148907ce58d8deb1e0502ce4768aef152e2b4c5e88a4915c223a4062852d0b7a02ca0e8c09f0a6e26720cbc597018106566f5871b01961c543e9417386762c6a0a7c4d514d1046618783bd08ed042e0b688fd000d03d604980bb021903b68698aac81d31fec7998f2b0a0233ac0628a36819720f4051838f071a03d2051c83d10da21ac3b080d881171b7c56540818116020405c408b83961c6c38a82a281132efc3578b8a8103268c08c88430e3a1fc425c80550b1e116402bcd1b009b0a3404440158a8a1d62002c561036200145808057002a201c001825901162a4a00ac0cb00ae001400a820b15d62b3c0268abd1602020448e893d01462b7c6ec805b0b722c5440e87b70fca21a457b87330aed028e02b80e920da0c5c1938173014503a602b90b914f6032c002801504162bac5678b130b2e03a425381bd009a2af458087bd0fca2bdc829827515260c5c326810a8197015c00a8acf009a2af42948adf20ba028c605881c81032f2c02b8005002a082c5758acf1626165c25381bd009a2af426883d90e7e2bda02bc005002a082c5758acf1626165c25381bd009a2af458080eb143e27d4343814f15be14a40658057179613441ec8af718be1f9453d8e1904ea2a4a02bc7b10a520fec40284a7123a24f46ec8ba90a06312433385bf01020ae411d805681970054567804d157a053c56f8529000a2c041fd880501da1a1c1058aeb1626165c07484a7037a287c4fa89b120a62bdc3f286cd14c207cc7e1890514f62aa416d8e810142032c471893d032a386454941959552298458081b7137a19a41b38733199d032e29488050b2e129c8298bcb183a24a425980cb10aa18440ca414f81da053c0b9ca93002a2b3c002820b15d6129c0de804d157a2c0460581f30b9e29ec03f8f770a3a09d45f08a6107e232640e8883d1611053e076831718160cba076c7d3064e03b4085cb1516260054567804d157a00145808e190fca2bdc3c58adf0207035c28740ed8fa60c9c58a8003000a00541058aeb159e2c4c2cb81bd009a2af45808a9301da2b7c1fd85bd0a521e2c6978af701261b340238fca81db05941938687000a00541058aeb159e2c4c2cb80e9094e06f40268abd160235647318a7b0fca09d457b86db0c0a0f644538929125e243c4718b9509b20a540498fcb021607d405d82bd0759028e4758b12802b37ac554801515d6072c0b940158ab61f9c40e8197162a053c002804d0af61b6c322863f029e0f8c2bd8a610ace386c54980a314f609d42ad804d157a0014580819f16261f6c00a84dd1a0203b458481031886082456f85cf0a3908261fd84ad03a1040e3f385d3108231f443640ed907a03b4837820901b239bc00440158af629843f3855b1042159c0a78e1b1526028c53d8275009a2af40028b01037e03ec0818161110e13cc69a8adf094612f41fd801503a22c2410684870f8241bc2f441d1900e18340059080837f17ec30085d30941067e2d788351135065e6f5885921b1053e2c3804d0af6011c0028b0120d610c40518a7b1c362a4c2ad87e7157a21243ed80e9029e067c0498d6109ea08e40cb8adf0f8a128c25d8593064e0fec00a8aa9037e25cc46a884d112a258a0dfcaa915262c0453081b704ea201c5cc8b37114e19a44de860d0e660d9c4b68b08833f15ec0a7884901d2028c53d87db1c362a4c53082df086209d40028b01100e156c3f3819f09ea08e425184bb002a0a6c46a8d01114e066c3068e591611067e0518a7b0fb6386c549857b14c20b7c0028b01036e01348358275100e156c3f3819f1c2e208455480f90536236c46a8b63166e26f4420836710d61ccc33483f1143631c456f419f962a21dc70b8aa8832f35847d1414f800a01342ad86db07b503a6589882d19ea072c57540a39c36156c3f3804d015a02bc05180e909ea1f2425d8197002903a60268e1b015e028c190855b1f1e02b42ad87e708ba065c0cf805f077a164469a40a38ab61f9c0078011050a12f405181a30879) (q (ReplayFast.packedGroup 6 0x1940e683a70cea0ee471c44a99c5a0f1a24bcabb14863ee4548446994f218344d7444d87b21c0c2768bcf1bb90cb62a3832d15be06a642081a8865b151c2a980a3158a11342b08a3b037a149c2348a71065a0364457446995ba1c040e58ad70b2e058c04f8cc5133911362a38da286d3364c1b4432d8a8e0cb45128ade865b151c6cf8547068a059e4418a9e8257208440e86db21ca3ab469e832502cd0456420811502560362182c55d092d0bee2a38bb8836b1b04619416f86ea0c12096c12d02c603f45468a910fae0cb42178553151e328c0218a4f0d1e137454c8de50e7a05bc542849f04b63d7c1f883cd1a0905be51985531946293c01e841b085e2a3c3478043072e1f5c3b987e70e7a0bec54484df104229a438582db031e3efc1e6892f127230c44a388cd036a1dc40f3821b02de01cc224c8d111a50bee2178a8f0e7a14c417d8e5d12860f344918e9100b62a2a19ecc171f7d0cb6096832d03ee0cf21b5c1d910d90bee39e897d1aca0fc412d8a8483ef1b4c15841c590ee2a62096c7171c362a343eb855b01d61f9c0b180fd150a0bec193832906422a0c52789ff0d4e3cfc4bc8877109a12fc234881d0b2612f451286e30eaa002207ecdeb1ec221240fb8849095217c40e284b50a0211242b1844d025a361c36881631bd63d844c781cb0e2e2e1c4b8907f104a12ec01d8259094e0dac18b80fd1321143642484a90be2361c0e28717096914066f58f61109207dc07581c5096a361c42484a90be21b446f5844d0dfa127c2ae83610f3620941adc94d14510b5e2e88bd4838b37ac7b08849038a0b5a11dc667047619820e2c8491bd63d840e2835b1b0e07dc085ca251082364408544f98a6e201c78884d104f609f448a8b4311fe3f4a22ec0871d21071642481c512e237ac7b0884909f107164248501132207141fd880502c637ac7b0844d131e12b4286836b197203dc49e8449025a1f5c49482750d3a1172286c4ad109214044c881c507f620140b1844d131e361c5b084491a0624744ab8c851f921172280cdeb1ec2361c4248877130a210451280d91ad513e60e581f689bf150460f44dd944a03647d643fd84d60ff226acd0118990ff624f83fc838b11340e241bb9a0206ea264c68f04ea063c14c88db11aa2d8c59b84fd10ba0a52231c80704ea301444b444d9b0e2124231844c897f1f9c2ad8c26889b21242268d87109212a42f886b90dfa1e44420811508fe16b225ec841144a12ce06c8868895337ac4408f60890f20046e0447d8b2e34ba120c2410011118e3a7844d930a37ac43b8f6085af22042f841c595e61c0c57f412d9016361c2b0812d20fe0712096c44d025a0b5c551412d889a37f44248985062e0bec03e897109761584579898f1b0e328c83a8f8f01ca12d409680cd06b5113618b847c85af21240fbc877130907161b5884903ee17c45798af51b0e264423181b7064e0c840e28c850afa40b44c281cb0e2e2e1c38287b705ae0d9c0d4c86d035203620e2c8490be2121c2b08af315ea071460e844d05b60c9c18b8321190a11742be829b205a3ba404989850946072c4b88705095a1f9c56c881d09ea3c1c2e7897e889b071442485f1090e15845798af51b0e0bec0de807d12e21c14005844d04e62b640968463115215f2096c2fb0ac2361c06b907f008e043668c8d6d021a04b46ac8564890f2bcc0758849100e1ffc4c889fb090d071657980eb109217c425489fb100e0712254c93d109217c42b08d8720fe2bcc42485f115ea039423184a9090f11f44c241c5927a238c579898f01d60c9c194831713f60c8455180e51f6e11743998dfd038a26f2226c4b50ac22bcc4c7880507f6113449e86670d0e418c072444d95e620144c78af51056121c25d82fb062e0c84642844c890f2f2c25a8af307f620142b0898f15ea20ac6c3884909961f64294807d125225c44ce809320fe011c0728f650176043462f83170af911f66c3856110421edc3924463909217c417d807d0e0a2bcc4c7836b03ee06f457a8991036e118c4c28561100e317c41088250afa1edc3438ee905ae24f41b387ad1f6d118e57988491322201c2f882fb00fa1c144b8898f06d612ec0de8af51056361c5bb902d20ea12d407280cd09fa2b6449e8d59089b15f44944035881e104401a435b95ba1c0c56c41f7890e12cc1b58463089a0b6c65786fd08ba0b7c17c89910be207dc35c8d130f721ef45c2835b0f2233c433e847d001107de259844d08c632bc1b5845d05f217c416d82df13220bec25d9075096a011c458898f01ca01f44b888ed0b2e12f457a8ad915e614a41fd806f0ac207dc4c244bd8e06063c1ec857f15b912ee5668703159112d655d8703156d12ce231844d05b632bc1c18afb14ca0d3c53f8e57067e0b7c17c89910be241d40238ac105f61a9c569895f172a24dc5e988b115a60b6c57087f90a52135c0498fca890f0d64231c46314ca2ab41788fd488c70dac24384631545121e1b58703154e118e178834f08b91136226836b08920bf47b0844d06d6112417b834508bb430453a444d94ca292417b8a7f05fa3482224ca430e0628fa21ec0d910dd051621e8145001d10f67a181450241051e4b0814701b110de3a18bc0873f1c4c024430d8f72127c11f835b1409062e3de87b90392062c1868c0684ff0e7c25f4071862a) (ReplayFast.packedGroup 6 0xc9407380190146022c5368a7714e228c429884688117009c410881d002a1b6c18a90e5131e058c343800d071a1ccc106812b1b32022c0bf811281170f640198ab30a5a022a095c0271042207400a86db03e20c544c781630d0e00341c68733041a06c46578113079a13bc3e287c90989044e3ef87fb0c623cd44978b9900e9028e0e584a311da13cc5dd81be803300541c680d90eae439400685d5004e208440e86db062a039c3fd83250ec2263c0b1824d10ce16e416d86870e6608342c98719195e395c6dc8019109a25e449988d90b3a18c42c083cd00ea24b4768829a80eb09d42588a850aee2a2200cd04111063da200ac34f071a005406c876501a200640138113103a1a1c1828deb0ec2263c0b187570466106c399820d039629a45358a7714f6293482681b104aa028c27e8543110624f42ce8b0d129225446f38b89053e1e042258205119e01d2051caeb1542220c5774019804e044c41082db103a1a1c182838d002a03643b08765131e0034399820d039607ec0c7801909461ecc4768baf127a03440518766803308340fd818f004e044c40e86871bd60e3400a80d90ec21d944c787570e66072c00c8ae715d62a8412a854301a22a2a00cc1fb0256252c14880270226208416d881d0d0e0c146f5838d002a03643b08765131e058c3ab841b001a1ccc10680d10ff60cac075800502fe063c3ef80df0c66266c4e88a83152224e412a8f41166223340f3827904ee113c451801883f7044c1828deb071a005406c875714a2298444181b114c904ae10687df004e044c40e8687060a0e3400a80d90ec21d944c781630eae00340e581fb031e297452b8a59100a12b409541fb92661f7c319817f8dfa1cbc657412b81a204aa089cdeb071a005406c87610eca263c0b182490eae219443385b9001a072c42c87cd0f7a1f9c3f1803b018e09644788caf027e25e44b9892d11e609d4068834315162a1c08985971e2904fe42682250472165c4418aea825724cc4968f7304ea2a42051c689095a13f457340159f5a0e3401381cb115e093c00a87e70fc60e3c004849b0a9217dc09885b6802b22bc1c68015004e23dc06480cb07a6126c38c85f6802b009c40e8687060a23dc0648821115e0e34399820d01960e2c0bf838f131e126c2a4848b142a041434e8005087e0f345b982cf125e220c5cc8a5106262a92006c38d004e173c6058821025600340338405093600542a4851d01f607ec50a400d8256173c013800d1b6a177c68e886c801b04ac1b086bf004e0e3409f80a30012210400640a3a03a052c051412b804e0e341b0813f0b9e04ac3b2876306c6205c004412b804e0e341b0813f181620842e786db063e01fc5f08cd909163264095883d203904fe2e787570eaa1e2400485ff028204fc6da8dc28933242c24c44c58302045a24bca6914da28c43a58a4c871b21046678869071a03621d5c2db05be00ec410420d9bd60832103c1b70e5613f2068c841071603446b58ccf1b860c5c2ea80d90ba60924103420d841a06a425e875520850836106832d83622bea106caf711062a8a0b3c1b1149104861838a6a804f048442c85470aa623c42ae8561108204541c6838f0716036400488690e661d54106802715ee2b7c5808abd097e35cc2bb402781960454106898f02ce04841c7838d0012210406c88690eaa1ccc240816307160dec1b388590a8e154c47881bd0aba158429381cb065a156424b83510e761bf46bd8f6b0bfa164c827802715962ac454386930755009e2628a37004e2a12262c3d90d3e337429c84bb813e290224bc1bd15a62c145608caf12be3972106c167108204841c680d910d20e3c004848107160dec08a836710b2151c2a988f10aba1584054820d060e03b2196c5470ff615742a98ab315ae2b1456e8adb15122b8434983510e7602a453886fd194209d42b6416782420e3c1c680091082036443487550e66032c0b1838b06f6045442c85470aa623c42ae85610a4e072c19684bb127a250c49184bf02ce2fe425f8bb31292125c3808de7098a220c54d44c5897e1c043fd81bd07f6140c4b48569109912fe7978ade897704841c7838d0012210406c88690eaa1ccc240838b06f6032c08a83670aba15842a985471dfe12ec56f8b01159e291455e8a9301ee009c2bb8a610b020c1c57b44bb8aba04542a3812106f60e3c1c680091082036443487550196220c77f432d8a4e12fc77f84bb0a4e0cb225fc943124603a40be888315bd0cb66cc8163037a0cb449e894317f2249c4a4892301d23ccc56b8add15be13142cb8570865b3bfc4418adf160229147ca8a930aee156407b8a7b060e2982090c8590a8e154c478855d0ac2149c0e580a3065a210408a8ccf035221b4399901d0b7203642e985e7049a092410380e91b3224845b1808b0fd20d4414083451b720d0c77f81290242003c04787cb0c06189418390b5097639944418b008977220c55e408b90b223c4420886d0b7203a44908b63123a2f2c4918d99037a072c0458581018e11ec27587771c8a15641ec8b591509022e42c88f101d224745e589231b3206f40e5808b08d213c42758cdb0b2e25a45748c771569081e4208287040e34fa045c84903962c0453b8acb1482022c66d890f18a203a44419095154912d62cb8ab4874f412c51882eb14d107361e384a900d2))))) (q (q (q (ReplayFast.packedGroup 6 0x43620d2c09f1235067e0d8817f001a24ea0bfc17f0b0e04fe0bf80051c022164092819f074606947478cf3027e0c4415080b1104a1b0c2a3855d080d04fe42c8849027e02e4105413f9526216467981f5094e165c060907b15f22fdc2a387e5104a0c9409f41a5824a2c74679419f824a0ac20bfc737036205fa09fc005077d04960d881790d6604fc0928b0902ff2c3443a819e824b00a4399812506f22042092c73300520de401481790d6632bc360817f0d0e1454092873703ea2af45308aeb034a24bc5ad8b3718a224540ec8597159e1f9c7538075037e2a4c56f8861095a37c20eccabd03ea1f5c42e81bf0746129c1ec853709a106fe0fa87e71d4e154c03a8a93183e2b7c3878a7a834b1f5c7df8ddd14f60f6460f8553159d04960bc86b3005232bc0bf86c1008e1a1c0928a6715e22b0c28a87d70c0e058c0d2893717a606a456a843303a6165c26884d90a6e024c52583271f9506a654c87e70aa601d460f86831b36037c54041a5962a2d4c20e8e8f1bee2b520bcc1a51c0205e40068e24834b38040d2417f8d7e38040bf81a5801a2c520bfc6bf1c0205fc0cfc00d161d05fe35f8e010e6a05e60068b06824b1a1c58a8b0f1c4a2c1c36086b30d7e299c28a80470c0e04943f387e90076205449d8b53031e24e446f83c911623c5c049853a824b2c547128b070d7e2b0c35985150d82299c58d8b0f0d0e034c3bc84d3024a0bec5258ad503a6203453141418b2e215a09fc1b10e52117405c412b8fce154c22e88228227210c3f3828703da044a092cea70545045681f8b0482271f9c25c884301063b0c0bc811f04c2163c59980090b1a1612084c5470982336429085d1205503ee3598e1e80e301c413f40f78b9a0022076c0d30871039e2a086b30d961c2a05ec0bd034a265205ec7f1017a0aca069c849005103464058439033e144a065c847017212e43f387ca817b1f1c4f58282802b005453e8a6b0362220453f40b781b20daa00ac015150229ac0d8887714fd01d603280b7014612dc05b8cd90ba2003417d80750b5e1f4a03ac0650a8e34345dd8074816f151c4108e43096e019406380bd05f60c5416b86db1776104420786731a7a002405b851b070e0b62063c4b70a8e3c2205ece431e0e151c4108e43069e019438586c11bd60caa051c4b70a8e023e35e8cd881170d3468040658362019203ac3570c0101967318029801a1f4a013c547001a209c67f85c52146168c09240199cc6003405487d2801b009c00687e5077a207441086cb002a1a74014807f17c203ec00c402980ca00a400687e5002a134c34e802710420c9c40e86cd0d96189c0e580a900ea391c54d8aa114a22ab45418a6b0fb609d41044075801a02a401383bd002a001450e840d001a02a401383bd002a001434e8075110629fa03ac00d0152019401487e5002a134c0138a1d0ff6032c0b183bd000a207436686cb0d0e072c03a8a5314b2299452783fb095a1f6c29f407580ca1834013800d077a2874065838d203a1ccc054884100521f9400a84d30ff6001440e86cb0d9a011c41082db0d0e072c12a8883158211ec54b8aef07f6250c4a2859d04ea06dc1048543095a15cc49188cd0c8625440de818306ce2d5415f886d017603642e9848f0a6a092420b84230f021bf403a85eb088a117c0848c971432029203ac251009a0d0c0078085011e13ca032c00d0fca005401380cb077a00144108327154e02a44418b0c805300343f28015004e20841938a9f077a001444180288033173c28e80bd1a7900566f580cb002a009c0688d38802b009c00687e5103a1b343658a1d077a072c00a8adb15ce2c0455284ad01a20ed4147888301d9005600a800d004e1f9440e86cd0d961a1c50e83bd039600645548a9b15422a7c77f8aa7146a294439a83fb095a20144a1803d0a6225d44918c470b72340c2488a83142a019480e8393087900660068027077a006456f8883001a00a60548ae08033003401387e5103a1b2c1de8019157a220c0548ac08033005400680270fca207436686cb0d0e28741de81cb01a20e3405486b70e6603b462488831286248c25f4015801a009c3f2881d0d9a1b2c00c80d10029006600c8027001a28740548b048033009c00687e5103a1b343658a1d077a034400a8bb3160100563068a911576297c56e8aa701ee290a006c115001a009c3f48821063e207400a838d0db61d5c3aa878901b200242ff8141035100364208015071a009c006874f0eca1d8c1b480d901460022006c015001a0e340e580190f9a1f9c3f1803b018e096404585b901b2219c3b087570486058c4c780fd005225e4426813f054a01d41d68327064a36642cb85d88053058c42c800d11e20054499892d04ea03440698029150d01d6063838d01b21d8407e898f02c609343ab88670b72216400687e711e2096401d87cd002a1ccc10681cb054a05946f98d991f2a1fbc0738b9900ea229a073c92f12e6107425a884c8117003400c87e7018e00541c68733004e21b4127808b014600243af848101fa17dc2c9904111063eb47b440a380ce1f82045c38d049e1d540ec4019871a009c40e801910da093c04587550f122394004408b804e208440e8015071a439436d83250fd6019c1574019804e208440e8015001a0e342dc85d501b2219c3b08757049a092487286db062a) (q (ReplayFast.packedGroup 6 0x40a054ca991bca02a20d4cad502f22c540d88b1b00fa2bc42cb843319fe2c1c0ab81bd00d62b0c5338a2b137628046118a990352356424983bd0756292c5578afd03a600f429b860513a60c0427c87111d9906a60bc8b1502ae308c56a81b1163601f45788597086601ac5618a67160e1a6c0de8ae3101a06941fd8a4b18ba1b140e9893f1bb5055e56a8179162a06c458d806b1586299c29385470ac22b8c4788a4b02ae2c1c03e880f0d3606945788597035200ec540896f06161b1444e8afd03a6060c3028cca835306c458d859707f61a6c01e8a2b140206a466d8aaf121e2f2c1718b99070a1ec411d415794ce01ac5618561149600f42a388f115c6149c56a81bd02f22c540d88b1b145626ec50086b9069e2a04153809f05ee1f9430980b1078e07640ba891910be0f3445e88df12f202fc20480c515320a840e782c5155e0c3c08c8157055a0ebc3e58183030a209c72a859f0dfa21320eccae30fca2a041e38e45079a05d20e8c0a509e506d654c81b51585069654c8ae30a6206943d781bf8f6610920dac5531c2e307c525828d150106b61f180568353165c1888cdb121e30346288cc6834b2b8c54c80c507f606dc6818f65124a1ec432181d882f31dcc0348179033f01dc58d418b8fce01d20bcc773109207ca092c3cd108a189c56182150b121ccc3ae8e5d160d01ae6f181250da201a40358077127501ae7f08afd0fbe0a4409286d100d22c540cf806b163617840bc870916b63a9c4bd807d15aa33fc5788597109901ae3f1806a82f3067c0bc4125833e2c1c2ae8125162e4174115818b1501067e021855d0d7e13840cf822b1275067e0cf803b009d067e54c855d0d7e138458d8a671fc22be4176812515fa2b5405c905d031e2bc452584cf0b2e23745e981ac80871afc2ae8105093e41d461383bd03de010c1868403088e13a4315418b9496010c54c8a670cb606c458d87db02f21b44158825b1fc22b541f8903d15f905e658d82911fc22d420a0c6f31c621be2048c00d012233fa092c141024905762de8aa08283157440e81050fc61f946df41258e7600a4082c1790e2e04942ae86d1104a127c0a0907d0bee04140ae81611c0e096c00483b918da22441f641418e2e15740d8818b184e05020c5c1790e2e15743688825024a0c5c0d887e509d20aec0a041798e2e04942ae86d1104a127c0d88cd11ebe041430085ff091203243dc87e502f208fc5af80090e8e172c2db80531ece09b20bcc6d1093e157441281251ebe041430087170362050603e8418824b127c368855d0086096c22383b9024a0fb42178e43145104962ae83bc81db02e467f40a984ea229a034c1b101da2a0405489790b3a236442f8b0f162a01a4571812515aa050417a8abf160e1acc0bc8953216641a454c827520f105e635986130fca106c5718a81078e1f4c0ba905d079a3914525414181da2a040548979126605e4587412581da2a0458d8b15015225e449987e70aa6049456187d31416299c3c2881c824b154c3f3806915c603b454080a912f216745878b15157e2c1c3e98e17177228746008a990b422bf2034cb0f01da02a44bc859d126601a40a087e703162b0c03a87d30a8e2fdc4a98a1d0d0e299c0928b0683171f9c58d85e117ed05065878b1b01da2a040548979126605040bccac302f23f8457e4179962a2d4c5338a0b0fa5050605c8af115aa2a0442f82f50fca00640e88a4a81db0d441a287d2815302a41ac81b1127502a605481b10e522c6c5878afd0c0e2c5437f80ed15aa154c3f3816311062abc753881d0d0e1174410832514ce06a40278b50815302a40768ad50aa61f9c5878b1502c62c6c1a78a810fb6220c5578ea715323f8440e8a1d04ea272c3668b071bca299c7b78b45036e0b7c341894500321c2c3218dbb110d03b626580ed03f62c6c219814101521a1c3f184cb161e2c540b18afd0dfe181c1a88a8102f22b0c0bf8a4b0d2a019454c8d9b04ea092a0bfc537034905e658a82cd06a22a0458786ff155e132c0de81630d7e1b5c5838a671ede2384178818f0d2a24e452588df1fd505062af847101522b8c5878afd0c0e2c54265843315e206f403481631586074c15b853b101a10744978937128e31445e98b3109da10c42b48a4b1a56027c4b78a8081db132c0de8b0f162a058c38080ed109904963068d6509fa2b8c17d8a9881db132c0a04069836a03b40df817f001a2b8c0c58809056a2c3c0bc81250e66058c1588b1d11e23a3c13a806914163f84109406991e2092c3f286131c46254c33f8175095201a475a418b801a06fc0bc817f024a2a640cf831120ba0ac458e8825103e02c42ae818b054d03b642480ec836b06fc0bf800d02f2049439981fb16361a0c3f184310f86013c02282cd04122a644b781b50af2184c71183c702ea073c1dc830e841300340bf8b1b06a205fc00681bf15c604940bc8b1b0862292c06288090fc6207c16d804f15861f0c56a8e8f040b09d465541fb839606c458d41f19d9624745e58d28836b39240da81c9062a32b43e382d1044e09c20bac65502ea11da0eccae31532366c81341bf82f206fc0f88327024a0c4457c8325063607640bf800d056214545618a4b15aa2a6454083a514cd07c609281e98a8e20920ecc1251c861ccc0928179037e184c33f87e5103e0c6c0f441bf801a) (ReplayFast.packedGroup 6 0x1b7417c83e5038e149c29989c50432067432b87c50c32185c05241c7902634cc776419d8e4e21fc4fe40d18d0e060c32380d1139a0674056811709e903464e489f5100a00bc015802d00620be40f188c717322cdc6288f7102d2141c43c89f10b72034443f8a0106be402a0e1c8370c2a33b20afc4cb0c9224745e581b1069e405a06cc875032d032e1aa8ae0815337ac36080a9001a1f8c72787d281531f8c00687e70d861fa401d87bd0f9a001c30d83f1015203646cd80cb01b604960b980b281b7036c43b8a35153e2a7455082390181036e5448a33150e2a2c04f852d0b7a11f206cc40f08220364006840081b3071c00486c10666070c3dd80db115502a60068b61080102463f3833a8103001c10184db0a4901de0928077144602a4048407780ee02040e940178daa127c6c780d9002e0ff43aa800902be088a0e9ca2b016f210425e8a250eaa02da0a5c26b03a50106020832302ca0fcc6b7814d029606ec132815a83a70c8c508419f813e14dc646419987be13ba040c87b10e6020451341258362289a054c877042101de50f81b100ed02466f58a0c81030d2c506407790fe289a034caef090e2b82030c62108b234dc6cb8aaa800f001c0138061141606c42ae80910fa501860138007141606c409287d2800f01840138dad00c2009c8598a990d9a41a452580070332151c57180c51b362b5456182db063e08145404061800e2b5401381d300ee1b0403082db063e0ca41db83151502292c2a38a9904ea0202030c02700ee1b0400381d315aa3d2c0348b1516c2255c048806114962a042a38a9904ea0b84040cb6f15c501a6003888b010201a45404081804e1a9403b4069800e2b545618b1b15fa1c240408a4b0a6e011401380770ee601a40838a990d3e1b040e981bd05c205fc04f87a509ae243c48a8b3716b618d40cc81830a8e07f457181af1e4d020601380770d8241a203bcafd000e2b540de8ac3160e01f4346860508660204571854701222c54034807710421f8c01d8b1b01da1c244e7817f125e292c08180a880ef001c56a8ac3004e0c7c1948a81149605fc03b8709163506661138026812308cc0134081800e01f42198af115fa2c1c3028ac30d1a074c56a81bd004e14a41fd8805012206c45b086d312ae2c6c0768a4b008a2a042cb80811c8a332c48781831732099c0fe4091960e2b0c0038ad500fa2bc457e8b1500d2067c2cb870919a5001e003812500d202442a987e71586009c410881d063e1b343608a8115fa01d4583880f0fbe1814571868307f60202092c5530fce138c0134081804e0ca418a8a4b05ca2a62003c553000e2bf409280810331049601385a3024a154c1218199877a01a2092c7e70332068415e40079d2212e42d180270c4e146476c8f3910863af47a981b1000e2b8c29181250dfa235c164424b818a32aa124c5511ea1090e30a87f119c908ee11d89f8847f2bb44408aa0847722044ea42338da6089e1db8824844b0c946d8421585220e9c52782e1145d084e42c87ff000637945798ea9154908460068a2a841b1edc7dd86b108d612ca083c61b020d082e02985b68413132c05c41f983f2211c1458e510b1d08065ba8d34823b211c2d1811d0b9632ca052c0a509e905060098623028105f61168e2082bb2a7c0ae817c83f70fac51f8a8d0c922b620fac55d162d065e0fa8acf15d62a4c0cb8ade83e729945898a7f161a2e5c54b41b595c229242968c531c8906a63b786f0834b1b2c3f28bec82d7211402687ca818f1afc25b837c80931f7c3888713009235440b540bd815a02f2051c61b0eb5023e2a087e7184e137c385406b896e15043f3808e806b084449e402794ce01ac5618179162a00d43f3842f0aa62c1c34d8027184602bc52581a51c860ef441080a30556031a013c06b1586299c0bc8b15006a10bc583869b0fce06c458d8a8105621b1457e818f004e2b8c1fd81a91496134c54c81b51bb62abc49e8c1d12d506a658a842f160e2b8c1fd880f05621b1457e8605031e06c458d87db0d3628ac4dd8a01007a14c417b8157079a3a4457881d9053209dc1c0893d035107661fd88db183a2d8c0d4c23b0709055e34d89171d5d009e5338a8102f22c5401a82b10d8a2bf40c781b116361f6c2178b070aa61f9c0358ac3096e009c41082db02ae292c385803d079a30c475781b712722d6c54c88df12f618b4041829701fa024c42685930785055e01a84b702f22c542178b0705621b1457e860514ce063c0358ac30d36154c3f38e1709a62abc54c8211105e232449e8201083e376a01ac179162a06c458d806b1586299c56a815703521ae450e8c27069e2bf464987b90f6e1eec01d818f03b200d45ca893911be0f24031905d153225ac5574035888631a41428afd0f5e181c2bc8b0f006a1d1c1998c1b0a3e116c1f0859a83b3299c0bc8b1502ae06a4613803b143a2bf40c786b9104a0b6c03581d319260d3c56a81b116362b0c51589bb140223c440682a71fee0c5c82e809901422a64557827512d61df446d88dd0c12182c5ad8bd3111e394c7f7839e8353055c56a8179162a06c458d806b160e01f45788597035207640f983bd15f907ce5618a670d362b54302832e83b306a4540807d086605e458a81b119fe2c1c0ab81bd00d6299c1de8afd03a615e40c786051d5e24bc05484d3062e))) (q (ReplayFast.packedGroup 6 0xbc0158fcf127a251460b88cd00da27a40a3814b1392034477c867905ee27541cc89c48297051c7e7806d13d225143218943120224f460b8041002e2784015803102b62fd46d989dd13b20f640a584290fc6149c4fe8825139e1b4c4fa415b85b60c540b4414b802e2784020802b0062052a0a3cfcf00da27a44a18901002e2784020802b0062273401d814709ce0c7c4ec814b97ea20844ee85271d15051e020803b139a3f3c03689e9127a305c4a2801713c2196c4e4814713a20c2c611814b17ea152c0c189dd172a27620a3c01713c201046ac89c50c862334017802b005a0bac0ad406d928a190c466801713c2010432d802f005600b43f2806d139a0c1c4e4814703c6060c0a589d102b70b041a289d516aa0db44fa810b1401052e6ac830b17ea22720a3c01713c201046ac89c5060e272417e849313a901b64a28643128622ec020806d13ba051c4e8816905b60b7c6d689c8828f010400b89e1034a27643f2802b005a39f485989c51392027c29b8fb280db190c4668041002e2784017802b1c862fd436286cd05b627d44e4816916aa0c444ea40518082005c4f0802f005600b43ce879f0f4606f47218bf50d0e0b6c7e78945119a190c15f89d106220c2c18a89d5139a27245aa8ef90d8a27d2020c9f900a2010405b8a0080a327d44428218808321cc1134017802e0144012c00d1401005e00b81bb13ca12b4402802d006227e434886970d1627d44ec89e900821c8c0128eed0a0e14ac2dc84d513b9009600b89f90d1627a434889f5100a06ec4f2805114021a644e4806d13fa010438a89f10c1a1f3c256891d001609cc0a389cd108200920a3c1a30fe633ec18c823a808301b44fe80170d1627a434c89c90d2e276434889f500a228040dd89e5008220140a389dd1db63a841f284550c06068c0d089cd02961efc012414b8fe212b47768527040100960dd89e500da27f441687cf00a228042568805005e00c448e892112522d8c13a866b004a27420a3c7cf09f614ac33d8597123a2f2c69483cd0ca6068c4e6888119b627544e28d5304d60dec0a5875502b62f7a036c0170d1627a434c89c90d2e276434889f500a22804020880509f600bc01888350e42226c676860300da2774295867b12422d8c3358733198238dc435879308f211fc120406d9d4206842da4051802e06ec4f284ad100a00bc01680310b7a141c4908b6312ce27c402889f90d221a5c34589f513b227a443981c313f90146018802f037627942568805005a16f4283892116c6259c4f88041028e19ac302806d00a227a20a3c031005e06ec4f284ad100a00b42de850712422d8c4b389f1002e010427d865b0e661ce44fa814713d21a3434789d91392157424f8b6119d220941ad8798828f18540ca908f0f221274422906f0de101b6018802f037627942568805005a16f428389250c8601043d8860513d21f9443a887713ea275475489d1057e0b6c40f4017837627942568041100a00bc015802d0062005c4fc81d30a0e248447f8b630c76199c33489e90c06183439987e513e2065432783cd001a280439c89f50f22124424f842713b1005e0dd89e5095a010440284fb002e06f44ee852b0cf6405448e860d0c0a2f2c4f889e900da014602889fc80db14ac405887310fe08ec2cb8a0113ea08346944017837627942568805005e00b40188017140216f443988790a0e27f44fa89210fda16bc0368b6312ce27c200bc01713fa051c35489f4828f005c11189fc802f202c0dd89e5095a20143e7887f047627d411989d9002e051c4e489c50a660c0c0e3423390fe27d4405823b037627942568041005600b4018852f17ae4054490860d0c0a23fc4f889e90852083610683cd1d8d051e0b28555093e09240a382311a0108666f589d4837706ec4fc81cb14020864113c9fd10f60b344ea4223869622144ea4219837627e40e58873140106ee020865b0375084643e89d483770ac403e4179869e2732020c805005e00c4343804113f205e44f486050c7624f44a18c17124606ec4fa81b10da227f44ec87d7033a277410889e5164e3a42108c04113f200c40178687100a05e44f4863b1286248c01684ad0a0e074e2de800d000d06ee02081d313f105e602089f90d96276436289f50d0e2014017802d006200340bc87390cd2250c491819d13ba272c0dd41d3801a280443a81b113f906ee4f284ad0b7a141a0cec4fb0a5219ea068c0d113ea27a4343865b005e00ac4e486db0cf23be447082f713aa1c244e2837113f903464f486050d0e00bc01586d10da627644e486791df20bdc0c78b951d450106343880509f600bc0168031101617244f284ad0432149c297852b0a6627644ee89c501a227a431d89431246141c2dc85bd14020844405865b13ea1b6444289d502ca0c8c02081bb04ca3332068c2190a66271429589dd0a5e276429381d3139a202c2e489e5095a1b1c36783e50fe203440ce421983a627343ea880b0b9227942568687100a00bc015802d00623bb47b281c71242181417c88ff16c627a44e486690d921b3c4fa89d90ef210aa108c49f04de2584102c23b13f9074e405835113fa0d6411d419d93ea202c2e489e5095a1a1c402802f005600b4018819d0d9e27645eb852f124223fc5b182e9085506763ea89f50fe2196c40585c913ca12b434388051392) (q (ReplayFast.packedGroup 6 0x3f8456087e5001a2c6c2a08029044a2994356849305623a9c0328a7f01ce1acc54b83a7075218fc4438e05160a06dc05d8cb101c211d404888e716c621147914233801a436a0d0c3cd0341089e1de802882f709140bd418596261dcc01440a18fce17bc30986b30be9026604c80a1030902d63e487c10f8a15dc1fd87330c761bcc0d780b484471ee43e284f2843b003410cc00703622bbc6f5866e842b18143eb82df0991084635c87470f2508362ee837683530f040d442058716333c24683911a4a05340a48bea8353102c0d442018c261e3432841ff85d60a520fcc31d001107d61fd806e83d3155c3e087bf0d96339a0f1c3150d8216920ecc5531845074e425888683933c1c03541c78c2a065437887cb03523bcc658848b0a4102f600683e70fa502b62ad8321015a02f46fd811683872acc34d8ada837711cc236842a834b047c0fc41018a3a104469e40f9820203e427a40f18fe212e442383e300ae03c20b4c7ff05aa0b4c0d781688347085c7fa41a1a11e2c320b4c36702d106765388a6d02da28c20c9c877000d0616036804882cf05b451a887702cd05b634d816c82bf0b9c062836d106216f45238e97123a249448f88770f6209ec60b8bcb0c86260c0af823d0582218c2ca85990cba0cb407181b11581038e1ec8b950c62087407141798f621ecc13a8a7114e628c45368a4d16fa16f434d8ca482db0fec0db80c50a620bac6818f65124a1ec47e3416986ba0aa20adca6110ea29920a5ce8d10ee3b5a00bc01709f101de00b807706e501ee03b807a828f01dc00b81848257005c03b876c81c701dc0c940d1802e0b0a067c077002e12ba00ec01700ee007203ac017111901c600b888e80db005c5a1404980ee33ba010c077002e16f41fd8605149e063c3ed882913360854519803d0a6207640ab82cb116612bc7f483d707a209e44978049004101465b09075020901062d180e2807f226457d8ad30706257c31b4031908a0502017c53713a500b60d88a9680572a945518a5120ae2a9a013c641084100965758597159d005e10c8397002e06c41024017802e27b401789d905da009c4f0800d140220040158c51005a00c44ee84a50a0e16f4012402b802e27b401789d90d7e009c4f0802b005a22d401f89d5141607d42ae82b120ba27244e6822b13ba2714825809f0a5a03ca01fc01713da00bc4ec86bf001a1574270806d140100be020800d1402009c4f0802f0a6200fa017c00d14020104017803f938a00fc70b8210805f003450080410ee600fc3f3841b004e278400b89ed005600b401880eb00a216e42de89e51d22168c25c89c10aa60f3404980710852240c45e88cd01e600bc16d81270256145c5f489f30e5101c601f8687056101b643b89fc80a301b40bc402f808200fc00b89ed005e00ac6fb855313aa33844e482fd00a101b6018802713c200345008801005a141449088cb008200fc00b89ed005e00ac6de89d11d4e154c4ea82ef05e62724028c6ad16a9010601f801713da10bc4fa403f804e2784015803113ba14a401f89c5008227a41ec800d140220040ce892111fe10a4353869f13922d844fa4041807e271400b89ed0fca1acc02089d5064e207a020c7e5007e2714013801713da0e5c067403f802e27b401f82db016200fc16d841b01d60114013801713da0d3c4e682f305ee0b844ea89c913a21b040e481fe807f009c4f089dd0a52005c4f6803f13d21f943598179094a005c4f6802b005a027c0798409116e22d41e68c1d18a2323c77681830f5219b201fc02713c2277429484a5005600b41ec8409013e05e2013c01713da00bc0158031008227a457c89d9004e271402889d5007e272435382fd00da1fa403889dd0a6e0f642148903119a2d544fa8547184d01c603687e9002e27b457c804100e101b602889d5004e271401f89c905fa005c4f68af913b201044f486a7005e00ac4e686791192305c03689dd0fce01c62a08c2700e900fe0288027138a005c4f68af913b201044f4802f005600b435286c1007e01c44e68e4313a2142c4ee82750a6e0f6404f8d110f4e1022028c01713da0144360832503d101464e48547002e27b457c89d9008227a43538027138a307c4e6808d05ee3be44648c1700a227441888bf513ba01b629b809f00450146020801713da2be44ec89e90d4e009c4e282f71df2231c59b88c9031e00bc0168275074a0afc4ee87a50fce2eba013c01713da2be44ec804113d200bc015802d00c6153c6ac89d1139a09d433b89c9004e0b7c3538ef9031e275446483b31c2e305c3d28b9513b9009e6ac89cd002e27b403189d105ba09d457c89d9008227a4017802b005a27243538ef9031e23241d98c1d100625ac013876b13f9010600b89ed0d661332012c0b913c9005e02080170ffe009200bc0510082005c4f0865b00da1a1c72189dd00fa279425380d1028e27a4346868f13b2272427390b11b0a152c6748db3063e06c401d89d10a1605a44fe82751e9d051e00b89e1008201b43438e4313ba00bc015802d0fca069440f881d13b20b6c293854f0d3627144e490b3060e27444e6827521510346343801713c2010430284cd13d101b600b89e1008200bc01880d10c06183430289f113d206543f2806d0cd21ccc0a38a010e7230a44fa4147907a21ac4348c8102d90346020801713c2) (ReplayFast.packedGroup 6 0x429a00ec01d0ac2010457d8ac1006a2b4c54b802714ca29241d28fd4804f013c013801d0a4e010401a8ad312be151c4d48a49152e2b840628035001a2c6c523891d17961a94332404f804e292400e8527152e010401a8ad312be2b0457d800d16362c1403e809b0c0a1a3410c803b094e151c5708fab019602344ba90c9207d009e2b0801d803a013c013867714c9009e027800d16362a5c4018041006a2b4c4af8ac101da2bec3538fd504ea063c02a8027155a02cc01486b9066606bc04e40b3837a2bec58683831dfa00fa04ec04115f6063c16f8275001a2c6c401803501da06f459588e311ce305c49488cb1ca60e0c0f086fd04a60842013c04f003a0c9c01386b91049009e006803500822a5c00e8afb03ba011c7ea8055031e0b7c148804f1636200c07681bd0b862c3401381af064e09d47e581650126043c14e80bb0cb1009e30d832703ba011c560803515a6010457d88211f9605943dd8093021e3fdc2948ae107520404013851b0d09015601a89ab15a5013e00e8a97008200d4569895f15f62c140278a6516ba317c53f404f958200d4569804f0a522b84006807d0432129c0208afb160a181400e8b1b152e200c07681bd06522d84589811500ca00ec13a892d1252260c49e87d3138605941f883a91dde16e42e6886300120d9c12f404f803a2a5c0278a6500aa29fc01d88a9197e00a202ac03515a6003403e8219094e010457d8b050c0a2c6c401895f158203b40de89b704ea01ec4948395114e24f42ca892f16c2429c58981910312270c1fa8098809f00d45698041003a257c0ee8c5f16e5007654b8041006a2b4c4af8ac1037a2bec0068a490a6e013c556817305ce0154582807d0c0a1a3410c84a7013a09f4059803d036e30c405e8301003a165426889d3122a119421640bd9fa60fd447c8b99197102ce020803515a6257c54b8a49158214dc02a809b14fe013c53288a900510276020803515a6257c56085370136003403e8219094e2bec582868d0c0a0b9c58d880301da06f44db807b12520e54453809d11c616544978b2b03fe06e4071409b801a2c6c401803515a6027c13a807a811b00d4569800d0432129c5568ac1149214dc58d88030082257c0de84fb07f6059c2de81b502bd015602a8fd480d300d405c4055806a02e40208afb158200d45698a9714920e9453286c104ea027c0278aad05ce003429b8b1b1006257c07681bd0432129c26b890f166e229c595838300d21f4a027cac1006a2b4c29b800d1636200c020895f01da2bec02a8b130d3e013c65f803b013e09d403d80a9098e0e0c6578f37043101ee006803501da2b4c0de804115f62c1403e86050432129c789404f9582010457d8035009e2b4a02ac03515a6010457d8ca3009f307c53283a514fd00d602787170069013e01a87e7158201ec2a0881d0da60104560807b011a150402a8035009e023c3f3881d069e02f2047c5410fce023c0e4881c80f7015454b804115f6013c5828605001a38140468a4915c201ec53281bf02d901ee0fb803480ab010457d804f160a18140068e05006a1dcc0468a490fce2c6c4db805503b203246a28a7f1cae0cfc5608c8914ca00f403d8ae11f5614c40ab83cd07a20f5c7488219019612b406788b3194a23e413b82790e8610ac03a849880f71f9c01a8d4514ca010457d804f019232245608ea7155a076419f8e570aa6023440e800d163601545828e05149212dc38583cd1d5e18b4783892f127225fc5e288cd0b72244c0418e8d0736218a02ac7e7104e058c67e82870226047425c81ed09ca01543588ec30eea083c08f86ab04c2115c004404f885e00d60468a490fce010457d800d163626dc58987d30aa63a9c6fb82b110422a5c53f8e570d0e0b6c192880304ea299419f803515c20314059804f158200f42988e9d0126025404d89c1043233fc2568a47123a305c60e892901a201ec79e40b39636200c58281150c0a081a01ac00d0fa61f9c2a98821064a299415886871bee29fc7538a9700822bec25b818b009e2c1408a8605006a13f2046c57b1c36385c059808d0ab6003405e80af06420ae205ecaad14ca2a5c58281b7001a2c6c401804115f629fc3e988510da20b1c56040b39c2e023435c8184811b156c1ed4069835e0cca020cdeb017a37ac0148fe1158202345708ad30a52010430986b31bd62ab43f2800d069e0dfc53f8a4900d20d9c0b983ff14ca0f1c0ba83cd0cca246445e839d033d01a605c87e500820dfc1a78fe1158202345708ad30a52003407686130d6637ac58d8801043202cc85983c7039e05d418783cd07721994711890f0e662f144bb40419bd62ab40068b1b011a2b844008fe1008205cc03483bd07ce15843fc807d008a434c68780b280d337ac01440419bd60104293822680830234570800d008208642568b1b1fc22c147d58deb15821f94034891d0fa62f2c85984d30d8a0f9c532896f0d3619940fa81a080831f9403e8e910082211c25c83e30226169c0d2408d8fca30a42a38a1d0a8e003404682250fa502362a3808d183e00a2046c7e51fc201945248ac114ca00f40068b051c0a039c56985370a8e29fc17b809f011a02ec07988b5166e1f4c5dc87d1152d02367f080e715a6151c3f28065001a01f410c84a7011a2c1407681bd0a4201e43e98bb903e621140e340e79626)))) (q (q (ReplayFast.packedGroup 6 0x3c4403dc27304ea01ec338402394f600145228abd15ee056c1df809f0a6e063c17b87b31c96008a02ac0550c36012c046800d000e1f6426587471a261ae433e803b104a0fc429385610a8e02e410e85bb0b2e0c2440085bd1a5e07c403a809f07b228fa02ac04b001a001c43a808d109201541938311013a29ec5228abd15ee2a4c1d2815a813b0154188861b0096132c3a386b9066619f40bd80b9192a211412b4055809600340038877011a132c6798a6b15362a8c52886b90666063c35381af00aa0c5c2d98a350f66230202ac61b0d721d1c33e8333065615841bf87b7043e34d40b0817b0de6095c1fc83c115563b9c209404b801a001c43b808d1092132c3ec80d100aa186c08386c1015241a42f68c01103a33cc53585470e8e393c0f5809d07e209a42f98eab0096036a02ac0d1001a001c43b808d1092132c076807d043a129c2cb8055062a0ca41928de5150629ac54d8aa3019a2a9413a839480ab0344006800710ee0234424805503ae1b4c54d8aa3154a20943c5854717190156265807d043a165c25380d1001a001c43a808d109203b453d8cf3000a291455e800315ee3db43c5853707b21a341ca860513a641ec665827304ea1bf42a383a90306211486a882104ba015460687b90b9a03740d48eee81a300340038875011a21243f4831f12ae1a944108abd15ee3db42a3878b1fe5033651a85371535032e3e285210a3e17341e240c5822217ec1058a028133158482e8165064e043c04c80c5203605341d6878f12c10316193816503f23d3204cc56102ca0c9c0878fcb00ce12747a689610c02121424483ef026a0f2c2b2890c8023059406b8263075a427409980d5048e0604008900280671f64499885f11b201040c7801b013e18f200dc18f0fb2006c2658a3700661a9c72984d9172a3f6c38987110c160262060c3d90d4e3772031c59700c502f62a383bd001a18540ca884502d606a4084403f8c261acc5fb82a1007d02760068bf71a8a366a046c55d001a02341de90da81372a7c0608a82811b003400384cb109202e4046809b069e027405e80d9141615745dc82870456007c35f807a817b003410140b3831e133a04ec84909960034046809b19e6001a04dc0b90aba127c06487e919be026c2fb85ff041604c41b2409b8aba01443688825013602e400685e50286106483e409b893e019c50a8dcb129a381a046c4cb017208740468cdf15f2003404d8d8b0076014442484cb094e03b400387d910ee2a945418aa3146a1814231409b8aba1b4441290b106220412046c00d000e37ac679407b86220dd416982d1069205145df826103a9007e3de87b706220dd416982d1068e0d240a28343048a2ce200dc01f0036136203aca6d013e28da034c379062240e40b78c0d091a2f0a032cd6b07162ffc102406381720872027c63903c60832021ca39147e18142f140418e5a294a01fc9530d660ac40e64035894e05fa013c1b1003b003458d8035003a08cc013834f007e01442ae804315f20bbc6cd8069024900fe1198027003a282c0214027803a08cc368803515a606f40208afb160a1814028849f0aba292406487e90076027c0138ca3045607bc532833f152e0fc45ce402784660074064803b0aba1b444128051149200d4569800d00fa0864253804115f62c1430280ed037a041418a8463152d00761a7801d050e29fc00e803f062e010457d8027008e0cfc031804f02a6153c06b8e35164a38fc16a901b09fd013e5708ac1006a2b4c294801d007e0c5c0068069043201044af81bd1636158402788250d72429a031c04115f62b0453286a7008e007401f8317006a2b4c00680690432129c4af81bd163626dc589856100ca018c5708529009e1a8431b8fdb031a182c04c8ff709ae0bc44878aad18a205947ff8a46809f129c497804f126d019601f800d00822bec01a8ac100d208642b08a650d4e007418b8ad316362c1408a86db0c0a0334708810315c1009e00e803f062e009c006806904322b0401a8ad300822bec58d864b160a18143468075022a03342b08ae10206019203acb61007f009c01a8ad3001a01a410c84a7003a01044af8ac1037a2bec58d89b71492011429b834f14fe14242e0809f09ae243c48a891917322d6c44f803f1c0a2c1403d90a70c0a1a3413b827903060644149808d035e32f431d866316260fd43a281d700ea04ac55688d302aa0dbc0ac83a0811b0c540fe816f0da600a202ac1c1034500fe325828906ed009e01a8ad3001a01a410c84a70082009c01f834f0a1100fe01a8ad300820e0c006806904322bec560802714ca1a9c01f8b0516363a340668ae1008e007414383170a9e035c086403f804e00d4569800d00d20864253801d00820d3c284803f00c62b8201fcac1006a2b4c294801d062e010457d802714ca1a9c0238b0d001a01a410c84a712be06f458d833f007e24bc49b8561009f31445e98a4701ea135a013c01d050e010418a834f004e1b0c17786391c4e078c59780ff06ed009e1a7801d062a0a1c0208383001a01a410c8ac1006a03b45698afb16362c14746868d019a2b840a980270a9e035c71f85b902d1009e560804115f62c14346800d16363a34702834f14fe007418a8383006a2b4c0348219094e257c0de8a49008a14dc04f817f09ae32bc48789150da62e645ad82a91fae) (q (ReplayFast.packedGroup 6 0xf9c10a8aa2802f002400285530fce0034003884909c61e52008c8450fce0a1c6eb801109a6154c04189ef0b6234043168775041e13d40938343071208a435880388023168c089400b8aa61f9c2d18e91108e12e407882511282047a004c00d03250016006800721d2000e002800d000e21dc001800b15461f640048aa7011a2a6c07e8a5101822d6c4bd8849099603b405c82391099002e006800710ee02340028003001233cc07e8849099603b43ec80b901a22d8411c8a6b198a4152002c009000603f4006800710ea0234265800b002202e406881d7000a29ec0128045032e4104361804e8023005c008852700160024001808d041208742cb834f0fb229b453a8a79149a1a9c22640178996018c265800b002215840018291011a006c006801680371584001808d0f66006a00bc00901fa212407687d9002e330a00dc4cb0f5e12947858ab3194240bc51d401790be132c184803319b628fa008c00b0012000c07e800d000e21d40468849099603b43ec8c1f0046082410e8597002e263c40780e5209e0044021801f1771005e104821d0b2e002c42487d9001a001c04688750006307c011800901fa132c0768c270d7200ec82e822b198616ec48f803303f5002e26580b90926151c004800301fa0034003887710ea023410e84a70b2e002c01d8a6d14f629d466b8017184e1c7c0178a30801708742cb84a7011a124c2a38009000603f4006800710ea212426580ed0fb2002c01a80230d72209482e822b05b608bc02580470ce209d4453892f121e235402080b30035011e25384cb008d012e3ec808d0006165c253800909961ec40258d89147e027c798404b8c0e290c52f85c11575010e25384cb0086011e6c48a3f0afa027c453890f12c9010e25384cb0ce209d406f8f3714a500d61928628801708742498547131e002c19281d7104a00145228abd15ee1a1c01a400b931e0874253849309960034076800701ca008c008871f0ffe002c13a8043003e0bea021c6710af9002e25384cb0086229c04f892f121e25946c488e10081000e004800d000e21d43ec84cb10921f940238547077a208440e8a1d19e6000c09f8b091eda0c4418d83250d0e01f43068a9314f6056c10e84fd04ea129c005893c808f1f94004800d000e21dc0468849099603b43ec804719e62a6c4cf8aa7171a1d4c1de86c5094a14a42b0881f146a0b6c0258613069e29ac04f805514a20cac1e3803d056a06bc0ba81cf079a0c3c7228409017e0ebc1dc890f122a24640618e23178a314447988cb117a1ccc1fb8c8d0172087411c85bd12ee15bc78a80770896048c11b814703bd0156006800710ee011c67983bd0ac228d4424808d15362e343a9834f14d61f94362881f05b642cc54182750495012e29484a5099601f4552821d04720fec0fa85bd1a5e1a6c04f812114a1011e3138009001a001c43b8875011a212426580ed0fb2254c025807d042608742dd8047077a244475485270ac201545388adb14ae2b7454490290c1a070c5f940558b761f642de80e9123a24845e58b63133a01d402d8055097629da02ac3fb00a9016e53c809f148501564be800b0d3605e45274047899601f42dd800d000e21d4046800520f63e2c023404b8fca02341a7803e808f0034003887500122c2404684cb00fa3db485a8a1b00de0872004c00d000e21dc43a808d1092132c07687d90dc2002431380b9043a129c2cb80470426012c34e830700aa3e2c03c8911148a2af44d88f6d02b642d483d803d143616f402d80cf1a5e07c448e892111f2025c1ea83cf124e2d8c2b781710376114c038890680f30234025869d00aa3e2c0048627001a001c43a8877008e084c26580b9043a165c3ec884919e62a6c5c68aa5211e16f41fd83cd03e101560258009001a001c2a38493077a33ca025c0470996023400480b9043a1f94006800710ea012c3628a7b19e600145228abd1eda027c29b899d121e314402d907b00fe0bec05e404b80120654265808d017208742cb86150fca003400388770fb2207432786510a4e15842a383cd1e1a13b44878c51009605dc42286f880970034003895321660572023c4cb011a002405c821d0b2e1f94006800710ee02c450e85610a8e0d3c01f8cf314d6011c51a83dd0135011e35986150fca0cac1e382871a36073c08c4009869e012c006800710ee21d40468849099603b43ec802300aa01f4072821d094e00240758561002e004454d8aa314a22a943c58605031e1ffc54f8b95125e229c13a8151062e040c73040118ac201f402383271f9605944108f8f021e03143dc87bb029a026400880f6802f00ec7098a6a8013132c42487d9001a001c04688750096008c02a807d043a165c25380e510ee03b438f80090076265c5368a6b14ea40845188a4d0f160f6429b803d0612274c24a82fb0e2223ec338846f002e2422004c00d000e023402588490fb221d40118055099601f410e84a70e3e1ffc2cb887701da01ec55b8d89147e296c04f803d05ee2594487891918a222f4422805b01e60c2465080bb00fe032c290851f115601e42e686b11922002203dc4cb00fa08742538605013a28dc54d8a5305ee063c03d8c050cd901ee03e807a813b1814265807d043a129c1ec809d146a28bc0c78eaf125e01ec453409d87b21814265807d043a129c2e0853714a2) (ReplayFast.packedGroup 6 0x53420a8e088043150425b86a2803f12dc3f28015128207a42a0800b0056007c385888703a6038200fc0150c32007c0cd87e50462194400cc6c50031007e69a84b70fca00544a0800b005607a42a08b75110e074c2c880e0802b0d3c25b801f1e5215043f284f52006013400582b110e220ec00e8deb0022005200fc541096e002c23085210912110420a400b8016000400f80fd004d007e00586fd069e007c00b87e70c26008435980fb0ca20f8c0be822d034e37ac0d88201006623d2005c34f003e005c00081630056006c0068027036210bc003800b004600a43098025085e2be40c54029802e10bc0d8834f0fce00b4010803f005100b600580230002005c217800d000e06c4013834f003e058c015801b005a00960128687100621d483d815b161229ec57b84ad0c0e037a012c2b1002d002e00b842f036200343f38001108e12e42d18e91001617bc14581a50e52171c30e83b9010e120a00fc0170d820ac2007c34b003900060068007004e000c0008c2121d100060178001022e2efc25c8129001e04f401880250aa617ea000c01f0fce21140158ec1000200d402b816b0236186c3bf8037036234041a38042806f1f9c4228ec1000200d40b5808500ae13dc111855707d100d600087e7108a0ce46eb40018fce2114760801f005e00ac0208dd7050200d437586e9046200041d8803707c634d46f58731035604cc12b874d0f0e1e0c27981db103e10d42eb40378fce011427b40358fce2114017801f0082375c0238035006e00e469a40358fce2114017801f0082011c6eb828101260bfc3f388451bae00d400f873300c2008c0d8800d19fe00ac6cd80071c2e009c2ad82810fce012446a8bc512ee053c0148c27002101260d8800d0ab60a043f3802b0036012402790ab05ba012a027c00d000e385c01382810056006c02e90f08097138c10140499c2e009c14082730056006c53587db0022130c0508a5115460b7c6bf404782661f9c017801f0082011c1dd8e6a808f1f9c422802f003e01046eb8621114100d600f802f0fce211401584b71d8200d4023805f0081011e3f384b70a822dd402983df07c60ee403580ab1d3d01064228040806b00d469a4041809a1bb40b5403598ca1f9c42284b71d821504017820f006a13bc47a804700731f1c02683bb1b2d00d601784b70a8231943f38845005600d47a487c7009a365c4fb83c10a42042407c8820806b12dc2a0834706a60d343f388451d82007c01583391bae346c051811b0efe010200fc035066e1f9c017896d006a083c08b88450122346c01c855309de007c3164039966a00d6017896d0fce211401a8039008f375c0428342807300e401a802f12da045c3f388450f8e0a0402686fb07760116277855b02660bfa01cc035005e04dc69a823112da2114379834f036237ac3e38621010a224a01ac039026e37ac01a4039805e25b408b87e7108a13cc27b8557035a162201ac02f12da045c3f388451a6a00d40b584670442016401bc55309e900d60178d35069e25b401586210c3618541a9800d008100be19a8845005e011410b81411bd601141d8834f213e04bc0178031042e188c00988450056003401b845b17b2022401a843b00723bcc3d58021094100c610b8001006101163f38845008a0cc46eb4045836200346f5802b0fce045c0b5861b00ae010e1a78041803a045c3f385530022080c255805107d2029201cc5530bf100d63bf8b66805f37ac1a787e7108a12e476081b1003a072c01585a30b1e11640b5802f0c36154c00884ab040500ce09b8364805706c4015884100ca01a4014402f822e1f9c2ad81d0805700ac013402d885e031c0c5402b800e21dc00b8ea70aa621246118a6b002210bc0144017802e00740018c2100122a72012cbbf029204a4007401f822e066400f4023843a37ac0d8823f15dd008601083e50d6a184c76d80010aa20d02010c7f107ca1ad40be8c8e803f045c27980a71a69006e01580270066008c0178a8f005a212470580c9150a006c2a9812d151a21d463d8025149e1a3c00f8df714d227cc545808f15121a24010403380462124705801f0036154c1a784aa805b06c454b801b005a0f9c549402f804e000c543842f152600b643a802b801a2a62012c0230036009c006855309c6212486a402390161f9c5038003150d007e00d8e171506009c00681c480372a1c001802c802f212401340098012009a008c00d000e33cc00b800d000e002455287ff000a154c3f3882907ce35140828aa31c3a294454d80e5031e006c00f8011154e00ac39e892f178a2e64431857712fa16e461a8a9e80231f9c6a2810507ce0a44008401f8ffe267c3ed84a3096e12e408b8a9f043a16f41fd853100de121c0678aa7124224bc10b8b630169006e3f38d45020a2a6c2a98e1d07ce2a8c302800d000e0d9c00d84a3096e12e408b8a9f043a16f41fd8531194a01bc399896d154d006e0068007003e217400d401f8fce351408283e705220044286401b8fce35140828a9b14a2154c70e803d10420b6c1f38aa3031e181415a800d000e1ffc4cf882905222384497893712722e644a388bb119a237c2bb8437036619847d281e71fd22a7c1f883f500ee14f409d8139002208740778aa7012a2e043b8806d0896086c0244017801a001c0048aa5000a2a0c00b8a5101a6))) (q (q (ReplayFast.packedGroup 3 0x295454e8e33092624f419e8a6e802b08cc0d8801d0fae042c00388770002001407e8773001e002c4c781630056006c3f38bf51b160b6c0098aa7154a00445288f9714d638cc0db8d59127a251451a8c171292233401e86330e0e1b940f28187046a01cc2248450802708cc3f38d8b000a00ac731808e801f002c0028017036200742a087e7001a138c0c5841b141600440404005800a004c001800e802700140098c20800b004c0d880050039004e3f280150026185c1f1801f015a222400c8476803f150400a82510fca12dc1f184f516ea022c17f4015896e1f94005802b002a25040f4801f0a2202bc01080e100ce) (ReplayFast.packedGroup 2 0x432424b8a4d0f660672002c0091fb9000e0d8801d0006003c002800b002e004c5658a5515921a3c00a4013802e08cc0d8801d0216001c43b80051c86004c34380151545005e11981b1003a000c0858007001600040a580130bb5005611981b1003a042c00388770006003c00580010056006c00a8acd1596)) (q (ReplayFast.packedGroup 1 0x605b80010ddd000e21c80019bd600040058011004d00060068007004e00ec005802b00061fec000801b10ea00147e1834f14f229dc53d860d0192) (ReplayFast.packedGroup 0 0x6c40008deb0005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2193173 : (runProg 6 (evenMask 217) (s2193173,get4 s2193173 0) p2193173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  intro h64 h93 h94 h102 h112 h123
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u30 := (R u94 Z1481 94)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2193173 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z3011 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1003,Z3977,Z1003,Z1003⟩,Z1774,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨(R u1 Z382 1),(R u64 Z3277 64),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u121 (R u93 Z1249 93) 121),Z4062,(R u121 (R u93 Z1249 93) 121),(R u121 (R u93 Z1249 93) 121)⟩,(R u71 Z1994 71),(R Z2644 u123 123)⟩,⟨⟨Z563,Z3658,Z563,Z563⟩,⟨Z1394,Z4154,Z1394,Z1394⟩,Z2193,Z2755⟩,⟨⟨Z840,Z3881,Z840,Z840⟩,Z1567,Z2313,Z2882⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3101 u123 123) u128 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1089 70),Z4008,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1814,(R u121 Z2531 121)⟩,⟨⟨Z440,Z3341,Z440,Z440⟩,⟨(R Z1295 u30 30),Z4093,(R Z1295 u30 30),(R Z1295 u30 30)⟩,(R Z2060 u102 102),Z2660⟩,⟨⟨(R Z628 u69 69),Z3721,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1417,(R Z2220 u123 123),Z2790⟩,⟨⟨Z884,Z3914,Z884,Z884⟩,(R Z1608 u30 30),(R Z2353 u48 48),(R u57 Z2917 57)⟩⟩,⟨⟨⟨Z187,(R u121 (R u93 Z3144 93) 121),Z187,Z187⟩,⟨(R u71 Z1144 71),Z4026,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1848,Z2573⟩,⟨⟨Z480,Z3488,Z480,Z480⟩,⟨Z1347,Z4111,Z1347,Z1347⟩,(R u121 Z2104 121),Z2682⟩,⟨⟨(R u71 Z720 71),Z3789,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u93 Z1471 93),Z2252,Z2819⟩,⟨⟨Z926,Z3941,Z926,Z926⟩,(R u65 Z1679 65),Z2399,(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3231,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1196,Z4044,Z1196,Z1196⟩,(R u6 Z1912 6),Z2615⟩,⟨⟨Z521,Z3572,Z521,Z521⟩,⟨Z1378,Z4130,Z1378,Z1378⟩,Z2154,Z2700⟩,⟨⟨(R u112 Z778 112),Z3854,(R u112 Z778 112),(R u112 Z778 112)⟩,(R u94 Z1525 94),(R u112 Z2268 112),Z2847⟩,⟨⟨Z973,Z3959,Z973,Z973⟩,Z1722,Z2425,(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3015 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1034,Z3984,Z1034,Z1034⟩,Z1780,(R u57 Z2496 57)⟩,⟨⟨(R u65 Z405 65),Z3317,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u121 Z1257 121),Z4067,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u71 Z2002 71),Z2648⟩,⟨⟨Z575,Z3689,Z575,Z575⟩,⟨Z1404,Z4158,Z1404,Z1404⟩,Z2197,Z2764⟩,⟨⟨Z854,Z3897,Z854,Z854⟩,(R u93 Z1572 93),Z2324,Z2891⟩⟩,⟨⟨⟨Z88,(R u57 Z3106 57),Z88,Z88⟩,⟨(R u94 (R u70 Z1097 70) 94),Z4012,(R u94 (R u70 Z1097 70) 94),(R u94 (R u70 Z1097 70) 94)⟩,Z1823,Z2547⟩,⟨⟨Z457,Z3384,Z457,Z457⟩,⟨(R u94 Z1306 94),Z4098,(R u94 Z1306 94),(R u94 Z1306 94)⟩,(R u57 Z2072 57),Z2664⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z3735,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,Z1421,Z2225,(R Z2800 u102 102)⟩,⟨⟨Z894,Z3922,Z894,Z894⟩,(R u94 Z1625 94),Z2361,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3158,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z1152 71),Z4030,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1852,Z2581⟩,⟨⟨Z493,Z3509,Z493,Z493⟩,⟨Z1354,Z4116,Z1354,Z1354⟩,Z2112,Z2686⟩,⟨⟨(R u71 Z727 71),Z3803,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u94 (R u93 Z1510 93) 94),(R u112 Z2256 112),Z2834⟩,⟨⟨Z933,Z3945,Z933,Z933⟩,(R u65 Z1685 65),(R u112 Z2411 112),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z3258 u123 123) u128 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1204,Z4048,Z1204,Z1204⟩,(R u6 Z1925 6),Z2619⟩,⟨⟨Z526,Z3578,Z526,Z526⟩,⟨Z1382,Z4135,Z1382,Z1382⟩,Z2160,Z2729⟩,⟨⟨Z792,Z3861,Z792,Z792⟩,Z1539,Z2278,Z2854⟩,⟨⟨Z979,Z3965,Z979,Z979⟩,(R Z1742 u102 102),(R u112 Z2463 112),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u64 Z3059 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1041 93),Z3992,(R u93 Z1041 93),(R u93 Z1041 93)⟩,Z1789,(R u57 Z2503 57)⟩,⟨⟨Z417,Z3323,Z417,Z417⟩,⟨Z1269,Z4072,Z1269,Z1269⟩,Z2011,Z2652⟩,⟨⟨Z579,Z3708,Z579,Z579⟩,⟨Z1408,Z4162,Z1408,Z1408⟩,Z2203,Z2770⟩,⟨⟨Z863,Z3902,Z863,Z863⟩,Z1578,Z2328,(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z3117 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u94 (R u70 Z1103 70) 94),Z4016,(R u94 (R u70 Z1103 70) 94),(R u94 (R u70 Z1103 70) 94)⟩,Z1828,Z2562⟩,⟨⟨Z468,Z3425,Z468,Z468⟩,⟨(R u94 Z1312 94),Z4102,(R u94 Z1312 94),(R u94 Z1312 94)⟩,(R u57 Z2080 57),Z2674⟩,⟨⟨(R u70 Z674 70),Z3776,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u94 (R u93 Z1455 93) 94),Z2232,(R Z2805 u102 102)⟩,⟨⟨Z900,Z3931,Z900,Z900⟩,(R u1 Z1644 1),(R u112 Z2368 112),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u94 Z3202 94),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1158,Z4035,Z1158,Z1158⟩,(R Z1874 u5 5),Z2589⟩,⟨⟨Z504,Z3519,Z504,Z504⟩,⟨(R Z1370 u123 123),Z4120,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z2138,Z2690⟩,⟨⟨Z735,Z3828,Z735,Z735⟩,(R u94 (R u93 Z1514 93) 94),(R u112 Z2260 112),Z2838⟩,⟨⟨Z942,Z3949,Z942,Z942⟩,Z1696,(R u112 Z2415 112),(R u57 Z2948 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3263 u123 123),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1213,Z4053,Z1213,Z1213⟩,(R u7 Z1967 7),Z2626⟩,⟨⟨Z550,Z3619,Z550,Z550⟩,⟨Z1386,Z4139,Z1386,Z1386⟩,Z2165,Z2747⟩,⟨⟨(R u1 Z806 1),Z3868,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1553,Z2299,Z2858⟩,⟨⟨Z992,Z3969,Z992,Z992⟩,Z1746,(R u112 Z2470 112),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3094,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1053 u69 69),Z4002,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1798,(R u121 Z2523 121)⟩,⟨⟨Z431,Z3333,Z431,Z431⟩,⟨(R Z1291 u30 30),Z4076,(R Z1291 u30 30),(R Z1291 u30 30)⟩,(R Z2035 u48 48),Z2656⟩,⟨⟨(R u93 Z616 93),Z3715,(R u93 Z616 93),(R u93 Z616 93)⟩,⟨Z1412,Z4166,Z1412,Z1412⟩,Z2211,Z2783⟩,⟨⟨Z875,Z3908,Z875,Z875⟩,Z1595,Z2336,(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z3137 121),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1122 7),Z4021,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1839,Z2566⟩,⟨⟨Z473,Z3436,Z473,Z473⟩,⟨Z1336,Z4107,Z1336,Z1336⟩,(R u121 Z2096 121),Z2678⟩,⟨⟨(R u7 Z694 7),Z3783,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u94 (R u93 Z1460 93) 94),Z2239,Z2811⟩,⟨⟨Z913,Z3936,Z913,Z913⟩,(R u65 Z1670 65),Z2382,(R u121 Z2932 121)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3211,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1187,Z4039,Z1187,Z1187⟩,Z1895,Z2593⟩,⟨⟨Z512,Z3566,Z512,Z512⟩,⟨(R Z1374 u123 123),Z4125,(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z2142,Z2695⟩,⟨⟨(R Z763 u48 48),Z3837,(R Z763 u48 48),(R Z763 u48 48)⟩,(R u94 Z1519 94),Z2264,Z2843⟩,⟨⟨Z949,Z3955,Z949,Z949⟩,Z1707,Z2420,(R u57 Z2952 57)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R u64 Z3269 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u57 Z1226 57),Z4058,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1978 7),Z2636⟩,⟨⟨Z556,Z3652,Z556,Z556⟩,⟨Z1390,Z4150,Z1390,Z1390⟩,Z2169,Z2751⟩,⟨⟨(R u65 Z826 65),Z3876,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u93 Z1563 93),Z2306,(R u64 Z2867 64)⟩,⟨⟨Z999,Z3973,Z999,Z999⟩,Z1752,(R u112 Z2483 112),(R u57 Z3001 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3012 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1004,Z3978,Z1004,Z1004⟩,Z1775,Z2488⟩,⟨⟨(R u65 Z396 65),(R u64 Z3279 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u121 Z1251 121),Z4064,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u71 Z1997 71),(R Z2645 u123 123)⟩,⟨⟨Z565,Z3660,Z565,Z565⟩,⟨Z1395,Z4155,Z1395,Z1395⟩,Z2194,Z2758⟩,⟨⟨Z845,Z3883,Z845,Z845⟩,Z1569,Z2315,Z2886⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3102 u123 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u94 (R u70 Z1091 70) 94),Z4009,(R u94 (R u70 Z1091 70) 94),(R u94 (R u70 Z1091 70) 94)⟩,Z1817,(R u121 Z2532 121)⟩,⟨⟨Z450,Z3352,Z450,Z450⟩,⟨(R u94 Z1296 94),Z4095,(R u94 Z1296 94),(R u94 Z1296 94)⟩,Z2064,Z2661⟩,⟨⟨(R u6 Z635 6),Z3722,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1418,(R Z2221 u123 123),Z2792⟩,⟨⟨Z886,Z3916,Z886,Z886⟩,(R u94 Z1614 94),(R u112 Z2356 112),(R u57 Z2918 57)⟩⟩,⟨⟨⟨Z188,(R u121 Z3148 121),Z188,Z188⟩,⟨(R u71 Z1146 71),Z4027,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1849,Z2578⟩,⟨⟨Z481,Z3491,Z481,Z481⟩,⟨Z1349,Z4112,Z1349,Z1349⟩,(R u121 Z2106 121),Z2683⟩,⟨⟨(R u71 Z721 71),Z3791,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u93 Z1480 93),Z2253,Z2823⟩,⟨⟨Z928,Z3942,Z928,Z928⟩,(R u65 Z1681 65),Z2401,(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3237,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1198,Z4045,Z1198,Z1198⟩,(R u6 Z1918 6),Z2616⟩,⟨⟨Z522,Z3574,Z522,Z522⟩,⟨Z1379,Z4131,Z1379,Z1379⟩,Z2155,Z2721⟩,⟨⟨(R u112 Z781 112),Z3858,(R u112 Z781 112),(R u112 Z781 112)⟩,(R u94 Z1526 94),Z2269,Z2849⟩,⟨⟨Z975,Z3960,Z975,Z975⟩,Z1727,Z2427,(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3052,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1035 93),Z3986,(R u93 Z1035 93),(R u93 Z1035 93)⟩,Z1783,(R u57 Z2497 57)⟩,⟨⟨(R u65 Z408 65),Z3318,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u121 Z1258 121),Z4068,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u71 Z2003 71),Z2649⟩,⟨⟨Z576,Z3690,Z576,Z576⟩,⟨Z1405,Z4159,Z1405,Z1405⟩,Z2198,Z2765⟩,⟨⟨Z856,Z3898,Z856,Z856⟩,(R u93 Z1573 93),Z2325,Z2895⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z3110 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1099 70),Z4013,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1824,Z2548⟩,⟨⟨Z460,Z3385,Z460,Z460⟩,⟨(R u94 Z1307 94),Z4099,(R u94 Z1307 94),(R u94 Z1307 94)⟩,(R u57 Z2074 57),Z2665⟩,⟨⟨(R u70 Z668 70),Z3746,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1422,Z2226,(R Z2802 u102 102)⟩,⟨⟨Z896,Z3926,Z896,Z896⟩,Z1630,Z2362,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u64 Z3172 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u71 Z1153 71),Z4031,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1860,Z2583⟩,⟨⟨Z495,Z3512,Z495,Z495⟩,⟨Z1356,Z4117,Z1356,Z1356⟩,Z2117,Z2687⟩,⟨⟨(R u71 Z729 71),Z3805,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u94 (R u93 Z1511 93) 94),Z2257,Z2835⟩,⟨⟨Z935,Z3946,Z935,Z935⟩,Z1687,(R u112 Z2412 112),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3259 u123 123) u128 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1207,Z4050,Z1207,Z1207⟩,Z1958,Z2620⟩,⟨⟨Z527,Z3579,Z527,Z527⟩,⟨Z1383,Z4136,Z1383,Z1383⟩,Z2161,Z2730⟩,⟨⟨(R u1 Z795 1),Z3862,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1540,Z2285,Z2855⟩,⟨⟨Z982,Z3966,Z982,Z982⟩,Z1743,(R u112 Z2465 112),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3076,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1043,Z3994,Z1043,Z1043⟩,Z1794,(R u121 Z2516 121)⟩,⟨⟨Z421,Z3327,Z421,Z421⟩,⟨Z1271,Z4073,Z1271,Z1271⟩,Z2017,Z2653⟩,⟨⟨Z580,Z3710,Z580,Z580⟩,⟨Z1409,Z4163,Z1409,Z1409⟩,Z2205,Z2771⟩,⟨⟨Z866,Z3904,Z866,Z866⟩,Z1579,Z2329,(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z3122 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1110,Z4017,Z1110,Z1110⟩,Z1832,Z2563⟩,⟨⟨Z469,Z3427,Z469,Z469⟩,⟨Z1319,Z4103,Z1319,Z1319⟩,(R u57 Z2081 57),Z2675⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z3778,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,(R u94 (R u93 Z1456 93) 94),Z2233,Z2806⟩,⟨⟨Z902,Z3932,Z902,Z902⟩,(R u1 Z1647 1),(R u112 Z2371 112),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u94 Z3203 94),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1163,Z4036,Z1163,Z1163⟩,(R Z1875 u5 5),Z2590⟩,⟨⟨Z506,Z3546,Z506,Z506⟩,⟨(R Z1371 u123 123),Z4121,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z2139,Z2691⟩,⟨⟨Z739,Z3830,Z739,Z739⟩,(R u94 (R u93 Z1516 93) 94),(R u112 Z2261 112),Z2839⟩,⟨⟨Z945,Z3950,Z945,Z945⟩,Z1701,(R u112 Z2416 112),(R u57 Z2949 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R u64 Z3265 64),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1216,Z4054,Z1216,Z1216⟩,(R u7 Z1971 7),Z2630⟩,⟨⟨Z551,Z3620,Z551,Z551⟩,⟨Z1387,Z4147,Z1387,Z1387⟩,Z2166,Z2748⟩,⟨⟨(R u1 Z808 1),Z3873,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1555 u29 29),Z2303,Z2859⟩,⟨⟨Z994,Z3970,Z994,Z994⟩,Z1748,(R u112 Z2472 112),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3098,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1060 6),Z4004,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1799,(R u121 Z2525 121)⟩,⟨⟨Z433,Z3335,Z433,Z433⟩,⟨(R Z1292 u30 30),Z4090,(R Z1292 u30 30),(R Z1292 u30 30)⟩,(R u112 Z2042 112),Z2657⟩,⟨⟨(R u93 Z618 93),Z3716,(R u93 Z618 93),(R u93 Z618 93)⟩,⟨Z1414,Z4167,Z1414,Z1414⟩,Z2214,Z2784⟩,⟨⟨Z878,Z3909,Z878,Z878⟩,(R u64 Z1596 64),Z2337,(R Z2911 u128 128)⟩⟩,⟨⟨⟨Z141,(R u121 (R u93 Z3138 93) 121),Z141,Z141⟩,⟨(R u7 Z1129 7),Z4022,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1840,Z2567⟩,⟨⟨Z474,Z3437,Z474,Z474⟩,⟨Z1344,Z4108,Z1344,Z1344⟩,(R u121 Z2098 121),Z2679⟩,⟨⟨(R u7 Z703 7),Z3784,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u93 Z1465 93),Z2243,Z2812⟩,⟨⟨Z916,Z3937,Z916,Z916⟩,(R u65 Z1673 65),Z2393,(R u121 Z2933 121)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u64 Z3219 64),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1191,Z4041,Z1191,Z1191⟩,(R (R Z1900 u69 69) u102 102),Z2594⟩,⟨⟨Z513,Z3568,Z513,Z513⟩,⟨Z1375,Z4126,Z1375,Z1375⟩,Z2143,Z2696⟩,⟨⟨Z771,Z3839,Z771,Z771⟩,(R u94 Z1520 94),Z2265,Z2844⟩,⟨⟨Z950,Z3956,Z950,Z950⟩,Z1710,Z2421,(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R u64 Z3271 64),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u57 Z1231 57),Z4059,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u71 Z1988 71),Z2639⟩,⟨⟨Z559,Z3653,Z559,Z559⟩,⟨Z1391,Z4151,Z1391,Z1391⟩,Z2170,Z2752⟩,⟨⟨(R u65 Z830 65),Z3877,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u93 Z1564 93),Z2307,(R u64 Z2868 64)⟩,⟨⟨Z1000,Z3974,Z1000,Z1000⟩,Z1754,(R (R u112 Z2484 112) u128 128),(R u57 Z3002 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3013 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1025 u5 5) u29 29),Z3980,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,Z1777,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z399 65),(R u64 Z3282 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u121 Z1252 121),Z4065,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z1999 71),(R Z2646 u123 123)⟩,⟨⟨Z570,Z3661,Z570,Z570⟩,⟨Z1402,Z4156,Z1402,Z1402⟩,Z2195,Z2759⟩,⟨⟨Z847,Z3888,Z847,Z847⟩,Z1570,Z2317,Z2888⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3103 u123 123) u128 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1093 70),Z4010,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1820,Z2537⟩,⟨⟨Z451,Z3372,Z451,Z451⟩,⟨Z1297,Z4096,Z1297,Z1297⟩,(R u57 Z2067 57),Z2662⟩,⟨⟨(R u70 Z661 70),Z3724,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1419,(R Z2222 u123 123),Z2794⟩,⟨⟨Z889,Z3918,Z889,Z889⟩,Z1619,(R u112 Z2358 112),(R u57 Z2920 57)⟩⟩,⟨⟨⟨Z189,(R u121 (R u93 Z3149 93) 121),Z189,Z189⟩,⟨(R u71 Z1148 71),Z4028,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1850,Z2579⟩,⟨⟨Z484,Z3500,Z484,Z484⟩,⟨Z1350,Z4113,Z1350,Z1350⟩,(R u121 Z2107 121),Z2684⟩,⟨⟨(R u71 Z723 71),Z3792,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u94 (R u93 Z1508 93) 94),(R u112 Z2254 112),Z2824⟩,⟨⟨Z929,Z3943,Z929,Z929⟩,(R u65 Z1682 65),(R u112 Z2409 112),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3251,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1200,Z4046,Z1200,Z1200⟩,(R u6 Z1921 6),Z2617⟩,⟨⟨Z524,Z3575,Z524,Z524⟩,⟨Z1380,Z4133,Z1380,Z1380⟩,Z2156,Z2722⟩,⟨⟨(R u112 Z784 112),Z3859,(R u112 Z784 112),(R u112 Z784 112)⟩,(R u94 Z1533 94),Z2273,Z2850⟩,⟨⟨Z976,Z3961,Z976,Z976⟩,Z1733,Z2434,(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3057 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1037,Z3989,Z1037,Z1037⟩,Z1784,(R u57 Z2499 57)⟩,⟨⟨(R u65 Z409 65),Z3319,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u121 (R u93 Z1260 93) 121),Z4070,(R u121 (R u93 Z1260 93) 121),(R u121 (R u93 Z1260 93) 121)⟩,(R u71 Z2004 71),Z2650⟩,⟨⟨Z577,Z3696,Z577,Z577⟩,⟨Z1406,Z4160,Z1406,Z1406⟩,Z2200,Z2766⟩,⟨⟨Z858,Z3900,Z858,Z858⟩,(R u93 Z1575 93),Z2326,Z2897⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z3111 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u94 (R u70 Z1100 70) 94),Z4014,(R u94 (R u70 Z1100 70) 94),(R u94 (R u70 Z1100 70) 94)⟩,Z1825,Z2557⟩,⟨⟨Z463,Z3386,Z463,Z463⟩,⟨Z1309,Z4100,Z1309,Z1309⟩,(R u57 Z2076 57),Z2666⟩,⟨⟨(R u70 Z670 70),Z3763,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1424,Z2227,(R Z2803 u102 102)⟩,⟨⟨Z897,Z3928,Z897,Z897⟩,(R Z1638 u128 128),Z2365,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3183 u30 30),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u71 Z1155 71),Z4032,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1866,Z2586⟩,⟨⟨Z496,Z3515,Z496,Z496⟩,⟨Z1360,Z4118,Z1360,Z1360⟩,Z2126,Z2688⟩,⟨⟨(R u71 Z730 71),Z3806,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u94 (R u93 Z1512 93) 94),Z2258,Z2836⟩,⟨⟨Z937,Z3947,Z937,Z937⟩,Z1693,(R u112 Z2413 112),Z2946⟩⟩,⟨⟨⟨Z315,(R (R Z3260 u123 123) u128 128),Z315,Z315⟩,⟨Z1210,Z4051,Z1210,Z1210⟩,(R u7 Z1962 7),Z2621⟩,⟨⟨Z529,Z3610,Z529,Z529⟩,⟨Z1384,Z4137,Z1384,Z1384⟩,Z2163,Z2739⟩,⟨⟨(R u1 Z800 1),Z3863,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1541,Z2287,Z2856⟩,⟨⟨Z986,Z3967,Z986,Z986⟩,(R Z1744 u102 102),(R u112 Z2466 112),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3092,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u93 Z1045 93),Z3996,(R u93 Z1045 93),(R u93 Z1045 93)⟩,Z1795,(R u121 Z2519 121)⟩,⟨⟨Z424,Z3328,Z424,Z424⟩,⟨Z1283,Z4074,Z1283,Z1283⟩,Z2023,Z2654⟩,⟨⟨Z610,Z3712,Z610,Z610⟩,⟨Z1410,Z4164,Z1410,Z1410⟩,Z2207,Z2780⟩,⟨⟨Z868,Z3906,Z868,Z868⟩,Z1585,Z2334,Z2908⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z3132 121),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1113 7),Z4019,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1834,Z2564⟩,⟨⟨Z471,Z3432,Z471,Z471⟩,⟨Z1322,Z4104,Z1322,Z1322⟩,(R u57 Z2083 57),Z2676⟩,⟨⟨(R u70 Z677 70),Z3780,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u94 (R u93 Z1457 93) 94),Z2237,Z2807⟩,⟨⟨Z905,Z3934,Z905,Z905⟩,(R u1 Z1649 1),Z2374,(R u57 Z2929 57)⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u102 102),(R u94 Z3204 94),(R (R u70 (R Z280 u69 69) 70) u102 102),(R (R u70 (R Z280 u69 69) 70) u102 102)⟩,⟨Z1181,Z4037,Z1181,Z1181⟩,Z1889,Z2591⟩,⟨⟨Z507,Z3563,Z507,Z507⟩,⟨(R Z1372 u123 123),Z4122,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z2140,Z2692⟩,⟨⟨Z745,Z3833,Z745,Z745⟩,(R u94 (R u93 Z1517 93) 94),(R u112 Z2262 112),Z2840⟩,⟨⟨Z947,Z3953,Z947,Z947⟩,Z1704,(R u112 Z2418 112),(R u57 Z2950 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R u64 Z3266 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u57 Z1220 57),Z4056,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1973 7),Z2632⟩,⟨⟨Z552,Z3632,Z552,Z552⟩,⟨Z1388,Z4148,Z1388,Z1388⟩,Z2167,Z2749⟩,⟨⟨(R u65 Z821 65),Z3874,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u93 Z1561 93),Z2304,(R u64 Z2861 64)⟩,⟨⟨Z996,Z3971,Z996,Z996⟩,Z1749,(R u112 Z2474 112),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3099 u123 123) u128 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1076 6),Z4006,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1800,(R u121 Z2528 121)⟩,⟨⟨Z434,Z3337,Z434,Z434⟩,⟨Z1293,Z4091,Z1293,Z1293⟩,(R u112 Z2045 112),Z2658⟩,⟨⟨(R u93 Z622 93),Z3718,(R u93 Z622 93),(R u93 Z622 93)⟩,Z1415,(R Z2217 u123 123),Z2786⟩,⟨⟨Z880,Z3910,Z880,Z880⟩,(R u64 Z1597 64),Z2339,(R u57 Z2914 57)⟩⟩,⟨⟨⟨Z161,(R u121 Z3142 121),Z161,Z161⟩,⟨(R u71 Z1139 71),Z4023,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1846,Z2568⟩,⟨⟨Z477,Z3439,Z477,Z477⟩,⟨Z1345,Z4109,Z1345,Z1345⟩,(R u121 Z2100 121),Z2680⟩,⟨⟨(R u71 Z714 71),Z3786,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u93 Z1466 93),(R u112 Z2250 112),Z2817⟩,⟨⟨Z924,Z3938,Z924,Z924⟩,(R u65 Z1675 65),Z2394,(R u121 Z2934 121)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u64 Z3220 64),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1193,Z4042,Z1193,Z1193⟩,(R (R Z1901 u69 69) u102 102),Z2601⟩,⟨⟨Z516,Z3569,Z516,Z516⟩,⟨Z1376,Z4127,Z1376,Z1376⟩,Z2148,Z2698⟩,⟨⟨(R u112 Z772 112),Z3840,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u94 Z1522 94),(R u112 Z2266 112),Z2845⟩,⟨⟨Z951,Z3957,Z951,Z951⟩,Z1716,Z2422,(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R u64 Z3273 64),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u57 Z1232 57),Z4060,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u71 Z1991 71),(R Z2641 u123 123)⟩,⟨⟨Z561,Z3654,Z561,Z561⟩,⟨Z1392,Z4152,Z1392,Z1392⟩,Z2190,Z2753⟩,⟨⟨(R u65 Z832 65),Z3878,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1565,Z2309,(R u64 Z2874 64)⟩,⟨⟨Z1001,Z3975,Z1001,Z1001⟩,Z1760,(R (R u112 Z2485 112) u128 128),(R u57 Z3003 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z3014 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1032 93),Z3982,(R u93 Z1032 93),(R u93 Z1032 93)⟩,Z1778,(R u57 Z2493 57)⟩,⟨⟨(R u65 Z403 65),(R u64 (R Z3288 u48 48) 64),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u121 (R u93 Z1255 93) 121),Z4066,(R u121 (R u93 Z1255 93) 121),(R u121 (R u93 Z1255 93) 121)⟩,(R u71 Z2000 71),Z2647⟩,⟨⟨Z574,Z3665,Z574,Z574⟩,⟨Z1403,Z4157,Z1403,Z1403⟩,Z2196,Z2760⟩,⟨⟨Z849,Z3896,Z849,Z849⟩,(R u93 Z1571 93),Z2323,Z2889⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3105,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1095 70),Z4011,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1822,Z2541⟩,⟨⟨Z454,Z3375,Z454,Z454⟩,⟨(R u94 Z1301 94),Z4097,(R u94 Z1301 94),(R u94 Z1301 94)⟩,(R u57 Z2070 57),Z2663⟩,⟨⟨(R u70 Z664 70),Z3733,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1420,Z2223,Z2797⟩,⟨⟨Z892,Z3920,Z892,Z892⟩,Z1621,(R u112 Z2359 112),(R u57 Z2921 57)⟩⟩,⟨⟨⟨Z190,(R u121 (R u93 Z3150 93) 121),Z190,Z190⟩,⟨(R u71 Z1150 71),Z4029,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1851,Z2580⟩,⟨⟨Z490,Z3508,Z490,Z490⟩,⟨Z1353,Z4114,Z1353,Z1353⟩,(R u121 Z2109 121),Z2685⟩,⟨⟨(R u71 Z726 71),Z3801,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u94 (R u93 Z1509 93) 94),(R u112 Z2255 112),Z2833⟩,⟨⟨Z931,Z3944,Z931,Z931⟩,(R u65 Z1684 65),(R u112 Z2410 112),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3257,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1202,Z4047,Z1202,Z1202⟩,(R u6 Z1923 6),Z2618⟩,⟨⟨Z525,Z3577,Z525,Z525⟩,⟨Z1381,Z4134,Z1381,Z1381⟩,Z2158,Z2727⟩,⟨⟨Z786,Z3860,Z786,Z786⟩,Z1534,Z2276,Z2853⟩,⟨⟨Z977,Z3962,Z977,Z977⟩,(R Z1741 u102 102),(R u112 Z2462 112),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u64 Z3058 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1039 93),Z3990,(R u93 Z1039 93),(R u93 Z1039 93)⟩,Z1786,(R u57 Z2502 57)⟩,⟨⟨(R u65 Z412 65),Z3321,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u121 (R u93 Z1261 93) 121),Z4071,(R u121 (R u93 Z1261 93) 121),(R u121 (R u93 Z1261 93) 121)⟩,Z2005,Z2651⟩,⟨⟨Z578,Z3707,Z578,Z578⟩,⟨Z1407,Z4161,Z1407,Z1407⟩,Z2201,Z2768⟩,⟨⟨Z860,Z3901,Z860,Z860⟩,(R u93 Z1576 93),Z2327,Z2904⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z3116 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1102 70),Z4015,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1827,Z2560⟩,⟨⟨Z466,Z3390,Z466,Z466⟩,⟨Z1310,Z4101,Z1310,Z1310⟩,(R u57 Z2078 57),Z2667⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z3775,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,Z1427,Z2231,(R Z2804 u102 102)⟩,⟨⟨Z898,Z3930,Z898,Z898⟩,Z1640,(R u112 Z2367 112),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u94 Z3194 94),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u71 Z1156 71),Z4033,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1869,Z2588⟩,⟨⟨Z503,Z3517,Z503,Z503⟩,⟨Z1365,Z4119,Z1365,Z1365⟩,Z2132,Z2689⟩,⟨⟨(R u71 Z732 71),Z3823,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u94 (R u93 Z1513 93) 94),Z2259,Z2837⟩,⟨⟨Z939,Z3948,Z939,Z939⟩,Z1695,(R u112 Z2414 112),(R u57 Z2947 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3262 u123 123) u128 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1212,Z4052,Z1212,Z1212⟩,(R u7 Z1965 7),Z2623⟩,⟨⟨Z548,Z3613,Z548,Z548⟩,⟨Z1385,Z4138,Z1385,Z1385⟩,Z2164,Z2745⟩,⟨⟨(R u1 Z804 1),Z3866,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1544,Z2297,Z2857⟩,⟨⟨Z988,Z3968,Z988,Z988⟩,(R Z1745 u102 102),(R u112 Z2468 112),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3093,Z35,Z35⟩,⟨(R u93 Z1048 93),Z3998,(R u93 Z1048 93),(R u93 Z1048 93)⟩,Z1797,(R u121 Z2522 121)⟩,⟨⟨Z425,Z3331,Z425,Z425⟩,⟨(R Z1290 u30 30),Z4075,(R Z1290 u30 30),(R Z1290 u30 30)⟩,(R Z2033 u48 48),Z2655⟩,⟨⟨(R u93 Z612 93),Z3713,(R u93 Z612 93),(R u93 Z612 93)⟩,⟨Z1411,Z4165,Z1411,Z1411⟩,Z2209,Z2781⟩,⟨⟨Z873,Z3907,Z873,Z873⟩,Z1587,Z2335,(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z3136 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1118 7),Z4020,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1837,Z2565⟩,⟨⟨Z472,Z3433,Z472,Z472⟩,⟨Z1334,Z4106,Z1334,Z1334⟩,(R u121 Z2093 121),Z2677⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z3782,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,(R u94 (R u93 Z1459 93) 94),Z2238,Z2808⟩,⟨⟨Z907,Z3935,Z907,Z907⟩,(R u1 Z1659 1),(R Z2380 u102 102),(R u121 Z2931 121)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3205 u128 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1186,Z4038,Z1186,Z1186⟩,Z1892,Z2592⟩,⟨⟨Z510,Z3564,Z510,Z510⟩,⟨(R Z1373 u123 123),Z4123,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2141,Z2693⟩,⟨⟨Z751,Z3835,Z751,Z751⟩,(R u94 Z1518 94),Z2263,Z2841⟩,⟨⟨Z948,Z3954,Z948,Z948⟩,Z1705,Z2419,(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R u64 Z3268 64),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u57 Z1225 57),Z4057,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1974 7),Z2633⟩,⟨⟨Z553,Z3641,Z553,Z553⟩,⟨Z1389,Z4149,Z1389,Z1389⟩,Z2168,Z2750⟩,⟨⟨(R u65 Z824 65),Z3875,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u93 Z1562 93),Z2305,Z2862⟩,⟨⟨Z998,Z3972,Z998,Z998⟩,Z1751,(R (R u112 Z2482 112) u128 128),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3100 u123 123) u128 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u70 Z1086 70),Z4007,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1803,(R u121 Z2529 121)⟩,⟨⟨Z437,Z3339,Z437,Z437⟩,⟨(R Z1294 u30 30),Z4092,(R Z1294 u30 30),(R Z1294 u30 30)⟩,(R u112 Z2054 112),Z2659⟩,⟨⟨(R u93 Z625 93),Z3719,(R u93 Z625 93),(R u93 Z625 93)⟩,Z1416,(R Z2219 u123 123),Z2788⟩,⟨⟨Z882,Z3913,Z882,Z882⟩,(R u64 Z1607 64),Z2346,(R u57 Z2916 57)⟩⟩,⟨⟨⟨Z163,(R u121 Z3143 121),Z163,Z163⟩,⟨(R u71 Z1142 71),Z4025,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1847,Z2570⟩,⟨⟨Z478,Z3469,Z478,Z478⟩,⟨Z1346,Z4110,Z1346,Z1346⟩,(R u121 Z2102 121),Z2681⟩,⟨⟨(R u71 Z717 71),Z3787,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u93 Z1468 93),Z2251,Z2818⟩,⟨⟨Z925,Z3940,Z925,Z925⟩,(R u65 Z1676 65),Z2395,(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u64 Z3221 64),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1194,Z4043,Z1194,Z1194⟩,(R (R Z1902 u69 69) u102 102),Z2604⟩,⟨⟨Z519,Z3570,Z519,Z519⟩,⟨Z1377,Z4128,Z1377,Z1377⟩,Z2152,Z2699⟩,⟨⟨(R u112 Z775 112),Z3841,(R u112 Z775 112),(R u112 Z775 112)⟩,(R u94 Z1523 94),(R u112 Z2267 112),Z2846⟩,⟨⟨Z972,Z3958,Z972,Z972⟩,Z1721,Z2424,(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u64 Z3275 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u121 Z1246 121),Z4061,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u71 Z1993 71),(R Z2642 u123 123)⟩,⟨⟨Z562,Z3656,Z562,Z562⟩,⟨Z1393,Z4153,Z1393,Z1393⟩,Z2191,Z2754⟩,⟨⟨(R u65 Z834 65),Z3880,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1566,Z2311,Z2875⟩,⟨⟨Z1002,Z3976,Z1002,Z1002⟩,Z1763,(R (R u112 Z2486 112) u128 128),(R u57 Z3010 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2193173 ok2193173)
